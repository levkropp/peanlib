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
v n7
v n6
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n5
+ 5 12
v n1
* 13 14
v n2
+ 15 16
v n4
= 17 18
imp 19 8
imp 11 20
imp 21 8
* 13 2
+ 23 16
= 24 0
imp 25 8
imp 11 26
imp 27 8
v n8
+ 29 4
* 30 14
+ 5 31
* 30 2
+ 12 33
= 32 34
imp 35 8
all 36
imp 37 8
imp 38 8
all 39
imp 40 8
imp 28 41
imp 22 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49
* 14 2
z
= 51 52
* 12 12
+ 54 2
* 18 18
* 5 56
+ 57 14
= 55 58
+ 0 16
* 60 14
+ 4 61
* 60 2
+ 12 63
= 62 64
imp 65 8
all 66
imp 67 8
imp 68 8
all 69
imp 70 8
+ 5 61
+ 18 63
= 72 73
imp 74 8
all 75
imp 76 8
imp 77 8
all 78
imp 79 8
* 4 12
+ 81 61
* 5 18
* 29 83
+ 84 63
= 82 85
imp 86 8
all 87
imp 88 8
imp 89 8
all 90
imp 91 8
* 4 18
+ 93 61
* 12 5
+ 95 63
= 94 96
imp 97 8
all 98
imp 99 8
imp 100 8
all 101
imp 102 8
imp 103 8
imp 92 104
imp 105 8
imp 80 106
imp 71 107
imp 59 108
imp 53 109
all 110
all 111
all 112
all 113
all 114
all 115
all 116
* 0 0
+ 118 2
* 16 16
* 5 120
+ 121 14
= 119 122
* 12 0
* 124 124
* 18 16
* 5 126
* 127 127
+ 125 128
* 12 16
* 130 130
* 0 18
* 132 132
+ 131 133
* 52 134
* 132 130
* 130 132
+ 136 137
* 5 138
+ 135 139
+ 129 140
+ 141 52
* 127 124
* 124 127
+ 143 144
* 5 134
* 52 138
+ 146 147
+ 145 148
+ 14 2
* 150 150
+ 149 151
= 142 152
imp 123 153
imp 59 154
imp 53 155
all 156
all 157
all 158
all 159
all 160
all 161
all 162
s 12
+ 164 2
= 165 0
imp 166 8
all 167
imp 168 8
s 52
+ 170 2
+ 16 14
= 171 172
imp 173 8
all 174
imp 175 8
= 130 132
imp 177 8
imp 123 178
imp 59 179
imp 176 180
imp 53 181
imp 169 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
+ 18 2
= 191 14
imp 192 8
all 193
imp 194 8
+ 16 2
= 196 14
imp 197 8
all 198
imp 199 8
+ 12 2
= 201 83
imp 202 8
all 203
imp 204 8
+ 0 2
* 5 16
= 206 207
imp 208 8
all 209
imp 210 8
+ 124 127
+ 212 2
* 5 5
s 170
* 215 5
+ 214 216
+ 217 215
* 14 14
* 218 219
= 213 220
imp 221 8
all 222
imp 223 8
+ 130 132
+ 225 2
= 226 220
imp 227 8
all 228
imp 229 8
imp 230 8
imp 224 231
imp 232 8
imp 211 233
imp 205 234
imp 200 235
imp 195 236
all 237
all 238
all 239
all 240
all 241
all 242
+ 12 18
* 244 14
+ 0 245
* 244 2
+ 16 247
= 246 248
imp 249 8
all 250
imp 251 8
imp 252 8
all 253
imp 254 8
* 52 14
+ 256 247
+ 0 257
* 52 2
+ 245 259
+ 16 260
= 258 261
imp 262 8
imp 53 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 255 271
all 272
all 273
all 274
all 275
= 171 13
imp 277 8
all 278
imp 279 8
v n9
* 281 4
* 282 282
v n10
* 29 5
* 284 285
* 286 286
+ 283 287
* 281 5
* 289 289
* 4 29
* 291 291
+ 290 292
* 52 293
* 291 289
* 289 291
+ 295 296
* 284 297
+ 294 298
+ 288 299
+ 300 52
* 286 282
* 282 286
+ 302 303
* 284 293
* 52 297
+ 305 306
+ 304 307
* 244 244
+ 308 309
= 301 310
* 52 0
* 244 16
+ 312 313
+ 282 314
* 244 0
* 52 16
+ 316 317
+ 286 318
= 315 319
+ 289 257
+ 291 260
= 321 322
+ 118 120
* 2 2
+ 219 325
* 52 326
* 2 14
+ 328 51
* 284 329
+ 327 330
+ 324 331
+ 332 52
* 16 0
* 0 16
+ 334 335
* 284 326
* 52 329
+ 337 338
+ 336 339
+ 340 170
= 333 341
imp 323 342
imp 320 343
imp 311 344
imp 280 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355
all 356
+ 172 2
+ 18 0
= 358 359
imp 360 8
all 361
imp 362 8
imp 262 363
imp 53 364
imp 280 365
all 366
all 367
all 368
all 369
all 370
all 371
= 0 16
imp 373 8
imp 262 176
imp 374 375
all 376
all 377
all 378
all 379
all 380
all 381
= 335 52
* 18 329
+ 327 384
+ 324 385
+ 386 52
* 18 326
+ 388 338
+ 336 389
+ 390 170
= 387 391
* 60 60
* 18 151
+ 394 170
= 393 395
imp 392 396
imp 53 397
imp 383 398
all 399
all 400
all 401
all 402
all 403
v n11
s 405
+ 406 2
= 407 281
imp 408 8
all 409
imp 410 8
+ 405 2
v n13
= 412 413
imp 414 8
all 415
imp 416 8
+ 281 2
= 418 413
imp 419 8
all 420
imp 421 8
v n12
+ 423 2
v n14
* 425 405
= 424 426
imp 427 8
all 428
imp 429 8
+ 284 2
* 425 281
= 431 432
imp 433 8
all 434
imp 435 8
* 4 5
= 437 52
* 405 405
+ 439 5
* 284 284
* 413 441
+ 442 4
= 440 443
= 171 30
imp 445 8
all 446
imp 447 8
s 30
+ 449 2
s 215
s 451
* 452 425
+ 453 215
= 450 454
imp 455 8
all 456
imp 457 8
imp 458 8
imp 448 459
imp 460 8
imp 461 8
imp 444 462
imp 463 8
imp 464 8
imp 438 465
imp 466 8
* 281 281
+ 468 5
* 29 29
* 413 470
+ 471 4
= 469 472
imp 473 462
imp 474 8
imp 475 8
imp 438 476
imp 477 8
s 5
+ 479 2
= 480 30
imp 481 8
all 482
imp 483 8
* 6 0
+ 485 12
= 486 405
imp 487 8
imp 484 488
imp 489 8
= 165 30
imp 491 8
all 492
imp 493 8
* 6 16
+ 495 18
= 496 284
imp 497 8
imp 494 498
imp 499 8
* 6 14
+ 501 12
= 502 281
imp 503 8
imp 484 504
imp 505 8
* 6 2
+ 507 18
= 508 29
imp 509 8
imp 494 510
imp 511 8
v n16
* 513 513
* 215 513
+ 514 515
+ 516 215
v n15
* 518 518
* 517 519
= 196 520
imp 521 8
all 522
imp 523 8
= 150 520
imp 525 8
all 526
imp 527 8
= 171 14
imp 529 8
all 530
imp 531 8
* 518 325
+ 533 170
= 219 534
imp 535 8
imp 532 536
imp 537 8
imp 538 8
imp 528 539
imp 540 8
imp 541 8
imp 524 542
imp 543 8
imp 544 8
all 545
imp 546 8
imp 547 8
all 548
imp 549 8
imp 512 550
imp 506 551
imp 500 552
imp 490 553
imp 478 554
imp 467 555
imp 436 556
imp 430 557
imp 422 558
imp 417 559
imp 411 560
all 561
all 562
all 563
all 564
all 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
imp 404 575
imp 382 576
imp 372 577
imp 357 578
imp 276 579
imp 243 580
imp 190 581
imp 163 582
imp 117 583
imp 50 584"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
s 76
+ 96 1
v n7
v n6
+ 98 99
= 97 100
imp 101 79
all 102
imp 103 79
v n5
+ 99 105
* 106 5
+ 107 17
v n4
= 108 109
imp 110 79
imp 104 111
imp 112 79
* 106 1
+ 114 17
= 115 76
imp 116 79
imp 104 117
imp 118 79
v n8
+ 120 98
* 121 5
+ 99 122
* 121 1
+ 105 124
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 119 132
imp 113 133
all 134
all 135
all 136
all 137
all 138
all 139
all 140
imp 141 141
= 47 0
* 105 105
+ 144 1
* 109 109
* 99 146
+ 147 5
= 145 148
+ 76 17
* 150 5
+ 98 151
* 150 1
+ 105 153
= 152 154
imp 155 79
all 156
imp 157 79
imp 158 79
all 159
imp 160 79
+ 99 151
+ 109 153
= 162 163
imp 164 79
all 165
imp 166 79
imp 167 79
all 168
imp 169 79
* 98 105
+ 171 151
* 99 109
* 120 173
+ 174 153
= 172 175
imp 176 79
all 177
imp 178 79
imp 179 79
all 180
imp 181 79
* 98 109
+ 183 151
* 105 99
+ 185 153
= 184 186
imp 187 79
all 188
imp 189 79
imp 190 79
all 191
imp 192 79
imp 193 79
imp 182 194
imp 195 79
imp 170 196
imp 161 197
imp 149 198
imp 143 199
all 200
all 201
all 202
all 203
all 204
all 205
all 206
imp 207 207
* 76 76
+ 209 1
* 17 17
* 99 211
+ 212 5
= 210 213
* 105 76
* 215 215
* 109 17
* 99 217
* 218 218
+ 216 219
* 105 17
* 221 221
* 76 109
* 223 223
+ 222 224
* 0 225
* 223 221
* 221 223
+ 227 228
* 99 229
+ 226 230
+ 220 231
+ 232 0
* 218 215
* 215 218
+ 234 235
* 99 225
* 0 229
+ 237 238
+ 236 239
* 8 8
+ 240 241
= 233 242
imp 214 243
imp 149 244
imp 143 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
imp 253 253
s 105
+ 255 1
= 256 76
imp 257 79
all 258
imp 259 79
+ 39 1
= 261 18
imp 262 79
all 263
imp 264 79
= 221 223
imp 266 79
imp 214 267
imp 149 268
imp 265 269
imp 143 270
imp 260 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
imp 279 279
+ 109 1
= 281 5
imp 282 79
all 283
imp 284 79
+ 105 1
= 286 173
imp 287 79
all 288
imp 289 79
* 99 17
= 77 291
imp 292 79
all 293
imp 294 79
+ 215 218
+ 296 1
* 99 99
s 39
* 299 99
+ 298 300
+ 301 299
* 5 5
* 302 303
= 297 304
imp 305 79
all 306
imp 307 79
+ 221 223
+ 309 1
= 310 304
imp 311 79
all 312
imp 313 79
imp 314 79
imp 308 315
imp 316 79
imp 295 317
imp 290 318
imp 86 319
imp 285 320
all 321
all 322
all 323
all 324
all 325
all 326
imp 327 327
+ 105 109
* 329 5
+ 76 330
* 329 1
+ 17 332
= 331 333
imp 334 79
all 335
imp 336 79
imp 337 79
all 338
imp 339 79
* 0 5
+ 341 332
+ 76 342
+ 330 36
+ 17 344
= 343 345
imp 346 79
imp 143 347
imp 348 79
imp 349 79
all 350
imp 351 79
imp 352 79
all 353
imp 354 79
imp 340 355
all 356
all 357
all 358
all 359
imp 360 360
= 261 106
imp 362 79
all 363
imp 364 79
v n9
* 366 98
* 367 367
v n10
* 120 99
* 369 370
* 371 371
+ 368 372
* 366 99
* 374 374
* 98 120
* 376 376
+ 375 377
* 0 378
* 376 374
* 374 376
+ 380 381
* 369 382
+ 379 383
+ 373 384
+ 385 0
* 371 367
* 367 371
+ 387 388
* 369 378
* 0 382
+ 390 391
+ 389 392
* 329 329
+ 393 394
= 386 395
* 0 76
* 329 17
+ 397 398
+ 367 399
* 329 76
* 0 17
+ 401 402
+ 371 403
= 400 404
+ 374 342
+ 376 344
= 406 407
+ 209 211
* 1 1
+ 303 410
* 0 411
+ 52 47
* 369 413
+ 412 414
+ 409 415
+ 416 0
* 17 76
* 76 17
+ 418 419
* 369 411
* 0 413
+ 421 422
+ 420 423
+ 424 39
= 417 425
imp 408 426
imp 405 427
imp 396 428
imp 365 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
imp 441 441
+ 109 76
= 19 443
imp 444 79
all 445
imp 446 79
imp 346 447
imp 143 448
imp 365 449
all 450
all 451
all 452
all 453
all 454
all 455
imp 456 456
= 76 17
imp 458 79
imp 346 265
imp 459 460
all 461
all 462
all 463
all 464
all 465
all 466
imp 467 467
= 419 0
* 109 413
+ 412 470
+ 409 471
+ 472 0
* 109 411
+ 474 422
+ 420 475
+ 476 39
= 473 477
* 150 150
* 109 241
+ 480 39
= 479 481
imp 478 482
imp 143 483
imp 469 484
all 485
all 486
all 487
all 488
all 489
imp 490 490
* 98 99
= 492 0
v n11
* 494 494
+ 495 99
v n13
* 369 369
* 497 498
+ 499 98
= 496 500
= 261 121
imp 502 79
all 503
imp 504 79
s 121
+ 506 1
s 299
s 508
v n14
* 509 510
+ 511 299
= 507 512
imp 513 79
all 514
imp 515 79
imp 516 79
imp 505 517
imp 518 79
imp 519 79
imp 501 520
imp 521 79
imp 522 79
imp 493 523
imp 524 79
* 366 366
+ 526 99
* 120 120
* 497 528
+ 529 98
= 527 530
imp 531 520
imp 532 79
imp 533 79
imp 493 534
imp 535 79
+ 366 120
* 537 5
+ 497 538
* 537 1
+ 494 540
= 539 541
imp 542 79
all 543
imp 544 79
imp 545 79
all 546
imp 547 79
v n12
+ 549 538
+ 369 540
= 550 551
imp 552 79
all 553
imp 554 79
imp 555 79
all 556
imp 557 79
* 497 494
+ 559 538
v n15
* 549 369
* 561 562
+ 563 540
= 560 564
imp 565 79
all 566
imp 567 79
imp 568 79
all 569
imp 570 79
* 497 369
+ 572 538
* 494 549
+ 574 540
= 573 575
imp 576 79
all 577
imp 578 79
imp 579 79
all 580
imp 581 79
imp 582 79
imp 571 583
imp 584 79
* 494 366
* 586 586
* 369 120
* 497 588
* 589 589
+ 587 590
* 494 120
* 592 592
* 366 369
* 594 594
+ 593 595
* 0 596
* 594 592
* 592 594
+ 598 599
* 497 600
+ 597 601
+ 591 602
+ 603 0
* 589 586
* 586 589
+ 605 606
* 497 596
* 0 600
+ 608 609
+ 607 610
* 100 100
+ 611 612
= 604 613
= 592 594
imp 615 79
* 510 586
+ 562 617
+ 618 1
* 510 510
* 299 510
+ 620 621
+ 622 299
* 497 497
* 623 624
= 619 625
imp 626 79
all 627
imp 628 79
* 549 366
* 369 494
+ 630 631
+ 632 1
= 633 625
imp 634 79
all 635
imp 636 79
imp 637 79
imp 629 638
imp 639 79
+ 341 540
+ 559 641
+ 538 36
+ 563 643
= 642 644
imp 645 79
imp 143 646
imp 647 79
imp 648 79
all 649
imp 650 79
imp 651 79
all 652
* 510 549
+ 369 366
* 655 5
+ 654 656
* 655 1
+ 17 658
= 657 659
imp 660 79
all 661
imp 662 79
imp 663 79
all 664
imp 665 79
+ 341 658
+ 654 667
+ 656 36
+ 17 669
= 668 670
imp 671 79
imp 143 672
imp 673 79
imp 674 79
all 675
imp 676 79
imp 677 79
all 678
imp 679 79
imp 666 680
+ 494 369
* 682 5
+ 76 683
* 682 1
+ 17 685
= 684 686
imp 687 79
all 688
imp 689 79
imp 690 79
all 691
imp 692 79
+ 341 685
+ 76 694
+ 683 36
+ 17 696
= 695 697
imp 698 79
imp 143 699
imp 700 79
imp 701 79
all 702
imp 703 79
imp 704 79
all 705
imp 706 79
imp 693 707
all 708
+ 549 109
* 710 5
+ 76 711
* 710 1
+ 17 713
= 712 714
imp 715 79
all 716
imp 717 79
imp 718 79
all 719
imp 720 79
+ 341 713
+ 76 722
+ 711 36
+ 17 724
= 723 725
imp 726 79
imp 143 727
imp 728 79
imp 729 79
all 730
imp 731 79
imp 732 79
all 733
imp 734 79
imp 721 735
all 736
all 737
hyp
mp 360 739 739
spec 359 98 740
spec 738 99 741
spec 709 586 742
spec 681 589 743
mp 571 744 739
v n17
* 746 746
* 299 746
+ 747 748
+ 749 299
v n16
* 751 751
* 750 752
= 25 753
imp 754 79
all 755
imp 756 79
= 8 753
imp 758 79
all 759
imp 760 79
= 261 5
imp 762 79
all 763
imp 764 79
* 751 410
+ 766 39
= 303 767
imp 768 79
imp 765 769
imp 770 79
imp 771 79
imp 761 772
imp 773 79
imp 774 79
imp 757 775
imp 776 79
imp 777 79
all 778
imp 779 79
imp 780 79
all 781
imp 782 79
v n18
* 784 784
* 299 784
+ 785 786
+ 787 299
* 788 747
= 25 789
imp 790 79
all 791
imp 792 79
= 8 789
imp 794 79
all 795
imp 796 79
* 746 410
+ 798 39
= 303 799
imp 800 79
imp 765 801
imp 802 79
imp 803 79
imp 797 804
imp 805 79
imp 806 79
imp 793 807
imp 808 79
imp 809 79
all 810
imp 811 79
imp 812 79
all 813
imp 814 79
* 561 549
+ 816 694
* 497 510
+ 818 696
= 817 819
imp 820 79
imp 143 821
imp 822 79
imp 823 79
all 824
imp 825 79
imp 826 79
all 827
+ 816 683
+ 818 685
= 829 830
imp 831 79
all 832
imp 833 79
imp 834 79
all 835
imp 836 79
* 751 497
+ 549 494
* 839 5
+ 838 840
* 839 1
+ 17 842
= 841 843
imp 844 79
all 845
imp 846 79
imp 847 79
all 848
imp 849 79
+ 341 842
+ 838 851
+ 840 36
+ 17 853
= 852 854
imp 855 79
imp 143 856
imp 857 79
imp 858 79
all 859
imp 860 79
imp 861 79
all 862
imp 863 79
imp 850 864
+ 497 549
* 866 5
+ 76 867
* 866 1
+ 17 869
= 868 870
imp 871 79
all 872
imp 873 79
imp 874 79
all 875
imp 876 79
+ 341 869
+ 76 878
+ 867 36
+ 17 880
= 879 881
imp 882 79
imp 143 883
imp 884 79
imp 885 79
all 886
imp 887 79
imp 888 79
all 889
imp 890 79
imp 877 891
all 892
+ 510 109
* 894 5
+ 76 895
* 894 1
+ 17 897
= 896 898
imp 899 79
all 900
imp 901 79
imp 902 79
all 903
imp 904 79
+ 341 897
+ 76 906
+ 895 36
+ 17 908
= 907 909
imp 910 79
imp 143 911
imp 912 79
imp 913 79
all 914
imp 915 79
imp 916 79
all 917
imp 918 79
imp 905 919
all 920
all 921
spec 359 366 740
spec 922 120 923
spec 893 572 924
spec 865 574 925
mp 837 926 739
v n19
* 928 928
* 299 928
+ 929 930
+ 931 299
* 932 785
= 25 933
imp 934 79
all 935
imp 936 79
= 8 933
imp 938 79
all 939
imp 940 79
* 784 410
+ 942 39
= 303 943
imp 944 79
imp 765 945
imp 946 79
imp 947 79
imp 941 948
imp 949 79
imp 950 79
imp 937 951
imp 952 79
imp 953 79
all 954
imp 955 79
imp 956 79
all 957
imp 958 79
v n20
* 960 960
* 299 960
+ 961 962
+ 963 299
* 964 929
= 25 965
imp 966 79
all 967
imp 968 79
= 8 965
imp 970 79
all 971
imp 972 79
* 928 410
+ 974 39
= 303 975
imp 976 79
imp 765 977
imp 978 79
imp 979 79
imp 973 980
imp 981 79
imp 982 79
imp 969 983
imp 984 79
imp 985 79
all 986
imp 987 79
imp 988 79
all 989
imp 990 79
* 746 413
+ 412 992
+ 409 993
+ 994 0
* 746 411
+ 996 422
+ 420 997
+ 998 39
= 995 999
+ 329 1
= 1001 933
imp 1002 79
all 1003
imp 1004 79
* 443 443
= 1006 943
imp 1007 79
imp 765 1008
imp 1009 79
imp 1010 79
imp 941 1011
imp 1012 79
imp 1013 79
imp 1005 1014
imp 1015 79
imp 1016 79
all 1017
imp 1018 79
spec 989 150 739
+ 443 1
= 1021 789
imp 1022 79
all 1023
imp 1024 79
= 19 789
imp 1026 79
all 1027
imp 1028 79
* 746 241
+ 1030 39
= 479 1031
imp 1032 79
imp 265 1033
imp 1034 79
imp 1035 79
imp 1029 1036
imp 1037 79
imp 1038 79
imp 1025 1039
imp 1040 79
spec 1017 8 739
* 751 510
* 561 497
* 784 1044
+ 1043 1045
+ 1046 1
= 1047 789
imp 1048 79
all 1049
imp 1050 79
= 1021 1046
imp 1052 79
all 1053
imp 1054 79
* 746 561
* 928 1043
+ 1056 1057
= 1001 1058
imp 1059 79
all 1060
imp 1061 79
+ 1058 1
= 1063 5
imp 1064 79
all 1065
imp 1066 79
= 1001 5
imp 1068 79
all 1069
imp 1070 79
imp 1067 1071
imp 1062 1072
+ 106 1
= 1074 17
imp 1075 79
all 1076
imp 1077 79
= 1074 5
imp 1079 79
all 1080
imp 1081 79
imp 86 1082
imp 1078 1083
all 1084
* 746 654
+ 1044 1086
spec 94 150 739
spec 1085 1087 1088
spec 1073 753 1089
* 682 17
+ 397 1091
+ 1044 1092
* 682 76
+ 1094 402
+ 1086 1095
= 1093 1096
= 261 839
imp 1098 79
all 1099
imp 1100 79
= 261 866
imp 1102 79
all 1103
imp 1104 79
* 109 1
= 1106 0
* 0 109
+ 1108 842
+ 1043 1109
* 839 109
+ 1111 36
+ 1045 1112
= 1110 1113
+ 105 5
+ 1115 1
= 1116 1058
imp 1117 79
all 1118
imp 1119 79
imp 1114 1120
imp 1107 1121
imp 1105 1122
+ 510 497
= 261 1124
imp 1125 79
all 1126
imp 1127 79
+ 1056 878
+ 1057 880
= 1129 1130
* 784 751
* 960 1056
+ 1132 1133
= 19 1134
imp 1135 79
all 1136
imp 1137 79
imp 1131 1138
imp 143 1139
imp 1128 1140
all 1141
+ 561 510
= 261 1143
imp 1144 79
all 1145
imp 1146 79
* 1124 1
+ 341 1148
+ 1132 1149
* 1124 5
+ 1151 36
+ 17 1152
= 1150 1153
* 928 746
+ 1155 76
= 19 1156
imp 1157 79
all 1158
imp 1159 79
imp 1154 1160
imp 143 1161
imp 1147 1162
all 1163
all 1164
+ 751 561
= 261 1166
imp 1167 79
all 1168
imp 1169 79
* 1143 1
+ 341 1171
+ 76 1172
* 1143 5
+ 1174 36
+ 17 1175
= 1173 1176
imp 1177 447
imp 143 1178
imp 1170 1179
all 1180
all 1181
all 1182
+ 746 105
= 261 1184
imp 1185 79
all 1186
imp 1187 79
+ 751 109
* 1189 1
+ 341 1190
+ 76 1191
* 1189 5
+ 1193 36
+ 17 1194
= 1192 1195
imp 1196 447
imp 143 1197
imp 1188 1198
all 1199
all 1200
all 1201
all 1202
mp 456 739 739
spec 455 494 1204
spec 1203 369 1205
spec 1183 1044 1206
spec 1165 1086 1207
spec 1142 76 1208
spec 1123 17 1209
mp 1101 1210 739
mp 469 1211 739
mp 1097 1212 739
mp 1055 1090 1213
mp 1051 1214 739
mp 1025 739 1215
* 510 561
+ 838 1217
+ 1218 1
= 1219 789
imp 1220 79
all 1221
imp 1222 79
= 19 1218
imp 1224 79
all 1225
imp 1226 79
+ 150 1
* 746 510
* 561 751
+ 1229 1230
= 1228 1231
imp 1232 79
all 1233
imp 1234 79
+ 1231 1
= 1236 5
imp 1237 79
all 1238
imp 1239 79
= 1228 5
imp 1241 79
all 1242
imp 1243 79
imp 1240 1244
imp 1235 1245
= 1021 17
imp 1247 79
all 1248
imp 1249 79
= 1021 5
imp 1251 79
all 1252
imp 1253 79
imp 86 1254
imp 1250 1255
all 1256
+ 816 818
spec 94 8 739
spec 1257 1258 1259
spec 1246 753 1260
= 58 0
+ 402 842
+ 838 1263
* 839 17
+ 1265 36
+ 1217 1266
= 1264 1267
+ 76 5
+ 1269 1
= 1270 1231
imp 1271 79
all 1272
imp 1273 79
imp 1268 1274
imp 1262 1275
imp 1105 1276
+ 1229 878
+ 1230 880
= 1278 1279
* 784 561
* 751 746
+ 1281 1282
= 19 1283
imp 1284 79
all 1285
imp 1286 79
imp 1280 1287
imp 143 1288
imp 1128 1289
all 1290
+ 1281 1149
= 1292 1153
* 928 751
+ 1294 76
= 19 1295
imp 1296 79
all 1297
imp 1298 79
imp 1293 1299
imp 143 1300
imp 1147 1301
all 1302
all 1303
spec 1183 816 1206
spec 1304 818 1305
spec 1291 5 1306
spec 1277 1 1307
mp 1101 1308 739
mp 143 1309 739
mp 820 1310 739
mp 1227 1261 1311
mp 1223 1312 739
mp 1029 739 1313
= 816 818
imp 1315 79
= 838 1217
imp 1317 79
= 261 1269
imp 1319 79
all 1320
imp 1321 79
imp 1268 1322
imp 1318 1323
= 1229 1230
imp 1325 79
imp 1280 265
imp 1326 1327
all 1328
= 1281 17
imp 1330 79
imp 1293 265
imp 1331 1332
all 1333
all 1334
imp 1177 265
imp 459 1336
all 1337
all 1338
all 1339
imp 1196 265
imp 459 1341
all 1342
all 1343
all 1344
all 1345
mp 467 739 739
spec 466 494 1347
spec 1346 369 1348
spec 1340 816 1349
spec 1335 818 1350
spec 1329 5 1351
spec 1324 1 1352
mp 1316 1353 739
mp 820 1354 739
mp 265 739 1355
* 109 76
= 1357 0
+ 146 209
+ 211 410
* 0 1360
* 1 17
+ 1362 58
* 784 1363
+ 1361 1364
+ 1359 1365
+ 1366 0
+ 223 1357
* 784 1360
* 0 1363
+ 1369 1370
+ 1368 1371
+ 1372 39
= 1367 1373
* 25 25
* 784 1375
+ 1376 39
= 1006 1377
imp 1374 1378
imp 1262 1379
imp 1358 1380
* 105 109
= 1382 0
+ 144 146
* 928 413
+ 412 1385
+ 1384 1386
+ 1387 0
* 109 105
+ 1389 1382
* 928 411
+ 1391 422
+ 1390 1392
+ 1393 39
= 1388 1394
* 928 241
+ 1396 39
= 394 1397
imp 1395 1398
imp 143 1399
imp 1383 1400
all 1401
= 291 0
+ 298 211
* 960 413
+ 412 1405
+ 1404 1406
+ 1407 0
* 17 99
+ 1409 291
* 960 411
+ 1411 422
+ 1410 1412
+ 1413 39
= 1408 1414
+ 99 17
* 1416 1416
* 960 241
+ 1418 39
= 1417 1419
imp 1415 1420
imp 143 1421
imp 1403 1422
all 1423
all 1424
v n21
* 1426 413
+ 412 1427
+ 409 1428
+ 1429 0
* 1426 411
+ 1431 422
+ 420 1432
+ 1433 39
= 1430 1434
* 1426 241
+ 1436 39
= 479 1437
imp 1435 1438
imp 143 1439
imp 469 1440
all 1441
all 1442
all 1443
mp 490 739 739
spec 489 746 1445
spec 1444 76 1446
spec 1425 17 1447
spec 1402 5 1448
spec 1381 1 1449
mp 469 1450 739
mp 143 1451 739
mp 1000 1452 739
mp 1032 1356 1453
intro 1454
mp 1035 1314 1455
intro 1456
mp 1038 1216 1457
intro 1458
mp 1041 1042 1459
intro 1460
mp 1019 1020 1461
intro 1462
intro 1463
* 1044 1044
* 1086 1086
+ 1465 1466
* 816 816
* 818 818
+ 1468 1469
* 0 1470
* 818 816
* 816 818
+ 1472 1473
* 746 1474
+ 1471 1475
+ 1467 1476
+ 1477 0
* 1086 1044
* 1044 1086
+ 1479 1480
* 746 1470
* 0 1474
+ 1482 1483
+ 1481 1484
* 682 682
+ 1485 1486
= 1478 1487
* 1043 1043
* 1045 1045
+ 1489 1490
* 838 838
* 1217 1217
+ 1492 1493
* 0 1494
* 1217 838
* 838 1217
+ 1496 1497
* 784 1498
+ 1495 1499
+ 1491 1500
+ 1501 0
* 1045 1043
* 1043 1045
+ 1503 1504
* 784 1494
* 0 1498
+ 1506 1507
+ 1505 1508
* 839 839
+ 1509 1510
= 1502 1511
* 839 76
+ 1108 1513
+ 1043 1514
+ 1111 397
+ 1045 1516
= 1515 1517
imp 1268 1374
imp 1518 1519
imp 1512 1520
imp 1105 1521
* 1056 1056
* 1057 1057
+ 1523 1524
* 1229 1229
* 1230 1230
+ 1526 1527
* 0 1528
* 1230 1229
* 1229 1230
+ 1530 1531
* 928 1532
+ 1529 1533
+ 1525 1534
+ 1535 0
* 1057 1056
* 1056 1057
+ 1537 1538
* 928 1528
* 0 1532
+ 1540 1541
+ 1539 1542
* 866 866
+ 1543 1544
= 1536 1545
* 0 105
* 866 109
+ 1547 1548
+ 1056 1549
* 866 105
+ 1551 1108
+ 1057 1552
= 1550 1553
imp 1280 1395
imp 1554 1555
imp 1546 1556
imp 1128 1557
all 1558
* 1132 1132
* 1133 1133
+ 1560 1561
* 1281 1281
* 1282 1282
+ 1563 1564
* 0 1565
* 1282 1281
* 1281 1282
+ 1567 1568
* 960 1569
+ 1566 1570
+ 1562 1571
+ 1572 0
* 1133 1132
* 1132 1133
+ 1574 1575
* 960 1565
* 0 1569
+ 1577 1578
+ 1576 1579
* 1124 1124
+ 1580 1581
= 1573 1582
* 0 99
* 1124 17
+ 1584 1585
+ 1132 1586
* 1124 99
+ 1588 402
+ 1133 1589
= 1587 1590
+ 1282 1152
= 1292 1592
imp 1593 1415
imp 1591 1594
imp 1583 1595
imp 1147 1596
all 1597
all 1598
* 1155 1155
* 1426 1132
* 1601 1601
+ 1600 1602
* 1294 1294
* 746 784
* 1605 1605
+ 1604 1606
* 0 1607
* 1605 1294
* 1294 1605
+ 1609 1610
* 1426 1611
+ 1608 1612
+ 1603 1613
+ 1614 0
* 1601 1155
* 1155 1601
+ 1616 1617
* 1426 1607
* 0 1611
+ 1619 1620
+ 1618 1621
* 1143 1143
+ 1622 1623
= 1615 1624
* 1143 17
+ 397 1626
+ 1155 1627
* 1143 76
+ 1629 402
+ 1601 1630
= 1628 1631
+ 1294 1172
+ 1605 1175
= 1633 1634
imp 1635 1435
imp 1632 1636
imp 1625 1637
imp 1170 1638
all 1639
all 1640
all 1641
* 960 784
* 1643 1643
v n22
* 1645 1155
* 1646 1646
+ 1644 1647
* 960 746
* 1649 1649
* 784 928
* 1651 1651
+ 1650 1652
* 0 1653
* 1651 1649
* 1649 1651
+ 1655 1656
* 1645 1657
+ 1654 1658
+ 1648 1659
+ 1660 0
* 1646 1643
* 1643 1646
+ 1662 1663
* 1645 1653
* 0 1657
+ 1665 1666
+ 1664 1667
* 1189 1189
+ 1668 1669
= 1661 1670
* 1189 17
+ 397 1672
+ 1643 1673
* 1189 76
+ 1675 402
+ 1646 1676
= 1674 1677
+ 1649 1191
+ 1651 1194
= 1679 1680
* 1645 413
+ 412 1682
+ 409 1683
+ 1684 0
* 1645 411
+ 1686 422
+ 420 1687
+ 1688 39
= 1685 1689
imp 1681 1690
imp 1678 1691
imp 1671 1692
imp 1188 1693
all 1694
all 1695
all 1696
all 1697
* 1426 928
* 1699 1699
v n23
* 1701 1643
* 1702 1702
+ 1700 1703
* 1426 784
* 1705 1705
* 928 960
* 1707 1707
+ 1706 1708
* 0 1709
* 1707 1705
* 1705 1707
+ 1711 1712
* 1701 1713
+ 1710 1714
+ 1704 1715
+ 1716 0
* 1702 1699
* 1699 1702
+ 1718 1719
* 1701 1709
* 0 1713
+ 1721 1722
+ 1720 1723
+ 1724 394
= 1717 1725
+ 1699 399
+ 1702 403
= 1727 1728
+ 1705 342
+ 1707 344
= 1730 1731
* 1701 413
+ 412 1733
+ 409 1734
+ 1735 0
* 1701 411
+ 1737 422
+ 420 1738
+ 1739 39
= 1736 1740
imp 1732 1741
imp 1729 1742
imp 1726 1743
imp 365 1744
all 1745
all 1746
all 1747
all 1748
all 1749
* 1645 960
* 1751 1751
v n24
* 1426 99
* 1753 1754
* 1755 1755
+ 1752 1756
* 1645 99
* 1758 1758
* 960 1426
* 1760 1760
+ 1759 1761
* 0 1762
* 1760 1758
* 1758 1760
+ 1764 1765
* 1753 1766
+ 1763 1767
+ 1757 1768
+ 1769 0
* 1755 1751
* 1751 1755
+ 1771 1772
* 1753 1762
* 0 1766
+ 1774 1775
+ 1773 1776
+ 1777 394
= 1770 1778
+ 1751 399
+ 1755 403
= 1780 1781
+ 1758 342
+ 1760 344
= 1783 1784
* 1753 413
+ 412 1786
+ 409 1787
+ 1788 0
* 1753 411
+ 1790 422
+ 420 1791
+ 1792 39
= 1789 1793
imp 1785 1794
imp 1782 1795
imp 1779 1796
imp 365 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
* 1701 98
* 1805 1805
v n25
* 1807 1758
* 1808 1808
+ 1806 1809
* 1701 99
* 1811 1811
* 98 1645
* 1813 1813
+ 1812 1814
* 0 1815
* 1813 1811
* 1811 1813
+ 1817 1818
* 1807 1819
+ 1816 1820
+ 1810 1821
+ 1822 0
* 1808 1805
* 1805 1808
+ 1824 1825
* 1807 1815
* 0 1819
+ 1827 1828
+ 1826 1829
+ 1830 394
= 1823 1831
+ 1805 399
+ 1808 403
= 1833 1834
+ 1811 342
+ 1813 344
= 1836 1837
* 1807 413
+ 412 1839
+ 409 1840
+ 1841 0
* 1807 411
+ 1843 422
+ 420 1844
+ 1845 39
= 1842 1846
imp 1838 1847
imp 1835 1848
imp 1832 1849
imp 365 1850
all 1851
all 1852
all 1853
all 1854
all 1855
all 1856
all 1857
* 1753 98
* 1859 1859
v n26
* 1861 370
* 1862 1862
+ 1860 1863
* 1753 99
* 1865 1865
+ 1866 377
* 0 1867
* 376 1865
* 1865 376
+ 1869 1870
* 1861 1871
+ 1868 1872
+ 1864 1873
+ 1874 0
* 1862 1859
* 1859 1862
+ 1876 1877
* 1861 1867
* 0 1871
+ 1879 1880
+ 1878 1881
+ 1882 394
= 1875 1883
+ 1859 399
+ 1862 403
= 1885 1886
+ 1865 342
= 1888 407
* 1861 413
+ 412 1890
+ 409 1891
+ 1892 0
* 1861 411
+ 1894 422
+ 420 1895
+ 1896 39
= 1893 1897
imp 1889 1898
imp 1887 1899
imp 1884 1900
imp 365 1901
all 1902
all 1903
all 1904
all 1905
all 1906
all 1907
all 1908
all 1909
v n27
* 1911 370
* 1912 1912
+ 368 1913
* 1911 382
+ 379 1915
+ 1914 1916
+ 1917 0
* 1912 367
* 367 1912
+ 1919 1920
* 1911 378
+ 1922 391
+ 1921 1923
+ 1924 394
= 1918 1925
+ 1912 403
= 400 1927
* 1911 413
+ 412 1929
+ 409 1930
+ 1931 0
* 1911 411
+ 1933 422
+ 420 1934
+ 1935 39
= 1932 1936
imp 408 1937
imp 1928 1938
imp 1926 1939
imp 365 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
all 1948
all 1949
mp 441 739 739
spec 440 746 1951
spec 1950 561 1952
spec 1910 510 1953
spec 1858 497 1954
spec 1804 549 1955
spec 1750 494 1956
spec 1698 369 1957
spec 1642 76 1958
spec 1599 17 1959
spec 1559 5 1960
spec 1522 1 1961
mp 1101 1962 739
mp 1488 1963 739
mp 1097 1964 739
mp 820 1965 739
mp 1000 1464 1966
intro 1967
mp 820 739 739
intro 1969
intro 1970
mp 822 739 1971
intro 1972
dne 1973
mp 820 1968 1974
intro 1975
mp 143 739 739
intro 1977
intro 1978
mp 822 739 1979
intro 1980
dne 1981
mp 143 1976 1982
intro 1983
mp 823 1984 739
mp 991 739 1985
intro 1986
gen 1987
mp 825 739 1988
intro 1989
dne 1990
mp 959 739 1991
intro 1992
gen 1993
mp 828 927 1994
intro 1995
dne 1996
intro 1997
mp 645 739 739
intro 1999
intro 2000
mp 647 739 2001
intro 2002
dne 2003
mp 645 1998 2004
intro 2005
mp 647 739 1979
intro 2007
dne 2008
mp 143 2006 2009
intro 2010
mp 648 2011 739
mp 815 739 2012
intro 2013
gen 2014
mp 650 739 2015
intro 2016
dne 2017
mp 783 739 2018
intro 2019
gen 2020
mp 653 745 2021
intro 2022
dne 2023
intro 2024
mp 637 739 739
intro 2026
intro 2027
mp 639 739 2028
intro 2029
dne 2030
mp 637 2025 2031
intro 2032
mp 629 739 739
intro 2034
intro 2035
mp 639 739 2036
intro 2037
dne 2038
mp 629 2033 2039
intro 2040
+ 369 1
* 510 366
= 2042 2043
imp 2044 79
all 2045
imp 2046 79
+ 549 1
* 510 494
= 2048 2049
imp 2050 79
all 2051
imp 2052 79
+ 366 1
= 2054 497
imp 2055 79
all 2056
imp 2057 79
+ 494 1
= 2059 497
imp 2060 79
all 2061
imp 2062 79
= 2048 5
imp 2064 79
all 2065
imp 2066 79
= 2042 5
imp 2068 79
all 2069
imp 2070 79
+ 497 1
= 2072 816
imp 2073 79
all 2074
imp 2075 79
* 561 369
= 2059 2077
imp 2078 79
all 2079
imp 2080 79
+ 559 563
+ 2082 1
* 561 561
* 299 561
+ 2084 2085
+ 2086 299
* 2087 303
= 2083 2088
imp 2089 79
all 2090
imp 2091 79
+ 572 574
+ 2093 1
= 2094 2088
imp 2095 79
all 2096
imp 2097 79
imp 2098 79
imp 2092 2099
imp 2100 79
imp 2081 2101
imp 2076 2102
imp 2071 2103
imp 2067 2104
= 2072 5
imp 2106 79
all 2107
imp 2108 79
+ 510 1
= 2110 838
imp 2111 79
all 2112
imp 2113 79
* 751 17
= 2048 2115
imp 2116 79
all 2117
imp 2118 79
* 497 17
* 751 2120
+ 654 2121
+ 2122 1
* 299 751
+ 752 2124
+ 2125 299
* 2126 303
= 2123 2127
imp 2128 79
all 2129
imp 2130 79
* 510 17
* 549 497
+ 2132 2133
+ 2134 1
= 2135 2127
imp 2136 79
all 2137
imp 2138 79
imp 2139 79
imp 2131 2140
imp 2141 79
imp 2119 2142
imp 2114 2143
imp 86 2144
imp 2109 2145
all 2146
= 2110 5
imp 2148 79
all 2149
imp 2150 79
+ 561 1
= 2152 1229
imp 2153 79
all 2154
imp 2155 79
* 746 17
= 77 2157
imp 2158 79
all 2159
imp 2160 79
* 561 76
* 746 2132
+ 2162 2163
+ 2164 1
* 750 303
= 2165 2166
imp 2167 79
all 2168
imp 2169 79
* 561 17
* 76 510
+ 2171 2172
+ 2173 1
= 2174 2166
imp 2175 79
all 2176
imp 2177 79
imp 2178 79
imp 2170 2179
imp 2180 79
imp 2161 2181
imp 2156 2182
imp 86 2183
imp 2151 2184
all 2185
all 2186
+ 751 1
* 784 109
= 2188 2189
imp 2190 79
all 2191
imp 2192 79
* 784 17
= 77 2194
imp 2195 79
all 2196
imp 2197 79
* 751 76
* 784 217
+ 2199 2200
+ 2201 1
* 788 303
= 2202 2203
imp 2204 79
all 2205
imp 2206 79
+ 2115 223
+ 2208 1
= 2209 2203
imp 2210 79
all 2211
imp 2212 79
imp 2213 79
imp 2207 2214
imp 2215 79
imp 2198 2216
imp 2193 2217
imp 86 2218
imp 285 2219
all 2220
all 2221
all 2222
* 928 109
= 286 2224
imp 2225 79
all 2226
imp 2227 79
* 928 17
= 77 2229
imp 2230 79
all 2231
imp 2232 79
* 928 217
+ 215 2234
+ 2235 1
* 932 303
= 2236 2237
imp 2238 79
all 2239
imp 2240 79
= 310 2237
imp 2242 79
all 2243
imp 2244 79
imp 2245 79
imp 2241 2246
imp 2247 79
imp 2233 2248
imp 2228 2249
imp 86 2250
imp 285 2251
all 2252
all 2253
all 2254
all 2255
mp 327 739 739
spec 326 497 2257
spec 2256 494 2258
spec 2223 369 2259
spec 2187 366 2260
spec 2147 120 2261
spec 2105 549 2262
mp 2063 2263 739
mp 2058 2264 739
mp 2053 2265 739
mp 2047 2266 739
mp 640 2041 2267
intro 2268
s 494
+ 2270 1
= 2271 366
imp 2272 79
all 2273
imp 2274 79
s 549
+ 2276 1
= 2277 369
imp 2278 79
all 2279
imp 2280 79
* 120 1
= 2282 0
+ 366 5
= 261 2284
imp 2285 79
all 2286
imp 2287 79
* 549 549
+ 2289 1
* 510 495
+ 2291 120
= 2290 2292
+ 498 1
* 510 526
+ 2295 120
= 2294 2296
= 630 631
imp 2298 79
imp 2297 2299
imp 2293 2300
imp 2288 2301
imp 2283 2302
imp 2281 2303
s 497
+ 2305 1
= 2306 494
imp 2307 79
all 2308
imp 2309 79
+ 624 1
* 561 2289
+ 2312 5
= 2311 2313
+ 495 1
* 561 498
+ 2316 5
= 2315 2317
= 572 574
imp 2319 79
imp 2318 2320
imp 2314 2321
imp 265 2322
imp 143 2323
imp 2310 2324
all 2325
s 510
+ 2327 1
= 2328 76
imp 2329 79
all 2330
imp 2331 79
+ 620 1
* 751 624
+ 2334 5
= 2333 2335
* 751 211
+ 2337 5
= 2290 2338
= 2132 2133
imp 2340 79
imp 2339 2341
imp 2336 2342
imp 265 2343
imp 143 2344
imp 2332 2345
all 2346
all 2347
s 561
+ 2349 1
= 2350 76
imp 2351 79
all 2352
imp 2353 79
+ 2084 1
* 746 620
+ 2356 5
= 2355 2357
* 746 211
+ 2359 5
= 210 2360
= 2171 2172
imp 2362 79
imp 2361 2363
imp 2358 2364
imp 265 2365
imp 143 2366
imp 2354 2367
all 2368
all 2369
all 2370
+ 752 1
* 784 146
+ 2373 5
= 2372 2374
* 784 211
+ 2376 5
= 210 2377
= 2115 223
imp 2379 79
imp 2378 2380
imp 2375 2381
imp 265 2382
imp 143 2383
imp 260 2384
all 2385
all 2386
all 2387
all 2388
* 928 146
+ 2390 5
= 145 2391
* 928 211
+ 2393 5
= 210 2394
imp 2395 267
imp 2392 2396
imp 265 2397
imp 143 2398
imp 260 2399
all 2400
all 2401
all 2402
all 2403
all 2404
mp 279 739 739
spec 278 497 2406
spec 2405 494 2407
spec 2389 369 2408
spec 2371 366 2409
spec 2348 120 2410
spec 2326 98 2411
spec 2304 99 2412
mp 2275 2413 739
mp 493 2414 739
mp 505 2415 739
mp 501 2416 739
mp 531 2417 739
mp 616 2269 2418
intro 2419
* 562 562
* 617 617
+ 2421 2422
* 630 630
* 631 631
+ 2424 2425
* 0 2426
* 631 630
* 630 631
+ 2428 2429
* 510 2430
+ 2427 2431
+ 2423 2432
+ 2433 0
* 617 562
* 562 617
+ 2435 2436
* 510 2426
* 0 2430
+ 2438 2439
+ 2437 2440
+ 120 1
* 2442 2442
+ 2441 2443
= 2434 2444
imp 2297 2445
imp 2293 2446
imp 2283 2447
* 559 559
* 563 563
+ 2449 2450
* 572 572
* 574 574
+ 2452 2453
* 0 2454
* 574 572
* 572 574
+ 2456 2457
* 561 2458
+ 2455 2459
+ 2451 2460
+ 2461 0
* 563 559
* 559 563
+ 2463 2464
* 561 2454
* 0 2458
+ 2466 2467
+ 2465 2468
+ 2469 241
= 2462 2470
imp 2318 2471
imp 2314 2472
imp 143 2473
all 2474
* 654 654
* 2121 2121
+ 2476 2477
* 2132 2132
* 2133 2133
+ 2479 2480
* 0 2481
* 2133 2132
* 2132 2133
+ 2483 2484
* 751 2485
+ 2482 2486
+ 2478 2487
+ 2488 0
* 2121 654
* 654 2121
+ 2490 2491
* 751 2481
* 0 2485
+ 2493 2494
+ 2492 2495
+ 2496 241
= 2489 2497
imp 2339 2498
imp 2336 2499
imp 143 2500
all 2501
all 2502
* 2162 2162
* 2163 2163
+ 2504 2505
* 2171 2171
* 2172 2172
+ 2507 2508
* 0 2509
* 2172 2171
* 2171 2172
+ 2511 2512
* 746 2513
+ 2510 2514
+ 2506 2515
+ 2516 0
* 2163 2162
* 2162 2163
+ 2518 2519
* 746 2509
* 0 2513
+ 2521 2522
+ 2520 2523
+ 2524 241
= 2517 2525
imp 2361 2526
imp 2358 2527
imp 143 2528
all 2529
all 2530
all 2531
* 2199 2199
* 2200 2200
+ 2533 2534
* 2115 2115
+ 2536 224
* 0 2537
* 223 2115
* 2115 223
+ 2539 2540
* 784 2541
+ 2538 2542
+ 2535 2543
+ 2544 0
* 2200 2199
* 2199 2200
+ 2546 2547
* 784 2537
* 0 2541
+ 2549 2550
+ 2548 2551
+ 2552 241
= 2545 2553
imp 2378 2554
imp 2375 2555
imp 143 2556
all 2557
all 2558
all 2559
all 2560
* 2234 2234
+ 216 2562
* 928 229
+ 226 2564
+ 2563 2565
+ 2566 0
* 2234 215
* 215 2234
+ 2568 2569
* 928 225
+ 2571 238
+ 2570 2572
+ 2573 241
= 2567 2574
imp 2395 2575
imp 2392 2576
imp 143 2577
all 2578
all 2579
all 2580
all 2581
all 2582
mp 253 739 739
spec 252 497 2584
spec 2583 494 2585
spec 2561 369 2586
spec 2532 366 2587
spec 2503 120 2588
spec 2475 98 2589
spec 2448 99 2590
mp 493 2591 739
mp 501 2592 739
mp 531 2593 739
mp 614 2420 2594
intro 2595
mp 582 739 739
intro 2597
intro 2598
mp 584 739 2599
intro 2600
dne 2601
mp 582 2596 2602
intro 2603
mp 571 739 739
intro 2605
intro 2606
mp 584 739 2607
intro 2608
dne 2609
mp 571 2604 2610
intro 2611
+ 369 17
* 2613 5
+ 510 2614
* 2613 1
+ 549 2616
= 2615 2617
imp 2618 79
all 2619
imp 2620 79
imp 2621 79
all 2622
imp 2623 79
+ 497 2614
+ 494 2616
= 2625 2626
imp 2627 79
all 2628
imp 2629 79
imp 2630 79
all 2631
imp 2632 79
+ 654 2614
* 751 559
+ 2635 2616
= 2634 2636
imp 2637 79
all 2638
imp 2639 79
imp 2640 79
all 2641
imp 2642 79
+ 2049 2614
+ 2133 2616
= 2644 2645
imp 2646 79
all 2647
imp 2648 79
imp 2649 79
all 2650
imp 2651 79
imp 2652 79
imp 2643 2653
imp 2654 79
imp 2633 2655
imp 2624 2656
imp 2293 2657
imp 2283 2658
+ 561 151
+ 497 153
= 2660 2661
imp 2662 79
all 2663
imp 2664 79
imp 2665 79
all 2666
imp 2667 79
+ 510 151
+ 549 153
= 2669 2670
imp 2671 79
all 2672
imp 2673 79
imp 2674 79
all 2675
imp 2676 79
+ 1044 151
+ 1086 153
= 2678 2679
imp 2680 79
all 2681
imp 2682 79
imp 2683 79
all 2684
imp 2685 79
+ 816 151
+ 818 153
= 2687 2688
imp 2689 79
all 2690
imp 2691 79
imp 2692 79
all 2693
imp 2694 79
imp 2695 79
imp 2686 2696
imp 2697 79
imp 2677 2698
imp 2668 2699
imp 2314 2700
imp 143 2701
all 2702
+ 751 151
+ 510 153
= 2704 2705
imp 2706 79
all 2707
imp 2708 79
imp 2709 79
all 2710
imp 2711 79
= 2660 163
imp 2713 79
all 2714
imp 2715 79
imp 2716 79
all 2717
imp 2718 79
+ 1043 151
* 561 109
* 784 2721
+ 2722 153
= 2720 2723
imp 2724 79
all 2725
imp 2726 79
imp 2727 79
all 2728
imp 2729 79
* 751 109
+ 2731 151
+ 1217 153
= 2732 2733
imp 2734 79
all 2735
imp 2736 79
imp 2737 79
all 2738
imp 2739 79
imp 2740 79
imp 2730 2741
imp 2742 79
imp 2719 2743
imp 2712 2744
imp 2336 2745
imp 143 2746
all 2747
all 2748
+ 746 151
= 2750 154
imp 2751 79
all 2752
imp 2753 79
imp 2754 79
all 2755
imp 2756 79
= 2704 163
imp 2758 79
all 2759
imp 2760 79
imp 2761 79
all 2762
imp 2763 79
* 746 105
+ 2765 151
* 928 2731
+ 2767 153
= 2766 2768
imp 2769 79
all 2770
imp 2771 79
imp 2772 79
all 2773
imp 2774 79
* 746 109
+ 2776 151
* 105 751
+ 2778 153
= 2777 2779
imp 2780 79
all 2781
imp 2782 79
imp 2783 79
all 2784
imp 2785 79
imp 2786 79
imp 2775 2787
imp 2788 79
imp 2764 2789
imp 2757 2790
imp 2358 2791
imp 143 2792
all 2793
all 2794
all 2795
+ 784 151
= 2797 154
imp 2798 79
all 2799
imp 2800 79
imp 2801 79
all 2802
imp 2803 79
* 784 105
+ 2805 151
* 960 173
+ 2807 153
= 2806 2808
imp 2809 79
all 2810
imp 2811 79
imp 2812 79
all 2813
imp 2814 79
+ 2189 151
= 2816 186
imp 2817 79
all 2818
imp 2819 79
imp 2820 79
all 2821
imp 2822 79
imp 2823 79
imp 2815 2824
imp 2825 79
imp 170 2826
imp 2804 2827
imp 2375 2828
imp 143 2829
all 2830
all 2831
all 2832
all 2833
* 1426 173
+ 2835 153
= 172 2836
imp 2837 79
all 2838
imp 2839 79
imp 2840 79
all 2841
imp 2842 79
imp 2843 194
imp 2844 79
imp 170 2845
imp 161 2846
imp 2392 2847
imp 143 2848
all 2849
all 2850
all 2851
all 2852
all 2853
mp 207 739 739
spec 206 497 2855
spec 2854 494 2856
spec 2834 369 2857
spec 2796 366 2858
spec 2749 120 2859
spec 2703 98 2860
spec 2659 99 2861
mp 493 2862 739
mp 501 2863 739
mp 548 2864 739
mp 558 2865 739
mp 585 2612 2866
intro 2867
= 256 121
imp 2869 79
all 2870
imp 2871 79
* 100 1
+ 2873 109
= 2874 120
imp 2875 79
imp 2872 2876
imp 2877 79
* 100 17
+ 2879 109
= 2880 369
imp 2881 79
imp 2872 2882
imp 2883 79
s 99
+ 2885 1
= 2886 537
imp 2887 79
all 2888
imp 2889 79
* 121 76
+ 2891 105
= 2892 494
imp 2893 79
imp 2890 2894
imp 2895 79
+ 124 105
= 2897 366
imp 2898 79
imp 2890 2899
imp 2900 79
+ 497 656
+ 494 658
= 2902 2903
imp 2904 79
all 2905
imp 2906 79
imp 2907 79
all 2908
imp 2909 79
imp 2901 2910
imp 2896 2911
s 98
+ 2913 1
= 2914 655
imp 2915 79
all 2916
imp 2917 79
+ 538 99
= 2919 549
imp 2920 79
imp 2918 2921
imp 2922 79
+ 540 99
= 2924 369
imp 2925 79
imp 2918 2926
imp 2927 79
+ 510 683
+ 549 685
= 2929 2930
imp 2931 79
all 2932
imp 2933 79
imp 2934 79
all 2935
imp 2936 79
imp 2928 2937
imp 2923 2938
all 2939
= 97 682
imp 2941 79
all 2942
imp 2943 79
+ 656 17
= 2945 497
imp 2946 79
imp 2944 2947
imp 2948 79
+ 658 17
= 2950 494
imp 2951 79
imp 2944 2952
imp 2953 79
+ 561 840
+ 497 842
= 2955 2956
imp 2957 79
all 2958
imp 2959 79
imp 2960 79
all 2961
imp 2962 79
imp 2954 2963
imp 2949 2964
all 2965
all 2966
= 97 839
imp 2968 79
all 2969
imp 2970 79
+ 683 17
= 2972 510
imp 2973 79
imp 2971 2974
imp 2975 79
+ 685 17
= 2977 76
imp 2978 79
imp 2971 2979
imp 2980 79
+ 751 867
+ 105 869
= 2982 2983
imp 2984 79
all 2985
imp 2986 79
imp 2987 79
all 2988
imp 2989 79
imp 2981 2990
imp 2976 2991
all 2992
all 2993
all 2994
= 97 866
imp 2996 79
all 2997
imp 2998 79
+ 840 17
= 3000 109
imp 3001 79
imp 2999 3002
imp 3003 79
+ 842 17
= 3005 76
imp 3006 79
imp 2999 3007
imp 3008 79
+ 99 1151
+ 105 1148
= 3010 3011
imp 3012 79
all 3013
imp 3014 79
imp 3015 79
all 3016
imp 3017 79
imp 3009 3018
imp 3004 3019
all 3020
all 3021
all 3022
all 3023
+ 510 99
= 97 3025
imp 3026 79
all 3027
imp 3028 79
+ 497 105
* 3030 5
+ 3031 17
= 3032 109
imp 3033 79
imp 3029 3034
imp 3035 79
* 3030 1
+ 3037 17
= 3038 76
imp 3039 79
imp 3029 3040
imp 3041 79
+ 561 98
* 3043 5
+ 99 3044
* 3043 1
+ 105 3046
= 3045 3047
imp 3048 79
all 3049
imp 3050 79
imp 3051 79
all 3052
imp 3053 79
imp 3042 3054
imp 3036 3055
all 3056
all 3057
all 3058
all 3059
all 3060
mp 141 739 739
spec 140 98 3062
spec 3061 99 3063
spec 3024 369 3064
spec 2995 120 3065
spec 2967 109 3066
spec 2940 17 3067
spec 2912 1 3068
mp 2884 3069 739
mp 2878 3070 739
mp 558 2868 3071
intro 3072
= 2886 121
imp 3074 79
all 3075
imp 3076 79
* 100 5
+ 3078 105
= 3079 366
imp 3080 79
imp 3077 3081
imp 3082 79
* 100 76
+ 3084 105
= 3085 494
imp 3086 79
imp 3077 3087
imp 3088 79
= 2914 537
imp 3090 79
all 3091
imp 3092 79
* 121 109
+ 3094 99
= 3095 549
imp 3096 79
imp 3093 3097
imp 3098 79
+ 124 99
= 3100 369
imp 3101 79
imp 3093 3102
imp 3103 79
+ 510 656
+ 549 658
= 3105 3106
imp 3107 79
all 3108
imp 3109 79
imp 3110 79
all 3111
imp 3112 79
imp 3104 3113
imp 3099 3114
s 120
+ 3116 1
= 3117 655
imp 3118 79
all 3119
imp 3120 79
+ 538 98
= 3122 497
imp 3123 79
imp 3121 3124
imp 3125 79
+ 540 98
= 3127 494
imp 3128 79
imp 3121 3129
imp 3130 79
+ 561 683
+ 497 685
= 3132 3133
imp 3134 79
all 3135
imp 3136 79
imp 3137 79
all 3138
imp 3139 79
imp 3131 3140
imp 3126 3141
all 3142
= 2945 510
imp 3144 79
imp 2944 3145
imp 3146 79
= 2950 549
imp 3148 79
imp 2944 3149
imp 3150 79
+ 751 840
+ 510 842
= 3152 3153
imp 3154 79
all 3155
imp 3156 79
imp 3157 79
all 3158
imp 3159 79
imp 3151 3160
imp 3147 3161
all 3162
all 3163
= 2972 561
imp 3165 79
imp 2971 3166
imp 3167 79
+ 746 867
= 3169 2983
imp 3170 79
all 3171
imp 3172 79
imp 3173 79
all 3174
imp 3175 79
imp 2981 3176
imp 3168 3177
all 3178
all 3179
all 3180
spec 3024 494 3064
spec 3181 366 3182
spec 3164 105 3183
spec 3143 76 3184
spec 3115 5 3185
mp 3089 3186 739
mp 3083 3187 739
mp 548 3073 3188
intro 3189
mp 516 739 739
intro 3191
intro 3192
mp 518 739 3193
intro 3194
dne 3195
mp 516 3190 3196
intro 3197
mp 505 739 739
intro 3199
intro 3200
mp 518 739 3201
intro 3202
dne 3203
mp 505 3198 3204
intro 3205
mp 519 739 739
intro 3207
intro 3208
mp 532 739 3209
intro 3210
dne 3211
mp 519 3206 3212
intro 3213
mp 531 739 739
intro 3215
intro 3216
mp 532 739 3217
intro 3218
dne 3219
mp 531 3214 3220
intro 3221
mp 533 739 739
intro 3223
intro 3224
mp 535 739 3225
intro 3226
dne 3227
mp 533 3222 3228
intro 3229
mp 493 739 739
intro 3231
intro 3232
mp 535 739 3233
intro 3234
dne 3235
mp 493 3230 3236
intro 3237
mp 536 3238 739
intro 3239
mp 516 3240 3196
intro 3241
mp 505 3242 3204
intro 3243
mp 521 739 3209
intro 3245
dne 3246
mp 519 3244 3247
intro 3248
mp 501 739 739
intro 3250
intro 3251
mp 521 739 3252
intro 3253
dne 3254
mp 501 3249 3255
intro 3256
mp 522 739 739
intro 3258
intro 3259
mp 524 739 3260
intro 3261
dne 3262
mp 522 3257 3263
intro 3264
mp 524 739 3233
intro 3266
dne 3267
mp 493 3265 3268
intro 3269
mp 525 3270 739
intro 3271
intro 3272
intro 3273
intro 3274
intro 3275
intro 3276
intro 3277
intro 3278
intro 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
gen 3285
gen 3286
gen 3287
gen 3288
gen 3289
gen 3290
gen 3291
gen 3292
gen 3293
gen 3294
gen 3295
intro 3296
intro 3297
intro 3298
intro 3299
intro 3300
intro 3301
intro 3302
intro 3303
intro 3304
intro 3305
intro 3306
intro 739
mp 491 3307 3308
intro 3309
mp 468 3310 3308
intro 3311
mp 457 3312 3308
intro 3313
mp 442 3314 3308
intro 3315
mp 361 3316 3308
intro 3317
mp 328 3318 3308
intro 3319
mp 280 3320 3308
intro 3321
mp 254 3322 3308
intro 3323
mp 208 3324 3308
intro 3325
mp 142 3326 3308
intro 3327
= 281 17
imp 3329 79
all 3330
imp 3331 79
= 286 76
imp 3333 79
all 3334
imp 3335 79
+ 109 8
= 3337 17
spec 3334 8 739
+ 105 18
= 3340 1
= 1 76
+ 109 5
= 1 3343
refl 77
law 3345
subst 3344 77 17 739 3346
refl 17
law 3348
subst 3342 17 77 3347 3349
= 3340 13
= 1 109
+ 105 17
= 1 3353
refl 3343
law 3355
subst 3354 3343 76 739 3356
refl 76
law 3358
subst 3352 76 3343 3357 3359
+ 5 109
+ 1 3361
+ 3343 1
+ 3353 5
= 1 3364
= 3364 1
+ 3361 1
+ 17 105
+ 3368 5
= 3369 1
+ 1 109
+ 5 3371
+ 76 8
+ 5 77
= 3373 3374
all 3375
spec 34 5 739
spec 3376 1 3377
spec 32 109 3378
+ 5 281
+ 17 1115
= 3381 25
+ 1 105
= 286 3383
spec 15 109 739
spec 3384 1 3385
refl 3380
law 3387
subst 3382 281 3371 3386 3388
+ 3368 1
+ 17 286
= 3390 3391
= 1270 3373
all 3393
spec 23 5 739
spec 3394 109 3395
spec 3392 1 3396
subst 3370 3380 3372 3389 3397
subst 3370 3372 3362 3379 3398
= 3364 13
spec 3384 5 3385
refl 3363
law 3402
subst 3400 3343 3361 3401 3403
subst 3366 3367 3362 3399 3404
subst 3365 3363 3362 3405 3403
+ 109 13
+ 5 17
+ 105 3408
= 3409 1
+ 1 3343
+ 5 3353
= 3412 8
refl 3411
law 3414
subst 3413 3343 3361 3401 3415
+ 105 8
+ 5 286
= 3417 3418
+ 99 8
+ 99 1
+ 5 3421
= 3420 3422
all 3423
spec 34 109 739
spec 3424 1 3425
spec 3419 5 3426
subst 3410 3411 3362 3416 3427
= 3340 286
+ 1 17
= 25 3430
spec 15 5 739
spec 3431 1 3432
refl 3337
law 3434
subst 3429 8 13 3433 3435
subst 3341 3407 3362 3428 3436
subst 3341 3362 3363 3406 3437
subst 3351 3343 76 3360 3438
subst 3341 77 17 3350 3439
mp 3338 3339 3440
intro 3441
mp 3336 739 3442
intro 3443
gen 3444
mp 81 739 3445
intro 3446
dne 3447
mp 3332 739 3448
intro 3449
gen 3450
mp 81 739 3451
intro 3452
dne 3453
intro 3454
intro 3455
gen 3456
gen 3457
gen 3458
mp 95 3328 3459
intro 3460
s 1
* 57 3462
* 5 3462
* 17 3464
= 3463 3465
imp 72 3466
all 3467
* 47 0
* 1 0
* 5 3470
= 3469 3471
ind 72
* 57 0
= 3474 1
= 0 1
* 5 0
* 17 0
= 3478 58
= 1 3477
mul0 1
law 3481
refl 3470
law 3483
subst 3480 3470 0 3482 3484
refl 3477
law 3486
subst 3479 0 3470 3485 3487
= 1 3478
mul0 5
law 3490
subst 3489 3477 0 3491 3487
subst 3476 3477 3471 3488 3492
mul0 47
law 3494
subst 3475 0 3471 3493 3495
mp 3472 3473 3496
* 419 6
= 3498 1
+ 70 57
* 419 5
+ 3501 419
= 3502 1
+ 71 57
* 76 57
+ 3505 419
= 3506 1
+ 47 5
* 17 3508
+ 57 17
* 76 3510
* 76 1
= 3511 3512
* 17 6
= 1 3514
mulS 5 1
law 3516
refl 3464
law 3518
subst 3515 3464 3508 3517 3519
refl 3509
law 3521
subst 3513 3508 3464 3520 3522
= 1 3511
+ 57 1
* 76 3525
+ 3505 3512
= 3526 3527
* 109 8
* 109 5
+ 3530 1106
= 3529 3531
all 3532
spec 62 17 739
spec 3533 47 3534
spec 3528 5 3535
subst 3524 3509 3504 3536 3522
subst 3507 3509 3465 3523 3537
+ 1 419
= 3502 3539
refl 3500
law 3541
subst 3540 70 71 739 3542
subst 3503 3504 3465 3538 3543
mulS 57 1
law 3545
subst 3499 3500 3465 3544 3546
intro 3547
gen 3548
mp 3468 3497 3549
gen 3550
gen 3551
mp 75 3461 3552
intro 3553
= 151 1
* 1 18
* 5 150
= 3557 1
+ 1362 52
* 5 76
* 5 17
+ 3560 3561
= 3562 1
+ 58 52
* 76 5
+ 3565 3561
+ 3565 1
= 3566 3567
spec 54 1 739
spec 53 5 3569
refl 3564
law 3571
subst 3568 52 47 3570 3572
+ 1 3561
= 3562 3574
spec 53 17 3569
refl 3559
law 3577
subst 3575 1362 58 3576 3578
subst 3563 3564 65 3573 3579
* 5 77
+ 3560 47
= 3581 3582
spec 62 1 739
spec 61 17 3584
spec 3583 5 3585
subst 3558 3559 65 3580 3586
* 1 150
= 153 3588
spec 54 18 739
spec 3589 1 3590
subst 3555 3556 65 3587 3591
gen 3592
gen 3593
gen 3594
mp 69 3554 3595
intro 3596
+ 5 3462
* 17 3598
* 17 3462
+ 57 3600
= 3599 3601
imp 60 3602
all 3603
+ 1 0
* 5 3605
+ 47 3477
= 3606 3607
ind 60
+ 5 0
* 17 3610
= 3611 1
= 57 1
+ 47 0
+ 57 0
= 3615 3525
refl 3614
law 3617
subst 3616 0 3477 3492 3618
= 1 3615
add0 47
law 3621
subst 3620 3614 47 3622 3618
subst 3613 3614 3607 3619 3623
= 3611 58
add0 1
law 3626
refl 3606
law 3628
subst 3625 3605 1 3627 3629
subst 3612 47 3607 3624 3630
mp 3608 3609 3631
+ 17 6
* 76 3633
= 3634 1
* 17 9
s 18
* 76 3637
= 3638 1
+ 56 17
* 76 18
+ 3641 76
= 3642 1
+ 59 17
+ 419 3565
+ 3645 76
= 3646 1
+ 58 17
+ 57 3648
+ 3565 76
+ 419 3650
+ 419 1
= 3651 3652
* 76 6
= 1 3654
mulS 17 1
law 3656
refl 3600
law 3658
subst 3655 3600 3648 3657 3659
refl 3649
law 3661
subst 3653 3648 3600 3660 3662
+ 3645 1
+ 419 3567
= 3664 3665
+ 1357 5
+ 3667 1
+ 1357 8
= 3668 3669
all 3670
spec 23 57 739
spec 3671 58 3672
spec 3666 17 3673
subst 3647 3649 3601 3663 3674
+ 1 76
= 3642 3676
refl 3640
law 3678
subst 3677 56 59 739 3679
subst 3643 3644 3601 3675 3680
mulS 17 8
law 3682
subst 3639 3640 3601 3681 3683
= 3634 3512
addS 5 1
law 3686
refl 3599
law 3688
subst 3685 3598 9 3687 3689
subst 3635 3636 3601 3684 3690
intro 3691
gen 3692
mp 3604 3632 3693
gen 3694
gen 3695
mp 63 3597 3696
intro 3697
* 3462 5
= 3464 3699
imp 53 3700
all 3701
= 3470 36
ind 53
= 3477 1
= 1 341
spec 37 1 739
refl 36
law 3708
subst 3706 36 0 3707 3709
subst 3705 0 36 3710 3482
mp 3703 3704 3711
= 3514 1
= 3510 1
+ 52 5
* 6 17
= 1 3716
spec 50 1 739
spec 49 5 3718
refl 3699
law 3720
subst 3717 3699 3715 3719 3721
= 3510 3430
refl 3508
law 3724
subst 3723 47 52 739 3725
subst 3714 3715 3699 3722 3726
subst 3713 3508 3699 3727 3517
intro 3728
gen 3729
mp 3702 3712 3730
gen 3731
mp 55 3698 3732
intro 3733
* 6 3462
+ 3464 3462
= 3735 3736
imp 49 3737
all 3738
* 3462 0
+ 3470 0
= 3740 3741
ind 49
* 6 0
= 3744 1
+ 3477 0
= 1 3746
add0 3470
law 3748
refl 3741
law 3750
subst 3747 3741 3470 3749 3751
subst 3476 3470 3741 3752 3485
mul0 3462
law 3754
subst 3745 0 3741 3753 3755
mp 3742 3743 3756
s 17
* 3758 6
= 3759 1
+ 46 6
* 3758 5
+ 3762 3758
= 3763 1
+ 48 6
+ 57 5
+ 3766 3758
= 3767 1
+ 48 5
s 3769
+ 3766 17
s 3771
= 3772 1
+ 3508 1
s 3774
+ 3510 5
s 3776
= 3777 1
+ 3508 3462
+ 3510 6
+ 1 6
= 3780 3781
refl 3779
law 3783
subst 3782 3508 3464 3520 3784
= 1 3780
addS 3508 1
law 3787
subst 3786 3779 3775 3788 3784
subst 3778 3779 3736 3785 3789
= 3772 3462
+ 3766 1
+ 3525 5
= 3792 3793
+ 419 5
+ 3795 1
+ 3652 5
= 3796 3797
all 3798
spec 29 47 739
spec 3799 1 3800
spec 3794 5 3801
refl 3770
law 3803
subst 3791 3769 3774 3802 3804
subst 3773 3775 3736 3790 3805
addS 48 5
law 3807
subst 3768 3770 3736 3806 3808
+ 1 3758
= 3763 3810
refl 3761
law 3812
subst 3811 46 48 739 3813
subst 3764 3765 3736 3809 3814
mulS 6 1
law 3816
subst 3760 3761 3736 3815 3817
intro 3818
gen 3819
mp 3739 3757 3820
gen 3821
mp 51 3734 3822
intro 3823
* 39 3462
= 3825 3462
imp 44 3826
all 3827
* 39 0
= 3829 0
ind 44
mul0 39
law 3832
mp 3830 3831 3833
* 39 6
= 3835 1
+ 43 39
* 39 5
+ 3838 39
= 3839 1
+ 43 0
s 3841
+ 3838 0
s 3843
= 3844 1
s 43
s 3838
= 3847 3462
refl 3846
law 3849
subst 3848 43 1 739 3850
= 3844 3462
add0 43
law 3853
refl 3842
law 3855
subst 3852 3841 43 3854 3856
subst 3845 3846 3462 3851 3857
addS 43 0
law 3859
subst 3840 3842 3462 3858 3860
mulS 39 1
law 3862
subst 3836 3837 3462 3861 3863
intro 3864
gen 3865
mp 3828 3834 3866
mp 45 3824 3867
intro 3868
* 5 39
= 3870 1
+ 3470 1
+ 3477 5
= 3873 1
spec 3 1 739
= 3873 13
refl 3872
law 3877
subst 3876 3470 0 3482 3878
subst 3874 2 1 3875 3879
mulS 1 0
law 3881
subst 3871 3872 1 3880 3882
gen 3883
mp 42 3869 3884
intro 3885
* 0 3462
= 3887 0
imp 37 3888
all 3889
* 0 0
= 3891 0
ind 37
mul0 0
law 3894
mp 3892 3893 3895
* 0 6
= 3897 1
+ 36 0
+ 341 0
= 3900 1
add0 36
law 3902
subst 3901 36 0 739 3903
mulS 0 1
law 3905
subst 3898 3899 0 3904 3906
intro 3907
gen 3908
mp 3890 3896 3909
mp 38 3886 3910
intro 3911
+ 76 18
= 3913 1
+ 150 5
= 3915 1
+ 3408 1
+ 17 76
+ 3918 1
+ 17 77
= 3919 3920
spec 3394 17 3395
spec 3921 1 3922
= 3915 13
= 77 3676
spec 15 17 739
spec 3925 5 3926
refl 19
law 3928
subst 3924 18 3408 3927 3929
subst 3916 3917 31 3923 3930
= 1 3915
+ 76 25
= 1228 3933
= 3363 3337
all 3935
spec 23 17 739
spec 3936 5 3937
spec 3934 1 3938
subst 3932 19 20 3939 3929
subst 3914 19 31 3931 3940
gen 3941
gen 3942
gen 3943
mp 35 3912 3944
intro 3945
+ 17 13
+ 1269 17
= 1 3948
spec 3936 1 3937
spec 3393 5 3950
refl 26
law 3952
subst 3949 26 3947 3951 3953
= 3913 77
refl 20
law 3956
subst 3955 8 13 3433 3957
subst 3914 3947 26 3954 3958
subst 3916 20 26 3959 3939
gen 3960
gen 3961
gen 3962
mp 30 3946 3963
intro 3964
+ 18 3462
+ 17 3598
= 3966 3967
imp 21 3968
all 3969
+ 8 0
+ 5 3605
= 3971 3972
ind 21
+ 18 0
= 3975 1
= 18 25
= 1 3610
refl 3605
law 3979
subst 3978 3605 1 3627 3980
refl 8
law 3982
subst 3977 1 3605 3981 3983
add0 8
law 3985
subst 3976 8 3972 3984 3986
mp 3973 3974 3987
+ 150 6
= 3989 1
s 19
s 3915
= 3992 1
s 20
s 3913
= 3995 1
+ 17 9
+ 76 3637
= 3998 77
= 1 3633
refl 3598
law 4001
subst 4000 3598 9 3687 4002
refl 3997
law 4004
subst 3999 9 3598 4003 4005
= 1 3998
addS 17 8
law 4008
subst 4007 3997 3994 4009 4005
subst 3996 3997 3967 4006 4010
= 3992 3462
refl 3991
law 4013
subst 4012 19 20 739 4014
subst 3993 3994 3967 4011 4015
addS 18 1
law 4017
subst 3990 3991 3967 4016 4018
intro 4019
gen 4020
mp 3970 3988 4021
gen 4022
gen 4023
mp 24 3965 4024
intro 4025
+ 3462 5
= 3598 4027
imp 14 4028
all 4029
= 3605 2
ind 14
= 3610 1
+ 0 5
= 1 4034
refl 2
law 4036
subst 4035 2 1 3875 4037
subst 4033 1 2 4038 3627
mp 4031 4032 4039
= 3633 1
= 3637 1
s 13
+ 6 17
= 1 4044
spec 11 1 739
spec 10 5 4046
refl 4027
law 4048
subst 4045 4027 4043 4047 4049
= 3637 3462
refl 9
law 4052
subst 4051 8 13 739 4053
subst 4042 4043 4027 4050 4054
subst 4041 9 4027 4055 3687
intro 4056
gen 4057
mp 4030 4040 4058
gen 4059
mp 16 4026 4060
intro 4061
+ 6 3462
s 3598
= 4063 4064
imp 10 4065
all 4066
+ 3462 0
s 3605
= 4068 4069
ind 10
+ 6 0
= 4072 1
= 6 3462
refl 3462
law 4075
subst 4074 1 3605 3981 4076
add0 3462
law 4078
subst 4073 3462 4069 4077 4079
mp 4070 4071 4080
+ 3758 6
= 4082 1
s 7
+ 3758 5
s 4085
= 4086 1
s 9
s 3637
= 4089 3462
refl 4088
law 4091
subst 4090 9 3598 4003 4092
= 4086 3462
refl 4084
law 4095
subst 4094 7 9 739 4096
subst 4087 4088 4064 4093 4097
addS 6 1
law 4099
subst 4083 4084 4064 4098 4100
intro 4101
gen 4102
mp 4067 4081 4103
gen 4104
mp 12 4062 4105
intro 4106
+ 0 3462
= 4108 3462
imp 3 4109
all 4110
+ 0 0
= 4112 0
ind 3
add0 0
law 4115
mp 4113 4114 4116
+ 0 6
= 4118 1
s 2
s 4034
= 4121 3462
refl 4120
law 4123
subst 4122 2 1 739 4124
addS 0 1
law 4126
subst 4119 4120 3462 4125 4127
intro 4128
gen 4129
mp 4111 4117 4130
mp 4 4107 4131"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + n1)) → False)) → False) → (((((n0 + n1) * n5) + n4) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + n1)) → False)) → False) → (((((n0 + n1) * n6) + n4) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n2 + ((n0 + n1) * n7)) = (n3 + ((n0 + n1) * n8))) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n1 + ((n5 + n6) * n7)) = (n3 + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n2 + ((n5 + n6) * n7)) = (n4 + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, ((((n1 * n3) + ((n5 + n6) * n7)) = ((n0 * (n2 * n4)) + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n1 * n4) + ((n5 + n6) * n7)) = ((n3 * n2) + ((n5 + n6) * n8))) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → ((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n4) → False)) → False) → (((n5 * n6) = 0) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n5 + n6)) → False)) → False) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n0 * n2)) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = (n0 * n4)) → False)) → False) → ((((∀ n6 : Nat, (((((n1 * n3) + (n0 * (n2 * n4))) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))) → False)) → False) → (((∀ n6 : Nat, (((((n1 * n4) + (n3 * n2)) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + ((n0 + n1) * n4)) = (n3 + ((n0 + n1) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (n5 + n6)) → False)) → False) → (((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))) → ((((n1 * n3) + ((0 * n7) + ((n5 + n6) * n8))) = ((n0 * (n2 * n4)) + (((n5 + n6) * n7) + (0 * n8)))) → ((((n1 * n4) + ((0 * n9) + ((n5 + n6) * n10))) = ((n3 * n2) + (((n5 + n6) * n9) + (0 * n10)))) → (((((n7 * n7) + (n8 * n8)) + ((0 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (0 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → ((∀ n6 : Nat, ((((n4 + n5) + n6) = (n2 + n3)) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 = n3) → False) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → ((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n4 + n5)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n3) + n14) = n5) → False)) → False) → (((∀ n14 : Nat, (((n3 + n14) = n1) → False)) → False) → (((∀ n14 : Nat, (((n5 + n14) = n1) → False)) → False) → (((∀ n14 : Nat, (((n2 + n14) = (n0 * n3)) → False)) → False) → (((∀ n14 : Nat, (((n4 + n14) = (n0 * n5)) → False)) → False) → (((((n6 * n7) = 0) → ((((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 * n7) = 0) → ((((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n10) + n8) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n11) + n9) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n12) + n8) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n13) + n9) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((n14 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n16 : Nat, (((n15 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((n14 * n14) = ((n0 * (n15 * n15)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + n1))) ∧ ((((n0 + n1) * n5) + n4) = n2)) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + n1))) ∧ ((((n0 + n1) * n6) + n4) = n3)) → (∃ n7 : Nat, (∃ n8 : Nat, ((n2 + ((n0 + n1) * n7)) = (n3 + ((n0 + n1) * n8)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n1 + ((n5 + n6) * n7)) = (n3 + ((n5 + n6) * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n2 + ((n5 + n6) * n7)) = (n4 + ((n5 + n6) * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((n1 * n3) + ((n5 + n6) * n7)) = ((n0 * (n2 * n4)) + ((n5 + n6) * n8))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n1 * n4) + ((n5 + n6) * n7)) = ((n3 * n2) + ((n5 + n6) * n8))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → ((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n4)) → (((n5 * n6) = 0) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n5 + n6))) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n2 + n6) = n5)) → ((∃ n6 : Nat, ((n4 + n6) = n5)) → ((∃ n6 : Nat, ((n1 + n6) = (n0 * n2))) → ((∃ n6 : Nat, ((n3 + n6) = (n0 * n4))) → ((∃ n6 : Nat, ((((n1 * n3) + (n0 * (n2 * n4))) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5)))) ∧ (∃ n6 : Nat, ((((n1 * n4) + (n3 * n2)) + n6) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n5 * n5))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + ((n0 + n1) * n4)) = (n3 + ((n0 + n1) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ ((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (n5 + n6))) → (((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))) → ((((n1 * n3) + ((0 * n7) + ((n5 + n6) * n8))) = ((n0 * (n2 * n4)) + (((n5 + n6) * n7) + (0 * n8)))) → ((((n1 * n4) + ((0 * n9) + ((n5 + n6) * n10))) = ((n3 * n2) + (((n5 + n6) * n9) + (0 * n10)))) → (((((n7 * n7) + (n8 * n8)) + ((0 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (0 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((n4 * n5) = 0) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → (∃ n6 : Nat, (((n4 + n5) + n6) = (n2 + n3)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 = n3) → False) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → (∃ n6 : Nat, (((Nat.succ 0) + n6) = (n4 + n5))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n3) + n14) = n5)) → ((∃ n14 : Nat, ((n3 + n14) = n1)) → ((∃ n14 : Nat, ((n5 + n14) = n1)) → ((∃ n14 : Nat, ((n2 + n14) = (n0 * n3))) → ((∃ n14 : Nat, ((n4 + n14) = (n0 * n5))) → ((((n6 * n7) = 0) ∧ ((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → ((((n6 * n7) = 0) ∧ ((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n10) + n8) = n2)) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n11) + n9) = n3)) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n12) + n8) = n4)) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n13) + n9) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, ((n14 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n16 : Nat, ((n15 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ ((n14 * n14) = ((n0 * (n15 * n15)) + (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))) :=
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
