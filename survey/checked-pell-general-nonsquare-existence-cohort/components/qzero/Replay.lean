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
all 11"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
= 7 5
imp 136 89
all 137
imp 138 89
imp 139 89
all 140
s 17
+ 142 1
= 143 5
imp 144 89
all 145
imp 146 89
imp 94 89
imp 147 148
all 149
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 148 147
imp 98 161
all 162
all 163
+ 51 1
= 165 17
imp 166 89
all 167
imp 168 89
= 165 5
imp 170 89
all 171
imp 172 89
= 165 69
imp 174 89
all 175
imp 176 89
imp 173 177
imp 169 178
all 179
all 180
= 5 0
imp 182 89
= 59 0
imp 184 89
imp 153 185
imp 183 186
all 187
all 188
= 17 0
imp 190 89
= 70 0
imp 192 89
imp 153 193
imp 191 194
hyp
spec 188 5 196
spec 195 1 197
mp 182 196 196
intro 199
mp 183 198 200
mp 153 201 196
mp 184 202 196
intro 203
dne 204
intro 205
intro 206
gen 207
gen 208
intro 209
= 0 59
= 0 1
imp 212 89
imp 173 213
spec 150 0 196
spec 214 59 215
= 165 102
imp 217 89
all 218
imp 219 89
= 165 125
imp 221 89
all 222
imp 223 89
imp 173 224
imp 220 225
spec 180 5 196
spec 226 1 227
= 0 5
imp 229 89
= 2 17
imp 231 89
all 232
imp 233 89
imp 213 173
imp 92 235
spec 163 0 196
spec 236 5 237
spec 92 5 196
mp 234 238 239
refl 0
law 241
subst 152 0 5 196 242
mp 182 196 243
intro 244
mp 230 240 245
mp 169 228 246
spec 236 1 237
spec 92 1 196
mp 92 248 249
subst 152 0 1 196 242
mp 152 196 251
intro 252
mp 213 250 253
mp 173 247 254
mp 177 216 255
= 1 69
refl 59
law 258
subst 257 59 0 196 259
mp 211 256 260
intro 261
intro 262
intro 263
gen 264
gen 265
mp 189 210 266
intro 267
* 51 51
+ 269 1
= 270 69
imp 271 89
all 272
imp 273 89
= 165 269
imp 275 89
all 276
imp 277 89
= 270 5
imp 279 89
all 280
imp 281 89
imp 282 173
imp 278 283
imp 98 173
imp 169 285
all 286
spec 115 51 196
spec 287 269 288
spec 284 59 289
= 51 269
= 51 1
imp 292 173
spec 100 51 196
spec 293 269 294
= 1 269
spec 56 51 196
refl 269
law 298
subst 296 269 51 297 299
mp 291 295 300
mp 278 290 301
= 270 125
imp 303 89
all 304
imp 305 89
imp 173 306
imp 220 307
= 165 117
imp 309 89
all 310
imp 311 89
* 51 17
+ 313 1
* 117 5
= 314 315
imp 316 89
all 317
imp 318 89
imp 98 319
imp 312 320
all 321
= 314 125
imp 323 89
all 324
imp 325 89
imp 98 326
imp 220 327
all 328
all 329
spec 134 51 196
spec 330 5 331
spec 322 51 332
spec 308 1 333
mp 169 334 196
mp 173 335 196
mp 274 302 336
intro 337
intro 338
gen 339
gen 340
mp 181 268 341
intro 342
s 102
+ 344 1
= 345 17
imp 346 89
all 347
imp 348 89
spec 159 1 196
mp 153 350 196
s 117
+ 352 1
= 353 102
imp 354 89
all 355
imp 356 89
spec 355 1 196
+ 352 5
= 359 1
+ 102 5
= 1 102
+ 117 17
= 1 363
refl 361
law 365
subst 364 361 17 196 366
refl 17
law 368
subst 362 17 361 367 369
= 359 118
= 1 17
refl 5
law 373
subst 372 5 154 196 374
+ 1 102
+ 51 376
+ 102 154
+ 117 6
= 1 379
= 379 1
+ 102 165
+ 51 5
+ 117 383
= 384 1
+ 51 103
+ 117 5
+ 51 387
= 388 165
+ 1 117
= 118 390
spec 15 102 196
spec 391 1 392
refl 386
law 394
subst 389 103 376 393 395
+ 117 165
+ 51 118
= 397 398
v n5
+ 400 8
+ 400 1
+ 5 402
= 401 403
all 404
spec 34 102 196
spec 405 51 406
spec 399 1 407
subst 385 386 377 396 408
= 379 118
= 6 1
+ 1 51
spec 15 1 196
spec 14 51 413
+ 5 51
= 1 415
= 415 1
+ 1 0
s 418
+ 5 0
s 420
= 421 154
add0 1
law 423
refl 419
law 425
subst 422 418 1 424 426
addS 1 0
law 428
subst 417 419 154 427 429
refl 412
law 431
subst 416 412 154 430 432
subst 411 412 165 414 433
refl 378
law 435
subst 410 154 165 434 436
subst 381 382 377 409 437
subst 380 378 377 438 436
+ 51 102
+ 440 1
+ 51 117
+ 442 5
= 443 1
+ 442 1
= 445 398
+ 383 1
+ 51 8
= 447 448
all 449
spec 23 51 196
spec 450 102 451
spec 446 1 452
subst 444 386 377 396 453
= 359 13
= 352 1
+ 102 51
spec 391 51 392
+ 117 51
= 1 459
= 459 1
+ 102 0
s 462
+ 117 0
s 464
= 465 154
add0 102
law 467
refl 463
law 469
subst 466 462 102 468 470
addS 102 0
law 472
subst 461 463 344 471 473
refl 457
law 475
subst 460 457 344 474 476
subst 456 457 440 458 477
refl 345
law 479
subst 455 344 440 478 480
subst 360 441 377 454 481
subst 360 377 378 439 482
subst 371 154 5 375 483
subst 360 361 17 370 484
mp 346 358 485
intro 486
mp 357 196 487
intro 488
gen 489
mp 157 351 490
intro 491
dne 492
mp 349 196 493
intro 494
= 102 1
= 102 103
= 1 5
refl 1
law 499
subst 498 1 0 196 500
= 1 462
+ 17 0
add0 17
law 504
refl 503
law 506
subst 502 503 17 505 507
subst 497 0 1 501 508
subst 496 25 5 196 509
mp 37 196 510
intro 511
dne 512
mp 349 196 513
intro 514
mp 153 495 515
intro 516
dne 517
mp 349 196 518
intro 519
gen 520
mp 97 196 521
intro 522
dne 523
intro 524
intro 525
gen 526
gen 527
mp 164 343 528
intro 529
= 154 0
imp 531 89
= 6 154
imp 533 89
all 534
imp 535 89
imp 532 536
imp 159 537
all 538
= 0 0
imp 540 89
= 0 154
imp 542 89
all 543
imp 544 89
imp 541 545
ind 159
mp 540 196 242
intro 548
dne 549
intro 550
mp 546 547 551
= 154 154
spec 534 1 196
refl 154
law 555
mp 553 554 556
intro 557
intro 558
intro 559
gen 560
mp 539 552 561
mp 160 530 562
intro 563
= 143 17
imp 565 89
all 566
imp 567 89
spec 140 5 196
= 8 17
imp 570 89
all 571
imp 572 89
= 345 5
imp 574 89
all 575
imp 576 89
imp 98 577
imp 349 578
= 353 17
imp 580 89
all 581
imp 582 89
= 353 5
imp 584 89
all 585
imp 586 89
imp 98 587
imp 583 588
all 589
spec 115 6 196
spec 590 1 591
spec 579 5 592
mp 147 593 196
spec 100 1 196
spec 99 5 595
subst 372 5 1 196 374
mp 498 596 597
mp 573 594 598
mp 568 569 599
intro 600
intro 601
gen 602
gen 603
mp 151 564 604
intro 605
nz 1
law 607
+ 5 154
= 609 420
+ 1 6
= 611 418
= 6 0
imp 612 613
+ 1 142
= 615 13
= 142 5
imp 616 617
all 618
spec 46 154 196
spec 619 0 620
spec 614 5 621
+ 17 6
= 623 1
+ 142 5
= 625 1
= 1 503
add0 5
law 628
refl 420
law 630
subst 627 420 5 629 631
subst 626 5 420 632 196
+ 51 13
= 1 625
+ 51 17
+ 636 5
= 637 1
+ 51 18
= 639 165
= 25 42
spec 15 5 196
spec 641 1 642
refl 448
law 644
subst 640 8 13 643 645
+ 636 1
+ 51 25
= 647 648
spec 450 5 451
spec 649 1 650
subst 638 448 634 646 651
= 625 13
= 142 1
spec 641 51 642
+ 17 51
= 1 656
= 656 1
s 503
= 659 154
refl 421
law 661
subst 660 420 5 629 662
addS 5 0
law 664
subst 658 421 6 663 665
refl 415
law 667
subst 657 415 6 666 668
subst 654 415 383 655 669
refl 7
law 671
subst 653 6 383 670 672
subst 626 447 634 652 673
subst 635 7 634 674 672
+ 5 165
+ 17 383
= 677 1
+ 17 165
= 679 648
+ 102 8
+ 5 103
= 681 682
all 683
spec 34 5 196
spec 684 51 685
spec 680 1 686
subst 678 448 634 646 687
= 623 25
refl 609
law 690
subst 689 154 165 434 691
subst 624 676 634 688 692
subst 624 634 7 675 693
subst 624 7 420 633 694
mp 610 622 695
mp 531 608 696
mp 89 196 697
intro 698
gen 699
mp 138 196 700
intro 701
dne 702
intro 703
gen 704
mp 141 606 705
intro 706
* 400 102
+ 708 1
= 709 123
imp 710 89
all 711
imp 712 89
v n6
* 714 117
+ 715 1
= 716 708
imp 717 89
all 718
imp 719 89
* 5 102
* 117 1
+ 721 722
+ 708 723
= 724 123
spec 718 723 196
* 17 117
+ 727 64
+ 715 728
* 1 102
= 729 730
+ 400 5
= 1 400
+ 714 17
= 1 734
refl 732
law 736
subst 735 732 117 196 737
refl 117
law 739
subst 733 117 732 738 740
* 734 5
+ 727 742
+ 715 743
* 734 1
= 744 745
= 1 387
refl 103
law 748
subst 747 103 17 196 749
subst 362 17 103 750 369
= 744 1
* 1 400
* 102 400
+ 721 754
+ 753 755
+ 64 756
* 732 103
* 734 387
= 1 759
= 759 1
+ 5 400
* 762 376
+ 17 714
+ 5 117
* 764 765
= 766 1
+ 64 721
+ 753 754
+ 768 769
* 5 17
+ 771 727
* 5 714
* 117 714
+ 773 774
+ 772 775
= 776 1
+ 721 769
+ 64 778
+ 727 775
+ 771 780
+ 771 1
= 781 782
+ 773 1
+ 727 784
+ 727 1
+ 773 786
= 785 787
+ 754 8
+ 754 1
+ 5 790
= 789 791
all 792
spec 34 721 196
spec 793 753 794
spec 788 754 795
refl 779
law 797
subst 783 778 756 796 798
+ 772 1
+ 771 786
= 800 801
* 17 102
+ 803 5
+ 804 1
+ 803 8
= 805 806
all 807
spec 23 64 196
spec 808 721 809
spec 802 769 810
subst 777 779 757 799 811
* 5 376
* 400 376
+ 813 814
* 17 765
* 714 765
+ 816 817
= 818 1
+ 768 814
+ 772 817
= 821 800
= 817 1
* 400 1
+ 824 708
* 714 5
+ 826 715
= 827 1
+ 753 708
+ 773 715
= 830 784
* 714 1
* 1 714
= 832 833
spec 66 400 196
spec 834 102 835
refl 829
law 837
subst 831 708 754 836 838
+ 1 715
= 827 840
spec 834 1 835
refl 825
law 843
subst 841 824 753 842 844
subst 828 829 769 839 845
* 714 8
+ 826 832
= 847 848
v n7
* 850 8
* 850 5
* 850 1
+ 852 853
= 851 854
all 855
spec 74 400 196
spec 856 1 857
spec 849 102 858
subst 823 825 769 846 859
refl 820
law 861
subst 822 814 769 860 862
+ 1 817
= 818 864
= 816 1
+ 59 721
+ 69 727
+ 1 727
= 868 869
* 1 17
= 70 871
spec 66 5 196
spec 872 1 873
refl 867
law 875
subst 870 59 64 874 876
* 102 8
* 102 1
+ 125 879
= 878 880
all 881
spec 74 5 196
spec 882 1 883
spec 72 102 884
subst 866 867 768 877 885
refl 815
law 887
subst 865 813 768 886 888
subst 819 820 770 863 889
* 764 1
+ 70 832
= 891 892
* 361 1
+ 879 59
= 894 895
all 896
spec 80 5 196
spec 897 400 898
spec 893 376 899
subst 767 815 770 890 900
subst 767 770 757 812 901
* 762 103
* 764 387
= 904 891
refl 903
law 906
subst 905 103 376 393 907
* 1 387
= 759 909
+ 714 1
+ 1 714
= 911 912
spec 15 400 196
spec 913 5 914
refl 758
law 916
subst 910 732 762 915 917
subst 761 903 763 908 918
subst 761 763 757 902 919
subst 760 758 757 920 917
+ 753 721
+ 64 922
+ 754 923
+ 773 727
+ 771 925
+ 774 926
= 927 1
+ 754 922
+ 64 929
+ 774 925
+ 771 931
= 932 782
= 931 1
+ 754 721
+ 753 935
+ 774 727
+ 773 937
= 938 784
+ 774 1
+ 1 774
= 940 941
spec 15 754 196
spec 942 721 943
refl 936
law 945
subst 939 935 755 944 946
+ 774 784
+ 773 940
= 948 949
* 400 850
+ 951 8
+ 951 1
+ 5 953
= 952 954
all 955
spec 34 754 196
spec 956 753 957
spec 950 721 958
subst 934 936 756 947 959
refl 930
law 961
subst 933 929 756 960 962
+ 774 782
+ 771 940
= 964 965
spec 956 64 957
spec 966 922 967
subst 928 930 757 963 968
* 732 1
+ 721 970
+ 754 971
+ 774 743
= 973 940
= 743 1
+ 64 753
+ 721 976
+ 771 773
+ 727 978
= 979 1
+ 721 753
+ 64 981
+ 727 773
+ 771 983
= 984 782
= 786 869
spec 15 721 196
spec 986 753 987
refl 982
law 989
subst 985 981 922 988 990
+ 727 782
= 992 801
spec 793 64 794
spec 993 753 994
subst 980 982 923 991 995
= 743 786
= 742 1
* 762 1
* 764 5
= 1000 1
+ 59 824
+ 69 826
= 1003 1
+ 64 824
+ 771 826
= 1006 782
refl 1005
law 1008
subst 1007 824 753 842 1009
+ 1 826
= 1003 1011
refl 1002
law 1013
subst 1012 59 64 874 1014
subst 1004 1005 976 1010 1015
spec 893 1 899
subst 1001 1002 976 1016 1017
= 742 64
refl 970
law 1020
subst 1019 732 762 915 1021
subst 998 999 976 1018 1022
refl 971
law 1024
subst 997 970 976 1023 1025
subst 975 977 923 996 1026
refl 972
law 1028
subst 974 971 923 1027 1029
+ 1 743
= 744 1031
+ 708 971
refl 1033
law 1034
subst 1032 708 754 836 1035
subst 752 972 924 1030 1036
subst 752 924 757 969 1037
subst 752 757 758 921 1038
subst 746 103 17 751 1039
subst 731 732 117 741 1040
mp 725 726 1041
intro 1042
mp 720 196 1043
intro 1044
gen 1045
mp 106 196 1046
intro 1047
dne 1048
mp 713 196 1049
intro 1050
gen 1051
mp 121 196 1052
intro 1053
dne 1054
intro 1055
intro 1056
gen 1057
gen 1058
gen 1059
gen 1060
mp 135 707 1061
intro 1062
= 118 17
imp 1064 89
all 1065
imp 1066 89
= 402 102
imp 1068 89
all 1069
imp 1070 89
+ 117 8
= 1072 17
spec 1069 8 196
+ 400 18
= 1075 1
= 1075 13
= 1 117
+ 400 17
= 1 1079
refl 387
law 1081
subst 1080 387 102 196 1082
refl 102
law 1084
subst 1078 102 387 1083 1085
+ 1 765
+ 387 1
+ 1079 5
= 1 1089
= 1089 1
+ 765 1
+ 17 400
+ 1093 5
= 1094 1
+ 5 390
spec 684 1 685
spec 32 117 1097
+ 5 118
+ 17 732
= 1100 25
+ 1 400
= 402 1102
spec 15 117 196
spec 1103 1 1104
refl 1099
law 1106
subst 1101 118 390 1105 1107
+ 1093 1
+ 17 402
= 1109 1110
+ 361 1
= 1112 681
all 1113
spec 23 5 196
spec 1114 117 1115
spec 1111 1 1116
subst 1095 1099 1096 1108 1117
subst 1095 1096 1087 1098 1118
= 1089 13
spec 1103 5 1104
refl 1088
law 1122
subst 1120 387 765 1121 1123
subst 1091 1092 1087 1119 1124
subst 1090 1088 1087 1125 1123
+ 117 13
+ 5 17
+ 400 1128
= 1129 1
+ 1 387
+ 5 1079
= 1132 8
refl 1131
law 1134
subst 1133 387 765 1121 1135
+ 714 8
+ 5 911
= 1137 1138
all 1139
spec 34 117 196
spec 1140 1 1141
spec 404 5 1142
subst 1130 1131 1087 1136 1143
= 1075 402
refl 1072
law 1146
subst 1145 8 13 643 1147
subst 1076 1127 1087 1144 1148
subst 1076 1087 1088 1126 1149
subst 1077 387 102 1086 1150
subst 1076 103 17 751 1151
mp 1073 1074 1152
intro 1153
mp 1071 196 1154
intro 1155
gen 1156
mp 106 196 1157
intro 1158
dne 1159
mp 1067 196 1160
intro 1161
gen 1162
mp 106 196 1163
intro 1164
dne 1165
intro 1166
intro 1167
gen 1168
gen 1169
gen 1170
mp 116 1063 1171
intro 1172
= 420 1
spec 96 0 196
= 503 1
subst 1176 5 1 196 629
mp 1174 1175 1177
intro 1178
intro 1179
gen 1180
gen 1181
mp 101 1173 1182
intro 1183
spec 90 1 196
spec 3 1 196
mp 3 1185 1186
intro 1187
gen 1188
mp 93 1184 1189
intro 1190
* 69 154
* 5 154
* 17 1193
= 1192 1194
imp 84 1195
all 1196
* 59 0
* 1 0
* 5 1199
= 1198 1200
ind 84
* 69 0
= 1203 1
* 5 0
* 17 0
= 1206 70
= 1 1205
mul0 1
law 1209
refl 1199
law 1211
subst 1208 1199 0 1210 1212
refl 1205
law 1214
subst 1207 0 1199 1213 1215
= 1 1206
mul0 5
law 1218
subst 1217 1205 0 1219 1215
subst 212 1205 1200 1216 1220
mul0 59
law 1222
subst 1204 0 1200 1221 1223
mp 1201 1202 1224
* 102 17
* 1226 6
= 1227 1
+ 82 69
* 1226 5
+ 1230 1226
= 1231 1
+ 83 69
* 102 69
+ 1234 1226
= 1235 1
+ 59 5
* 17 1237
+ 69 17
* 102 1239
= 1240 879
* 17 6
= 1 1242
mulS 5 1
law 1244
refl 1193
law 1246
subst 1243 1193 1237 1245 1247
refl 1238
law 1249
subst 1241 1237 1193 1248 1250
= 1 1240
+ 69 1
* 102 1253
+ 1234 879
= 1254 1255
* 117 8
+ 315 722
= 1257 1258
all 1259
spec 74 17 196
spec 1260 59 1261
spec 1256 5 1262
subst 1252 1238 1233 1263 1250
subst 1236 1238 1194 1251 1264
+ 1 1226
= 1231 1266
refl 1229
law 1268
subst 1267 82 83 196 1269
subst 1232 1233 1194 1265 1270
mulS 69 1
law 1272
subst 1228 1229 1194 1271 1273
intro 1274
gen 1275
mp 1197 1225 1276
gen 1277
gen 1278
mp 87 1191 1279
intro 1280
+ 102 17
* 1282 5
= 1283 1
* 1 18
* 5 1282
= 1286 1
+ 871 64
+ 721 771
= 1289 1
+ 70 64
+ 125 771
+ 125 1
= 1292 1293
spec 66 1 196
spec 65 5 1295
refl 1291
law 1297
subst 1294 64 59 1296 1298
+ 1 771
= 1289 1300
spec 65 17 1295
refl 1288
law 1303
subst 1301 871 70 1302 1304
subst 1290 1291 77 1299 1305
* 5 103
+ 721 59
= 1307 1308
spec 74 1 196
spec 73 17 1310
spec 1309 5 1311
subst 1287 1288 77 1306 1312
* 1282 1
* 1 1282
= 1314 1315
spec 66 18 196
spec 1316 1 1317
subst 1284 1285 77 1313 1318
gen 1319
gen 1320
gen 1321
mp 81 1281 1322
intro 1323
* 17 609
* 17 154
+ 69 1326
= 1325 1327
imp 72 1328
all 1329
* 5 418
+ 59 1205
= 1331 1332
ind 72
* 17 420
= 1335 1
= 69 1
+ 59 0
+ 69 0
= 1339 1253
refl 1338
law 1341
subst 1340 0 1205 1220 1342
= 1 1339
add0 59
law 1345
subst 1344 1338 59 1346 1342
subst 1337 1338 1332 1343 1347
= 1335 70
refl 1331
law 1350
subst 1349 418 1 424 1351
subst 1336 59 1332 1348 1352
mp 1333 1334 1353
* 102 623
= 1355 1
* 17 9
s 18
* 102 1358
= 1359 1
+ 68 17
* 102 18
+ 1362 102
= 1363 1
+ 71 17
+ 1226 125
+ 1366 102
= 1367 1
+ 70 17
+ 69 1369
+ 125 102
+ 1226 1371
+ 1226 1
= 1372 1373
* 102 6
= 1 1375
mulS 17 1
law 1377
refl 1326
law 1379
subst 1376 1326 1369 1378 1380
refl 1370
law 1382
subst 1374 1369 1326 1381 1383
+ 1366 1
+ 1226 1293
= 1385 1386
* 117 102
+ 1388 5
+ 1389 1
+ 1388 8
= 1390 1391
all 1392
spec 23 69 196
spec 1393 70 1394
spec 1387 17 1395
subst 1368 1370 1327 1384 1396
= 1363 376
refl 1361
law 1399
subst 1398 68 71 196 1400
subst 1364 1365 1327 1397 1401
mulS 17 8
law 1403
subst 1360 1361 1327 1402 1404
= 1355 879
addS 5 1
law 1407
refl 1325
law 1409
subst 1406 609 9 1408 1410
subst 1356 1357 1327 1405 1411
intro 1412
gen 1413
mp 1330 1354 1414
gen 1415
gen 1416
mp 75 1324 1417
intro 1418
* 154 5
= 1193 1420
imp 65 1421
all 1422
= 1199 48
ind 65
= 1205 1
* 0 5
= 1 1427
spec 49 1 196
refl 48
law 1430
subst 1428 48 0 1429 1431
subst 1426 0 48 1432 1210
mp 1424 1425 1433
= 1242 1
= 1239 1
+ 64 5
* 6 17
= 1 1438
spec 62 1 196
spec 61 5 1440
refl 1420
law 1442
subst 1439 1420 1437 1441 1443
= 1239 42
refl 1237
law 1446
subst 1445 59 64 196 1447
subst 1436 1437 1420 1444 1448
subst 1435 1237 1420 1449 1245
intro 1450
gen 1451
mp 1423 1434 1452
gen 1453
mp 67 1419 1454
intro 1455
* 6 154
+ 1193 154
= 1457 1458
imp 61 1459
all 1460
* 154 0
+ 1199 0
= 1462 1463
ind 61
* 6 0
= 1466 1
+ 1205 0
= 1 1468
add0 1199
law 1470
refl 1463
law 1472
subst 1469 1463 1199 1471 1473
subst 212 1199 1463 1474 1213
mul0 154
law 1476
subst 1467 0 1463 1475 1477
mp 1464 1465 1478
* 142 6
= 1480 1
+ 58 6
* 142 5
+ 1483 142
= 1484 1
+ 60 6
+ 69 5
+ 1487 142
= 1488 1
+ 60 5
s 1490
+ 1487 17
s 1492
= 1493 1
+ 1237 1
s 1495
+ 1239 5
s 1497
= 1498 1
+ 1237 154
+ 1239 6
= 1501 611
refl 1500
law 1503
subst 1502 1237 1193 1248 1504
= 1 1501
addS 1237 1
law 1507
subst 1506 1500 1496 1508 1504
subst 1499 1500 1458 1505 1509
= 1493 154
+ 1487 1
+ 1253 5
= 1512 1513
+ 1226 5
+ 1515 1
+ 1373 5
= 1516 1517
all 1518
spec 29 59 196
spec 1519 1 1520
spec 1514 5 1521
refl 1491
law 1523
subst 1511 1490 1495 1522 1524
subst 1494 1496 1458 1510 1525
addS 60 5
law 1527
subst 1489 1491 1458 1526 1528
= 1484 615
refl 1482
law 1531
subst 1530 58 60 196 1532
subst 1485 1486 1458 1529 1533
mulS 6 1
law 1535
subst 1481 1482 1458 1534 1536
intro 1537
gen 1538
mp 1461 1479 1539
gen 1540
mp 63 1456 1541
intro 1542
* 51 154
= 1544 154
imp 56 1545
all 1546
* 51 0
= 1548 0
ind 56
mul0 51
law 1551
mp 1549 1550 1552
* 51 6
= 1554 1
+ 55 51
* 51 5
+ 1557 51
= 1558 1
+ 55 0
s 1560
+ 1557 0
s 1562
= 1563 1
s 55
s 1557
= 1566 154
refl 1565
law 1568
subst 1567 55 1 196 1569
= 1563 154
add0 55
law 1572
refl 1561
law 1574
subst 1571 1560 55 1573 1575
subst 1564 1565 154 1570 1576
addS 55 0
law 1578
subst 1559 1561 154 1577 1579
mulS 51 1
law 1581
subst 1555 1556 154 1580 1582
intro 1583
gen 1584
mp 1547 1553 1585
mp 57 1543 1586
intro 1587
* 5 51
= 1589 1
+ 1199 1
+ 1205 5
= 1592 1
= 1592 13
refl 1591
law 1595
subst 1594 1199 0 1210 1596
subst 1593 2 1 1186 1597
mulS 1 0
law 1599
subst 1590 1591 1 1598 1600
gen 1601
mp 54 1588 1602
intro 1603
* 0 154
= 1605 0
imp 49 1606
all 1607
* 0 0
= 1609 0
ind 49
mul0 0
law 1612
mp 1610 1611 1613
* 0 6
= 1615 1
+ 48 0
+ 1427 0
= 1618 1
add0 48
law 1620
subst 1619 48 0 196 1621
mulS 0 1
law 1623
subst 1616 1617 0 1622 1624
intro 1625
gen 1626
mp 1608 1614 1627
mp 50 1604 1628
intro 1629
= 103 25
= 102 17
imp 1631 1632
= 118 8
= 117 5
imp 1634 1635
all 1636
spec 40 17 196
spec 1637 5 1638
spec 1633 1 1639
= 361 1
+ 5 102
= 1642 1
spec 14 5 413
subst 1643 13 8 1644 196
= 103 376
spec 15 17 196
spec 1646 1 1647
subst 1641 42 8 1645 1648
mp 36 1640 1649
intro 1650
gen 1651
gen 1652
gen 1653
mp 47 1630 1654
intro 1655
+ 17 154
= 1657 609
imp 1658 37
imp 38 1659
all 1660
= 420 418
imp 1662 94
ind 38
= 17 1
subst 1176 418 1 424 196
subst 1665 420 1 1666 632
intro 1667
mp 1663 1664 1668
s 25
= 1670 9
inj 25 8
law 1672
s 361
= 1674 1
+ 102 6
= 1676 1
subst 1677 609 9 1408 196
= 1 1676
addS 17 1
law 1680
refl 1657
law 1682
subst 1679 1657 1670 1681 1683
subst 1675 1657 9 1678 1684
mp 1671 1673 1685
mp 36 196 1686
intro 1687
intro 1688
gen 1689
mp 1661 1669 1690
gen 1691
gen 1692
mp 41 1656 1693
intro 1694
+ 102 18
= 1696 1
+ 1282 5
= 1698 1
+ 1128 1
+ 17 102
+ 1701 1
+ 17 103
= 1702 1703
spec 1114 17 1115
spec 1704 1 1705
= 1698 13
spec 1646 5 1647
refl 19
law 1709
subst 1707 18 1128 1708 1710
subst 1699 1700 31 1706 1711
= 1 1698
+ 1282 1
+ 102 25
= 1714 1715
= 1088 1072
all 1717
spec 23 17 196
spec 1718 5 1719
spec 1716 1 1720
subst 1713 19 20 1721 1710
subst 1697 19 31 1712 1722
gen 1723
gen 1724
gen 1725
mp 35 1695 1726
intro 1727
+ 17 13
+ 361 17
= 1 1730
spec 1718 1 1719
spec 1113 5 1732
refl 26
law 1734
subst 1731 26 1729 1733 1735
= 1696 103
refl 20
law 1738
subst 1737 8 13 643 1739
subst 1697 1729 26 1736 1740
subst 1699 20 26 1741 1721
gen 1742
gen 1743
gen 1744
mp 30 1728 1745
intro 1746
+ 18 154
+ 17 609
= 1748 1749
imp 21 1750
all 1751
+ 8 0
+ 5 418
= 1753 1754
ind 21
+ 18 0
= 1757 1
= 18 25
= 1 420
refl 418
law 1761
subst 1760 418 1 424 1762
refl 8
law 1764
subst 1759 1 418 1763 1765
add0 8
law 1767
subst 1758 8 1754 1766 1768
mp 1755 1756 1769
+ 1282 6
= 1771 1
s 19
s 1698
= 1774 1
s 20
s 1696
= 1777 1
+ 17 9
+ 102 1358
= 1780 103
= 1 623
subst 1782 609 9 1408 691
refl 1779
law 1784
subst 1781 9 609 1783 1785
= 1 1780
addS 17 8
law 1788
subst 1787 1779 1776 1789 1785
subst 1778 1779 1749 1786 1790
= 1774 154
refl 1773
law 1793
subst 1792 19 20 196 1794
subst 1775 1776 1749 1791 1795
addS 18 1
law 1797
subst 1772 1773 1749 1796 1798
intro 1799
gen 1800
mp 1752 1770 1801
gen 1802
gen 1803
mp 24 1747 1804
intro 1805
+ 154 5
= 609 1807
imp 14 1808
all 1809
= 418 2
ind 14
+ 0 5
= 1 1813
refl 2
law 1815
subst 1814 2 1 1186 1816
subst 1174 1 2 1817 424
mp 1811 1812 1818
= 1358 1
s 13
+ 6 17
= 1 1822
spec 11 1 196
spec 10 5 1824
refl 1807
law 1826
subst 1823 1807 1821 1825 1827
= 1358 154
refl 9
law 1830
subst 1829 8 13 196 1831
subst 1820 1821 1807 1828 1832
subst 624 9 1807 1833 1408
intro 1834
gen 1835
mp 1810 1819 1836
gen 1837
mp 16 1806 1838
intro 1839
+ 6 154
s 609
= 1841 1842
imp 10 1843
all 1844
+ 154 0
= 1846 419
ind 10
+ 6 0
= 1849 1
subst 533 1 418 1763 556
add0 154
law 1852
subst 1850 154 419 1851 1853
mp 1847 1848 1854
+ 142 6
= 1856 1
s 7
s 625
= 1859 1
s 9
s 1358
= 1862 154
refl 1861
law 1864
subst 1863 9 609 1783 1865
= 1859 154
refl 1858
law 1868
subst 1867 7 9 196 1869
subst 1860 1861 1842 1866 1870
addS 6 1
law 1872
subst 1857 1858 1842 1871 1873
intro 1874
gen 1875
mp 1845 1855 1876
gen 1877
mp 12 1840 1878
intro 1879
+ 0 154
= 1881 154
imp 3 1882
all 1883
+ 0 0
= 1885 0
ind 3
add0 0
law 1888
mp 1886 1887 1889
+ 0 6
= 1891 1
s 2
s 1813
= 1894 154
refl 1893
law 1896
subst 1895 2 1 196 1897
addS 0 1
law 1899
subst 1892 1893 154 1898 1900
intro 1901
gen 1902
mp 1884 1890 1903
mp 4 1880 1904"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) :=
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
