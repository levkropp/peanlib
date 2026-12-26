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
* 0 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
s 0
* 13 13
= 12 14
imp 15 7
all 16
imp 17 7
z
s 19
+ 20 3
= 21 5
imp 22 7
all 23
imp 24 7
* 3 3
v n3
* 27 1
= 26 28
imp 29 7
imp 25 30
all 31
all 32
imp 18 33
imp 10 34
all 35
all 36
= 27 26
imp 38 7
all 39
= 21 0
imp 41 7
all 42
imp 43 7
* 5 26
= 1 45
imp 46 7
imp 44 47
imp 40 48
all 49
all 50
all 51
imp 37 52"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 102 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 1 0
imp 136 83
s 1
= 5 138
imp 139 83
all 140
imp 141 83
imp 137 142
all 143
imp 102 83
= 8 17
imp 146 83
all 147
imp 148 83
imp 145 149
all 150
all 151
imp 98 83
= 122 5
imp 154 83
all 155
imp 156 83
imp 153 157
imp 102 158
all 159
all 160
imp 149 98
imp 102 162
all 163
all 164
* 0 0
+ 166 1
= 167 0
imp 168 83
all 169
imp 170 83
+ 51 1
* 51 51
= 172 173
imp 174 83
all 175
imp 176 83
imp 177 83
imp 171 178
imp 179 83
= 7 17
imp 181 83
all 182
imp 183 83
imp 145 184
all 185
all 186
imp 157 83
imp 188 149
all 189
all 190
* 5 5
s 192
+ 193 1
* 6 6
= 194 195
imp 196 83
all 197
imp 198 83
all 199
+ 192 1
= 201 192
imp 202 83
all 203
imp 204 83
imp 199 83
imp 205 206
imp 207 83
all 208
= 201 17
imp 210 83
all 211
imp 212 83
= 122 195
imp 214 83
all 215
imp 216 83
imp 217 83
imp 213 218
imp 219 83
s 106
= 201 221
imp 222 83
all 223
imp 224 83
s 221
+ 226 1
= 227 195
imp 228 83
all 229
imp 230 83
imp 231 83
imp 225 232
imp 233 83
imp 234 83
all 235
imp 236 83
imp 220 237
all 238
all 239
imp 220 83
all 241
imp 242 83
all 243
= 194 17
imp 245 83
all 246
imp 247 83
= 172 17
imp 249 83
all 250
imp 251 83
* 1 1
* 106 192
= 253 254
imp 255 83
imp 252 256
all 257
all 258
imp 217 259
imp 248 260
all 261
all 262
imp 263 263
v n4
= 201 265
imp 266 83
all 267
imp 268 83
s 265
+ 270 1
= 271 195
imp 272 83
all 273
imp 274 83
imp 275 83
imp 269 276
imp 277 83
imp 278 83
all 279
hyp
spec 243 17 281
* 17 17
= 283 254
imp 284 83
= 194 265
imp 286 83
all 287
imp 288 83
= 172 106
imp 290 83
all 291
imp 292 83
* 265 283
= 253 294
imp 295 83
imp 293 296
v n5
* 298 192
= 253 299
imp 300 83
imp 252 301
all 302
= 194 298
imp 304 83
all 305
imp 306 83
s 298
+ 308 1
= 309 195
imp 310 83
all 311
imp 312 83
v n6
* 314 192
= 253 315
imp 316 83
imp 252 317
all 318
all 319
imp 313 320
imp 307 321
mp 263 281 281
spec 262 106 323
spec 322 1 324
mp 289 325 281
mp 275 326 281
spec 303 5 327
spec 297 17 328
mp 252 329 281
intro 330
= 253 106
imp 332 83
+ 283 1
= 334 5
imp 335 83
all 336
imp 337 83
= 192 1
imp 339 83
s 283
+ 341 1
= 342 5
imp 343 83
all 344
imp 345 83
imp 340 346
imp 338 347
spec 160 253 281
spec 348 106 349
mp 269 350 281
= 106 253
= 265 253
imp 353 83
spec 354 1 281
= 1 192
refl 253
law 357
subst 356 253 106 281 358
mp 352 355 359
intro 360
mp 333 351 361
mp 289 331 362
intro 363
mp 275 281 281
intro 365
intro 366
mp 277 281 367
intro 368
dne 369
mp 275 364 370
intro 371
mp 269 281 281
intro 373
intro 374
mp 277 281 375
intro 376
dne 377
mp 269 372 378
intro 379
mp 278 380 281
mp 285 281 381
intro 382
gen 383
mp 280 282 384
intro 385
dne 386
intro 387
intro 388
gen 389
gen 390
gen 391
intro 392
intro 393
intro 281
mp 264 394 395
intro 396
= 201 121
imp 398 83
all 399
imp 400 83
s 121
+ 402 1
= 403 195
imp 404 83
all 405
imp 406 83
imp 407 83
imp 401 408
imp 409 83
imp 410 83
all 411
imp 412 83
imp 243 413
all 414
= 201 0
imp 416 83
all 417
imp 418 83
= 172 195
imp 420 83
all 421
imp 422 83
imp 423 83
imp 419 424
imp 425 83
imp 426 83
all 427
imp 428 83
ind 243
spec 427 0 281
mp 180 431 281
intro 432
mp 429 430 433
= 201 106
imp 435 83
all 436
imp 437 83
+ 221 1
= 439 195
imp 440 83
all 441
imp 442 83
imp 443 83
imp 438 444
imp 445 83
= 201 270
imp 447 83
all 448
imp 449 83
s 270
+ 451 1
= 452 195
imp 453 83
all 454
imp 455 83
imp 456 83
imp 450 457
imp 458 83
imp 459 83
all 460
imp 461 83
imp 446 462
spec 239 5 281
spec 463 1 464
mp 220 465 281
mp 237 281 466
intro 467
gen 468
mp 242 281 469
intro 470
dne 471
intro 472
gen 473
mp 415 434 474
mp 244 397 475
intro 476
+ 195 1
= 478 121
imp 479 83
all 480
imp 481 83
s 6
* 483 483
= 403 484
imp 485 83
all 486
imp 487 83
imp 488 83
imp 482 489
imp 490 83
spec 235 138 281
* 121 121
+ 493 1
= 494 5
imp 495 83
all 496
imp 497 83
* 402 402
= 7 499
imp 500 83
all 501
imp 502 83
imp 503 83
imp 498 504
imp 505 83
* 138 138
= 8 493
imp 508 83
all 509
imp 510 83
= 195 1
imp 511 512
imp 498 513
spec 164 507 281
spec 514 6 515
= 227 5
imp 517 83
all 518
imp 519 83
imp 520 83
= 8 221
imp 522 83
all 523
imp 524 83
imp 521 525
spec 190 6 281
spec 526 507 527
mp 408 528 281
mp 482 516 529
mp 217 281 281
intro 531
intro 532
mp 219 281 533
intro 534
dne 535
mp 217 530 536
spec 208 138 281
subst 506 507 6 537 538
mp 491 492 539
intro 540
mp 237 281 541
intro 542
spec 235 1 281
= 25 121
imp 545 83
all 546
imp 547 83
= 334 106
imp 549 83
all 550
imp 551 83
imp 115 338
imp 552 553
* 106 106
+ 555 1
= 556 17
imp 557 83
all 558
imp 559 83
= 556 5
imp 561 83
all 562
imp 563 83
imp 102 564
imp 560 565
all 566
spec 119 253 281
spec 567 5 568
spec 554 6 569
mp 213 281 281
intro 571
intro 572
mp 219 281 573
intro 574
dne 575
mp 213 570 576
spec 96 5 281
mp 548 577 578
mp 401 281 579
mp 407 580 281
intro 581
mp 410 544 582
intro 583
mp 237 281 584
intro 585
mp 408 543 586
intro 587
dne 588
intro 589
gen 590
gen 591
mp 240 477 592
intro 593
spec 86 253 281
mp 205 281 595
spec 199 1 281
mp 199 596 597
intro 598
gen 599
mp 209 594 600
intro 601
s 253
+ 1 1
+ 603 604
= 605 507
spec 197 604 281
+ 5 5
+ 193 608
= 609 1
+ 1 253
+ 1 611
+ 51 612
= 1 195
* 172 172
+ 51 5
* 616 616
= 617 1
+ 172 611
+ 616 1
+ 51 8
= 620 621
all 622
spec 23 51 281
spec 623 1 624
spec 622 611 625
* 51 172
* 1 172
+ 627 628
* 51 616
* 5 616
+ 630 631
= 632 1
+ 172 628
+ 616 631
= 635 620
= 631 1
+ 52 253
* 5 51
+ 639 192
+ 1 192
= 640 641
spec 53 1 281
refl 638
law 644
subst 642 52 1 643 645
* 5 172
+ 639 59
= 647 648
spec 74 1 281
spec 73 51 650
spec 649 1 651
subst 637 638 611 646 652
refl 634
law 654
subst 636 628 611 653 655
+ 1 631
= 632 657
= 630 1
+ 173 55
* 51 5
+ 173 661
= 662 1
+ 51 55
+ 51 661
= 665 172
spec 56 1 281
refl 664
law 668
subst 666 55 1 667 669
+ 1 661
= 662 671
spec 56 51 281
refl 660
law 674
subst 672 173 51 673 675
subst 663 664 172 670 676
= 627 660
* 51 8
+ 661 55
= 679 680
all 681
spec 74 51 281
spec 682 51 683
spec 678 1 684
subst 659 660 172 677 685
refl 629
law 687
subst 658 627 172 686 688
subst 633 634 619 656 689
* 616 1
+ 55 59
= 691 692
all 693
spec 80 51 281
spec 694 1 695
spec 693 172 696
subst 618 629 619 690 697
subst 618 619 613 626 698
* 172 138
* 616 6
= 701 691
= 6 1
+ 1 51
spec 15 1 281
spec 14 51 705
+ 5 51
= 1 707
= 707 1
+ 1 0
s 710
+ 5 0
s 712
= 713 138
add0 1
law 715
refl 711
law 717
subst 714 710 1 716 718
addS 1 0
law 720
subst 709 711 138 719 721
refl 704
law 723
subst 708 704 138 722 724
subst 703 704 172 706 725
refl 700
law 727
subst 702 138 172 726 728
* 1 6
= 195 730
refl 507
law 732
subst 731 138 172 726 733
subst 512 700 615 729 734
subst 512 615 613 699 735
subst 614 507 613 736 733
+ 51 253
+ 738 604
+ 51 192
+ 740 608
= 741 1
+ 253 604
+ 51 743
+ 192 608
+ 51 745
= 746 172
= 745 1
+ 253 1
+ 1 749
+ 192 5
+ 5 751
= 752 8
= 201 641
spec 15 253 281
spec 754 1 755
refl 750
law 757
subst 753 749 611 756 758
+ 192 8
+ 5 201
= 760 761
+ 283 8
+ 5 334
= 763 764
all 765
spec 34 253 281
spec 766 1 767
spec 762 1 768
subst 748 750 612 759 769
refl 744
law 771
subst 747 743 612 770 772
+ 740 1
+ 51 201
= 774 775
spec 623 253 624
spec 776 604 777
subst 742 744 613 773 778
+ 1 608
= 609 780
= 193 1
+ 253 51
spec 754 51 755
+ 192 51
= 1 785
= 785 1
+ 253 0
s 788
+ 192 0
s 790
= 791 138
add0 253
law 793
refl 789
law 795
subst 792 788 253 794 796
addS 253 0
law 798
subst 787 789 603 797 799
refl 783
law 801
subst 786 783 603 800 802
subst 782 783 738 784 803
refl 605
law 805
subst 781 603 738 804 806
subst 610 739 613 779 807
subst 610 613 507 737 808
mp 606 607 809
intro 810
gen 811
mp 200 602 812
intro 813
imp 149 83
spec 186 1 281
spec 185 5 816
mp 815 817 281
mp 157 281 818
intro 819
dne 820
intro 821
gen 822
gen 823
mp 191 814 824
intro 825
= 1 5
imp 827 83
spec 160 1 281
spec 159 5 829
imp 115 83
= 8 106
imp 832 83
all 833
imp 834 83
imp 831 835
spec 151 5 281
spec 836 1 837
mp 145 838 281
mp 149 830 839
= 17 1
imp 841 115
spec 104 5 281
spec 842 1 843
refl 1
law 845
subst 827 1 5 281 846
mp 98 844 847
mp 102 281 848
intro 849
mp 828 840 850
intro 851
gen 852
gen 853
mp 187 826 854
intro 855
+ 166 0
= 857 0
spec 169 0 281
= 857 1
+ 0 0
add0 0
law 862
= 857 710
mul0 0
law 865
refl 857
law 867
subst 864 166 0 866 868
subst 860 861 0 863 869
mp 858 859 870
intro 871
mp 171 281 872
+ 51 0
= 874 173
spec 175 0 281
= 874 1
= 1 173
refl 173
law 879
subst 878 173 51 673 880
add0 51
law 882
subst 877 51 173 881 883
mp 875 876 884
intro 885
mp 177 873 886
intro 887
mp 180 856 888
intro 889
= 122 17
imp 891 83
all 892
imp 893 83
spec 134 5 281
= 439 17
imp 896 83
all 897
imp 898 83
= 439 5
imp 900 83
all 901
imp 902 83
imp 102 903
imp 899 904
= 271 17
imp 906 83
all 907
imp 908 83
= 271 5
imp 910 83
all 911
imp 912 83
imp 102 913
imp 909 914
all 915
spec 119 6 281
spec 916 1 917
spec 905 5 918
imp 841 83
imp 920 903
imp 115 921
spec 160 5 281
spec 922 1 923
mp 102 924 281
mp 153 925 281
mp 157 919 926
mp 149 927 281
mp 894 895 928
intro 929
dne 930
intro 931
intro 932
gen 933
gen 934
mp 165 890 935
intro 936
spec 143 1 281
mp 137 938 281
= 271 106
imp 940 83
all 941
imp 942 83
spec 941 1 281
+ 270 5
= 945 1
+ 106 5
= 1 106
+ 265 17
= 1 949
refl 947
law 951
subst 950 947 17 281 952
refl 17
law 954
subst 948 17 947 953 955
+ 265 1
= 945 957
= 1 17
refl 5
law 960
subst 959 5 138 281 961
+ 1 106
+ 51 963
+ 106 138
+ 265 6
= 1 966
= 966 1
+ 106 172
+ 265 616
= 970 1
+ 51 107
+ 265 5
+ 51 973
= 974 172
+ 1 265
= 957 976
spec 15 106 281
spec 977 1 978
refl 972
law 980
subst 975 107 963 979 981
+ 265 172
+ 51 957
= 983 984
+ 298 8
+ 298 1
+ 5 987
= 986 988
all 989
spec 34 106 281
spec 990 51 991
spec 985 1 992
subst 971 972 964 982 993
= 966 957
refl 965
law 996
subst 995 138 172 726 997
subst 968 969 964 994 998
subst 967 965 964 999 997
+ 51 106
+ 1001 1
+ 51 265
+ 1003 5
= 1004 1
+ 1003 1
= 1006 984
spec 623 106 624
spec 1007 1 1008
subst 1005 972 964 982 1009
= 945 13
= 270 1
+ 106 51
spec 977 51 978
+ 265 51
= 1 1015
= 1015 1
+ 106 0
s 1018
+ 265 0
s 1020
= 1021 138
add0 106
law 1023
refl 1019
law 1025
subst 1022 1018 106 1024 1026
addS 106 0
law 1028
subst 1017 1019 221 1027 1029
refl 1013
law 1031
subst 1016 1013 221 1030 1032
subst 1012 1013 1001 1014 1033
refl 439
law 1035
subst 1011 221 1001 1034 1036
subst 946 1002 964 1010 1037
subst 946 964 965 1000 1038
subst 958 138 5 962 1039
subst 946 947 17 956 1040
mp 896 944 1041
intro 1042
mp 943 281 1043
intro 1044
gen 1045
mp 141 939 1046
intro 1047
dne 1048
mp 899 281 1049
intro 1050
= 106 1
= 106 107
subst 827 1 0 281 846
= 1 1018
+ 17 0
add0 17
law 1057
refl 1056
law 1059
subst 1055 1056 17 1058 1060
subst 1053 0 1 1054 1061
subst 1052 25 5 281 1062
mp 37 281 1063
intro 1064
dne 1065
mp 899 281 1066
intro 1067
mp 137 1051 1068
intro 1069
dne 1070
mp 899 281 1071
intro 1072
gen 1073
mp 101 281 1074
intro 1075
dne 1076
intro 1077
intro 1078
gen 1079
gen 1080
mp 161 937 1081
intro 1082
= 8 121
imp 1084 83
all 1085
imp 1086 83
imp 188 1087
all 1088
imp 151 1089
all 1090
imp 91 83
= 8 0
imp 1093 83
all 1094
imp 1095 83
imp 1092 1096
all 1097
ind 151
spec 91 1 281
mp 91 281 1100
intro 1101
dne 1102
intro 1103
gen 1104
mp 1098 1099 1105
= 25 221
imp 1107 83
all 1108
imp 1109 83
= 8 270
imp 1111 83
all 1112
imp 1113 83
spec 128 1 281
spec 127 17 1115
= 957 5
imp 1117 83
all 1118
imp 1119 83
imp 1120 83
= 8 265
imp 1122 83
all 1123
imp 1124 83
imp 1121 1125
spec 1126 1 281
= 271 6
imp 1128 83
all 1129
imp 1130 83
imp 1120 1131
spec 128 17 281
spec 1132 1 1133
mp 115 1134 281
subst 913 138 5 962 1135
mp 899 281 1136
intro 1137
mp 831 1127 1138
mp 835 1116 1139
subst 1114 138 5 962 1140
mp 1110 281 1141
intro 1142
gen 1143
mp 141 939 1144
intro 1145
dne 1146
mp 1087 281 1147
intro 1148
spec 91 6 281
subst 525 0 1 1054 1150
mp 1087 281 1151
intro 1152
mp 137 1149 1153
intro 1154
dne 1155
intro 1156
gen 1157
intro 1158
gen 1159
mp 1091 1106 1160
mp 152 1083 1161
intro 1162
= 138 0
imp 1164 83
= 6 138
imp 1166 83
all 1167
imp 1168 83
imp 1165 1169
imp 143 1170
all 1171
= 0 0
imp 1173 83
= 0 138
imp 1175 83
all 1176
imp 1177 83
imp 1174 1178
ind 143
refl 0
law 1181
mp 1173 281 1182
intro 1183
dne 1184
intro 1185
mp 1179 1180 1186
= 138 138
spec 1167 1 281
refl 138
law 1190
mp 1188 1189 1191
intro 1192
intro 1193
intro 1194
gen 1195
mp 1172 1187 1196
mp 144 1163 1197
intro 1198
nz 1
law 1200
+ 5 138
= 1202 712
+ 1 6
= 1204 710
= 6 0
imp 1205 1206
+ 1 121
= 1208 13
= 121 5
imp 1209 1210
all 1211
spec 46 138 281
spec 1212 0 1213
spec 1207 5 1214
+ 17 6
= 1216 1
+ 121 5
= 1218 1
= 1 1056
add0 5
law 1221
refl 712
law 1223
subst 1220 712 5 1222 1224
subst 1219 5 712 1225 281
+ 51 13
= 1 1218
+ 51 17
+ 1229 5
= 1230 1
+ 51 18
= 1232 172
= 25 42
spec 15 5 281
spec 1234 1 1235
refl 621
law 1237
subst 1233 8 13 1236 1238
+ 1229 1
+ 51 25
= 1240 1241
spec 623 5 624
spec 1242 1 1243
subst 1231 621 1227 1239 1244
= 1218 13
= 121 1
spec 1234 51 1235
+ 17 51
= 1 1249
= 1249 1
s 1056
= 1252 138
refl 713
law 1254
subst 1253 712 5 1222 1255
addS 5 0
law 1257
subst 1251 713 6 1256 1258
refl 707
law 1260
subst 1250 707 6 1259 1261
subst 1247 707 616 1248 1262
refl 7
law 1264
subst 1246 6 616 1263 1265
subst 1219 620 1227 1245 1266
subst 1228 7 1227 1267 1265
+ 5 172
+ 17 616
= 1270 1
+ 17 172
= 1272 1241
+ 106 8
+ 5 107
= 1274 1275
all 1276
spec 34 5 281
spec 1277 51 1278
spec 1273 1 1279
subst 1271 621 1227 1239 1280
= 1216 25
refl 1202
law 1283
subst 1282 138 172 726 1284
subst 1217 1269 1227 1281 1285
subst 1217 1227 7 1268 1286
subst 1217 7 712 1226 1287
mp 1203 1215 1288
mp 1164 1201 1289
mp 83 281 1290
intro 1291
gen 1292
mp 132 281 1293
intro 1294
dne 1295
intro 1296
gen 1297
mp 135 1199 1298
intro 1299
= 439 121
imp 1301 83
all 1302
imp 1303 83
spec 1302 1 281
+ 221 5
= 1306 138
= 1 947
refl 25
law 1309
subst 1308 25 5 281 1310
subst 959 5 25 1311 961
= 1306 1
+ 51 42
s 25
s 947
= 1 1316
= 1316 1
+ 42 51
+ 5 106
+ 1320 51
= 1321 1
+ 1 1229
= 1269 621
spec 34 1 281
spec 33 51 1325
spec 1324 17 1326
+ 1 1249
+ 5 1013
= 1329 8
= 107 963
spec 15 17 281
spec 1331 51 1332
refl 1328
law 1334
subst 1330 1249 1229 1333 1335
+ 1320 1
= 1337 1275
spec 23 1 281
spec 22 17 1339
spec 1338 51 1340
subst 1322 1328 1323 1336 1341
subst 1322 1323 1314 1327 1342
s 42
= 1 1321
+ 42 0
s 1346
+ 1320 0
s 1348
= 1349 138
add0 42
law 1351
refl 1347
law 1353
subst 1350 1346 42 1352 1354
addS 42 0
law 1356
subst 1322 1347 1344 1355 1357
refl 1319
law 1359
subst 1345 1319 1344 1358 1360
= 1316 138
spec 1331 1 1332
refl 1315
law 1364
subst 1362 25 42 1363 1365
subst 1318 1344 1319 1361 1366
subst 1318 1319 1314 1343 1367
subst 1317 1315 1314 1368 1365
+ 1001 5
= 1370 1
+ 51 947
= 1372 172
refl 1241
law 1374
subst 1373 25 42 1363 1375
= 1002 972
spec 623 17 624
spec 1377 1 1378
subst 1371 1241 1314 1376 1379
= 1306 13
= 221 1
= 1 1013
= 1013 1
= 1019 138
refl 1252
law 1386
subst 1385 1056 17 1058 1387
addS 17 0
law 1389
subst 1384 1252 121 1388 1390
refl 1249
law 1392
subst 1383 1249 121 1391 1393
subst 1382 1249 1229 1333 1394
refl 122
law 1396
subst 1381 121 1229 1395 1397
subst 1313 1240 1314 1380 1398
subst 1313 1314 1315 1369 1399
subst 1307 25 5 1312 1400
mp 123 1305 1401
intro 1402
mp 1304 281 1403
intro 1404
gen 1405
mp 101 281 1406
intro 1407
dne 1408
intro 1409
gen 1410
gen 1411
mp 129 1300 1412
intro 1413
= 957 17
imp 1415 83
all 1416
imp 1417 83
= 987 106
imp 1419 83
all 1420
imp 1421 83
+ 265 8
= 1423 17
spec 1420 8 281
+ 298 18
= 1426 1
= 1 973
refl 107
law 1429
subst 1428 107 17 281 1430
subst 948 17 107 1431 955
= 1426 13
= 1 265
+ 298 17
= 1 1435
refl 973
law 1437
subst 1436 973 106 281 1438
refl 106
law 1440
subst 1434 106 973 1439 1441
+ 5 265
+ 1 1443
+ 973 1
+ 1435 5
= 1 1446
= 1446 1
+ 1443 1
+ 17 298
+ 1450 5
= 1451 1
+ 5 976
spec 1277 1 1278
spec 32 265 1454
+ 5 957
+ 298 5
+ 17 1457
= 1458 25
+ 1 298
= 987 1460
spec 15 265 281
spec 1461 1 1462
refl 1456
law 1464
subst 1459 957 976 1463 1465
+ 1450 1
+ 17 987
= 1467 1468
+ 947 1
= 1470 1274
all 1471
spec 23 5 281
spec 1472 265 1473
spec 1469 1 1474
subst 1452 1456 1453 1466 1475
subst 1452 1453 1444 1455 1476
= 1446 13
spec 1461 5 1462
refl 1445
law 1480
subst 1478 973 1443 1479 1481
subst 1448 1449 1444 1477 1482
subst 1447 1445 1444 1483 1481
+ 265 13
+ 5 17
+ 298 1486
= 1487 1
+ 1 973
+ 5 1435
= 1490 8
refl 1489
law 1492
subst 1491 973 1443 1479 1493
+ 314 8
+ 314 1
+ 5 1496
= 1495 1497
all 1498
spec 34 265 281
spec 1499 1 1500
spec 989 5 1501
subst 1488 1489 1444 1494 1502
= 1426 987
refl 1423
law 1505
subst 1504 8 13 1236 1506
subst 1427 1485 1444 1503 1507
subst 1427 1444 1445 1484 1508
subst 1433 973 106 1442 1509
subst 1427 107 17 1432 1510
mp 1424 1425 1511
intro 1512
mp 1422 281 1513
intro 1514
gen 1515
mp 110 281 1516
intro 1517
dne 1518
mp 1418 281 1519
intro 1520
gen 1521
mp 110 281 1522
intro 1523
dne 1524
intro 1525
intro 1526
gen 1527
gen 1528
gen 1529
mp 120 1414 1530
intro 1531
= 712 1
spec 100 0 281
= 1056 1
subst 1535 5 1 281 1222
mp 1533 1534 1536
intro 1537
intro 1538
gen 1539
gen 1540
mp 105 1532 1541
intro 1542
= 704 138
spec 94 51 281
= 1 6
subst 1546 138 172 726 1191
subst 709 172 138 1547 706
mp 1544 1545 1548
intro 1549
gen 1550
mp 97 1543 1551
intro 1552
spec 89 1 281
spec 3 1 281
mp 3 1554 1555
intro 1556
gen 1557
mp 92 1553 1558
intro 1559
= 710 1
spec 84 0 281
mp 1561 1562 716
intro 1563
gen 1564
mp 87 1560 1565
intro 1566
+ 106 17
* 1568 5
= 1569 1
* 1 18
* 5 1568
= 1572 1
* 1 17
+ 1574 64
* 5 106
* 5 17
+ 1576 1577
= 1578 1
+ 70 64
* 106 5
+ 1581 1577
+ 1581 1
= 1582 1583
spec 66 1 281
spec 65 5 1585
refl 1580
law 1587
subst 1584 64 59 1586 1588
+ 1 1577
= 1578 1590
spec 65 17 1585
refl 1575
law 1593
subst 1591 1574 70 1592 1594
subst 1579 1580 77 1589 1595
* 5 107
+ 1576 59
= 1597 1598
spec 73 17 650
spec 1599 5 1600
subst 1573 1575 77 1596 1601
* 1568 1
* 1 1568
= 1603 1604
spec 66 18 281
spec 1605 1 1606
subst 1570 1571 77 1602 1607
gen 1608
gen 1609
gen 1610
mp 81 1567 1611
intro 1612
* 17 1202
* 17 138
+ 69 1615
= 1614 1616
imp 72 1617
all 1618
* 5 710
* 5 0
+ 59 1621
= 1620 1622
ind 72
* 17 712
= 1625 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1629 1630
* 17 0
= 1 1632
mul0 5
law 1634
refl 1621
law 1636
subst 1633 1621 0 1635 1637
refl 1628
law 1639
subst 1631 0 1621 1638 1640
= 1 1629
add0 59
law 1643
subst 1642 1628 59 1644 1640
subst 1627 1628 1622 1641 1645
= 1625 70
refl 1620
law 1648
subst 1647 710 1 716 1649
subst 1626 59 1622 1646 1650
mp 1623 1624 1651
* 106 1216
= 1653 1
* 17 9
s 18
* 106 1656
= 1657 1
+ 68 17
* 106 18
+ 1660 106
= 1661 1
+ 71 17
* 106 17
+ 1664 1581
+ 1665 106
= 1666 1
+ 70 17
+ 69 1668
+ 1581 106
+ 1664 1670
+ 1664 1
= 1671 1672
* 106 6
= 1 1674
mulS 17 1
law 1676
refl 1615
law 1678
subst 1675 1615 1668 1677 1679
refl 1669
law 1681
subst 1673 1668 1615 1680 1682
+ 1665 1
+ 1664 1583
= 1684 1685
* 265 106
+ 1687 5
+ 1688 1
+ 1687 8
= 1689 1690
all 1691
spec 23 69 281
spec 1692 70 1693
spec 1686 17 1694
subst 1667 1669 1616 1683 1695
= 1661 963
refl 1659
law 1698
subst 1697 68 71 281 1699
subst 1662 1663 1616 1696 1700
mulS 17 8
law 1702
subst 1658 1659 1616 1701 1703
* 106 1
= 1653 1705
addS 5 1
law 1707
refl 1614
law 1709
subst 1706 1202 9 1708 1710
subst 1654 1655 1616 1704 1711
intro 1712
gen 1713
mp 1619 1652 1714
gen 1715
gen 1716
mp 75 1613 1717
intro 1718
* 5 138
* 138 5
= 1720 1721
imp 65 1722
all 1723
* 1 0
= 1725 48
ind 65
= 1621 1
* 0 5
= 1 1729
spec 49 1 281
refl 48
law 1732
subst 1730 48 0 1731 1733
mul0 1
law 1735
subst 1728 0 48 1734 1736
mp 1726 1727 1737
* 17 6
= 1739 1
+ 59 5
+ 69 17
= 1742 1
+ 64 5
* 6 17
= 1 1745
spec 62 1 281
spec 61 5 1747
refl 1721
law 1749
subst 1746 1721 1744 1748 1750
= 1742 42
refl 1741
law 1753
subst 1752 59 64 281 1754
subst 1743 1744 1721 1751 1755
mulS 5 1
law 1757
subst 1740 1741 1721 1756 1758
intro 1759
gen 1760
mp 1724 1738 1761
gen 1762
mp 67 1719 1763
intro 1764
* 6 138
+ 1720 138
= 1766 1767
imp 61 1768
all 1769
* 138 0
+ 1725 0
= 1771 1772
ind 61
* 6 0
= 1775 1
= 0 1
+ 1621 0
= 1 1778
add0 1725
law 1780
refl 1772
law 1782
subst 1779 1772 1725 1781 1783
= 1 1621
refl 1725
law 1786
subst 1785 1725 0 1736 1787
subst 1777 1725 1772 1784 1788
mul0 138
law 1790
subst 1776 0 1772 1789 1791
mp 1773 1774 1792
* 121 6
= 1794 1
+ 58 6
* 121 5
+ 1797 121
= 1798 1
+ 60 6
+ 69 5
+ 1801 121
= 1802 1
+ 60 5
s 1804
+ 1801 17
s 1806
= 1807 1
+ 1741 1
s 1809
+ 1742 5
s 1811
= 1812 1
+ 1741 138
+ 1742 6
= 1815 1204
= 1 1739
refl 1720
law 1818
subst 1817 1720 1741 1758 1819
refl 1814
law 1821
subst 1816 1741 1720 1820 1822
= 1 1815
addS 1741 1
law 1825
subst 1824 1814 1810 1826 1822
subst 1813 1814 1767 1823 1827
= 1807 138
+ 1801 1
+ 1630 5
= 1830 1831
+ 1664 5
+ 1833 1
+ 1672 5
= 1834 1835
all 1836
spec 29 59 281
spec 1837 1 1838
spec 1832 5 1839
refl 1805
law 1841
subst 1829 1804 1809 1840 1842
subst 1808 1810 1767 1828 1843
addS 60 5
law 1845
subst 1803 1805 1767 1844 1846
= 1798 1208
refl 1796
law 1849
subst 1848 58 60 281 1850
subst 1799 1800 1767 1847 1851
mulS 6 1
law 1853
subst 1795 1796 1767 1852 1854
intro 1855
gen 1856
mp 1770 1793 1857
gen 1858
mp 63 1765 1859
intro 1860
* 51 138
= 1862 138
imp 56 1863
all 1864
* 51 0
= 1866 0
ind 56
mul0 51
law 1869
mp 1867 1868 1870
* 51 6
= 1872 1
+ 55 51
+ 661 51
= 1875 1
+ 55 0
s 1877
+ 661 0
s 1879
= 1880 1
s 55
s 661
= 1883 138
refl 1882
law 1885
subst 1884 55 1 281 1886
= 1880 138
add0 55
law 1889
refl 1878
law 1891
subst 1888 1877 55 1890 1892
subst 1881 1882 138 1887 1893
addS 55 0
law 1895
subst 1876 1878 138 1894 1896
mulS 51 1
law 1898
subst 1873 1874 138 1897 1899
intro 1900
gen 1901
mp 1865 1871 1902
mp 57 1861 1903
intro 1904
= 639 1
+ 1725 1
+ 1621 5
= 1908 1
= 1908 13
refl 1907
law 1911
subst 1910 1725 0 1736 1912
subst 1909 2 1 1555 1913
mulS 1 0
law 1915
subst 1906 1907 1 1914 1916
gen 1917
mp 54 1905 1918
intro 1919
* 0 138
= 1921 0
imp 49 1922
all 1923
= 166 0
ind 49
mp 1925 1926 866
* 0 6
= 1928 1
+ 48 0
+ 1729 0
= 1931 1
add0 48
law 1933
subst 1932 48 0 281 1934
mulS 0 1
law 1936
subst 1929 1930 0 1935 1937
intro 1938
gen 1939
mp 1924 1927 1940
mp 50 1920 1941
intro 1942
= 107 25
= 106 17
imp 1944 1945
= 957 8
= 265 5
imp 1947 1948
all 1949
spec 40 17 281
spec 1950 5 1951
spec 1946 1 1952
= 947 1
= 1320 1
spec 14 5 705
subst 1955 13 8 1956 281
subst 1954 42 8 1957 1363
mp 36 1953 1958
intro 1959
gen 1960
gen 1961
gen 1962
mp 47 1943 1963
intro 1964
+ 17 138
= 1966 1202
imp 1967 37
imp 38 1968
all 1969
= 712 710
imp 1971 98
ind 38
subst 1535 710 1 716 281
subst 841 712 1 1974 1225
intro 1975
mp 1972 1973 1976
= 1315 9
inj 25 8
law 1979
+ 106 6
= 1981 1
subst 1982 1202 9 1708 281
= 1 1981
addS 17 1
law 1985
refl 1966
law 1987
subst 1984 1966 1315 1986 1988
subst 1318 1966 9 1983 1989
mp 1978 1980 1990
mp 36 281 1991
intro 1992
intro 1993
gen 1994
mp 1970 1977 1995
gen 1996
gen 1997
mp 41 1965 1998
intro 1999
+ 106 18
= 2001 1
+ 1568 5
= 2003 1
+ 1486 1
+ 17 106
+ 2006 1
+ 17 107
= 2007 2008
spec 1472 17 1473
spec 2009 1 2010
= 2003 13
spec 1331 5 1332
refl 19
law 2014
subst 2012 18 1486 2013 2015
subst 2004 2005 31 2011 2016
= 1 2003
+ 1568 1
+ 106 25
= 2019 2020
= 1445 1423
all 2022
spec 23 17 281
spec 2023 5 2024
spec 2021 1 2025
subst 2018 19 20 2026 2015
subst 2002 19 31 2017 2027
gen 2028
gen 2029
gen 2030
mp 35 2000 2031
intro 2032
+ 17 13
+ 947 17
= 1 2035
spec 2023 1 2024
spec 1471 5 2037
refl 26
law 2039
subst 2036 26 2034 2038 2040
= 2001 107
refl 20
law 2043
subst 2042 8 13 1236 2044
subst 2002 2034 26 2041 2045
subst 2004 20 26 2046 2026
gen 2047
gen 2048
gen 2049
mp 30 2033 2050
intro 2051
+ 18 138
+ 17 1202
= 2053 2054
imp 21 2055
all 2056
+ 8 0
+ 5 710
= 2058 2059
ind 21
+ 18 0
= 2062 1
= 18 25
= 1 712
refl 710
law 2066
subst 2065 710 1 716 2067
refl 8
law 2069
subst 2064 1 710 2068 2070
add0 8
law 2072
subst 2063 8 2059 2071 2073
mp 2060 2061 2074
+ 1568 6
= 2076 1
s 19
s 2003
= 2079 1
s 20
s 2001
= 2082 1
+ 17 9
+ 106 1656
= 2085 107
= 1 1216
subst 2087 1202 9 1708 1284
refl 2084
law 2089
subst 2086 9 1202 2088 2090
= 1 2085
addS 17 8
law 2093
subst 2092 2084 2081 2094 2090
subst 2083 2084 2054 2091 2095
= 2079 138
refl 2078
law 2098
subst 2097 19 20 281 2099
subst 2080 2081 2054 2096 2100
addS 18 1
law 2102
subst 2077 2078 2054 2101 2103
intro 2104
gen 2105
mp 2057 2075 2106
gen 2107
gen 2108
mp 24 2052 2109
intro 2110
+ 138 5
= 1202 2112
imp 14 2113
all 2114
= 710 2
ind 14
+ 0 5
= 1 2118
refl 2
law 2120
subst 2119 2 1 1555 2121
subst 1533 1 2 2122 716
mp 2116 2117 2123
= 1656 1
s 13
+ 6 17
= 1 2127
spec 11 1 281
spec 10 5 2129
refl 2112
law 2131
subst 2128 2112 2126 2130 2132
= 1656 138
refl 9
law 2135
subst 2134 8 13 281 2136
subst 2125 2126 2112 2133 2137
subst 1217 9 2112 2138 1708
intro 2139
gen 2140
mp 2115 2124 2141
gen 2142
mp 16 2111 2143
intro 2144
+ 6 138
s 1202
= 2146 2147
imp 10 2148
all 2149
+ 138 0
= 2151 711
ind 10
+ 6 0
= 2154 1
subst 1166 1 710 2068 1191
add0 138
law 2157
subst 2155 138 711 2156 2158
mp 2152 2153 2159
+ 121 6
= 2161 1
s 7
s 1218
= 2164 1
s 9
s 1656
= 2167 138
refl 2166
law 2169
subst 2168 9 1202 2088 2170
= 2164 138
refl 2163
law 2173
subst 2172 7 9 281 2174
subst 2165 2166 2147 2171 2175
addS 6 1
law 2177
subst 2162 2163 2147 2176 2178
intro 2179
gen 2180
mp 2150 2160 2181
gen 2182
mp 12 2145 2183
intro 2184
+ 0 138
= 2186 138
imp 3 2187
all 2188
= 861 0
ind 3
mp 2190 2191 863
+ 0 6
= 2193 1
s 2
s 2118
= 2196 138
refl 2195
law 2198
subst 2197 2 1 281 2199
addS 0 1
law 2201
subst 2194 2195 138 2200 2202
intro 2203
gen 2204
mp 2189 2192 2205
mp 4 2185 2206"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n1 * n1)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((n3 * n3) = (n0 * (n2 * n2))) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = (n0 * (n2 * n2))) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n1 * n1)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1)))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((n3 * n3) = (n0 * (n2 * n2))) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((n0 = (n3 * n3)) → False)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (((n1 * n1) = (n0 * (n2 * n2))) → False))))))) :=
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
