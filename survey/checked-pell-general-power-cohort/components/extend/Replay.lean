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
  peanis_table% "v n6
s 0
v n0
+ 1 2
z
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n5
s 24
+ 25 2
v n3
s 27
* 28 6
s 29
= 26 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 24
= 14 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
+ 28 2
= 44 0
imp 45 10
all 46
imp 47 10
s 14
+ 49 2
v n4
* 28 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
* 2 53
+ 58 14
= 24 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 57 64
imp 65 10
s 6
+ 67 2
s 28
* 69 51
s 70
= 68 71
imp 72 10
all 73
imp 74 10
* 2 71
+ 76 6
= 24 77
imp 78 10
all 79
imp 80 10
imp 81 10
imp 75 82
imp 83 10
v n9
v n7
+ 86 0
* 87 87
+ 88 86
+ 24 51
* 90 90
+ 91 24
+ 89 92
* 93 93
+ 94 89
= 85 95
v n8
+ 27 14
* 98 98
+ 99 27
+ 6 2
* 101 101
+ 102 6
+ 100 103
* 104 104
+ 105 100
= 97 106
* 27 14
= 108 4
v n20
* 86 110
v n19
* 0 112
+ 111 113
v n22
v n18
* 24 116
v n17
* 51 118
+ 117 119
* 115 120
v n21
* 51 116
* 24 118
+ 123 124
* 122 125
+ 121 126
+ 114 127
+ 128 14
* 0 110
* 86 112
+ 130 131
* 122 120
* 115 125
+ 133 134
+ 132 135
+ 136 27
= 129 137
* 6 2
= 139 4
* 86 116
* 0 118
+ 141 142
* 24 110
* 51 112
+ 144 145
+ 143 146
+ 147 2
* 0 116
* 86 118
+ 149 150
* 51 110
* 24 112
+ 152 153
+ 151 154
+ 155 6
= 148 156
imp 157 10
imp 140 158
imp 159 10
imp 160 10
imp 138 161
imp 162 10
imp 163 10
imp 109 164
imp 165 10
imp 166 10
imp 107 167
imp 168 10
imp 169 10
imp 96 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
imp 181 10
all 182
imp 183 10
imp 184 10
all 185
imp 186 10
imp 187 10
all 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
imp 84 196
imp 66 197
imp 48 198
all 199
all 200
all 201
imp 202 10
imp 43 203
imp 204 10
imp 205 10
imp 23 206
imp 207 10
imp 208 10
all 209
imp 210 10
imp 211 10
all 212
imp 213 10
v n10
= 215 95
= 85 106
v n15
* 86 218
v n14
* 0 220
+ 219 221
v n13
* 24 223
v n12
* 51 225
+ 224 226
* 118 227
v n16
* 51 223
* 24 225
+ 230 231
* 229 232
+ 228 233
+ 222 234
+ 235 14
* 0 218
* 86 220
+ 237 238
* 229 227
* 118 232
+ 240 241
+ 239 242
+ 243 27
= 236 244
* 86 223
* 0 225
+ 246 247
* 24 218
* 51 220
+ 249 250
+ 248 251
+ 252 2
* 0 223
* 86 225
+ 254 255
* 51 218
* 24 220
+ 257 258
+ 256 259
+ 260 6
= 253 261
imp 262 10
imp 140 263
imp 264 10
imp 265 10
imp 245 266
imp 267 10
imp 268 10
imp 109 269
imp 270 10
imp 271 10
imp 217 272
imp 273 10
imp 274 10
imp 216 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
imp 283 10
all 284
imp 285 10
imp 286 10
all 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
s 51
+ 302 2
* 69 6
s 304
= 303 305
imp 306 10
all 307
imp 308 10
* 2 305
+ 310 51
= 14 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 309 316
imp 317 10
= 44 1
imp 319 10
all 320
imp 321 10
imp 322 198
all 323
all 324
all 325
imp 326 10
imp 318 327
imp 328 10
imp 329 10
imp 23 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 335 10
all 336
imp 337 10
imp 301 338
imp 214 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
+ 5 4
* 351 351
+ 352 5
+ 4 4
* 354 354
+ 355 4
+ 353 356
* 357 357
+ 358 353
s 359
+ 360 2
= 361 8
imp 362 10
all 363
imp 364 10
+ 15 359
= 14 366
imp 367 10
all 368
imp 369 10
imp 370 10
imp 365 371
imp 372 10
+ 215 85
* 374 374
+ 375 215
+ 97 86
* 377 377
+ 378 97
+ 376 379
* 380 380
+ 381 376
s 382
+ 383 2
v n11
s 385
* 386 6
s 387
= 384 388
imp 389 10
all 390
imp 391 10
* 2 388
+ 393 382
= 14 394
imp 395 10
all 396
imp 397 10
imp 398 10
imp 392 399
imp 400 10
= 44 220
imp 402 10
all 403
imp 404 10
v n25
* 86 406
v n24
* 0 408
+ 407 409
v n27
v n23
* 24 412
* 51 115
+ 413 414
* 411 415
v n26
* 51 412
* 24 115
+ 418 419
* 417 420
+ 416 421
+ 410 422
+ 423 14
* 0 406
* 86 408
+ 425 426
* 417 415
* 411 420
+ 428 429
+ 427 430
+ 431 27
= 424 432
* 86 412
* 0 115
+ 434 435
* 24 406
* 51 408
+ 437 438
+ 436 439
+ 440 2
* 0 412
* 86 115
+ 442 443
* 51 406
* 24 408
+ 445 446
+ 444 447
+ 448 6
= 441 449
imp 450 10
imp 140 451
imp 452 10
imp 453 10
imp 433 454
imp 455 10
imp 456 10
imp 109 457
imp 458 10
imp 459 10
imp 107 460
imp 461 10
imp 462 10
imp 96 463
imp 464 10
imp 465 10
all 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 471 10
all 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 477 10
all 478
imp 479 10
imp 480 10
all 481
imp 482 10
imp 483 10
all 484
imp 485 10
imp 486 10
all 487
imp 488 10
imp 84 489
imp 66 490
imp 405 491
all 492
all 493
all 494
imp 495 10
imp 401 496
imp 497 10
imp 498 10
imp 373 499
imp 500 10
imp 501 10
all 502
imp 503 10
imp 504 10
all 505
imp 506 10
* 0 385
+ 255 508
* 24 215
* 51 85
+ 510 511
* 220 512
* 51 215
* 24 85
+ 514 515
* 223 516
+ 513 517
+ 509 518
+ 519 14
* 86 385
+ 247 521
* 223 512
* 220 516
+ 523 524
+ 522 525
+ 526 27
= 520 527
* 86 215
* 0 85
+ 529 530
* 51 385
+ 231 532
+ 531 533
+ 534 2
* 0 215
* 86 85
+ 536 537
* 24 385
+ 226 539
+ 538 540
+ 541 6
= 535 542
imp 543 10
imp 140 544
imp 545 10
imp 546 10
imp 528 547
imp 548 10
imp 549 10
imp 109 550
imp 551 10
+ 0 24
* 553 553
+ 554 0
+ 51 27
* 556 556
+ 557 51
+ 555 558
* 559 559
+ 560 555
s 561
+ 562 2
s 386
* 564 6
s 565
= 563 566
imp 567 10
all 568
imp 569 10
* 2 566
+ 571 561
= 14 572
imp 573 10
all 574
imp 575 10
imp 576 10
imp 570 577
imp 578 10
s 220
= 44 580
imp 581 10
all 582
imp 583 10
imp 584 491
all 585
all 586
all 587
imp 588 10
imp 579 589
imp 590 10
imp 591 10
imp 373 592
imp 593 10
imp 594 10
all 595
imp 596 10
imp 597 10
all 598
imp 599 10
imp 552 600
imp 507 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
imp 350 617"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
z
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n5
s 24
+ 25 2
v n3
s 27
* 28 6
s 29
= 26 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 24
= 14 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
+ 28 2
= 44 0
imp 45 10
all 46
imp 47 10
s 14
+ 49 2
v n4
* 28 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
* 2 53
+ 58 14
= 24 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 57 64
imp 65 10
s 6
+ 67 2
s 28
* 69 51
s 70
= 68 71
imp 72 10
all 73
imp 74 10
* 2 71
+ 76 6
= 24 77
imp 78 10
all 79
imp 80 10
imp 81 10
imp 75 82
imp 83 10
v n9
v n7
+ 86 0
* 87 87
+ 88 86
+ 24 51
* 90 90
+ 91 24
+ 89 92
* 93 93
+ 94 89
= 85 95
v n8
+ 27 14
* 98 98
+ 99 27
+ 6 2
* 101 101
+ 102 6
+ 100 103
* 104 104
+ 105 100
= 97 106
* 27 14
= 108 4
v n20
* 86 110
v n19
* 0 112
+ 111 113
v n22
v n18
* 24 116
v n17
* 51 118
+ 117 119
* 115 120
v n21
* 51 116
* 24 118
+ 123 124
* 122 125
+ 121 126
+ 114 127
+ 128 14
* 0 110
* 86 112
+ 130 131
* 122 120
* 115 125
+ 133 134
+ 132 135
+ 136 27
= 129 137
* 6 2
= 139 4
* 86 116
* 0 118
+ 141 142
* 24 110
* 51 112
+ 144 145
+ 143 146
+ 147 2
* 0 116
* 86 118
+ 149 150
* 51 110
* 24 112
+ 152 153
+ 151 154
+ 155 6
= 148 156
imp 157 10
imp 140 158
imp 159 10
imp 160 10
imp 138 161
imp 162 10
imp 163 10
imp 109 164
imp 165 10
imp 166 10
imp 107 167
imp 168 10
imp 169 10
imp 96 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
imp 181 10
all 182
imp 183 10
imp 184 10
all 185
imp 186 10
imp 187 10
all 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
imp 84 196
imp 66 197
imp 48 198
all 199
all 200
all 201
imp 202 10
imp 43 203
imp 204 10
imp 205 10
imp 23 206
imp 207 10
imp 208 10
all 209
imp 210 10
imp 211 10
all 212
imp 213 10
v n10
= 215 95
= 85 106
v n15
* 86 218
v n14
* 0 220
+ 219 221
v n13
* 24 223
v n12
* 51 225
+ 224 226
* 118 227
v n16
* 51 223
* 24 225
+ 230 231
* 229 232
+ 228 233
+ 222 234
+ 235 14
* 0 218
* 86 220
+ 237 238
* 229 227
* 118 232
+ 240 241
+ 239 242
+ 243 27
= 236 244
* 86 223
* 0 225
+ 246 247
* 24 218
* 51 220
+ 249 250
+ 248 251
+ 252 2
* 0 223
* 86 225
+ 254 255
* 51 218
* 24 220
+ 257 258
+ 256 259
+ 260 6
= 253 261
imp 262 10
imp 140 263
imp 264 10
imp 265 10
imp 245 266
imp 267 10
imp 268 10
imp 109 269
imp 270 10
imp 271 10
imp 217 272
imp 273 10
imp 274 10
imp 216 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
imp 283 10
all 284
imp 285 10
imp 286 10
all 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
s 51
+ 302 2
* 69 6
s 304
= 303 305
imp 306 10
all 307
imp 308 10
* 2 305
+ 310 51
= 14 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 309 316
imp 317 10
= 44 1
imp 319 10
all 320
imp 321 10
imp 322 198
all 323
all 324
all 325
imp 326 10
imp 318 327
imp 328 10
imp 329 10
imp 23 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 335 10
all 336
imp 337 10
imp 301 338
imp 214 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
imp 350 350
v n11
* 86 352
* 0 215
+ 353 354
* 24 85
* 51 97
+ 356 357
* 223 358
* 51 85
* 24 97
+ 360 361
* 225 362
+ 359 363
+ 355 364
+ 365 14
* 0 352
* 86 215
+ 367 368
* 225 358
* 223 362
+ 370 371
+ 369 372
+ 373 27
= 366 374
* 86 85
* 0 97
+ 376 377
* 24 352
* 51 215
+ 379 380
+ 378 381
+ 382 2
* 0 85
* 86 97
+ 384 385
* 51 352
* 24 215
+ 387 388
+ 386 389
+ 390 6
= 383 391
imp 392 10
imp 140 393
imp 394 10
imp 395 10
imp 375 396
imp 397 10
imp 398 10
imp 109 399
imp 400 10
+ 218 220
* 402 402
+ 403 218
+ 223 225
* 405 405
+ 406 223
+ 404 407
* 408 408
+ 409 404
= 410 95
+ 352 215
* 412 412
+ 413 352
+ 85 97
* 415 415
+ 416 85
+ 414 417
* 418 418
+ 419 414
= 420 106
+ 131 149
* 51 229
+ 124 423
* 122 424
* 24 229
+ 119 426
* 110 427
+ 425 428
+ 422 429
+ 430 14
+ 113 141
* 110 424
* 122 427
+ 433 434
+ 432 435
+ 436 27
= 431 437
* 0 229
+ 150 439
+ 153 123
+ 440 441
+ 442 2
* 86 229
+ 142 444
+ 145 117
+ 445 446
+ 447 6
= 443 448
imp 449 10
imp 140 450
imp 451 10
imp 452 10
imp 438 453
imp 454 10
imp 455 10
imp 109 456
imp 457 10
imp 458 10
imp 421 459
imp 460 10
imp 461 10
imp 411 462
imp 463 10
imp 464 10
all 465
imp 466 10
imp 467 10
all 468
imp 469 10
imp 470 10
all 471
imp 472 10
imp 473 10
all 474
imp 475 10
imp 476 10
all 477
imp 478 10
imp 479 10
all 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 401 488
all 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
all 502
imp 421 167
imp 504 10
imp 505 10
imp 411 506
imp 507 10
imp 508 10
all 509
imp 510 10
imp 511 10
all 512
imp 513 10
imp 514 10
all 515
imp 516 10
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
imp 523 10
all 524
imp 525 10
imp 526 10
all 527
imp 528 10
imp 529 10
all 530
imp 531 10
+ 5 4
* 533 533
+ 534 5
+ 4 4
* 536 536
+ 537 4
+ 535 538
* 539 539
+ 540 535
s 541
+ 542 2
= 543 8
imp 544 10
all 545
imp 546 10
+ 15 541
= 14 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 547 553
imp 554 10
+ 215 85
* 556 556
+ 557 215
+ 97 86
* 559 559
+ 560 97
+ 558 561
* 562 562
+ 563 558
s 564
+ 565 2
s 352
* 567 6
s 568
= 566 569
imp 570 10
all 571
imp 572 10
* 2 569
+ 574 564
= 14 575
imp 576 10
all 577
imp 578 10
imp 579 10
imp 573 580
imp 581 10
= 44 220
imp 583 10
all 584
imp 585 10
v n25
* 86 587
v n24
* 0 589
+ 588 590
v n27
v n23
* 24 593
* 51 115
+ 594 595
* 592 596
v n26
* 51 593
* 24 115
+ 599 600
* 598 601
+ 597 602
+ 591 603
+ 604 14
* 0 587
* 86 589
+ 606 607
* 598 596
* 592 601
+ 609 610
+ 608 611
+ 612 27
= 605 613
* 86 593
* 0 115
+ 615 616
* 24 587
* 51 589
+ 618 619
+ 617 620
+ 621 2
* 0 593
* 86 115
+ 623 624
* 51 587
* 24 589
+ 626 627
+ 625 628
+ 629 6
= 622 630
imp 631 10
imp 140 632
imp 633 10
imp 634 10
imp 614 635
imp 636 10
imp 637 10
imp 109 638
imp 639 10
imp 640 10
imp 107 641
imp 642 10
imp 643 10
imp 96 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 649 10
all 650
imp 651 10
imp 652 10
all 653
imp 654 10
imp 655 10
all 656
imp 657 10
imp 658 10
all 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 664 10
all 665
imp 666 10
imp 667 10
all 668
imp 669 10
imp 84 670
imp 66 671
imp 586 672
all 673
all 674
all 675
imp 676 10
imp 582 677
imp 678 10
imp 679 10
imp 555 680
imp 681 10
imp 682 10
all 683
imp 684 10
imp 685 10
all 686
imp 687 10
s 420
+ 689 2
= 690 30
imp 691 10
all 692
imp 693 10
+ 35 420
= 14 695
imp 696 10
all 697
imp 698 10
imp 699 10
imp 694 700
imp 701 10
* 86 598
+ 703 606
v n28
+ 627 599
* 705 706
+ 619 594
* 592 708
+ 707 709
+ 704 710
+ 711 14
* 0 598
+ 713 588
* 592 706
* 705 708
+ 715 716
+ 714 717
+ 718 27
= 712 719
+ 607 623
* 24 598
+ 722 626
+ 721 723
+ 724 2
+ 590 615
* 51 598
+ 727 618
+ 726 728
+ 729 6
= 725 730
imp 731 10
imp 140 732
imp 733 10
imp 734 10
imp 720 735
imp 736 10
imp 737 10
imp 109 738
imp 739 10
imp 740 10
imp 107 741
imp 742 10
imp 743 10
imp 96 744
imp 745 10
imp 746 10
all 747
imp 748 10
imp 749 10
all 750
imp 751 10
imp 752 10
all 753
imp 754 10
imp 755 10
all 756
imp 757 10
imp 758 10
all 759
imp 760 10
imp 761 10
all 762
imp 763 10
imp 764 10
all 765
imp 766 10
imp 767 10
all 768
imp 769 10
imp 84 770
imp 66 771
imp 48 772
all 773
all 774
all 775
imp 776 10
imp 702 777
imp 778 10
imp 779 10
imp 555 780
imp 781 10
imp 782 10
all 783
imp 784 10
imp 785 10
all 786
imp 787 10
+ 229 218
* 789 789
+ 790 229
+ 220 223
* 792 792
+ 793 220
+ 791 794
* 795 795
+ 796 791
= 797 95
+ 225 352
* 799 799
+ 800 225
+ 801 558
* 802 802
+ 803 801
= 804 106
* 86 122
+ 806 130
* 593 441
* 115 446
+ 808 809
+ 807 810
+ 811 14
* 0 122
+ 813 111
* 115 441
* 593 446
+ 815 816
+ 814 817
+ 818 27
= 812 819
* 24 122
+ 821 152
+ 422 822
+ 823 2
* 51 122
+ 825 144
+ 432 826
+ 827 6
= 824 828
imp 829 10
imp 140 830
imp 831 10
imp 832 10
imp 820 833
imp 834 10
imp 835 10
imp 109 836
imp 837 10
imp 838 10
imp 805 839
imp 840 10
imp 841 10
imp 798 842
imp 843 10
imp 844 10
all 845
imp 846 10
imp 847 10
all 848
imp 849 10
imp 850 10
all 851
imp 852 10
imp 853 10
all 854
imp 855 10
imp 856 10
all 857
imp 858 10
imp 859 10
all 860
imp 861 10
imp 862 10
all 863
imp 864 10
imp 865 10
all 866
imp 867 10
s 95
+ 869 2
= 870 305
imp 871 10
all 872
imp 873 10
+ 310 95
= 14 875
imp 876 10
all 877
imp 878 10
imp 879 10
imp 874 880
imp 881 10
imp 322 772
all 883
all 884
all 885
imp 886 10
imp 882 887
imp 888 10
imp 889 10
imp 555 890
imp 891 10
imp 892 10
all 893
imp 894 10
imp 895 10
all 896
imp 897 10
imp 868 898
imp 788 899
s 804
+ 901 2
= 902 30
imp 903 10
all 904
imp 905 10
+ 35 804
= 14 907
imp 908 10
all 909
imp 910 10
imp 911 10
imp 906 912
imp 913 10
* 86 592
+ 915 713
v n29
* 917 620
* 705 628
+ 918 919
+ 916 920
+ 921 14
* 0 592
+ 923 703
* 705 620
* 917 628
+ 925 926
+ 924 927
+ 928 27
= 922 929
* 24 592
+ 931 727
+ 591 932
+ 933 2
* 51 592
+ 935 722
+ 608 936
+ 937 6
= 934 938
imp 939 10
imp 140 940
imp 941 10
imp 942 10
imp 930 943
imp 944 10
imp 945 10
imp 109 946
imp 947 10
imp 948 10
imp 107 949
imp 950 10
imp 951 10
imp 96 952
imp 953 10
imp 954 10
all 955
imp 956 10
imp 957 10
all 958
imp 959 10
imp 960 10
all 961
imp 962 10
imp 963 10
all 964
imp 965 10
imp 966 10
all 967
imp 968 10
imp 969 10
all 970
imp 971 10
imp 972 10
all 973
imp 974 10
imp 975 10
all 976
imp 977 10
imp 84 978
imp 66 979
imp 48 980
all 981
all 982
all 983
imp 984 10
imp 914 985
imp 986 10
imp 987 10
imp 555 988
imp 989 10
imp 990 10
all 991
imp 992 10
imp 993 10
all 994
imp 995 10
+ 118 229
* 997 997
+ 998 118
+ 999 404
* 1000 1000
+ 1001 999
= 1002 95
+ 624 813
* 589 146
* 593 154
+ 1005 1006
+ 1004 1007
+ 1008 14
+ 616 806
* 593 146
* 589 154
+ 1011 1012
+ 1010 1013
+ 1014 27
= 1009 1015
+ 600 825
+ 114 1017
+ 1018 2
+ 595 821
+ 132 1020
+ 1021 6
= 1019 1022
imp 1023 10
imp 140 1024
imp 1025 10
imp 1026 10
imp 1016 1027
imp 1028 10
imp 1029 10
imp 109 1030
imp 1031 10
imp 1032 10
imp 217 1033
imp 1034 10
imp 1035 10
imp 1003 1036
imp 1037 10
imp 1038 10
all 1039
imp 1040 10
imp 1041 10
all 1042
imp 1043 10
imp 1044 10
all 1045
imp 1046 10
imp 1047 10
all 1048
imp 1049 10
imp 1050 10
all 1051
imp 1052 10
imp 1053 10
all 1054
imp 1055 10
imp 1056 10
all 1057
imp 1058 10
imp 1059 10
all 1060
imp 1061 10
imp 322 980
all 1063
all 1064
all 1065
imp 1066 10
imp 318 1067
imp 1068 10
imp 1069 10
imp 555 1070
imp 1071 10
imp 1072 10
all 1073
imp 1074 10
imp 1075 10
all 1076
imp 1077 10
imp 1062 1078
imp 996 1079
all 1080
* 86 705
+ 1082 923
v n30
* 1084 723
* 917 728
+ 1085 1086
+ 1083 1087
+ 1088 14
* 0 705
+ 1090 915
* 917 723
* 1084 728
+ 1092 1093
+ 1091 1094
+ 1095 27
= 1089 1096
* 24 705
+ 1098 935
+ 704 1099
+ 1100 2
* 51 705
+ 1102 931
+ 714 1103
+ 1104 6
= 1101 1105
imp 1106 10
imp 140 1107
imp 1108 10
imp 1109 10
imp 1097 1110
imp 1111 10
imp 1112 10
imp 109 1113
imp 1114 10
imp 1115 10
imp 107 1116
imp 1117 10
imp 1118 10
imp 96 1119
imp 1120 10
imp 1121 10
all 1122
imp 1123 10
imp 1124 10
all 1125
imp 1126 10
imp 1127 10
all 1128
imp 1129 10
imp 1130 10
all 1131
imp 1132 10
imp 1133 10
all 1134
imp 1135 10
imp 1136 10
all 1137
imp 1138 10
imp 1139 10
all 1140
imp 1141 10
imp 1142 10
all 1143
imp 1144 10
imp 84 1145
imp 66 1146
imp 48 1147
all 1148
all 1149
all 1150
imp 1151 10
imp 43 1152
imp 1153 10
imp 1154 10
imp 555 1155
imp 1156 10
imp 1157 10
all 1158
imp 1159 10
imp 1160 10
all 1161
imp 1162 10
* 587 822
* 589 826
+ 1164 1165
+ 617 1166
+ 1167 14
* 589 822
* 587 826
+ 1169 1170
+ 625 1171
+ 1172 27
= 1168 1173
+ 807 596
+ 1175 2
+ 814 601
+ 1177 6
= 1176 1178
imp 1179 10
imp 140 1180
imp 1181 10
imp 1182 10
imp 1174 1183
imp 1184 10
imp 1185 10
imp 109 1186
imp 1187 10
imp 1188 10
imp 217 1189
imp 1190 10
imp 1191 10
imp 216 1192
imp 1193 10
imp 1194 10
all 1195
imp 1196 10
imp 1197 10
all 1198
imp 1199 10
imp 1200 10
all 1201
imp 1202 10
imp 1203 10
all 1204
imp 1205 10
imp 1206 10
all 1207
imp 1208 10
imp 1209 10
all 1210
imp 1211 10
imp 1212 10
all 1213
imp 1214 10
imp 1215 10
all 1216
imp 1217 10
imp 322 1147
all 1219
all 1220
all 1221
imp 1222 10
imp 318 1223
imp 1224 10
imp 1225 10
imp 555 1226
imp 1227 10
imp 1228 10
all 1229
imp 1230 10
imp 1231 10
all 1232
imp 1233 10
imp 1218 1234
imp 1163 1235
all 1236
all 1237
* 86 917
+ 1239 1090
v n31
* 1241 932
* 1084 936
+ 1242 1243
+ 1240 1244
+ 1245 14
* 0 917
+ 1247 1082
* 1084 932
* 1241 936
+ 1249 1250
+ 1248 1251
+ 1252 27
= 1246 1253
* 24 917
+ 1255 1102
+ 916 1256
+ 1257 2
* 51 917
+ 1259 1098
+ 924 1260
+ 1261 6
= 1258 1262
imp 1263 10
imp 140 1264
imp 1265 10
imp 1266 10
imp 1254 1267
imp 1268 10
imp 1269 10
imp 109 1270
imp 1271 10
imp 1272 10
imp 107 1273
imp 1274 10
imp 1275 10
imp 96 1276
imp 1277 10
imp 1278 10
all 1279
imp 1280 10
imp 1281 10
all 1282
imp 1283 10
imp 1284 10
all 1285
imp 1286 10
imp 1287 10
all 1288
imp 1289 10
imp 1290 10
all 1291
imp 1292 10
imp 1293 10
all 1294
imp 1295 10
imp 1296 10
all 1297
imp 1298 10
imp 1299 10
all 1300
imp 1301 10
imp 84 1302
imp 66 1303
imp 48 1304
all 1305
all 1306
all 1307
imp 1308 10
imp 43 1309
imp 1310 10
imp 1311 10
imp 23 1312
imp 1313 10
imp 1314 10
all 1315
imp 1316 10
imp 1317 10
all 1318
imp 1319 10
* 598 1017
* 587 1020
+ 1321 1322
+ 721 1323
+ 1324 14
* 587 1017
* 598 1020
+ 1326 1327
+ 726 1328
+ 1329 27
= 1325 1330
+ 1004 706
+ 1332 2
+ 1010 708
+ 1334 6
= 1333 1335
imp 1336 10
imp 140 1337
imp 1338 10
imp 1339 10
imp 1331 1340
imp 1341 10
imp 1342 10
imp 109 1343
imp 1344 10
imp 1345 10
imp 217 1346
imp 1347 10
imp 1348 10
imp 216 1349
imp 1350 10
imp 1351 10
all 1352
imp 1353 10
imp 1354 10
all 1355
imp 1356 10
imp 1357 10
all 1358
imp 1359 10
imp 1360 10
all 1361
imp 1362 10
imp 1363 10
all 1364
imp 1365 10
imp 1366 10
all 1367
imp 1368 10
imp 1369 10
all 1370
imp 1371 10
imp 1372 10
all 1373
imp 1374 10
imp 322 1304
all 1376
all 1377
all 1378
imp 1379 10
imp 318 1380
imp 1381 10
imp 1382 10
imp 23 1383
imp 1384 10
imp 1385 10
all 1386
imp 1387 10
imp 1388 10
all 1389
imp 1390 10
imp 1375 1391
imp 1320 1392
all 1393
all 1394
all 1395
* 86 1084
+ 1397 1247
v n32
+ 1098 119
* 1399 1400
+ 1102 124
* 1241 1402
+ 1401 1403
+ 1398 1404
+ 1405 14
* 0 1084
+ 1407 1239
* 1241 1400
* 1399 1402
+ 1409 1410
+ 1408 1411
+ 1412 27
= 1406 1413
+ 1082 142
* 24 1084
+ 1416 1259
+ 1415 1417
+ 1418 2
+ 1090 150
* 51 1084
+ 1421 1255
+ 1420 1422
+ 1423 6
= 1419 1424
imp 1425 10
imp 140 1426
imp 1427 10
imp 1428 10
imp 1414 1429
imp 1430 10
imp 1431 10
imp 109 1432
imp 1433 10
imp 1434 10
imp 107 1435
imp 1436 10
imp 1437 10
imp 96 1438
imp 1439 10
imp 1440 10
all 1441
imp 1442 10
imp 1443 10
all 1444
imp 1445 10
imp 1446 10
all 1447
imp 1448 10
imp 1449 10
all 1450
imp 1451 10
imp 1452 10
all 1453
imp 1454 10
imp 1455 10
all 1456
imp 1457 10
imp 1458 10
all 1459
imp 1460 10
imp 1461 10
all 1462
imp 1463 10
imp 84 1464
imp 66 1465
imp 48 1466
all 1467
all 1468
all 1469
imp 1470 10
imp 43 1471
imp 1472 10
imp 1473 10
imp 23 1474
imp 1475 10
imp 1476 10
all 1477
imp 1478 10
imp 1479 10
all 1480
imp 1481 10
+ 594 226
* 592 1483
+ 599 231
* 598 1485
+ 1484 1486
+ 591 1487
+ 1488 14
* 598 1483
* 592 1485
+ 1490 1491
+ 608 1492
+ 1493 27
= 1489 1494
+ 615 247
+ 1496 620
+ 1497 2
+ 623 255
+ 1499 628
+ 1500 6
= 1498 1501
imp 1502 10
imp 140 1503
imp 1504 10
imp 1505 10
imp 1495 1506
imp 1507 10
imp 1508 10
imp 109 1509
imp 1510 10
imp 1511 10
imp 217 1512
imp 1513 10
imp 1514 10
imp 216 1515
imp 1516 10
imp 1517 10
all 1518
imp 1519 10
imp 1520 10
all 1521
imp 1522 10
imp 1523 10
all 1524
imp 1525 10
imp 1526 10
all 1527
imp 1528 10
imp 1529 10
all 1530
imp 1531 10
imp 1532 10
all 1533
imp 1534 10
imp 1535 10
all 1536
imp 1537 10
imp 1538 10
all 1539
imp 1540 10
imp 322 1466
all 1542
all 1543
all 1544
imp 1545 10
imp 318 1546
imp 1547 10
imp 1548 10
imp 23 1549
imp 1550 10
imp 1551 10
all 1552
imp 1553 10
imp 1554 10
all 1555
imp 1556 10
imp 1541 1557
imp 1482 1558
all 1559
all 1560
all 1561
all 1562
* 86 1241
+ 1564 1407
v n33
* 1566 120
* 1399 125
+ 1567 1568
+ 1565 1569
+ 1570 14
* 0 1241
+ 1572 1397
* 1399 120
* 1566 125
+ 1574 1575
+ 1573 1576
+ 1577 27
= 1571 1578
* 24 1241
+ 1580 1421
+ 143 1581
+ 1582 2
* 51 1241
+ 1584 1416
+ 151 1585
+ 1586 6
= 1583 1587
imp 1588 10
imp 140 1589
imp 1590 10
imp 1591 10
imp 1579 1592
imp 1593 10
imp 1594 10
imp 109 1595
imp 1596 10
imp 1597 10
imp 107 1598
imp 1599 10
imp 1600 10
imp 96 1601
imp 1602 10
imp 1603 10
all 1604
imp 1605 10
imp 1606 10
all 1607
imp 1608 10
imp 1609 10
all 1610
imp 1611 10
imp 1612 10
all 1613
imp 1614 10
imp 1615 10
all 1616
imp 1617 10
imp 1618 10
all 1619
imp 1620 10
imp 1621 10
all 1622
imp 1623 10
imp 1624 10
all 1625
imp 1626 10
imp 84 1627
imp 66 1628
imp 48 1629
all 1630
all 1631
all 1632
imp 1633 10
imp 43 1634
imp 1635 10
imp 1636 10
imp 23 1637
imp 1638 10
imp 1639 10
all 1640
imp 1641 10
imp 1642 10
all 1643
imp 1644 10
* 705 227
* 592 232
+ 1646 1647
+ 704 1648
+ 1649 14
* 592 227
* 705 232
+ 1651 1652
+ 714 1653
+ 1654 27
= 1650 1655
+ 248 723
+ 1657 2
+ 256 728
+ 1659 6
= 1658 1660
imp 1661 10
imp 140 1662
imp 1663 10
imp 1664 10
imp 1656 1665
imp 1666 10
imp 1667 10
imp 109 1668
imp 1669 10
imp 1670 10
imp 217 1671
imp 1672 10
imp 1673 10
imp 216 1674
imp 1675 10
imp 1676 10
all 1677
imp 1678 10
imp 1679 10
all 1680
imp 1681 10
imp 1682 10
all 1683
imp 1684 10
imp 1685 10
all 1686
imp 1687 10
imp 1688 10
all 1689
imp 1690 10
imp 1691 10
all 1692
imp 1693 10
imp 1694 10
all 1695
imp 1696 10
imp 1697 10
all 1698
imp 1699 10
imp 322 1629
all 1701
all 1702
all 1703
imp 1704 10
imp 318 1705
imp 1706 10
imp 1707 10
imp 23 1708
imp 1709 10
imp 1710 10
all 1711
imp 1712 10
imp 1713 10
all 1714
imp 1715 10
imp 1700 1716
imp 1645 1717
all 1718
all 1719
all 1720
all 1721
all 1722
* 86 1399
+ 1724 113
v n34
* 1726 120
+ 1727 1575
+ 1725 1728
+ 1729 14
* 0 1399
+ 1731 131
* 1726 125
+ 1567 1733
+ 1732 1734
+ 1735 27
= 1730 1736
* 24 1399
+ 1738 145
+ 143 1739
+ 1740 2
* 51 1399
+ 1742 153
+ 151 1743
+ 1744 6
= 1741 1745
imp 1746 10
imp 140 1747
imp 1748 10
imp 1749 10
imp 1737 1750
imp 1751 10
imp 1752 10
imp 109 1753
imp 1754 10
imp 1755 10
imp 107 1756
imp 1757 10
imp 1758 10
imp 96 1759
imp 1760 10
imp 1761 10
all 1762
imp 1763 10
imp 1764 10
all 1765
imp 1766 10
imp 1767 10
all 1768
imp 1769 10
imp 1770 10
all 1771
imp 1772 10
imp 1773 10
all 1774
imp 1775 10
imp 1776 10
all 1777
imp 1778 10
imp 1779 10
all 1780
imp 1781 10
imp 1782 10
all 1783
imp 1784 10
imp 84 1785
imp 66 1786
imp 48 1787
all 1788
all 1789
all 1790
imp 1791 10
imp 43 1792
imp 1793 10
imp 1794 10
imp 23 1795
imp 1796 10
imp 1797 10
all 1798
imp 1799 10
imp 1800 10
all 1801
imp 1802 10
+ 915 221
* 917 227
+ 1805 1652
+ 1804 1806
+ 1807 14
+ 923 238
* 917 232
+ 1646 1810
+ 1809 1811
+ 1812 27
= 1808 1813
+ 931 250
+ 248 1815
+ 1816 2
+ 935 258
+ 256 1818
+ 1819 6
= 1817 1820
imp 1821 10
imp 140 1822
imp 1823 10
imp 1824 10
imp 1814 1825
imp 1826 10
imp 1827 10
imp 109 1828
imp 1829 10
imp 1830 10
imp 217 1831
imp 1832 10
imp 1833 10
imp 216 1834
imp 1835 10
imp 1836 10
all 1837
imp 1838 10
imp 1839 10
all 1840
imp 1841 10
imp 1842 10
all 1843
imp 1844 10
imp 1845 10
all 1846
imp 1847 10
imp 1848 10
all 1849
imp 1850 10
imp 1851 10
all 1852
imp 1853 10
imp 1854 10
all 1855
imp 1856 10
imp 1857 10
all 1858
imp 1859 10
imp 322 1787
all 1861
all 1862
all 1863
imp 1864 10
imp 318 1865
imp 1866 10
imp 1867 10
imp 23 1868
imp 1869 10
imp 1870 10
all 1871
imp 1872 10
imp 1873 10
all 1874
imp 1875 10
imp 1860 1876
imp 1803 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
v n35
* 1885 120
+ 1886 1733
+ 114 1887
+ 1888 14
* 1885 125
+ 1727 1890
+ 132 1891
+ 1892 27
= 1889 1893
imp 1894 161
imp 1895 10
imp 1896 10
imp 109 1897
imp 1898 10
imp 1899 10
imp 107 1900
imp 1901 10
imp 1902 10
imp 96 1903
imp 1904 10
imp 1905 10
all 1906
imp 1907 10
imp 1908 10
all 1909
imp 1910 10
imp 1911 10
all 1912
imp 1913 10
imp 1914 10
all 1915
imp 1916 10
imp 1917 10
all 1918
imp 1919 10
imp 1920 10
all 1921
imp 1922 10
imp 1923 10
all 1924
imp 1925 10
imp 1926 10
all 1927
imp 1928 10
imp 84 1929
imp 66 1930
imp 48 1931
all 1932
all 1933
all 1934
imp 1935 10
imp 43 1936
imp 1937 10
imp 1938 10
imp 23 1939
imp 1940 10
imp 1941 10
all 1942
imp 1943 10
imp 1944 10
all 1945
imp 1946 10
* 1084 227
+ 1948 1810
+ 222 1949
+ 1950 14
* 1084 232
+ 1805 1952
+ 239 1953
+ 1954 27
= 1951 1955
imp 1956 266
imp 1957 10
imp 1958 10
imp 109 1959
imp 1960 10
imp 1961 10
imp 217 1962
imp 1963 10
imp 1964 10
imp 216 1965
imp 1966 10
imp 1967 10
all 1968
imp 1969 10
imp 1970 10
all 1971
imp 1972 10
imp 1973 10
all 1974
imp 1975 10
imp 1976 10
all 1977
imp 1978 10
imp 1979 10
all 1980
imp 1981 10
imp 1982 10
all 1983
imp 1984 10
imp 1985 10
all 1986
imp 1987 10
imp 1988 10
all 1989
imp 1990 10
imp 322 1931
all 1992
all 1993
all 1994
imp 1995 10
imp 318 1996
imp 1997 10
imp 1998 10
imp 23 1999
imp 2000 10
imp 2001 10
all 2002
imp 2003 10
imp 2004 10
all 2005
imp 2006 10
imp 1991 2007
imp 1947 2008
all 2009
all 2010
all 2011
all 2012
all 2013
all 2014
all 2015
v n36
* 2017 120
+ 2018 126
+ 114 2019
+ 2020 14
* 2017 125
+ 133 2022
+ 132 2023
+ 2024 27
= 2021 2025
imp 2026 161
imp 2027 10
imp 2028 10
imp 109 2029
imp 2030 10
imp 2031 10
imp 107 2032
imp 2033 10
imp 2034 10
imp 96 2035
imp 2036 10
imp 2037 10
all 2038
imp 2039 10
imp 2040 10
all 2041
imp 2042 10
imp 2043 10
all 2044
imp 2045 10
imp 2046 10
all 2047
imp 2048 10
imp 2049 10
all 2050
imp 2051 10
imp 2052 10
all 2053
imp 2054 10
imp 2055 10
all 2056
imp 2057 10
imp 2058 10
all 2059
imp 2060 10
imp 84 2061
imp 66 2062
imp 48 2063
all 2064
all 2065
all 2066
imp 2067 10
imp 43 2068
imp 2069 10
imp 2070 10
imp 23 2071
imp 2072 10
imp 2073 10
all 2074
imp 2075 10
imp 2076 10
all 2077
imp 2078 10
* 1241 227
+ 2080 233
+ 222 2081
+ 2082 14
* 1241 232
+ 240 2084
+ 239 2085
+ 2086 27
= 2083 2087
imp 2088 266
imp 2089 10
imp 2090 10
imp 109 2091
imp 2092 10
imp 2093 10
imp 217 2094
imp 2095 10
imp 2096 10
imp 216 2097
imp 2098 10
imp 2099 10
all 2100
imp 2101 10
imp 2102 10
all 2103
imp 2104 10
imp 2105 10
all 2106
imp 2107 10
imp 2108 10
all 2109
imp 2110 10
imp 2111 10
all 2112
imp 2113 10
imp 2114 10
all 2115
imp 2116 10
imp 2117 10
all 2118
imp 2119 10
imp 2120 10
all 2121
imp 2122 10
imp 322 2063
all 2124
all 2125
all 2126
imp 2127 10
imp 318 2128
imp 2129 10
imp 2130 10
imp 23 2131
imp 2132 10
imp 2133 10
all 2134
imp 2135 10
imp 2136 10
all 2137
imp 2138 10
imp 2123 2139
imp 2079 2140
all 2141
all 2142
all 2143
all 2144
all 2145
all 2146
all 2147
all 2148
hyp
mp 350 2150 2150
spec 349 220 2151
spec 2149 223 2152
spec 2016 225 2153
spec 1884 352 2154
spec 1723 215 2155
spec 1563 85 2156
spec 1396 541 2157
spec 1238 95 2158
spec 1081 106 2159
spec 900 97 2160
mp 688 2161 2150
+ 255 367
+ 388 360
* 220 2164
+ 380 356
* 223 2166
+ 2165 2167
+ 2163 2168
+ 2169 14
+ 247 353
* 223 2164
* 220 2166
+ 2172 2173
+ 2171 2174
+ 2175 27
= 2170 2176
+ 368 384
+ 231 387
+ 2178 2179
+ 2180 2
+ 354 376
+ 226 379
+ 2182 2183
+ 2184 6
= 2181 2185
imp 2186 10
imp 140 2187
imp 2188 10
imp 2189 10
imp 2177 2190
imp 2191 10
imp 2192 10
imp 109 2193
imp 2194 10
* 51 27
= 2196 4
* 97 223
+ 2198 255
+ 367 388
* 218 2200
+ 379 354
* 220 2202
+ 2201 2203
+ 2199 2204
+ 2205 27
* 97 225
+ 246 2207
* 220 2200
* 218 2202
+ 2209 2210
+ 2208 2211
+ 2212 51
= 2206 2213
* 14 2
= 2215 4
* 97 352
+ 2217 368
+ 254 231
+ 2218 2219
+ 2220 2
* 97 215
+ 353 2222
+ 224 247
+ 2223 2224
+ 2225 14
= 2221 2226
imp 2227 10
imp 2216 2228
imp 2229 10
imp 2230 10
imp 2214 2231
imp 2232 10
imp 2233 10
imp 2197 2234
imp 2235 10
+ 215 97
* 2237 2237
+ 2238 215
+ 801 2239
* 2240 2240
+ 2241 801
= 2242 106
imp 2243 839
imp 2244 10
imp 2245 10
imp 798 2246
imp 2247 10
imp 2248 10
all 2249
imp 2250 10
imp 2251 10
all 2252
imp 2253 10
imp 2254 10
all 2255
imp 2256 10
imp 2257 10
all 2258
imp 2259 10
imp 2260 10
all 2261
imp 2262 10
imp 2263 10
all 2264
imp 2265 10
imp 2266 10
all 2267
imp 2268 10
imp 2269 10
all 2270
imp 2271 10
imp 2236 2272
* 24 51
= 2274 4
* 85 220
+ 2276 2198
* 229 2163
* 218 2171
+ 2278 2279
+ 2277 2280
+ 2281 51
* 97 220
* 85 223
+ 2283 2284
* 218 2163
* 229 2171
+ 2286 2287
+ 2285 2288
+ 2289 24
= 2282 2290
* 85 225
+ 2292 2217
+ 238 254
+ 2293 2294
+ 2295 2
* 85 352
+ 2207 2297
+ 221 246
+ 2298 2299
+ 2300 6
= 2296 2301
imp 2302 10
imp 140 2303
imp 2304 10
imp 2305 10
imp 2291 2306
imp 2307 10
imp 2308 10
imp 2275 2309
imp 2310 10
+ 407 417
* 2312 2312
+ 2313 407
= 2314 106
imp 2315 1033
imp 2316 10
imp 2317 10
imp 1003 2318
imp 2319 10
imp 2320 10
all 2321
imp 2322 10
imp 2323 10
all 2324
imp 2325 10
imp 2326 10
all 2327
imp 2328 10
imp 2329 10
all 2330
imp 2331 10
imp 2332 10
all 2333
imp 2334 10
imp 2335 10
all 2336
imp 2337 10
imp 2338 10
all 2339
imp 2340 10
imp 2341 10
all 2342
imp 2343 10
imp 2311 2344
all 2345
* 0 14
= 2347 4
* 215 218
+ 2349 2276
* 118 2199
* 229 2208
+ 2351 2352
+ 2350 2353
+ 2354 14
* 85 218
* 215 220
+ 2356 2357
* 229 2199
* 118 2208
+ 2359 2360
+ 2358 2361
+ 2362 0
= 2355 2363
* 215 223
+ 2365 2292
* 97 218
+ 2367 238
+ 2366 2368
+ 2369 2
* 215 225
+ 2284 2371
+ 219 2283
+ 2372 2373
+ 2374 6
= 2370 2375
imp 2376 10
imp 140 2377
imp 2378 10
imp 2379 10
imp 2364 2380
imp 2381 10
imp 2382 10
imp 2348 2383
imp 2384 10
+ 116 118
* 2386 2386
+ 2387 116
+ 2388 791
* 2389 2389
+ 2390 2388
= 2391 95
+ 220 215
* 2393 2393
+ 2394 220
+ 2395 417
* 2396 2396
+ 2397 2395
= 2398 106
imp 2399 1189
imp 2400 10
imp 2401 10
imp 2392 2402
imp 2403 10
imp 2404 10
all 2405
imp 2406 10
imp 2407 10
all 2408
imp 2409 10
imp 2410 10
all 2411
imp 2412 10
imp 2413 10
all 2414
imp 2415 10
imp 2416 10
all 2417
imp 2418 10
imp 2419 10
all 2420
imp 2421 10
imp 2422 10
all 2423
imp 2424 10
imp 2425 10
all 2426
imp 2427 10
imp 2385 2428
all 2429
all 2430
* 352 229
+ 2432 2349
* 116 2277
* 118 2285
+ 2434 2435
+ 2433 2436
+ 2437 14
* 215 229
* 352 218
+ 2439 2440
* 118 2277
* 116 2285
+ 2442 2443
+ 2441 2444
+ 2445 27
= 2438 2446
* 352 220
+ 2448 2365
* 85 229
+ 2450 2367
+ 2449 2451
+ 2452 2
* 352 223
+ 2357 2454
* 97 229
+ 2456 2356
+ 2455 2457
+ 2458 6
= 2453 2459
imp 2460 10
imp 140 2461
imp 2462 10
imp 2463 10
imp 2447 2464
imp 2465 10
imp 2466 10
imp 109 2467
imp 2468 10
+ 112 116
* 2470 2470
+ 2471 112
+ 2472 999
* 2473 2473
+ 2474 2472
= 2475 95
imp 421 1346
imp 2477 10
imp 2478 10
imp 2476 2479
imp 2480 10
imp 2481 10
all 2482
imp 2483 10
imp 2484 10
all 2485
imp 2486 10
imp 2487 10
all 2488
imp 2489 10
imp 2490 10
all 2491
imp 2492 10
imp 2493 10
all 2494
imp 2495 10
imp 2496 10
all 2497
imp 2498 10
imp 2499 10
all 2500
imp 2501 10
imp 2502 10
all 2503
imp 2504 10
imp 2469 2505
all 2506
all 2507
all 2508
* 225 118
+ 2510 2432
+ 2349 250
* 112 2512
+ 257 2357
* 116 2514
+ 2513 2515
+ 2511 2516
+ 2517 14
* 352 118
* 225 229
+ 2519 2520
* 116 2512
* 112 2514
+ 2522 2523
+ 2521 2524
+ 2525 27
= 2518 2526
* 225 218
+ 2528 2448
* 215 118
+ 2530 423
+ 2529 2531
+ 2532 2
* 225 220
+ 2440 2534
+ 119 2439
+ 2535 2536
+ 2537 6
= 2533 2538
imp 2539 10
imp 140 2540
imp 2541 10
imp 2542 10
imp 2527 2543
imp 2544 10
imp 2545 10
imp 109 2546
imp 2547 10
+ 110 112
* 2549 2549
+ 2550 110
+ 116 225
* 2552 2552
+ 2553 116
+ 2551 2554
* 2555 2555
+ 2556 2551
= 2557 95
imp 421 641
imp 2559 10
imp 2560 10
imp 2558 2561
imp 2562 10
imp 2563 10
all 2564
imp 2565 10
imp 2566 10
all 2567
imp 2568 10
imp 2569 10
all 2570
imp 2571 10
imp 2572 10
all 2573
imp 2574 10
imp 2575 10
all 2576
imp 2577 10
imp 2578 10
all 2579
imp 2580 10
imp 2581 10
all 2582
imp 2583 10
imp 2584 10
all 2585
imp 2586 10
imp 2548 2587
all 2588
all 2589
all 2590
all 2591
* 223 116
+ 2593 2510
+ 426 257
* 110 2595
+ 423 249
* 112 2597
+ 2596 2598
+ 2594 2599
+ 2600 14
* 225 116
* 223 118
+ 2602 2603
* 112 2595
* 110 2597
+ 2605 2606
+ 2604 2607
+ 2608 27
= 2601 2609
* 223 229
+ 2611 2528
+ 2612 120
+ 2613 2
* 223 218
+ 2520 2615
+ 2616 125
+ 2617 6
= 2614 2618
imp 2619 10
imp 140 2620
imp 2621 10
imp 2622 10
imp 2610 2623
imp 2624 10
imp 2625 10
imp 109 2626
imp 2627 10
+ 122 110
* 2629 2629
+ 2630 122
+ 2631 407
* 2632 2632
+ 2633 2631
= 2634 95
imp 421 741
imp 2636 10
imp 2637 10
imp 2635 2638
imp 2639 10
imp 2640 10
all 2641
imp 2642 10
imp 2643 10
all 2644
imp 2645 10
imp 2646 10
all 2647
imp 2648 10
imp 2649 10
all 2650
imp 2651 10
imp 2652 10
all 2653
imp 2654 10
imp 2655 10
all 2656
imp 2657 10
imp 2658 10
all 2659
imp 2660 10
imp 2661 10
all 2662
imp 2663 10
imp 2628 2664
all 2665
all 2666
all 2667
all 2668
all 2669
* 220 112
+ 2671 149
+ 2672 429
+ 2673 14
* 220 116
+ 113 2675
+ 2676 435
+ 2677 27
= 2674 2678
* 220 118
+ 2680 439
+ 2681 441
+ 2682 2
* 220 229
+ 142 2684
+ 2685 446
+ 2686 6
= 2683 2687
imp 2688 10
imp 140 2689
imp 2690 10
imp 2691 10
imp 2679 2692
imp 2693 10
imp 2694 10
imp 109 2695
imp 2696 10
+ 115 220
* 2698 2698
+ 2699 115
+ 2700 407
* 2701 2701
+ 2702 2700
= 2703 95
imp 421 949
imp 2705 10
imp 2706 10
imp 2704 2707
imp 2708 10
imp 2709 10
all 2710
imp 2711 10
imp 2712 10
all 2713
imp 2714 10
imp 2715 10
all 2716
imp 2717 10
imp 2718 10
all 2719
imp 2720 10
imp 2721 10
all 2722
imp 2723 10
imp 2724 10
all 2725
imp 2726 10
imp 2727 10
all 2728
imp 2729 10
imp 2730 10
all 2731
imp 2732 10
imp 2697 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 421 1116
imp 2741 10
imp 2742 10
imp 411 2743
imp 2744 10
imp 2745 10
all 2746
imp 2747 10
imp 2748 10
all 2749
imp 2750 10
imp 2751 10
all 2752
imp 2753 10
imp 2754 10
all 2755
imp 2756 10
imp 2757 10
all 2758
imp 2759 10
imp 2760 10
all 2761
imp 2762 10
imp 2763 10
all 2764
imp 2765 10
imp 2766 10
all 2767
imp 2768 10
imp 166 2769
all 2770
all 2771
all 2772
all 2773
all 2774
all 2775
all 2776
+ 153 357
* 593 2778
+ 145 361
* 115 2780
+ 2779 2781
+ 807 2782
+ 2783 14
* 115 2778
* 593 2780
+ 2785 2786
+ 814 2787
+ 2788 27
= 2784 2789
+ 131 377
+ 2791 822
+ 2792 2
+ 113 385
+ 2794 826
+ 2795 6
= 2793 2796
imp 2797 10
imp 140 2798
imp 2799 10
imp 2800 10
imp 2790 2801
imp 2802 10
imp 2803 10
imp 109 2804
imp 2805 10
+ 931 423
* 1241 2807
+ 935 426
* 1084 2809
+ 2808 2810
+ 1240 2811
+ 2812 14
* 1084 2807
* 1241 2809
+ 2814 2815
+ 1248 2816
+ 2817 27
= 2813 2818
+ 915 439
+ 2820 1256
+ 2821 2
+ 923 444
+ 2823 1260
+ 2824 6
= 2822 2825
imp 2826 10
imp 140 2827
imp 2828 10
imp 2829 10
imp 2819 2830
imp 2831 10
imp 2832 10
imp 109 2833
imp 2834 10
imp 2835 10
imp 421 2836
imp 2837 10
imp 2838 10
imp 411 2839
imp 2840 10
imp 2841 10
all 2842
imp 2843 10
imp 2844 10
all 2845
imp 2846 10
imp 2847 10
all 2848
imp 2849 10
imp 2850 10
all 2851
imp 2852 10
imp 2853 10
all 2854
imp 2855 10
imp 2856 10
all 2857
imp 2858 10
imp 2859 10
all 2860
imp 2861 10
imp 2862 10
all 2863
imp 2864 10
imp 2806 2865
all 2866
all 2867
all 2868
all 2869
all 2870
all 2871
all 2872
all 2873
* 589 358
* 593 362
+ 2875 2876
+ 1004 2877
+ 2878 14
* 593 358
* 589 362
+ 2880 2881
+ 1010 2882
+ 2883 27
= 2879 2884
+ 378 1017
+ 2886 2
+ 386 1020
+ 2888 6
= 2887 2889
imp 2890 10
imp 140 2891
imp 2892 10
imp 2893 10
imp 2885 2894
imp 2895 10
imp 2896 10
imp 109 2897
imp 2898 10
* 1399 424
* 1241 427
+ 2900 2901
+ 1398 2902
+ 2903 14
* 1241 424
* 1399 427
+ 2905 2906
+ 1408 2907
+ 2908 27
= 2904 2909
+ 440 1417
+ 2911 2
+ 445 1422
+ 2913 6
= 2912 2914
imp 2915 10
imp 140 2916
imp 2917 10
imp 2918 10
imp 2910 2919
imp 2920 10
imp 2921 10
imp 109 2922
imp 2923 10
imp 2924 10
imp 421 2925
imp 2926 10
imp 2927 10
imp 411 2928
imp 2929 10
imp 2930 10
all 2931
imp 2932 10
imp 2933 10
all 2934
imp 2935 10
imp 2936 10
all 2937
imp 2938 10
imp 2939 10
all 2940
imp 2941 10
imp 2942 10
all 2943
imp 2944 10
imp 2945 10
all 2946
imp 2947 10
imp 2948 10
all 2949
imp 2950 10
imp 2951 10
all 2952
imp 2953 10
imp 2899 2954
all 2955
all 2956
all 2957
all 2958
all 2959
all 2960
all 2961
all 2962
all 2963
+ 615 354
* 587 358
+ 2966 2881
+ 2965 2967
+ 2968 14
+ 623 368
* 587 362
+ 2875 2971
+ 2970 2972
+ 2973 27
= 2969 2974
+ 594 380
+ 378 2976
+ 2977 2
+ 599 388
+ 386 2979
+ 2980 6
= 2978 2981
imp 2982 10
imp 140 2983
imp 2984 10
imp 2985 10
imp 2975 2986
imp 2987 10
imp 2988 10
imp 109 2989
imp 2990 10
+ 1564 149
* 1566 424
+ 2993 2906
+ 2992 2994
+ 2995 14
+ 1572 141
* 1566 427
+ 2900 2998
+ 2997 2999
+ 3000 27
= 2996 3001
+ 1580 123
+ 440 3003
+ 3004 2
+ 1584 117
+ 445 3006
+ 3007 6
= 3005 3008
imp 3009 10
imp 140 3010
imp 3011 10
imp 3012 10
imp 3002 3013
imp 3014 10
imp 3015 10
imp 109 3016
imp 3017 10
imp 3018 10
imp 421 3019
imp 3020 10
imp 3021 10
imp 411 3022
imp 3023 10
imp 3024 10
all 3025
imp 3026 10
imp 3027 10
all 3028
imp 3029 10
imp 3030 10
all 3031
imp 3032 10
imp 3033 10
all 3034
imp 3035 10
imp 3036 10
all 3037
imp 3038 10
imp 3039 10
all 3040
imp 3041 10
imp 3042 10
all 3043
imp 3044 10
imp 3045 10
all 3046
imp 3047 10
imp 2991 3048
all 3049
all 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
* 598 358
+ 3060 2971
+ 355 3061
+ 3062 14
* 598 362
+ 2966 3064
+ 369 3065
+ 3066 27
= 3063 3067
imp 3068 396
imp 3069 10
imp 3070 10
imp 109 3071
imp 3072 10
* 1726 424
+ 3074 2998
+ 422 3075
+ 3076 14
* 1726 427
+ 2993 3078
+ 432 3079
+ 3080 27
= 3077 3081
imp 3082 453
imp 3083 10
imp 3084 10
imp 109 3085
imp 3086 10
imp 3087 10
imp 421 3088
imp 3089 10
imp 3090 10
imp 411 3091
imp 3092 10
imp 3093 10
all 3094
imp 3095 10
imp 3096 10
all 3097
imp 3098 10
imp 3099 10
all 3100
imp 3101 10
imp 3102 10
all 3103
imp 3104 10
imp 3105 10
all 3106
imp 3107 10
imp 3108 10
all 3109
imp 3110 10
imp 3111 10
all 3112
imp 3113 10
imp 3114 10
all 3115
imp 3116 10
imp 3073 3117
all 3118
all 3119
all 3120
all 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
all 3128
* 592 358
+ 3130 363
+ 355 3131
+ 3132 14
* 592 362
+ 370 3134
+ 369 3135
+ 3136 27
= 3133 3137
imp 3138 396
imp 3139 10
imp 3140 10
imp 109 3141
imp 3142 10
* 1885 424
+ 3144 428
+ 422 3145
+ 3146 14
* 1885 427
+ 433 3148
+ 432 3149
+ 3150 27
= 3147 3151
imp 3152 453
imp 3153 10
imp 3154 10
imp 109 3155
imp 3156 10
imp 3157 10
imp 421 3158
imp 3159 10
imp 3160 10
imp 411 3161
imp 3162 10
imp 3163 10
all 3164
imp 3165 10
imp 3166 10
all 3167
imp 3168 10
imp 3169 10
all 3170
imp 3171 10
imp 3172 10
all 3173
imp 3174 10
imp 3175 10
all 3176
imp 3177 10
imp 3178 10
all 3179
imp 3180 10
imp 3181 10
all 3182
imp 3183 10
imp 3184 10
all 3185
imp 3186 10
imp 3143 3187
all 3188
all 3189
all 3190
all 3191
all 3192
all 3193
all 3194
all 3195
all 3196
all 3197
all 3198
all 3199
spec 502 220 2150
spec 3200 223 3201
spec 3129 225 3202
spec 3059 352 3203
spec 2964 215 3204
spec 2874 85 3205
spec 2777 86 3206
spec 2740 0 3207
spec 2670 24 3208
spec 2592 51 3209
spec 2509 27 3210
spec 2431 14 3211
spec 2346 6 3212
spec 2273 2 3213
mp 2195 3214 2150
mp 532 2162 3215
intro 3216
intro 3217
gen 3218
gen 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
gen 3225
gen 3226
gen 3227
gen 3228
gen 3229
gen 3230
gen 3231
gen 3232
intro 3233
intro 3234
+ 794 801
* 3236 3236
+ 3237 794
+ 220 0
* 3239 3239
+ 3240 220
+ 3241 92
* 3242 3242
+ 3243 3241
= 3238 3244
= 564 106
+ 2675 142
+ 3247 2599
+ 3248 14
+ 149 2680
+ 3250 2607
+ 3251 27
= 3249 3252
+ 2684 237
+ 3254 120
+ 3255 2
* 220 218
+ 439 3257
+ 3258 125
+ 3259 6
= 3256 3260
imp 3261 10
imp 140 3262
imp 3263 10
imp 3264 10
imp 3253 3265
imp 3266 10
imp 3267 10
imp 109 3268
imp 3269 10
imp 3270 10
imp 3246 3271
imp 3272 10
imp 3273 10
imp 3245 3274
imp 3275 10
imp 3276 10
all 3277
imp 3278 10
imp 3279 10
all 3280
imp 3281 10
imp 3282 10
all 3283
imp 3284 10
imp 3285 10
all 3286
imp 3287 10
imp 3288 10
all 3289
imp 3290 10
imp 3291 10
all 3292
imp 3293 10
imp 3294 10
all 3295
imp 3296 10
spec 486 86 2150
+ 407 414
* 3299 3299
+ 3300 407
+ 407 92
* 3302 3302
+ 3303 407
= 3301 3304
+ 417 89
* 3306 3306
+ 3307 417
= 3308 106
+ 2603 2520
* 112 251
* 116 259
+ 3311 3312
+ 3310 3313
+ 3314 14
+ 2510 2611
* 116 251
* 112 259
+ 3317 3318
+ 3316 3319
+ 3320 27
= 3315 3321
+ 2615 2534
+ 3323 424
+ 3324 2
* 223 220
+ 2528 3326
+ 3327 427
+ 3328 6
= 3325 3329
imp 3330 10
imp 140 3331
imp 3332 10
imp 3333 10
imp 3322 3334
imp 3335 10
imp 3336 10
imp 109 3337
imp 3338 10
imp 3339 10
imp 3309 3340
imp 3341 10
imp 3342 10
imp 3305 3343
imp 3344 10
imp 3345 10
all 3346
imp 3347 10
imp 3348 10
all 3349
imp 3350 10
imp 3351 10
all 3352
imp 3353 10
imp 3354 10
all 3355
imp 3356 10
imp 3357 10
all 3358
imp 3359 10
imp 3360 10
all 3361
imp 3362 10
spec 3295 0 2150
+ 215 51
* 3365 3365
+ 3366 215
+ 801 3367
* 3368 3368
+ 3369 801
= 804 3370
+ 0 24
* 3372 3372
+ 3373 0
+ 561 3374
* 3375 3375
+ 3376 561
= 3377 106
+ 2520 2440
+ 2357 230
* 116 3380
+ 250 2365
* 118 3382
+ 3381 3383
+ 3379 3384
+ 3385 14
+ 2432 2528
* 118 3380
* 116 3382
+ 3388 3389
+ 3387 3390
+ 3391 27
= 3386 3392
+ 2534 2454
+ 2439 257
+ 3394 3395
+ 3396 2
* 225 223
+ 2448 3398
+ 423 2349
+ 3399 3400
+ 3401 6
= 3397 3402
imp 3403 10
imp 140 3404
imp 3405 10
imp 3406 10
imp 3393 3407
imp 3408 10
imp 3409 10
imp 109 3410
imp 3411 10
imp 3412 10
imp 3378 3413
imp 3414 10
imp 3415 10
imp 3371 3416
imp 3417 10
imp 3418 10
all 3419
imp 3420 10
imp 3421 10
all 3422
imp 3423 10
imp 3424 10
all 3425
imp 3426 10
imp 3427 10
all 3428
imp 3429 10
imp 3430 10
all 3431
imp 3432 10
spec 3361 24 2150
= 420 420
= 95 106
+ 2440 2357
+ 2284 2207
* 118 3438
+ 2198 2292
* 229 3440
+ 3439 3441
+ 3437 3442
+ 3443 14
+ 2349 2448
* 229 3438
* 118 3440
+ 3446 3447
+ 3445 3448
+ 3449 27
= 3444 3450
+ 2454 2371
+ 2356 2283
+ 3452 3453
+ 3454 2
* 352 225
+ 2365 3456
+ 2367 2276
+ 3457 3458
+ 3459 6
= 3455 3460
imp 3461 10
imp 140 3462
imp 3463 10
imp 3464 10
imp 3451 3465
imp 3466 10
imp 3467 10
imp 109 3468
imp 3469 10
imp 3470 10
imp 3436 3471
imp 3472 10
imp 3473 10
imp 3435 3474
imp 3475 10
imp 3476 10
all 3477
imp 3478 10
imp 3479 10
all 3480
imp 3481 10
imp 3482 10
all 3483
imp 3484 10
imp 3485 10
all 3486
imp 3487 10
spec 3431 51 2150
= 564 564
+ 51 27
* 3491 3491
+ 3492 51
+ 3374 3493
* 3494 3494
+ 3495 3374
+ 0 14
* 3497 3497
+ 3498 0
+ 3499 103
* 3500 3500
+ 3501 3499
= 3496 3502
+ 2357 2284
+ 2207 353
* 229 3505
+ 255 2217
* 218 3507
+ 3506 3508
+ 3504 3509
+ 3510 14
+ 2276 2365
* 218 3505
* 229 3507
+ 3513 3514
+ 3512 3515
+ 3516 0
= 3511 3517
+ 2371 2297
+ 2283 246
+ 3519 3520
+ 3521 2
* 215 352
+ 2292 3523
+ 238 2198
+ 3524 3525
+ 3526 6
= 3522 3527
imp 3528 10
imp 140 3529
imp 3530 10
imp 3531 10
imp 3518 3532
imp 3533 10
imp 3534 10
imp 2348 3535
imp 3536 10
imp 3537 10
imp 3503 3538
imp 3539 10
imp 3540 10
imp 3490 3541
imp 3542 10
imp 3543 10
all 3544
imp 3545 10
imp 3546 10
all 3547
imp 3548 10
imp 3549 10
all 3550
imp 3551 10
spec 3486 27 2150
= 3308 3308
+ 92 100
* 3555 3555
+ 3556 92
+ 92 103
* 3558 3558
+ 3559 92
= 3557 3560
* 218 355
* 220 369
+ 3562 3563
+ 3438 3564
+ 3565 51
* 220 355
* 218 369
+ 3567 3568
+ 3440 3569
+ 3570 24
= 3566 3571
+ 2297 2222
+ 3573 248
+ 3574 2
* 85 215
+ 2217 3576
+ 3577 256
+ 3578 6
= 3575 3579
imp 3580 10
imp 140 3581
imp 3582 10
imp 3583 10
imp 3572 3584
imp 3585 10
imp 3586 10
imp 2275 3587
imp 3588 10
imp 3589 10
imp 3561 3590
imp 3591 10
imp 3592 10
imp 3554 3593
imp 3594 10
imp 3595 10
all 3596
imp 3597 10
imp 3598 10
all 3599
imp 3600 10
spec 3550 14 2150
= 3377 3377
+ 14 6
* 3604 3604
+ 3605 14
+ 3493 3606
* 3607 3607
+ 3608 3493
+ 14 2
* 3610 3610
+ 3611 14
+ 3493 3612
* 3613 3613
+ 3614 3493
= 3609 3615
+ 354 356
* 220 3617
+ 388 384
* 223 3619
+ 3618 3620
+ 3505 3621
+ 3622 27
* 223 3617
* 220 3619
+ 3624 3625
+ 3507 3626
+ 3627 51
= 3623 3628
+ 2222 376
+ 247 379
+ 3630 3631
+ 3632 2
* 97 85
+ 368 3634
+ 231 367
+ 3635 3636
+ 3637 14
= 3633 3638
imp 3639 10
imp 2216 3640
imp 3641 10
imp 3642 10
imp 3629 3643
imp 3644 10
imp 3645 10
imp 2197 3646
imp 3647 10
imp 3648 10
imp 3616 3649
imp 3650 10
imp 3651 10
imp 3603 3652
imp 3653 10
imp 3654 10
all 3655
imp 3656 10
spec 3599 6 2150
= 95 95
= 106 106
imp 401 10
imp 3660 3661
imp 3662 10
imp 3663 10
imp 3659 3664
imp 3665 10
spec 3655 2 2150
refl 95
law 3668
mp 3659 2150 3669
refl 106
law 3671
mp 3660 2150 3672
mp 401 3673 2150
intro 3674
mp 3663 3670 3675
intro 3676
mp 3666 3667 3677
intro 3678
mp 3657 3658 3679
intro 3680
mp 3601 3602 3681
intro 3682
mp 3552 3553 3683
intro 3684
mp 3488 3489 3685
intro 3686
mp 3433 3434 3687
intro 3688
mp 3363 3364 3689
intro 3690
mp 3297 3298 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
gen 3697
gen 3698
gen 3699
gen 3700
gen 3701
gen 3702
gen 3703
gen 3704
gen 3705
gen 3706
gen 3707
mp 503 3235 3708
intro 3709
intro 2150
mp 351 3710 3711"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n9) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n9) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n9) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n7 = ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) → ((((n8 = ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) → (((((n14 * n15) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n15) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n14)) → (((((n16 * n17) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n17) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ n9)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n9) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n9) * n11))) + n7)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n9)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((n7 = ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) ∧ ((n8 = ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) ∧ (((n14 * n15) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n15) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n14)) ∧ (((n16 * n17) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n17) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n16))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n8)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ n9))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))))))))))))))))))))) :=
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
