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
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
v n3
v n2
* 13 14
= 15 3
v n1
v n0
* 17 18
= 19 3
* 5 5
* 6 6
+ 21 22
* 9 9
* 10 10
+ 24 25
* 1 26
* 10 9
+ 28 11
* 0 29
+ 27 30
+ 23 31
+ 32 3
* 6 5
+ 34 7
* 0 26
* 1 29
+ 36 37
+ 35 38
s 3
+ 39 40
= 33 41
* 13 13
* 14 14
+ 43 44
* 17 17
* 18 18
+ 46 47
* 1 48
* 18 17
+ 50 19
* 0 51
+ 49 52
+ 45 53
+ 54 3
* 14 13
+ 56 15
* 0 48
* 1 51
+ 58 59
+ 57 60
+ 61 40
= 55 62
* 5 13
* 6 14
+ 64 65
* 9 17
* 10 18
+ 67 68
* 0 69
* 10 17
* 9 18
+ 71 72
* 1 73
+ 70 74
+ 66 75
* 76 76
* 6 13
* 5 14
+ 78 79
* 1 69
* 0 73
+ 81 82
+ 80 83
* 84 84
+ 77 85
* 5 17
* 6 18
+ 87 88
* 9 13
* 10 14
+ 90 91
+ 89 92
* 93 93
* 6 17
* 5 18
+ 95 96
* 10 13
* 9 14
+ 98 99
+ 97 100
* 101 101
+ 94 102
* 1 103
* 101 93
* 93 101
+ 105 106
* 0 107
+ 104 108
+ 86 109
+ 110 3
* 84 76
* 76 84
+ 112 113
* 0 103
* 1 107
+ 115 116
+ 114 117
+ 118 40
= 111 119
imp 63 120
imp 42 121
imp 20 122
imp 16 123
imp 12 124
imp 8 125
imp 4 126
all 127
all 128
all 129
all 130
all 131
all 132
all 133
all 134
all 135
all 136"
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
= 25 5
imp 94 89
all 95
imp 96 89
s 17
+ 98 1
= 99 6
imp 100 89
all 101
imp 102 89
imp 97 103
all 104
all 105
= 1 0
imp 107 89
s 1
= 5 109
imp 110 89
all 111
imp 112 89
imp 108 113
all 114
imp 97 89
= 8 17
imp 117 89
all 118
imp 119 89
imp 116 120
all 121
all 122
= 8 0
imp 124 107
all 125
all 126
v n3
+ 128 1
= 129 17
imp 130 89
all 131
imp 132 89
* 17 109
* 5 109
= 134 135
imp 136 37
imp 133 137
all 138
all 139
all 140
all 137
all 142
all 143
v n5
+ 145 17
v n4
+ 147 128
= 146 148
= 129 18
+ 145 1
+ 147 5
= 151 152
imp 150 153
imp 149 154
all 155
all 156
all 157
all 158
all 159
all 160
= 59 0
= 5 0
imp 108 163
imp 162 164
all 165
all 166
v n9
v n8
* 168 169
= 170 0
v n7
v n6
* 172 173
= 174 0
* 145 147
= 176 0
* 128 17
= 178 0
* 172 128
* 173 17
+ 180 181
* 145 5
* 147 1
+ 183 184
* 168 185
* 147 5
* 145 1
+ 187 188
* 169 189
+ 186 190
+ 182 191
* 192 192
* 173 128
* 172 17
+ 194 195
* 169 185
* 168 189
+ 197 198
+ 196 199
* 200 200
+ 193 201
* 172 5
* 173 1
+ 203 204
* 145 128
* 147 17
+ 206 207
+ 205 208
* 209 209
* 173 5
* 172 1
+ 211 212
* 147 128
* 145 17
+ 214 215
+ 213 216
* 217 217
+ 210 218
* 169 219
* 217 209
* 209 217
+ 221 222
* 168 223
+ 220 224
+ 202 225
* 173 172
+ 227 174
* 145 145
* 147 147
+ 229 230
* 168 231
* 147 145
+ 233 176
* 169 234
+ 232 235
+ 228 236
* 128 128
* 17 17
+ 238 239
* 5 5
* 1 1
+ 241 242
* 169 243
+ 64 59
* 168 245
+ 244 246
+ 240 247
* 237 248
* 172 172
* 173 173
+ 250 251
* 169 231
* 168 234
+ 253 254
+ 252 255
* 17 128
+ 257 178
* 168 243
* 169 245
+ 259 260
+ 258 261
* 256 262
+ 249 263
+ 226 264
* 200 192
* 192 200
+ 266 267
* 168 219
* 169 223
+ 269 270
+ 268 271
* 256 248
* 237 262
+ 273 274
+ 272 275
= 265 276
imp 162 277
imp 179 278
imp 177 279
imp 175 280
imp 171 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
all 289
all 290
all 291
* 128 1
+ 69 293
+ 185 294
* 128 5
+ 296 70
+ 189 297
= 295 298
imp 149 299
all 300
all 301
all 302
all 303
all 304
all 305
+ 172 147
+ 173 145
= 307 308
+ 182 189
+ 196 185
= 310 311
imp 150 312
imp 309 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
+ 256 0
+ 237 51
= 323 324
+ 248 0
+ 262 51
= 326 327
+ 226 0
+ 272 51
= 329 330
imp 328 331
imp 325 332
imp 162 333
imp 179 334
imp 177 335
imp 175 336
imp 171 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
hyp
intro 349
+ 275 0
+ 264 51
= 351 352
* 169 147
+ 354 180
v n10
+ 181 183
* 356 357
+ 215 211
* 168 359
+ 358 360
+ 355 361
* 362 362
* 172 147
* 169 128
+ 364 365
* 168 357
* 356 359
+ 367 368
+ 366 369
* 370 370
+ 363 371
* 169 17
+ 373 203
* 173 147
+ 375 206
+ 374 376
* 377 377
* 169 5
+ 195 379
+ 176 194
+ 380 381
* 382 382
+ 378 383
* 168 384
* 382 377
* 377 382
+ 386 387
* 356 388
+ 385 389
+ 372 390
* 172 169
* 169 172
+ 392 393
+ 251 229
* 356 395
* 145 173
* 173 145
+ 397 398
* 168 399
+ 396 400
+ 394 401
+ 230 238
+ 239 241
* 168 404
* 5 17
+ 406 69
* 356 407
+ 405 408
+ 403 409
* 402 410
* 169 169
+ 412 250
* 168 395
* 356 399
+ 414 415
+ 413 416
* 128 147
+ 418 214
* 356 404
* 168 407
+ 420 421
+ 419 422
* 417 423
+ 411 424
+ 391 425
* 370 362
* 362 370
+ 427 428
* 356 384
* 168 388
+ 430 431
+ 429 432
* 417 410
* 402 423
+ 434 435
+ 433 436
= 426 437
+ 436 1
+ 425 51
= 439 440
+ 391 1
+ 433 51
= 442 443
imp 441 444
imp 438 445
* 168 145
+ 447 354
v n11
* 449 182
* 356 196
+ 450 451
+ 448 452
* 453 453
* 169 145
* 168 147
+ 455 456
* 356 182
* 449 196
+ 458 459
+ 457 460
* 461 461
+ 454 462
* 168 128
+ 464 373
* 172 145
+ 466 375
+ 465 467
* 468 468
* 168 17
+ 365 470
+ 398 364
+ 471 472
* 473 473
+ 469 474
* 356 475
* 473 468
* 468 473
+ 477 478
* 449 479
+ 476 480
+ 463 481
* 169 168
+ 483 170
* 449 252
* 356 228
+ 485 486
+ 484 487
* 356 240
* 449 258
+ 489 490
+ 231 491
* 488 492
* 168 168
+ 494 412
* 356 252
* 449 228
+ 496 497
+ 495 498
* 449 240
* 356 258
+ 500 501
+ 234 502
* 499 503
+ 493 504
+ 482 505
* 461 453
* 453 461
+ 507 508
* 449 475
* 356 479
+ 510 511
+ 509 512
* 499 492
* 488 503
+ 514 515
+ 513 516
= 506 517
+ 516 1
+ 505 5
= 519 520
+ 482 1
+ 513 5
= 522 523
imp 521 524
imp 518 525
all 526
* 356 173
+ 528 447
v n12
* 530 355
* 449 366
+ 531 532
+ 529 533
* 534 534
* 168 173
* 356 145
+ 536 537
* 449 355
* 530 366
+ 539 540
+ 538 541
* 542 542
+ 535 543
* 356 147
+ 545 464
* 169 173
+ 547 466
+ 546 548
* 549 549
* 356 128
+ 456 551
+ 174 455
+ 552 553
* 554 554
+ 550 555
* 449 556
* 554 549
* 549 554
+ 558 559
* 530 560
+ 557 561
+ 544 562
+ 563 17
* 542 534
* 534 542
+ 565 566
* 530 556
* 449 560
+ 568 569
+ 567 570
* 356 356
+ 572 494
* 449 413
* 530 394
+ 574 575
+ 573 576
* 449 403
* 530 419
+ 578 579
+ 395 580
* 577 581
* 168 356
* 356 168
+ 583 584
* 530 413
* 449 394
+ 586 587
+ 585 588
* 530 403
* 449 419
+ 590 591
+ 399 592
* 589 593
+ 582 594
+ 571 595
= 564 596
+ 595 1
= 598 18
+ 563 1
+ 571 5
= 600 601
imp 599 602
imp 597 603
all 604
all 605
* 449 172
+ 607 528
v n13
* 609 448
* 530 457
+ 610 611
+ 608 612
* 613 613
* 356 172
* 449 173
+ 615 616
* 530 448
* 609 457
+ 618 619
+ 617 620
* 621 621
+ 614 622
* 449 145
+ 624 545
* 168 172
+ 626 547
+ 625 627
* 628 628
* 449 147
+ 537 630
+ 393 536
+ 631 632
* 633 633
+ 629 634
* 530 635
* 633 628
* 628 633
+ 637 638
* 609 639
+ 636 640
+ 623 641
+ 642 17
* 621 613
* 613 621
+ 644 645
* 609 635
* 530 639
+ 647 648
+ 646 649
+ 650 128
= 643 651
+ 642 1
+ 650 5
= 653 654
imp 150 655
imp 652 656
all 657
all 658
all 659
* 530 169
+ 661 607
v n14
* 663 529
* 609 538
+ 664 665
+ 662 666
* 667 667
* 449 169
* 530 172
+ 669 670
* 609 529
* 663 538
+ 672 673
+ 671 674
* 675 675
+ 668 676
* 530 173
+ 678 624
* 356 169
+ 680 626
+ 679 681
* 682 682
* 530 145
+ 616 684
+ 170 615
+ 685 686
* 687 687
+ 683 688
* 609 689
* 687 682
* 682 687
+ 691 692
* 663 693
+ 690 694
+ 677 695
+ 696 17
= 697 148
+ 696 1
= 699 152
imp 150 700
imp 698 701
all 702
all 703
all 704
all 705
spec 160 226 349
spec 706 272 707
spec 660 275 708
spec 606 264 709
spec 527 51 710
spec 446 0 711
= 584 0
= 393 0
= 398 0
= 214 0
= 70 0
+ 181 188
* 356 718
+ 215 204
* 168 720
+ 719 721
+ 355 722
* 723 723
* 168 718
* 356 720
+ 725 726
+ 366 727
* 728 728
+ 724 729
+ 373 212
+ 731 376
* 732 732
* 169 1
+ 195 734
+ 735 381
* 736 736
+ 733 737
* 168 738
* 736 732
* 732 736
+ 740 741
* 356 742
+ 739 743
+ 730 744
+ 239 242
* 168 746
* 1 17
+ 748 70
* 356 749
+ 747 750
+ 403 751
* 402 752
* 356 746
* 168 749
+ 754 755
+ 419 756
* 417 757
+ 753 758
+ 745 759
* 728 723
* 723 728
+ 761 762
* 356 738
* 168 742
+ 764 765
+ 763 766
* 417 752
* 402 757
+ 768 769
+ 767 770
= 760 771
imp 717 772
imp 716 773
imp 715 774
imp 714 775
imp 713 776
* 449 356
= 778 0
* 449 205
* 356 213
+ 780 781
+ 448 782
* 783 783
* 356 205
* 449 213
+ 785 786
+ 457 787
* 788 788
+ 784 789
* 168 5
+ 791 734
+ 792 467
* 793 793
* 168 1
+ 379 795
+ 796 472
* 797 797
+ 794 798
* 356 799
* 797 793
* 793 797
+ 801 802
* 449 803
+ 800 804
+ 790 805
* 356 243
* 449 245
+ 807 808
+ 231 809
* 488 810
* 449 243
* 356 245
+ 812 813
+ 234 814
* 499 815
+ 811 816
+ 806 817
* 788 783
* 783 788
+ 819 820
* 449 799
* 356 803
+ 822 823
+ 821 824
* 499 810
* 488 815
+ 826 827
+ 825 828
= 818 829
imp 162 830
imp 177 831
imp 175 832
imp 171 833
imp 779 834
all 835
* 530 449
= 837 0
= 181 0
+ 528 470
+ 379 212
* 530 841
+ 203 734
* 449 843
+ 842 844
+ 840 845
* 846 846
* 356 17
+ 536 848
* 449 841
* 530 843
+ 850 851
+ 849 852
* 853 853
+ 847 854
* 356 5
+ 856 795
+ 547 195
+ 857 858
* 859 859
* 356 1
+ 791 861
+ 174 373
+ 862 863
* 864 864
+ 860 865
* 449 866
* 864 859
* 859 864
+ 868 869
* 530 870
+ 867 871
+ 855 872
+ 251 239
* 530 245
+ 812 875
+ 874 876
* 589 877
* 17 173
+ 879 181
* 530 243
+ 881 808
+ 880 882
* 577 883
+ 878 884
+ 873 885
* 853 846
* 846 853
+ 887 888
* 530 866
* 449 870
+ 890 891
+ 889 892
* 577 877
* 589 883
+ 894 895
+ 893 896
= 886 897
imp 162 898
imp 839 899
imp 714 900
imp 713 901
imp 838 902
all 903
all 904
* 609 530
= 906 0
* 449 128
+ 908 848
* 609 792
* 530 796
+ 910 911
+ 909 912
* 913 913
* 449 17
+ 551 915
* 530 792
* 609 796
+ 917 918
+ 916 919
* 920 920
+ 914 921
* 449 5
+ 923 861
+ 924 465
* 925 925
* 449 1
+ 856 927
+ 928 471
* 929 929
+ 926 930
* 530 931
* 929 925
* 925 929
+ 933 934
* 609 935
+ 932 936
+ 922 937
* 356 449
+ 939 778
* 609 495
* 530 484
+ 941 942
+ 940 943
* 609 245
+ 881 945
+ 240 946
* 944 947
* 449 449
+ 949 572
* 530 495
* 609 484
+ 951 952
+ 950 953
* 609 243
+ 955 875
+ 258 956
* 954 957
+ 948 958
+ 938 959
* 920 913
* 913 920
+ 961 962
* 609 931
* 530 935
+ 964 965
+ 963 966
* 954 947
* 944 957
+ 968 969
+ 967 970
= 960 971
imp 162 972
imp 179 973
imp 171 974
imp 779 975
imp 907 976
all 977
all 978
all 979
* 663 609
= 981 0
= 545 0
* 530 128
+ 984 915
+ 856 184
* 663 986
+ 187 861
* 609 988
+ 987 989
+ 985 990
* 991 991
* 530 17
+ 908 993
* 609 986
* 663 988
+ 995 996
+ 994 997
* 998 998
+ 992 999
* 530 5
+ 1001 927
+ 551 207
+ 1002 1003
* 1004 1004
* 530 1
+ 923 1006
+ 214 848
+ 1007 1008
* 1009 1009
+ 1005 1010
* 609 1011
* 1009 1004
* 1004 1009
+ 1013 1014
* 663 1015
+ 1012 1016
+ 1000 1017
* 449 530
+ 1019 837
+ 572 230
* 663 1021
* 147 356
+ 1023 545
* 609 1024
+ 1022 1025
+ 1020 1026
* 663 245
+ 955 1028
+ 240 1029
* 1027 1030
* 530 530
+ 1032 949
* 609 1021
* 663 1024
+ 1034 1035
+ 1033 1036
* 663 243
+ 1038 945
+ 258 1039
* 1037 1040
+ 1031 1041
+ 1018 1042
* 998 991
* 991 998
+ 1044 1045
* 663 1011
* 609 1015
+ 1047 1048
+ 1046 1049
* 1037 1030
* 1027 1040
+ 1051 1052
+ 1050 1053
= 1043 1054
imp 162 1055
imp 179 1056
imp 983 1057
imp 838 1058
imp 982 1059
all 1060
all 1061
all 1062
all 1063
v n15
* 1065 663
= 1066 0
* 609 128
+ 1068 993
* 1065 185
* 663 189
+ 1070 1071
+ 1069 1072
* 1073 1073
* 609 17
+ 984 1075
* 663 185
* 1065 189
+ 1077 1078
+ 1076 1079
* 1080 1080
+ 1074 1081
* 609 5
+ 1083 1006
+ 1084 208
* 1085 1085
* 609 1
+ 1001 1087
+ 1088 216
* 1089 1089
+ 1086 1090
* 663 1091
* 1089 1085
* 1085 1089
+ 1093 1094
* 1065 1095
+ 1092 1096
+ 1082 1097
* 530 609
+ 1099 906
* 1065 231
* 663 234
+ 1101 1102
+ 1100 1103
* 1065 245
+ 1038 1105
+ 240 1106
* 1104 1107
* 609 609
+ 1109 1032
* 663 231
* 1065 234
+ 1111 1112
+ 1110 1113
* 1065 243
+ 1115 1028
+ 258 1116
* 1114 1117
+ 1108 1118
+ 1098 1119
* 1080 1073
* 1073 1080
+ 1121 1122
* 1065 1091
* 663 1095
+ 1124 1125
+ 1123 1126
* 1114 1107
* 1104 1117
+ 1128 1129
+ 1127 1130
= 1120 1131
imp 162 1132
imp 179 1133
imp 177 1134
imp 907 1135
imp 1067 1136
all 1137
all 1138
all 1139
all 1140
all 1141
v n16
* 1143 1065
= 1144 0
* 663 173
= 1146 0
* 663 128
+ 1148 181
* 1143 185
+ 1150 1078
+ 1149 1151
* 1152 1152
* 663 17
+ 194 1154
* 1143 189
+ 1070 1156
+ 1155 1157
* 1158 1158
+ 1153 1159
* 663 5
+ 1161 204
+ 1162 208
* 1163 1163
* 663 1
+ 211 1165
+ 1166 216
* 1167 1167
+ 1164 1168
* 1065 1169
* 1167 1163
* 1163 1167
+ 1171 1172
* 1143 1173
+ 1170 1174
+ 1160 1175
* 173 663
+ 1177 1146
* 1143 231
+ 1179 1112
+ 1178 1180
* 1143 245
+ 1115 1182
+ 240 1183
* 1181 1184
* 663 663
+ 1186 251
* 1143 234
+ 1101 1188
+ 1187 1189
* 1143 243
+ 1191 1105
+ 258 1192
* 1190 1193
+ 1185 1194
+ 1176 1195
* 1158 1152
* 1152 1158
+ 1197 1198
* 1143 1169
* 1065 1173
+ 1200 1201
+ 1199 1202
* 1190 1184
* 1181 1193
+ 1204 1205
+ 1203 1206
= 1196 1207
imp 162 1208
imp 179 1209
imp 177 1210
imp 1147 1211
imp 1145 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
v n17
* 1220 1143
= 1221 0
* 1220 185
+ 1223 1156
+ 182 1224
* 1225 1225
* 1220 189
+ 1150 1227
+ 196 1228
* 1229 1229
+ 1226 1230
* 1143 219
* 1220 223
+ 1232 1233
+ 1231 1234
* 1220 231
+ 1236 1188
+ 228 1237
* 1220 245
+ 1191 1239
+ 240 1240
* 1238 1241
* 1220 234
+ 1179 1243
+ 252 1244
* 1220 243
+ 1246 1182
+ 258 1247
* 1245 1248
+ 1242 1249
+ 1235 1250
* 1229 1225
* 1225 1229
+ 1252 1253
* 1220 219
* 1143 223
+ 1255 1256
+ 1254 1257
* 1245 1241
* 1238 1248
+ 1259 1260
+ 1258 1261
= 1251 1262
imp 162 1263
imp 179 1264
imp 177 1265
imp 175 1266
imp 1222 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
v n18
* 1276 169
= 1277 0
* 1276 185
+ 1279 190
+ 182 1280
* 1281 1281
* 1276 189
+ 197 1283
+ 196 1284
* 1285 1285
+ 1282 1286
* 1276 223
+ 220 1288
+ 1287 1289
* 1276 231
+ 1291 235
+ 228 1292
* 1276 245
+ 244 1294
+ 240 1295
* 1293 1296
* 1276 234
+ 253 1298
+ 252 1299
* 1276 243
+ 1301 260
+ 258 1302
* 1300 1303
+ 1297 1304
+ 1290 1305
* 1285 1281
* 1281 1285
+ 1307 1308
* 1276 219
+ 1310 270
+ 1309 1311
* 1300 1296
* 1293 1303
+ 1313 1314
+ 1312 1315
= 1306 1316
imp 162 1317
imp 179 1318
imp 177 1319
imp 175 1320
imp 1278 1321
all 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
all 1329
spec 291 168 349
spec 1330 169 1331
spec 1275 172 1332
spec 1219 173 1333
spec 1142 145 1334
spec 1064 147 1335
spec 980 128 1336
spec 905 17 1337
spec 836 5 1338
spec 777 1 1339
mp 171 1340 349
mp 175 1341 349
mp 177 1342 349
mp 179 1343 349
mp 162 1344 349
mp 277 712 1345
* 51 51
* 0 0
+ 1347 1348
+ 1349 0
* 0 51
* 51 0
+ 1351 1352
+ 1353 51
= 1350 1354
+ 275 1353
+ 264 1349
= 1356 1357
+ 436 1353
+ 425 1349
= 1359 1360
+ 1349 1
= 1362 1354
imp 1363 441
imp 1361 1364
+ 516 1353
+ 505 1349
= 1366 1367
+ 1353 5
= 1362 1369
imp 1370 521
imp 1368 1371
all 1372
+ 595 17
* 589 581
* 577 593
+ 1375 1376
+ 1377 1349
= 1374 1378
= 1362 18
+ 1377 5
= 598 1381
imp 1380 1382
imp 1379 1383
all 1384
all 1385
* 530 231
* 609 234
+ 1387 1388
+ 252 1389
* 954 1390
* 609 231
* 530 234
+ 1392 1393
+ 228 1394
* 944 1395
+ 1391 1396
+ 1397 17
* 944 1390
* 954 1395
+ 1399 1400
+ 1401 128
= 1398 1402
+ 1397 1
+ 1401 5
= 1404 1405
imp 150 1406
imp 1403 1407
all 1408
all 1409
all 1410
* 609 573
* 663 585
+ 1412 1413
+ 1033 1414
* 609 395
* 663 399
+ 1416 1417
+ 413 1418
* 1415 1419
* 663 573
* 609 585
+ 1421 1422
+ 1020 1423
* 663 395
* 609 399
+ 1425 1426
+ 394 1427
* 1424 1428
+ 1420 1429
+ 1430 17
= 1431 148
+ 1430 1
= 1433 152
imp 150 1434
imp 1432 1435
all 1436
all 1437
all 1438
all 1439
spec 160 275 349
spec 1440 264 1441
spec 1411 1349 1442
spec 1386 1353 1443
spec 1373 51 1444
spec 1365 0 1445
+ 417 0
+ 402 51
= 1447 1448
+ 410 1
+ 423 51
= 1450 1451
+ 1351 55
+ 436 1453
+ 1347 48
+ 425 1455
= 1454 1456
imp 1452 1457
imp 1449 1458
+ 499 0
+ 488 51
= 1460 1461
+ 492 1
+ 503 5
= 1463 1464
* 0 5
+ 1466 55
+ 516 1467
* 51 5
+ 1469 48
+ 505 1470
= 1468 1471
imp 1465 1472
imp 1462 1473
all 1474
+ 577 0
+ 589 51
= 1476 1477
+ 581 1
= 1479 18
* 589 17
+ 582 1481
+ 1482 1467
* 577 17
+ 1375 1484
+ 1485 1470
= 1483 1486
imp 1480 1487
imp 1478 1488
all 1489
all 1490
+ 954 0
+ 944 51
= 1492 1493
* 954 128
* 944 17
+ 1495 1496
+ 1497 1467
* 944 128
* 954 17
+ 1499 1500
+ 1501 1470
= 1498 1502
imp 150 1503
imp 1494 1504
all 1505
all 1506
all 1507
+ 1415 147
+ 1424 51
= 1509 1510
* 1415 128
* 1424 17
+ 1512 1513
+ 187 55
+ 1514 1515
* 1424 128
* 1415 17
+ 1517 1518
+ 1469 184
+ 1519 1520
= 1516 1521
imp 150 1522
imp 1511 1523
all 1524
all 1525
all 1526
all 1527
* 663 950
* 1065 940
+ 1529 1530
+ 1110 1531
+ 1532 147
* 1065 950
* 663 940
+ 1534 1535
+ 1100 1536
+ 1537 145
= 1533 1538
* 1532 128
* 1537 17
+ 1540 1541
+ 1542 189
* 1537 128
* 1532 17
+ 1544 1545
+ 1546 185
= 1543 1547
imp 150 1548
imp 1539 1549
all 1550
all 1551
all 1552
all 1553
all 1554
+ 1186 1109
* 1065 1033
* 1143 1020
+ 1557 1558
+ 1556 1559
+ 1560 147
= 1561 308
* 1560 128
+ 1563 181
+ 1564 189
* 1560 17
+ 194 1566
+ 1567 185
= 1565 1568
imp 150 1569
imp 1562 1570
all 1571
all 1572
all 1573
all 1574
all 1575
all 1576
spec 321 256 349
spec 1577 237 1578
spec 1555 51 1579
spec 1528 0 1580
spec 1508 248 1581
spec 1491 262 1582
spec 1475 51 1583
spec 1459 0 1584
mp 325 1585 349
mp 328 1586 349
mp 1358 1446 1587
= 1350 1
= 1 1354
= 1354 1
+ 0 51
spec 3 51 349
+ 1 51
= 1354 1594
= 1353 1
+ 0 0
add0 0
law 1598
+ 0 1352
= 1600 2
mul0 51
law 1602
refl 1600
law 1604
subst 1601 1352 0 1603 1605
+ 1 1352
= 1353 1607
spec 49 51 349
refl 1353
law 1610
subst 1608 1351 0 1609 1611
subst 1596 1600 1597 1606 1612
subst 1596 1597 0 1599 1613
refl 1354
law 1615
subst 1595 1353 0 1614 1616
subst 1591 1592 51 1593 1617
subst 1590 1354 51 1618 1616
+ 51 0
add0 51
law 1621
+ 1 0
= 1350 1623
= 1349 1
+ 51 1348
+ 51 1
= 1626 1627
mul0 0
law 1629
refl 1626
law 1631
subst 1628 1348 0 1630 1632
+ 1 1348
= 1349 1634
spec 56 51 349
refl 1349
law 1637
subst 1635 1347 51 1636 1638
subst 1625 1626 1620 1633 1639
subst 1625 1620 51 1622 1640
refl 1350
law 1642
subst 1624 1349 51 1641 1643
subst 1589 1620 51 1622 1644
subst 1589 51 1354 1619 1645
mp 1355 1588 1646
mp 353 1346 1647
intro 1648
intro 1649
intro 1650
intro 1651
intro 1652
intro 1653
intro 1654
gen 1655
gen 1656
gen 1657
gen 1658
gen 1659
gen 1660
gen 1661
gen 1662
gen 1663
gen 1664
mp 348 350 1665
intro 1666
+ 208 189
+ 216 185
= 1668 1669
+ 182 216
+ 196 208
= 1671 1672
+ 355 381
+ 366 376
= 1674 1675
+ 376 1
+ 381 357
= 1677 1678
+ 355 1
+ 366 357
= 1680 1681
imp 1679 1682
imp 1676 1683
+ 448 472
+ 457 467
= 1685 1686
+ 467 1
+ 472 5
= 1688 1689
+ 448 1
+ 457 5
= 1691 1692
imp 1690 1693
imp 1687 1694
all 1695
+ 529 17
+ 538 548
= 1697 1698
+ 548 1
= 1700 18
+ 529 1
+ 538 5
= 1702 1703
imp 1701 1704
imp 1699 1705
all 1706
all 1707
+ 608 17
+ 617 128
= 1709 1710
+ 608 1
+ 617 5
= 1712 1713
imp 150 1714
imp 1711 1715
all 1716
all 1717
all 1718
+ 662 17
= 1720 148
+ 662 1
= 1722 152
imp 150 1723
imp 1721 1724
all 1725
all 1726
all 1727
all 1728
spec 160 182 349
spec 1729 196 1730
spec 1719 208 1731
spec 1708 216 1732
spec 1696 185 1733
spec 1684 189 1734
+ 169 145
+ 172 173
= 1736 1737
+ 354 212
+ 176 204
+ 1739 1740
+ 364 734
+ 375 188
+ 1742 1743
= 1741 1744
imp 1738 1745
+ 168 173
+ 169 172
= 1747 1748
+ 792 213
+ 796 205
= 1750 1751
imp 1749 1752
all 1753
+ 356 17
+ 168 169
= 1755 1756
+ 69 734
+ 857 1758
+ 379 70
+ 862 1760
= 1759 1761
imp 1757 1762
all 1763
all 1764
+ 449 17
+ 356 128
= 1766 1767
+ 924 294
+ 928 297
= 1769 1770
imp 1768 1771
all 1772
all 1773
all 1774
+ 530 17
= 1776 148
+ 1001 184
+ 1778 294
+ 187 1006
+ 1780 297
= 1779 1781
imp 1777 1782
all 1783
all 1784
all 1785
all 1786
spec 305 172 349
spec 1787 173 1788
spec 1775 145 1789
spec 1765 147 1790
spec 1754 128 1791
spec 1746 17 1792
mp 309 1793 349
mp 1673 1735 1794
* 128 145
* 17 147
+ 1796 1797
+ 1798 189
* 17 145
+ 1800 418
+ 1801 185
= 1799 1802
+ 208 1801
+ 216 1798
= 1804 1805
* 128 173
+ 1807 233
+ 376 1808
* 147 173
+ 1810 1796
+ 381 1811
= 1809 1812
+ 1811 1
+ 1808 357
= 1814 1815
imp 1816 1679
imp 1813 1817
* 147 172
+ 1819 397
+ 467 1820
* 145 172
+ 1822 1810
+ 472 1823
= 1821 1824
+ 1823 1
+ 1820 5
= 1826 1827
imp 1828 1690
imp 1825 1829
all 1830
+ 548 17
* 173 169
+ 1833 1822
+ 553 1834
= 1832 1835
+ 1834 1
= 1837 18
+ 553 5
= 1700 1839
imp 1838 1840
imp 1836 1841
all 1842
all 1843
+ 627 17
+ 632 128
= 1845 1846
+ 627 1
+ 632 5
= 1848 1849
imp 150 1850
imp 1847 1851
all 1852
all 1853
all 1854
+ 681 17
= 1856 148
+ 681 1
= 1858 152
imp 150 1859
imp 1857 1860
all 1861
all 1862
all 1863
all 1864
spec 160 208 349
spec 1865 216 1866
spec 1855 1798 1867
spec 1844 1801 1868
spec 1831 185 1869
spec 1818 189 1870
= 1809 1
+ 418 1796
+ 1800 1873
+ 1797 1874
= 1 1812
= 1812 1
+ 1797 1796
+ 1801 1878
+ 1796 1810
+ 1808 1880
= 1881 1
+ 1797 1873
+ 1800 1883
+ 1796 1
+ 1807 1885
+ 1807 1
+ 1796 1887
= 1886 1888
+ 1819 8
+ 1819 1
+ 5 1891
= 1890 1892
all 1893
spec 34 1800 349
spec 1894 1797 1895
spec 1889 1873 1896
+ 418 1878
+ 1800 1898
+ 233 1880
+ 1807 1900
= 1901 1887
+ 233 1885
+ 233 1
+ 1796 1904
= 1903 1905
+ 397 8
+ 397 1
+ 5 1908
= 1907 1909
all 1910
spec 34 418 349
spec 1911 1797 1912
spec 1906 1796 1913
refl 1899
law 1915
subst 1902 1898 1883 1914 1916
+ 1808 1
+ 1807 1904
= 1918 1919
+ 1819 5
+ 1921 1
= 1922 1890
all 1923
spec 23 1800 349
spec 1924 418 1925
spec 1920 1878 1926
subst 1882 1899 1884 1917 1927
subst 1882 1884 1875 1897 1928
+ 1801 1798
+ 1808 1811
= 1931 1918
+ 1810 1
+ 1 1810
= 1933 1934
spec 15 1796 349
spec 1935 1797 1936
refl 1930
law 1938
subst 1932 1798 1878 1937 1939
+ 1 1811
= 1812 1941
= 381 1
+ 418 1800
+ 1 233
= 1904 1945
spec 15 418 349
spec 1946 1800 1947
+ 418 215
+ 233 194
= 1950 1904
* 1 173
= 204 1952
spec 66 145 349
spec 1953 17 1954
refl 1949
law 1956
subst 1951 215 1800 1955 1957
+ 1 194
= 381 1959
* 1 145
= 188 1961
spec 66 147 349
spec 1962 128 1963
refl 216
law 1965
subst 1960 214 418 1964 1966
subst 1943 1949 1944 1958 1967
subst 1943 1944 1801 1948 1968
refl 1805
law 1970
subst 1942 216 1801 1969 1971
subst 1877 1930 1879 1940 1972
subst 1877 1879 1875 1929 1973
subst 1876 1805 1875 1974 1971
+ 1878 1801
+ 1880 1808
= 1977 1
+ 1796 1801
+ 1797 1979
+ 1810 1808
+ 1796 1981
= 1982 1885
= 1981 1
+ 1796 418
+ 1800 1985
+ 1810 233
+ 1807 1987
= 1988 1887
spec 1935 418 1936
refl 1986
law 1991
subst 1989 1985 1873 1990 1992
+ 1810 1887
+ 1807 1933
= 1994 1995
+ 1822 8
+ 1822 1
+ 5 1998
= 1997 1999
all 2000
spec 34 1796 349
spec 2001 1800 2002
spec 1996 418 2003
subst 1984 1986 1874 1993 2004
refl 1980
law 2006
subst 1983 1979 1874 2005 2007
+ 1880 1
+ 1796 1933
= 2009 2010
+ 1810 5
+ 2012 1
+ 1810 8
= 2013 2014
all 2015
spec 23 1797 349
spec 2016 1796 2017
spec 2011 1801 2018
subst 1978 1980 1875 2008 2019
+ 1 1808
= 1809 2021
= 376 1
+ 1796 207
+ 1810 206
= 2025 1933
spec 1962 17 1963
refl 2024
law 2028
subst 2026 207 1797 2027 2029
+ 1 206
= 376 2031
spec 1953 128 1954
refl 208
law 2034
subst 2032 206 1796 2033 2035
subst 2023 2024 1798 2030 2036
subst 2023 1798 1878 1937 2037
refl 1804
law 2039
subst 2022 208 1878 2038 2040
subst 1872 1976 1875 2020 2041
subst 1872 1875 1805 1975 2042
mp 1806 1871 2043
* 5 145
* 1 147
+ 2045 2046
+ 2047 189
* 5 147
+ 1961 2049
+ 2050 185
= 2048 2051
+ 1798 2050
+ 1801 2047
= 2053 2054
* 5 173
+ 2056 1800
+ 1811 2057
+ 879 2045
+ 1808 2059
= 2058 2060
+ 2059 1
+ 2057 357
= 2062 2063
imp 2064 1816
imp 2061 2065
* 17 172
+ 2067 1807
+ 1823 2068
* 128 172
+ 2070 879
+ 1820 2071
= 2069 2072
+ 2071 1
+ 2068 5
= 2074 2075
imp 2076 1828
imp 2073 2077
all 2078
+ 1834 17
* 145 169
+ 2081 227
* 147 169
+ 2083 2070
+ 2082 2084
= 2080 2085
+ 2084 1
= 2087 18
+ 2082 5
= 1837 2089
imp 2088 2090
imp 2086 2091
all 2092
all 2093
* 172 168
+ 2095 1833
+ 2096 17
* 173 168
+ 2098 392
+ 2099 128
= 2097 2100
+ 2096 1
+ 2099 5
= 2102 2103
imp 150 2104
imp 2101 2105
all 2106
all 2107
all 2108
* 169 356
+ 2110 2095
+ 2111 17
= 2112 148
+ 2111 1
= 2114 152
imp 150 2115
imp 2113 2116
all 2117
all 2118
all 2119
all 2120
spec 160 1798 349
spec 2121 1801 2122
spec 2109 2047 2123
spec 2094 2050 2124
spec 2079 185 2125
spec 2066 189 2126
+ 128 17
= 152 2128
+ 1810 293
+ 2056 70
+ 2130 2131
+ 1807 184
+ 879 59
+ 2133 2134
= 2132 2135
imp 2129 2136
+ 173 17
+ 145 147
= 2138 2139
+ 211 188
+ 69 184
+ 2141 2142
+ 183 204
+ 187 70
+ 2144 2145
= 2143 2146
imp 2140 2147
all 2148
all 2149
+ 172 17
+ 173 128
= 2151 2152
+ 205 294
+ 213 297
= 2154 2155
imp 2153 2156
all 2157
all 2158
all 2159
+ 169 17
= 2161 148
+ 379 184
+ 2163 294
+ 187 734
+ 2165 297
= 2164 2166
imp 2162 2167
all 2168
all 2169
all 2170
all 2171
spec 305 128 349
spec 2172 17 2173
spec 2160 5 2174
spec 2150 1 2175
spec 301 145 2176
spec 2137 147 2177
mp 150 2178 349
mp 2055 2127 2179
+ 2059 359
= 2181 1
+ 2049 2045
+ 1961 2183
+ 2046 2184
= 1 2063
= 2063 1
+ 2046 2045
+ 2050 2188
+ 2045 879
+ 2057 2190
= 2191 1
+ 2046 2183
+ 1961 2193
+ 2045 1
+ 2056 2195
+ 2056 1
+ 2045 2197
= 2196 2198
+ 2067 8
+ 2067 1
+ 5 2201
= 2200 2202
all 2203
spec 34 1961 349
spec 2204 2046 2205
spec 2199 2183 2206
+ 2049 2188
+ 1961 2208
+ 1800 2190
+ 2056 2210
= 2211 2197
+ 1800 2195
+ 1800 1
+ 2045 2214
= 2213 2215
+ 1807 8
+ 5 1887
= 2217 2218
all 2219
spec 34 2049 349
spec 2220 2046 2221
spec 2216 2045 2222
refl 2209
law 2224
subst 2212 2208 2193 2223 2225
+ 2057 1
+ 2056 2214
= 2227 2228
+ 2067 5
+ 2230 1
= 2231 2200
all 2232
spec 23 1961 349
spec 2233 2049 2234
spec 2229 2188 2235
subst 2192 2209 2194 2226 2236
subst 2192 2194 2185 2207 2237
= 2063 2227
= 357 1
+ 879 1
+ 1 879
= 2241 2242
spec 15 2045 349
spec 2243 2046 2244
+ 2045 184
+ 879 183
= 2247 2241
spec 1962 1 1963
refl 2246
law 2250
subst 2248 184 2046 2249 2251
+ 1 183
= 357 2253
spec 1953 5 1954
refl 185
law 2256
subst 2254 183 2045 2255 2257
subst 2240 2246 2047 2252 2258
subst 2240 2047 2188 2245 2259
refl 2051
law 2261
subst 2239 185 2188 2260 2262
subst 2187 2189 2185 2238 2263
subst 2186 2051 2185 2264 2262
+ 2188 2050
+ 2190 2057
= 2267 1
+ 2045 2050
+ 2046 2269
+ 879 2057
+ 2045 2271
= 2272 2195
= 2271 1
+ 2045 2049
+ 1961 2275
+ 879 1800
+ 2056 2277
= 2278 2197
spec 2243 2049 2244
refl 2276
law 2281
subst 2279 2275 2183 2280 2282
+ 879 2197
+ 2056 2241
= 2284 2285
+ 2070 8
+ 2070 1
+ 5 2288
= 2287 2289
all 2290
spec 34 2045 349
spec 2291 1961 2292
spec 2286 2049 2293
subst 2274 2276 2184 2283 2294
refl 2270
law 2296
subst 2273 2269 2184 2295 2297
+ 2190 1
+ 2045 2241
= 2299 2300
+ 879 5
+ 2302 1
+ 879 8
= 2303 2304
all 2305
spec 23 2046 349
spec 2306 2045 2307
spec 2301 2050 2308
subst 2268 2270 2185 2298 2309
+ 2188 189
+ 2190 359
= 2312 2299
= 359 1
+ 2049 1961
+ 1 1800
= 2214 2316
spec 15 2049 349
spec 2317 1961 2318
+ 2049 188
+ 1800 211
= 2321 2214
spec 1953 1 1954
refl 2320
law 2324
subst 2322 188 1961 2323 2325
+ 1 211
= 359 2327
spec 1962 5 1963
refl 189
law 2330
subst 2328 187 2049 2329 2331
subst 2314 2320 2315 2326 2332
subst 2314 2315 2050 2319 2333
refl 2311
law 2335
subst 2313 189 2050 2334 2336
+ 1 359
= 2181 2338
refl 2048
law 2340
subst 2339 2047 2188 2245 2341
subst 2182 2311 2266 2337 2342
subst 2182 2266 2185 2310 2343
subst 2182 2185 2051 2265 2344
mp 2052 2180 2345
mp 1803 2044 2346
mp 1670 1795 2347
intro 2348
intro 2349
gen 2350
gen 2351
gen 2352
gen 2353
gen 2354
gen 2355
gen 2356
gen 2357
mp 322 1667 2358
intro 2359
+ 178 187
+ 357 2361
= 2362 1
* 146 5
* 148 1
+ 2364 2365
* 2152 17
* 2139 5
+ 2367 2368
= 2369 1
* 148 5
+ 2371 2365
* 2139 17
+ 2373 2368
= 2374 1
* 146 1
+ 2371 2376
* 2152 5
+ 2373 2378
= 2379 1
* 5 128
+ 2381 2049
+ 1961 2382
+ 748 2383
+ 207 296
+ 359 2385
= 1 2386
= 2386 1
+ 748 2381
+ 2050 2389
+ 2381 1797
+ 2057 2391
= 2392 1
+ 748 2382
+ 1961 2394
+ 2381 1
+ 2056 2396
+ 2381 2197
= 2397 2398
spec 2204 748 2205
spec 2399 2382 2400
+ 2049 2389
+ 1961 2402
+ 1800 2391
+ 2056 2404
= 2405 2197
= 2404 1
+ 2049 2381
+ 748 2408
+ 1800 1797
+ 2381 2410
= 2411 2396
spec 2317 2381 2318
refl 2409
law 2414
subst 2412 2408 2382 2413 2415
+ 1800 2396
+ 2381 2214
= 2417 2418
spec 2220 748 2221
spec 2419 2381 2420
subst 2407 2409 2394 2416 2421
refl 2403
law 2423
subst 2406 2402 2394 2422 2424
spec 2229 2389 2235
subst 2393 2403 2395 2425 2426
subst 2393 2395 2384 2401 2427
+ 2050 297
+ 2057 2385
= 2430 2227
= 2385 1
+ 2381 748
+ 1797 1
+ 1 1797
= 2434 2435
spec 15 2381 349
spec 2436 748 2437
+ 2381 70
+ 1797 296
= 2440 2434
* 1 128
= 293 2442
spec 66 17 349
spec 2443 1 2444
refl 2439
law 2446
subst 2441 70 748 2445 2447
+ 1 296
= 2385 2449
= 184 2046
spec 66 128 349
spec 2451 5 2452
refl 297
law 2454
subst 2450 296 2381 2453 2455
subst 2432 2439 2433 2448 2456
subst 2432 2433 2389 2438 2457
refl 2429
law 2459
subst 2431 297 2389 2458 2460
+ 1 2385
= 2386 2462
refl 298
law 2464
subst 2463 189 2050 2334 2465
subst 2388 2429 2390 2461 2466
subst 2388 2390 2384 2428 2467
subst 2387 298 2384 2468 2465
+ 748 1961
+ 2382 2470
+ 1797 1800
+ 2381 2056
+ 2472 2473
= 2474 1
+ 748 2050
+ 2381 2476
+ 2381 2057
+ 1797 2478
= 2479 1
+ 2381 2050
+ 748 2481
+ 1797 2057
+ 2381 2483
= 2484 2396
+ 1797 2197
+ 2056 2434
= 2486 2487
+ 1796 8
+ 5 1885
= 2489 2490
all 2491
spec 34 2381 349
spec 2492 1961 2493
spec 2488 2049 2494
refl 2482
law 2496
subst 2485 2481 2383 2495 2497
+ 1797 2396
+ 2381 2434
= 2499 2500
spec 2492 748 2493
spec 2501 2050 2502
subst 2480 2482 2384 2498 2503
+ 2049 2470
+ 2381 2505
+ 1800 2473
+ 1797 2507
= 2508 2434
= 2507 1
+ 748 2315
+ 1800 2056
+ 2381 2512
= 2513 2396
refl 2511
law 2515
subst 2514 2315 2050 2319 2516
spec 2419 1961 2420
subst 2510 2511 2476 2517 2518
refl 2506
law 2520
subst 2509 2505 2476 2519 2521
+ 2472 1
+ 1797 2214
= 2523 2524
+ 1796 5
+ 2526 1
= 2527 2489
all 2528
spec 23 2381 349
spec 2529 2049 2530
spec 2525 2470 2531
subst 2475 2506 2477 2522 2532
subst 2475 2477 2384 2504 2533
+ 2382 2376
+ 2472 2378
= 2536 2523
= 2378 1
+ 17 145
* 2539 1
+ 128 173
* 2541 5
= 2542 1
+ 70 188
+ 296 211
= 2545 1
+ 748 188
+ 2381 211
= 2548 2396
refl 2547
law 2550
subst 2549 188 1961 2323 2551
= 2545 2327
refl 2544
law 2554
subst 2553 70 748 2445 2555
subst 2546 2547 2470 2552 2556
* 2541 1
+ 293 204
= 2558 2559
* 152 1
+ 184 59
= 2561 2562
all 2563
spec 80 17 349
spec 2564 145 2565
spec 2560 1 2566
subst 2543 2544 2470 2557 2567
= 2378 64
+ 173 1
+ 1 173
= 2570 2571
spec 15 145 349
spec 2572 17 2573
refl 2376
law 2575
subst 2569 146 2539 2574 2576
subst 2538 2540 2470 2568 2577
refl 2535
law 2579
subst 2537 2376 2470 2578 2580
+ 1 2378
= 2379 2582
= 2373 1
+ 128 147
* 2585 5
+ 147 145
* 2587 17
= 2588 1
+ 296 187
+ 207 215
= 2591 1
+ 2381 187
+ 1797 215
= 2594 2434
refl 2593
law 2596
subst 2595 187 2049 2329 2597
+ 1 215
= 2591 2599
refl 2590
law 2601
subst 2600 296 2381 2453 2602
subst 2592 2593 2382 2598 2603
* 2587 1
+ 184 188
= 2605 2606
+ 145 5
* 2608 1
+ 188 59
= 2609 2610
all 2611
spec 80 128 349
spec 2612 147 2613
spec 2607 5 2614
subst 2589 2590 2382 2604 2615
= 2373 748
+ 1 145
= 151 2618
spec 15 147 349
spec 2619 128 2620
refl 2371
law 2622
subst 2617 148 2585 2621 2623
subst 2584 2586 2382 2616 2624
refl 2377
law 2626
subst 2583 2371 2382 2625 2627
subst 2380 2535 2471 2581 2628
subst 2380 2471 2384 2534 2629
subst 2380 2384 298 2469 2630
+ 2373 64
= 2374 2632
= 1 2152
refl 146
law 2635
subst 2634 146 148 349 2636
refl 2372
law 2638
subst 2633 148 146 2637 2639
subst 2375 2377 298 2631 2640
+ 748 2368
= 2369 2642
refl 2366
law 2644
subst 2643 146 148 349 2645
subst 2370 2372 298 2641 2646
+ 406 2045
+ 2046 2648
+ 2442 2649
= 1 2369
+ 2442 2046
+ 2648 2652
+ 257 879
+ 2654 2183
= 2655 1
+ 2442 2188
+ 406 2657
+ 2049 2190
+ 257 2659
= 2660 1
+ 406 2188
+ 2442 2662
+ 257 2190
+ 2049 2664
+ 2049 1
= 2665 2666
+ 257 2195
+ 257 1
+ 2045 2669
= 2668 2670
+ 418 8
+ 418 1
+ 5 2673
= 2672 2674
all 2675
spec 34 406 349
spec 2676 2046 2677
spec 2671 2045 2678
refl 2663
law 2680
subst 2667 2662 2649 2679 2681
+ 257 2666
+ 2049 2669
= 2683 2684
spec 2676 2442 2677
spec 2685 2188 2686
subst 2661 2663 2650 2682 2687
+ 2045 2652
+ 406 2689
+ 879 2183
+ 257 2691
= 2692 2669
= 2691 1
+ 2442 2047
+ 2049 2059
= 2696 2666
refl 2695
law 2698
subst 2697 2047 2188 2245 2699
+ 879 2666
+ 2049 2241
= 2701 2702
spec 2291 2442 2292
spec 2703 2046 2704
subst 2694 2695 2657 2700 2705
refl 2690
law 2707
subst 2693 2689 2657 2706 2708
+ 2654 1
+ 257 2241
= 2710 2711
+ 418 5
+ 2713 1
= 2714 2672
all 2715
spec 23 406 349
spec 2716 2045 2717
spec 2712 2652 2718
subst 2656 2690 2658 2709 2719
subst 2656 2658 2650 2688 2720
+ 2648 2365
+ 2654 2368
= 2723 2710
= 2368 1
* 2585 1
* 2587 5
= 2727 1
+ 293 184
+ 187 183
= 2730 1
+ 2442 184
+ 2049 183
= 2733 2666
refl 2732
law 2735
subst 2734 184 2046 2249 2736
= 2730 2253
spec 2451 1 2452
refl 2729
law 2740
subst 2738 293 2442 2739 2741
subst 2731 2732 2652 2737 2742
spec 2607 1 2614
subst 2728 2729 2652 2743 2744
= 2368 64
refl 2365
law 2747
subst 2746 148 2585 2621 2748
subst 2725 2726 2652 2745 2749
refl 2722
law 2751
subst 2724 2365 2652 2750 2752
+ 1 2368
= 2369 2754
= 2367 1
* 2539 5
* 2541 17
= 2758 1
+ 69 183
+ 178 181
= 2761 1
+ 406 183
+ 257 181
= 2764 2669
refl 2763
law 2766
subst 2765 183 2045 2255 2767
+ 1 181
= 2761 2769
spec 2443 5 2444
refl 2760
law 2772
subst 2770 69 406 2771 2773
subst 2762 2763 2648 2768 2774
spec 2560 5 2566
subst 2759 2760 2648 2775 2776
= 2367 748
refl 2364
law 2779
subst 2778 146 2539 2574 2780
subst 2756 2757 2648 2777 2781
subst 2755 2364 2648 2782 2645
subst 2370 2722 2653 2753 2783
subst 2370 2653 2650 2721 2784
subst 2651 2366 2650 2785 2645
+ 2442 406
+ 2188 2787
+ 2049 257
+ 2190 2789
= 2790 1
+ 2442 2648
+ 2046 2792
+ 2045 2666
+ 2049 2195
= 2794 2795
+ 5 2241
= 2304 2797
all 2798
spec 34 2046 349
spec 2799 2442 2800
spec 2796 2648 2801
+ 2045 2787
+ 2046 2803
+ 879 2789
+ 2045 2805
= 2806 2195
= 2805 1
+ 2045 406
+ 2442 2809
+ 879 257
+ 2049 2811
= 2812 2666
spec 2243 406 2244
refl 2810
law 2815
subst 2813 2809 2648 2814 2816
spec 2703 406 2704
subst 2808 2810 2792 2817 2818
refl 2804
law 2820
subst 2807 2803 2792 2819 2821
spec 2301 2787 2308
subst 2791 2804 2793 2822 2823
subst 2791 2793 2650 2802 2824
+ 2188 294
+ 2190 2361
= 2827 2299
= 2361 1
+ 406 2442
+ 1 257
= 2669 2831
spec 15 406 349
spec 2832 2442 2833
+ 406 293
+ 257 187
= 2836 2669
refl 2835
law 2838
subst 2837 293 2442 2739 2839
+ 1 187
= 2361 2841
refl 294
law 2843
subst 2842 69 406 2771 2844
subst 2829 2835 2830 2840 2845
subst 2829 2830 2787 2834 2846
refl 2826
law 2848
subst 2828 294 2787 2847 2849
+ 1 2361
= 2362 2851
refl 295
law 2853
subst 2852 185 2188 2260 2854
subst 2363 2826 2788 2850 2855
subst 2363 2788 2650 2825 2856
subst 2363 2650 2366 2786 2857
subst 2363 2366 298 2647 2858
intro 2859
gen 2860
gen 2861
gen 2862
gen 2863
gen 2864
gen 2865
mp 306 2360 2866
intro 2867
= 168 0
imp 2869 89
= 169 0
* 1 359
+ 358 2872
+ 355 2873
* 2874 2874
* 1 357
+ 2876 368
+ 366 2877
* 2878 2878
+ 2875 2879
* 1 384
+ 2881 389
+ 2880 2882
* 1 399
+ 396 2884
+ 394 2885
* 1 404
+ 2887 408
+ 403 2888
* 2886 2889
* 1 395
+ 2891 415
+ 413 2892
* 1 407
+ 420 2894
+ 419 2895
* 2893 2896
+ 2890 2897
+ 2883 2898
* 2878 2874
* 2874 2878
+ 2900 2901
* 1 388
+ 430 2903
+ 2902 2904
* 2893 2889
* 2886 2896
+ 2906 2907
+ 2905 2908
= 2899 2909
= 1 168
refl 169
law 2912
subst 2911 169 0 349 2913
= 172 0
imp 2915 89
* 0 189
+ 186 2917
+ 182 2918
* 2919 2919
* 0 185
+ 2921 198
+ 196 2922
* 2923 2923
+ 2920 2924
* 0 219
+ 2926 224
+ 2925 2927
* 0 234
+ 232 2929
+ 228 2930
* 0 243
+ 2932 246
+ 240 2933
* 2931 2934
* 0 231
+ 2936 254
+ 252 2937
* 0 245
+ 259 2939
+ 258 2940
* 2938 2941
+ 2935 2942
+ 2928 2943
* 2923 2919
* 2919 2923
+ 2945 2946
* 0 223
+ 269 2948
+ 2947 2949
* 2938 2934
* 2931 2941
+ 2951 2952
+ 2950 2953
= 2944 2954
= 173 0
+ 354 2442
* 0 359
+ 358 2958
+ 2957 2959
* 2960 2960
+ 2046 365
* 0 357
+ 2963 368
+ 2962 2964
* 2965 2965
+ 2961 2966
+ 373 64
+ 2968 376
* 2969 2969
+ 748 379
+ 2971 381
* 2972 2972
+ 2970 2973
* 0 2974
* 2972 2969
* 2969 2972
+ 2976 2977
* 356 2978
+ 2975 2979
+ 2967 2980
* 1 169
+ 2982 734
* 0 399
+ 396 2984
+ 2983 2985
* 0 404
+ 2987 408
+ 403 2988
* 2986 2989
+ 412 242
* 0 395
+ 2992 415
+ 2991 2993
* 0 407
+ 420 2995
+ 419 2996
* 2994 2997
+ 2990 2998
+ 2981 2999
* 2965 2960
* 2960 2965
+ 3001 3002
* 356 2974
* 0 2978
+ 3004 3005
+ 3003 3006
* 2994 2989
* 2986 2997
+ 3008 3009
+ 3007 3010
= 3000 3011
= 1 172
refl 173
law 3014
subst 3013 173 0 349 3015
= 145 0
imp 3017 89
* 0 17
+ 180 3019
+ 3020 2918
* 3021 3021
* 0 128
+ 3023 195
+ 3024 2922
* 3025 3025
+ 3022 3026
+ 203 48
+ 3028 208
* 3029 3029
+ 1466 212
+ 3031 216
* 3032 3032
+ 3030 3033
* 0 3034
* 3032 3029
* 3029 3032
+ 3036 3037
* 168 3038
+ 3035 3039
+ 3027 3040
* 0 172
* 172 0
+ 3042 3043
+ 3044 2930
* 3045 2934
+ 250 1348
+ 3047 2937
* 3048 2941
+ 3046 3049
+ 3041 3050
* 3025 3021
* 3021 3025
+ 3052 3053
* 168 3034
* 0 3038
+ 3055 3056
+ 3054 3057
* 3048 2934
* 3045 2941
+ 3059 3060
+ 3058 3061
= 3051 3062
= 147 0
+ 354 3023
+ 181 64
* 356 3066
+ 748 211
* 0 3068
+ 3067 3069
+ 3065 3070
* 3071 3071
* 0 147
+ 3073 365
* 0 3066
* 356 3068
+ 3075 3076
+ 3074 3077
* 3078 3078
+ 3072 3079
+ 373 1466
+ 375 2442
+ 3081 3082
* 3083 3083
+ 3019 379
+ 2046 194
+ 3085 3086
* 3087 3087
+ 3084 3088
* 0 3089
* 3087 3083
* 3083 3087
+ 3091 3092
* 356 3093
+ 3090 3094
+ 3080 3095
* 0 169
* 169 0
+ 3097 3098
+ 251 242
* 356 3100
+ 1952 204
* 0 3102
+ 3101 3103
+ 3099 3104
* 3105 2989
+ 412 1348
* 0 3100
* 356 3102
+ 3108 3109
+ 3107 3110
* 3111 2997
+ 3106 3112
+ 3096 3113
* 3078 3071
* 3071 3078
+ 3115 3116
* 356 3089
* 0 3093
+ 3118 3119
+ 3117 3120
* 3111 2989
* 3105 2997
+ 3122 3123
+ 3121 3124
= 3114 3125
= 1 145
refl 147
law 3128
subst 3127 147 0 349 3129
= 128 0
imp 3131 89
+ 183 48
* 168 3133
+ 1466 188
* 0 3135
+ 3134 3136
+ 3020 3137
* 3138 3138
* 0 3133
* 168 3135
+ 3140 3141
+ 3024 3142
* 3143 3143
+ 3139 3144
+ 206 3019
+ 3028 3146
* 3147 3147
+ 3023 215
+ 3031 3149
* 3150 3150
+ 3148 3151
* 0 3152
* 3150 3147
* 3147 3150
+ 3154 3155
* 168 3156
+ 3153 3157
+ 3145 3158
+ 229 1348
* 168 3160
* 0 145
* 145 0
+ 3162 3163
* 0 3164
+ 3161 3165
+ 3044 3166
* 3167 2934
* 0 3160
* 168 3164
+ 3169 3170
+ 3047 3171
* 3172 2941
+ 3168 3173
+ 3159 3174
* 3143 3138
* 3138 3143
+ 3176 3177
* 168 3152
* 0 3156
+ 3179 3180
+ 3178 3181
* 3172 2934
* 3167 2941
+ 3183 3184
+ 3182 3185
= 3175 3186
= 17 0
+ 354 48
+ 181 1466
* 356 3190
+ 3019 211
* 0 3192
+ 3191 3193
+ 3189 3194
* 3195 3195
+ 3073 734
* 0 3190
* 356 3192
+ 3198 3199
+ 3197 3200
* 3201 3201
+ 3196 3202
+ 375 48
+ 3081 3204
* 3205 3205
+ 3073 204
+ 3085 3207
* 3208 3208
+ 3206 3209
* 0 3210
* 3208 3205
* 3205 3208
+ 3212 3213
* 356 3214
+ 3211 3215
+ 3203 3216
+ 251 1348
* 356 3218
* 0 173
* 173 0
+ 3220 3221
* 0 3222
+ 3219 3223
+ 3099 3224
+ 230 242
+ 3226 2988
* 3225 3227
* 0 3218
* 356 3222
+ 3229 3230
+ 3107 3231
+ 2046 184
+ 3233 2996
* 3232 3234
+ 3228 3235
+ 3217 3236
* 3201 3195
* 3195 3201
+ 3238 3239
* 356 3210
* 0 3214
+ 3241 3242
+ 3240 3243
* 3232 3227
* 3225 3234
+ 3245 3246
+ 3244 3247
= 3237 3248
= 1 128
refl 17
law 3251
subst 3250 17 0 349 3252
imp 163 89
+ 180 1348
+ 3255 3137
* 3256 3256
+ 3023 3043
+ 3258 3142
* 3259 3259
+ 3257 3260
+ 206 1348
+ 3028 3262
* 3263 3263
+ 3023 3163
+ 3031 3265
* 3266 3266
+ 3264 3267
* 0 3268
* 3266 3263
* 3263 3266
+ 3270 3271
* 168 3272
+ 3269 3273
+ 3261 3274
+ 238 1348
+ 3276 2933
* 3167 3277
* 128 0
+ 3023 3279
+ 3280 2940
* 3172 3281
+ 3278 3282
+ 3275 3283
* 3259 3256
* 3256 3259
+ 3285 3286
* 168 3268
* 0 3272
+ 3288 3289
+ 3287 3290
* 3172 3277
* 3167 3281
+ 3292 3293
+ 3291 3294
= 3284 3295
+ 354 1348
+ 181 48
* 356 3298
+ 3019 204
* 0 3300
+ 3299 3301
+ 3297 3302
* 3303 3303
+ 3073 3098
* 0 3298
* 356 3300
+ 3306 3307
+ 3305 3308
* 3309 3309
+ 3304 3310
+ 373 48
+ 375 1348
+ 3312 3313
* 3314 3314
+ 3019 734
+ 3073 3221
+ 3316 3317
* 3318 3318
+ 3315 3319
* 0 3320
* 3318 3314
* 3314 3318
+ 3322 3323
* 356 3324
+ 3321 3325
+ 3311 3326
+ 230 1348
* 0 746
+ 3329 750
+ 3328 3330
* 3225 3331
* 147 0
+ 3073 3333
* 0 749
+ 754 3335
+ 3334 3336
* 3232 3337
+ 3332 3338
+ 3327 3339
* 3309 3303
* 3303 3309
+ 3341 3342
* 356 3320
* 0 3324
+ 3344 3345
+ 3343 3346
* 3232 3331
* 3225 3337
+ 3348 3349
+ 3347 3350
= 3340 3351
= 1 5
refl 1
law 3354
subst 3353 1 0 349 3355
+ 181 1348
* 356 3357
+ 3019 3221
* 0 3359
+ 3358 3360
+ 3297 3361
* 3362 3362
* 0 3357
* 356 3359
+ 3364 3365
+ 3305 3366
* 3367 3367
+ 3363 3368
+ 373 1348
+ 3370 3313
* 3371 3371
+ 3019 3098
+ 3373 3317
* 3374 3374
+ 3372 3375
* 0 3376
* 3374 3371
* 3371 3374
+ 3378 3379
* 356 3380
+ 3377 3381
+ 3369 3382
+ 239 1348
* 0 3384
* 17 0
+ 3019 3386
* 356 3387
+ 3385 3388
+ 3328 3389
* 3225 3390
* 356 3384
* 0 3387
+ 3392 3393
+ 3334 3394
* 3232 3395
+ 3391 3396
+ 3383 3397
= 3398 1
* 145 494
* 145 3400
* 5 3401
* 5 3402
* 172 2095
* 5 3404
* 5 3405
* 145 2095
* 128 3407
* 5 3408
* 145 168
* 145 3410
* 128 3411
* 128 3412
* 128 250
* 128 3414
+ 3413 3415
+ 3409 3416
+ 3409 3417
+ 3406 3418
+ 3403 3419
+ 183 1348
* 0 3421
+ 1466 3163
* 168 3423
+ 3422 3424
+ 3258 3425
* 168 3421
* 0 3423
+ 3427 3428
+ 3255 3429
* 3426 3430
* 3430 3426
+ 3431 3432
+ 203 1348
+ 3434 3262
* 3435 3435
+ 1466 3043
+ 3437 3265
* 3438 3438
+ 3436 3439
* 168 3440
* 3438 3435
* 3435 3438
+ 3442 3443
* 0 3444
+ 3441 3445
+ 3433 3446
+ 241 1348
* 0 3448
* 5 0
+ 1466 3450
* 168 3451
+ 3449 3452
+ 3276 3453
* 3172 3454
* 168 3448
* 0 3451
+ 3456 3457
+ 3280 3458
* 3167 3459
+ 3455 3460
+ 3447 3461
* 3367 3362
* 3362 3367
+ 3463 3464
* 356 3376
* 0 3380
+ 3466 3467
+ 3465 3468
* 3232 3390
* 3225 3395
+ 3470 3471
+ 3469 3472
= 1 3473
= 3473 1
+ 3409 3413
+ 3409 3476
+ 3406 3477
+ 3403 3415
+ 3478 3479
* 169 2110
* 17 3481
* 17 3482
* 173 2110
* 147 3484
* 17 3485
* 173 356
* 173 3487
* 147 3488
* 147 3489
+ 3486 3490
+ 3486 3491
+ 3483 3492
* 173 572
* 173 3494
* 17 3495
* 17 3496
* 147 412
* 147 3498
+ 3497 3499
+ 3493 3500
= 3501 1
+ 3403 3418
+ 3406 3503
+ 3497 1
+ 3483 3505
+ 3483 1
+ 3497 3507
= 3506 3508
* 168 449
* 168 3510
* 128 3511
* 128 3512
+ 3513 8
+ 3513 1
+ 5 3515
= 3514 3516
all 3517
spec 34 3406 349
spec 3518 3403 3519
spec 3509 3418 3520
+ 3477 3479
+ 3406 3522
+ 3492 3500
+ 3483 3524
= 3525 3507
= 3524 1
+ 3403 3417
+ 3409 3528
+ 3486 3505
+ 3486 1
+ 3497 3531
= 3530 3532
* 172 3510
* 145 3534
* 128 3535
+ 3536 8
+ 3536 1
+ 5 3538
= 3537 3539
all 3540
spec 34 3409 349
spec 3541 3403 3542
spec 3533 3417 3543
+ 3476 3479
+ 3409 3545
+ 3491 3500
+ 3486 3547
= 3548 3531
= 3547 1
+ 3403 3416
+ 3409 3551
spec 3533 3416 3543
+ 3413 3479
+ 3409 3554
+ 3490 3500
+ 3486 3556
= 3557 3531
+ 3490 3505
+ 3490 1
+ 3497 3560
= 3559 3561
* 172 449
* 172 3563
* 145 3564
* 145 3565
+ 3566 8
+ 3566 1
+ 5 3568
= 3567 3569
all 3570
spec 34 3413 349
spec 3571 3403 3572
spec 3562 3415 3573
refl 3555
law 3575
subst 3558 3554 3551 3574 3576
+ 3491 1
+ 3486 3560
= 3578 3579
+ 3536 5
+ 3581 1
= 3582 3537
all 3583
spec 23 3409 349
spec 3584 3413 3585
spec 3580 3479 3586
subst 3550 3555 3552 3577 3587
subst 3550 3552 3528 3553 3588
refl 3546
law 3590
subst 3549 3545 3528 3589 3591
+ 3492 1
+ 3486 3578
= 3593 3594
spec 3584 3476 3585
spec 3595 3479 3596
subst 3527 3546 3529 3592 3597
subst 3527 3529 3503 3544 3598
refl 3523
law 3600
subst 3526 3522 3503 3599 3601
+ 3493 1
+ 3483 3593
= 3603 3604
+ 3513 5
+ 3606 1
= 3607 3514
all 3608
spec 23 3406 349
spec 3609 3477 3610
spec 3605 3479 3611
subst 3502 3523 3504 3602 3612
subst 3502 3504 3420 3521 3613
+ 3478 3461
+ 3493 3472
= 3616 3603
= 3472 1
+ 3415 3403
+ 3499 1
+ 1 3499
= 3620 3621
spec 15 3415 349
spec 3622 3403 3623
+ 3415 3460
+ 3499 3471
= 3626 3620
= 3471 1
* 5 168
* 5 3629
* 3411 3630
* 17 356
* 17 3632
* 3488 3633
= 3634 1
* 5 3400
* 5 3636
* 145 3637
* 17 3494
* 17 3639
* 173 3640
= 3641 1
* 145 3636
* 5 3643
* 173 3639
* 17 3645
= 3646 70
= 3645 1
* 2045 3400
* 879 1
* 17 204
= 3650 3651
* 296 1
* 128 59
= 3653 3654
all 3655
spec 86 5 349
spec 3656 145 3657
spec 3652 3400 3658
* 183 3400
* 181 3494
* 1 3494
= 3661 3662
refl 3660
law 3664
subst 3663 183 2045 2255 3665
= 1 3661
* 181 1
* 173 70
= 3668 3669
* 203 1
* 172 59
= 3671 3672
all 3673
spec 86 145 349
spec 3674 5 3675
spec 3670 3400 3676
subst 3667 3660 3643 3677 3665
subst 3648 3660 3649 3666 3678
subst 3648 3649 3402 3659 3679
refl 3644
law 3681
subst 3647 3643 3402 3680 3682
* 2045 3636
spec 3652 3636 3658
* 183 3636
* 181 3639
* 1 3639
= 3687 3688
refl 3686
law 3690
subst 3689 183 2045 2255 3691
= 1 3687
spec 3670 3636 3676
subst 3693 3686 3638 3694 3691
subst 3642 3686 3684 3692 3695
subst 3642 3684 3644 3685 3696
subst 3642 3644 3403 3683 3697
* 3410 3630
* 145 3699
* 3487 3633
* 173 3701
= 3702 204
= 3701 1
* 5 494
* 5 3705
* 145 3706
* 17 572
* 17 3708
* 173 3709
= 3710 1
* 145 3705
* 5 3712
* 173 3708
* 17 3714
= 3715 70
= 3714 1
* 2045 494
spec 3652 494 3658
* 183 494
* 181 572
* 1 572
= 3721 3722
refl 3720
law 3724
subst 3723 183 2045 2255 3725
= 1 3721
spec 3670 494 3676
subst 3727 3720 3712 3728 3725
subst 3717 3720 3718 3726 3729
subst 3717 3718 3636 3719 3730
refl 3713
law 3732
subst 3716 3712 3636 3731 3733
* 2045 3705
spec 3652 3705 3658
* 183 3705
* 181 3708
* 1 3708
= 3738 3739
refl 3737
law 3741
subst 3740 183 2045 2255 3742
= 1 3738
spec 3670 3705 3676
subst 3744 3737 3707 3745 3742
subst 3711 3737 3735 3743 3746
subst 3711 3735 3713 3736 3747
subst 3711 3713 3637 3734 3748
* 168 3630
* 145 3750
* 356 3633
* 173 3752
= 3753 204
= 3752 1
* 168 3629
* 5 3756
* 356 3632
* 17 3758
= 3759 70
= 3758 1
* 3629 168
* 3632 1
* 17 861
= 3763 3764
spec 3656 168 3657
spec 3765 168 3766
* 791 168
* 848 356
* 1 356
= 3769 3770
= 861 3770
spec 66 168 349
spec 3772 5 3773
refl 3768
law 3775
subst 3771 791 3629 3774 3776
= 1 3769
* 848 1
* 356 70
= 3779 3780
* 923 1
* 449 59
= 3782 3783
all 3784
spec 86 168 349
spec 3785 5 3786
spec 3781 168 3787
subst 3778 3768 3756 3788 3776
subst 3761 3768 3762 3777 3789
subst 3761 3762 3705 3767 3790
refl 3757
law 3792
subst 3760 3756 3705 3791 3793
* 3629 3629
spec 3765 3629 3766
* 791 3629
* 848 3632
* 1 3632
= 3798 3799
refl 3797
law 3801
subst 3800 791 3629 3774 3802
= 1 3798
spec 3781 3629 3787
subst 3804 3797 3750 3805 3802
subst 3755 3797 3795 3803 3806
subst 3755 3795 3757 3796 3807
subst 3755 3757 3706 3794 3808
refl 3751
law 3810
subst 3754 3750 3706 3809 3811
* 3487 1
* 173 861
= 3813 3814
spec 3674 168 3675
spec 3815 3630 3816
subst 3704 3751 3707 3812 3817
subst 3704 3707 3637 3749 3818
refl 3700
law 3820
subst 3703 3699 3637 3819 3821
* 3488 1
* 173 3813
= 3823 3824
spec 3674 3410 3675
spec 3825 3630 3826
subst 3635 3700 3638 3822 3827
subst 3635 3638 3403 3698 3828
* 3411 3459
* 3488 3395
= 3831 3823
= 3395 1
+ 0 3630
spec 3 3630 349
+ 0 3458
+ 0 3394
= 3837 2
= 3394 1
+ 3630 0
add0 3630
law 3841
+ 3630 3457
+ 3633 3393
+ 3633 1
= 3844 3845
= 3393 1
= 3393 48
= 3387 1
+ 0 3450
+ 0 3386
= 3851 2
mul0 5
law 3853
refl 3850
law 3855
subst 3852 3450 0 3854 3856
+ 1 3386
= 3387 3858
spec 49 5 349
refl 3451
law 3861
subst 3859 1466 0 3860 3862
subst 3849 3850 1597 3857 3863
subst 3849 1597 0 1599 3864
refl 3457
law 3866
subst 3848 3451 0 3865 3867
subst 3847 1348 0 1630 3868
refl 3843
law 3870
subst 3846 3457 0 3869 3871
+ 1 3393
= 3394 3873
= 3392 1
* 168 241
* 356 239
= 3877 1
* 5 791
* 17 848
= 3880 70
refl 3879
law 3882
subst 3881 791 3629 3774 3883
* 3629 5
spec 3765 5 3766
* 791 5
* 848 17
= 3888 748
refl 3887
law 3890
subst 3889 791 3629 3774 3891
= 1 3888
spec 3781 5 3787
subst 3893 3887 3876 3894 3891
subst 3878 3887 3885 3892 3895
subst 3878 3885 3879 3886 3896
subst 3878 3879 3630 3884 3897
= 3392 861
= 3384 1
+ 241 0
add0 241
law 3902
+ 239 1
= 3384 3904
refl 3448
law 3906
subst 3905 1348 0 1630 3907
subst 3900 3901 241 3903 3908
refl 3456
law 3910
subst 3899 3448 241 3909 3911
subst 3875 3876 3630 3898 3912
refl 3458
law 3914
subst 3874 3456 3630 3913 3915
subst 3839 3843 3840 3872 3916
subst 3839 3840 3630 3842 3917
refl 3836
law 3919
subst 3838 3458 3630 3918 3920
+ 1 3394
= 3395 3922
= 3334 1
+ 0 3279
+ 0 3333
= 3926 2
mul0 128
law 3928
refl 3925
law 3930
subst 3927 3279 0 3929 3931
+ 1 3333
= 3334 3933
spec 49 128 349
refl 3280
law 3936
subst 3934 3023 0 3935 3937
subst 3924 3925 1597 3932 3938
subst 3924 1597 0 1599 3939
refl 3459
law 3941
subst 3923 3280 0 3940 3942
subst 3833 3836 3834 3921 3943
subst 3833 3834 3630 3835 3944
refl 3830
law 3946
subst 3832 3459 3630 3945 3947
* 1 3395
= 3471 3949
= 3225 1
+ 0 3411
spec 3 3411 349
+ 0 3166
+ 0 3224
= 3955 2
= 3224 1
+ 3411 0
add0 3411
law 3959
+ 3411 3165
+ 3488 3223
+ 3488 1
= 3962 3963
= 3223 1
= 3223 48
= 3222 1
+ 0 3163
+ 0 3221
= 3969 2
mul0 145
law 3971
refl 3968
law 3973
subst 3970 3163 0 3972 3974
+ 1 3221
= 3222 3976
spec 49 145 349
refl 3164
law 3979
subst 3977 3162 0 3978 3980
subst 3967 3968 1597 3975 3981
subst 3967 1597 0 1599 3982
refl 3165
law 3984
subst 3966 3164 0 3983 3985
subst 3965 1348 0 1630 3986
refl 3961
law 3988
subst 3964 3165 0 3987 3989
+ 1 3223
= 3224 3991
= 3219 1
* 168 229
* 356 251
= 3995 1
* 145 447
* 173 528
= 3998 204
spec 3772 145 3773
refl 3997
law 4001
subst 3999 447 3410 4000 4002
* 3410 145
spec 3815 145 3816
* 447 145
* 528 173
= 4007 1952
refl 4006
law 4009
subst 4008 447 3410 4000 4010
= 1 4007
* 528 1
* 356 204
= 4013 4014
spec 3785 145 3786
spec 4015 145 4016
subst 4012 4006 3994 4017 4010
subst 3996 4006 4004 4011 4018
subst 3996 4004 3997 4005 4019
subst 3996 3997 3411 4003 4020
= 3219 861
= 3218 1
+ 229 0
add0 229
law 4025
+ 251 1
= 3218 4027
refl 3160
law 4029
subst 4028 1348 0 1630 4030
subst 4023 4024 229 4026 4031
refl 3161
law 4033
subst 4022 3160 229 4032 4034
subst 3993 3994 3411 4021 4035
refl 3166
law 4037
subst 3992 3161 3411 4036 4038
subst 3957 3961 3958 3990 4039
subst 3957 3958 3411 3960 4040
refl 3954
law 4042
subst 3956 3166 3411 4041 4043
+ 1 3224
= 3225 4045
= 3099 1
+ 0 3043
+ 0 3098
= 4049 2
mul0 172
law 4051
refl 4048
law 4053
subst 4050 3043 0 4052 4054
+ 1 3098
= 3099 4056
spec 49 172 349
refl 3044
law 4059
subst 4057 3042 0 4058 4060
subst 4047 4048 1597 4055 4061
subst 4047 1597 0 1599 4062
refl 3167
law 4064
subst 4046 3044 0 4063 4065
subst 3951 3954 3952 4044 4066
subst 3951 3952 3411 3953 4067
refl 3460
law 4069
subst 3950 3167 3411 4068 4070
subst 3628 3830 3631 3948 4071
subst 3628 3631 3403 3829 4072
refl 3625
law 4074
subst 3627 3460 3403 4073 4075
+ 1 3471
= 3472 4077
= 3470 1
* 250 238
* 412 230
= 4081 1
* 128 2070
* 172 4083
* 147 2083
* 169 4085
= 4086 1
* 172 2070
* 128 4088
* 169 2083
* 147 4090
= 4091 184
= 4090 1
* 2070 172
* 2083 1
* 147 734
= 4095 4096
* 183 1
* 145 59
= 4098 4099
all 4100
spec 86 128 349
spec 4101 172 4102
spec 4097 172 4103
* 180 172
* 354 169
= 4106 2982
= 734 2982
spec 66 172 349
spec 4108 128 4109
refl 4105
law 4111
subst 4107 180 2070 4110 4112
= 1 4106
* 354 1
* 169 184
= 4115 4116
* 791 1
* 168 59
= 4118 4119
all 4120
spec 86 172 349
spec 4121 128 4122
spec 4117 172 4123
subst 4114 4105 4088 4124 4112
subst 4093 4105 4094 4113 4125
subst 4093 4094 3414 4104 4126
refl 4089
law 4128
subst 4092 4088 3414 4127 4129
* 2070 2070
spec 4097 2070 4103
* 180 2070
* 354 2083
* 1 2083
= 4134 4135
refl 4133
law 4137
subst 4136 180 2070 4110 4138
= 1 4134
spec 4117 2070 4123
subst 4140 4133 4084 4141 4138
subst 4087 4133 4131 4139 4142
subst 4087 4131 4089 4132 4143
subst 4087 4089 3415 4130 4144
* 172 238
* 172 4146
* 169 230
* 169 4148
= 4149 734
= 4148 1
* 128 180
* 147 354
= 4153 184
refl 4152
law 4155
subst 4154 180 2070 4110 4156
* 2070 128
spec 4097 128 4103
* 180 128
* 354 147
= 4161 2046
refl 4160
law 4163
subst 4162 180 2070 4110 4164
= 1 4161
spec 4117 128 4123
subst 4166 4160 4146 4167 4164
subst 4151 4160 4158 4165 4168
subst 4151 4158 4152 4159 4169
subst 4151 4152 4083 4157 4170
refl 4147
law 4172
subst 4150 4146 4083 4171 4173
* 412 1
* 169 734
= 4175 4176
spec 4121 172 4122
spec 4177 238 4178
subst 4082 4147 4084 4174 4179
subst 4082 4084 3415 4145 4180
* 250 3454
* 412 3390
= 4183 4175
= 3390 1
+ 238 0
add0 238
law 4187
+ 238 3453
+ 230 3389
+ 230 1
= 4190 4191
= 3389 1
+ 0 3452
+ 0 3388
= 4195 2
= 3388 1
* 168 0
mul0 168
law 4199
= 3388 861
refl 3452
law 4202
subst 4201 3451 0 3865 4203
subst 4197 4198 0 4200 4204
refl 4194
law 4206
subst 4196 3452 0 4205 4207
+ 1 3388
= 3389 4209
= 3385 1
* 0 241
spec 49 241 349
= 3385 48
refl 3449
law 4215
subst 4214 3448 241 3909 4216
subst 4211 4212 0 4213 4217
refl 3453
law 4219
subst 4210 3449 0 4218 4220
subst 4193 4194 1597 4208 4221
subst 4193 1597 0 1599 4222
refl 4189
law 4224
subst 4192 3453 0 4223 4225
+ 1 3389
= 3390 4227
= 3328 1
= 3328 4191
refl 3276
law 4231
subst 4230 1348 0 1630 4232
subst 4229 4186 238 4188 4233
refl 3454
law 4235
subst 4228 3276 238 4234 4236
subst 4185 4189 4186 4226 4237
subst 4185 4186 238 4188 4238
refl 4182
law 4240
subst 4184 3454 238 4239 4241
* 1 3390
= 3470 4243
= 3232 1
+ 250 0
add0 250
law 4247
+ 250 3171
+ 412 3231
+ 412 1
= 4250 4251
= 3231 1
+ 0 3170
+ 0 3230
= 4255 2
= 3230 1
= 3230 861
refl 3170
law 4259
subst 4258 3164 0 3983 4260
subst 4257 4198 0 4200 4261
refl 4254
law 4263
subst 4256 3170 0 4262 4264
+ 1 3230
= 3231 4266
= 3229 1
* 0 229
spec 49 229 349
= 3229 48
refl 3169
law 4272
subst 4271 3160 229 4032 4273
subst 4268 4269 0 4270 4274
refl 3171
law 4276
subst 4267 3169 0 4275 4277
subst 4253 4254 1597 4265 4278
subst 4253 1597 0 1599 4279
refl 4249
law 4281
subst 4252 3171 0 4280 4282
+ 1 3231
= 3232 4284
= 3107 1
= 3107 4251
refl 3047
law 4288
subst 4287 1348 0 1630 4289
subst 4286 4246 250 4248 4290
refl 3172
law 4292
subst 4285 3047 250 4291 4293
subst 4245 4249 4246 4283 4294
subst 4245 4246 250 4248 4295
refl 3455
law 4297
subst 4244 3172 250 4296 4298
subst 4079 4182 4080 4242 4299
subst 4079 4080 3415 4181 4300
refl 3461
law 4302
subst 4078 3455 3415 4301 4303
subst 3618 3625 3619 4076 4304
subst 3618 3619 3479 3624 4305
refl 3615
law 4307
subst 3617 3461 3479 4306 4308
+ 1 3472
= 3473 4310
= 3469 1
+ 0 3478
spec 3 3478 349
+ 0 3446
+ 0 3468
= 4316 2
= 3468 1
+ 3478 0
add0 3478
law 4320
+ 3478 3445
+ 3493 3467
= 4323 3603
= 3467 1
= 3467 48
= 3380 1
+ 0 3443
+ 0 3379
= 4329 2
= 3379 1
* 5 172
+ 4332 1796
* 4333 0
mul0 4333
law 4335
* 4333 3438
* 17 169
+ 4338 1810
* 4339 3374
* 4339 1
= 4340 4341
= 3374 1
+ 0 3265
+ 0 3317
= 4345 2
= 3317 1
= 3317 3976
refl 3265
law 4349
subst 4348 3023 0 3935 4350
subst 4347 3968 1597 3975 4351
subst 4347 1597 0 1599 4352
refl 4344
law 4354
subst 4346 3265 0 4353 4355
+ 1 3317
= 3374 4357
= 3373 1
= 3373 4056
refl 3437
law 4361
subst 4360 1466 0 3860 4362
subst 4359 4048 1597 4055 4363
subst 4359 1597 0 1599 4364
refl 3438
law 4366
subst 4358 3437 0 4365 4367
subst 4343 4344 1597 4356 4368
subst 4343 1597 0 1599 4369
refl 4337
law 4371
subst 4342 3438 0 4370 4372
* 1 3374
= 3379 4374
= 3371 1
+ 4332 3262
+ 4338 3313
+ 4338 1
= 4378 4379
= 3313 1
+ 1796 0
add0 1796
law 4383
+ 1796 1348
+ 1810 1348
= 4386 1933
refl 4385
law 4388
subst 4387 1348 0 1630 4389
= 3313 1634
refl 3262
law 4392
subst 4391 206 1796 2033 4393
subst 4381 4385 4382 4390 4394
subst 4381 4382 1796 4384 4395
refl 4377
law 4397
subst 4380 3262 1796 4396 4398
+ 1 3313
= 3371 4400
= 3370 1
+ 4332 0
add0 4332
law 4404
+ 4332 1348
+ 4338 1348
= 4407 4379
refl 4406
law 4409
subst 4408 1348 0 1630 4410
= 3370 1634
spec 4108 5 4109
refl 3434
law 4414
subst 4412 203 4332 4413 4415
subst 4402 4406 4403 4411 4416
subst 4402 4403 4332 4405 4417
refl 3435
law 4419
subst 4401 3434 4332 4418 4420
subst 4376 4377 4333 4399 4421
refl 3443
law 4423
subst 4375 3435 4333 4422 4424
subst 4331 4337 4334 4373 4425
subst 4331 4334 0 4336 4426
refl 4328
law 4428
subst 4330 3443 0 4427 4429
+ 1 3379
= 3380 4431
= 3378 1
* 0 4333
spec 49 4333 349
* 0 3435
* 0 3371
= 4437 48
refl 4436
law 4439
subst 4438 3435 4333 4422 4440
* 1 3371
= 3378 4442
refl 3442
law 4444
subst 4443 3438 0 4370 4445
subst 4433 4436 4434 4441 4446
subst 4433 4434 0 4435 4447
refl 3444
law 4449
subst 4432 3442 0 4448 4450
subst 4327 4328 1597 4430 4451
subst 4327 1597 0 1599 4452
refl 3445
law 4454
subst 4326 3444 0 4453 4455
subst 4325 1348 0 1630 4456
refl 4322
law 4458
subst 4324 3445 0 4457 4459
+ 1 3467
= 3468 4461
= 3466 1
* 5 250
* 5 4464
* 128 1822
* 5 4466
* 128 229
* 128 4468
+ 4467 4469
+ 4467 4470
+ 4465 4471
* 168 4472
* 17 412
* 17 4474
* 147 1833
* 17 4476
* 147 251
* 147 4478
+ 4477 4479
+ 4477 4480
+ 4475 4481
* 356 4482
= 4483 1
* 168 4465
* 168 4471
+ 4485 4486
* 356 4475
* 356 4481
+ 4488 4489
= 4490 1
+ 3406 4486
+ 3483 4489
= 4493 3507
= 4489 1
* 168 4467
* 168 4470
+ 4496 4497
* 356 4477
* 356 4480
+ 4499 4500
= 4501 1
+ 3409 4497
+ 3486 4500
= 4504 3531
= 4500 1
* 168 4469
+ 4496 4507
* 356 4479
+ 4499 4509
= 4510 1
+ 3409 4507
+ 3486 4509
= 4513 3531
= 4509 1
* 168 4468
* 128 4516
* 356 4478
* 147 4518
= 4519 184
= 4518 1
* 128 3994
* 147 3995
= 4523 184
refl 4522
law 4525
subst 4524 3994 3411 4021 4526
* 128 168
* 4528 229
* 1023 1
* 147 861
= 4530 4531
spec 4101 168 4102
spec 4532 229 4533
* 464 229
* 545 251
* 1 251
= 4536 4537
spec 3772 128 3773
refl 4535
law 4540
subst 4538 464 4528 4539 4541
= 1 4536
* 545 1
* 356 184
= 4544 4545
spec 3785 128 3786
spec 4546 229 4547
subst 4543 4535 4516 4548 4541
subst 4521 4535 4529 4542 4549
subst 4521 4529 4522 4534 4550
subst 4521 4522 3412 4527 4551
refl 4517
law 4553
subst 4520 4516 3412 4552 4554
* 4528 4468
spec 4532 4468 4533
* 464 4468
* 545 4478
* 1 4478
= 4559 4560
refl 4558
law 4562
subst 4561 464 4528 4539 4563
= 1 4559
spec 4546 4468 4547
subst 4565 4558 4507 4566 4563
subst 4515 4558 4556 4564 4567
subst 4515 4556 4517 4557 4568
subst 4515 4517 3413 4555 4569
refl 4512
law 4571
subst 4514 4507 3413 4570 4572
+ 1 4509
= 4510 4574
= 4499 1
* 168 4466
* 5 4577
* 356 4476
* 17 4579
= 4580 70
= 4579 1
* 168 1822
* 128 4583
* 356 1833
* 147 4585
= 4586 184
= 4585 1
* 145 626
* 173 680
= 4590 204
spec 3772 172 3773
refl 4589
law 4593
subst 4591 626 2095 4592 4594
* 3410 172
spec 3815 172 3816
* 447 172
* 528 169
= 4599 2982
refl 4598
law 4601
subst 4600 447 3410 4000 4602
= 1 4599
spec 4015 172 4016
subst 4604 4598 4583 4605 4602
subst 4588 4598 4596 4603 4606
subst 4588 4596 4589 4597 4607
subst 4588 4589 3407 4595 4608
refl 4584
law 4610
subst 4587 4583 3407 4609 4611
* 4528 1822
spec 4532 1822 4533
* 464 1822
* 545 1833
* 1 1833
= 4616 4617
refl 4615
law 4619
subst 4618 464 4528 4539 4620
= 1 4616
spec 4546 1822 4547
subst 4622 4615 4577 4623 4620
subst 4582 4615 4613 4621 4624
subst 4582 4613 4584 4614 4625
subst 4582 4584 3408 4612 4626
refl 4578
law 4628
subst 4581 4577 3408 4627 4629
* 3629 4466
spec 3765 4466 3766
* 791 4466
* 848 4476
* 1 4476
= 4634 4635
refl 4633
law 4637
subst 4636 791 3629 3774 4638
= 1 4634
spec 3781 4466 3787
subst 4640 4633 4496 4641 4638
subst 4576 4633 4631 4639 4642
subst 4576 4631 4578 4632 4643
subst 4576 4578 3409 4630 4644
refl 4508
law 4646
subst 4575 4496 3409 4645 4647
subst 4511 4512 3476 4573 4648
+ 4477 1
* 356 4650
+ 4499 861
= 4651 4652
* 449 8
+ 923 927
= 4654 4655
all 4656
spec 74 168 349
spec 4657 4467 4658
spec 4653 4469 4659
subst 4506 4508 3476 4649 4660
refl 4503
law 4662
subst 4505 4497 3476 4661 4663
+ 1 4500
= 4501 4665
refl 4498
law 4667
subst 4666 4496 3409 4645 4668
subst 4502 4503 3477 4664 4669
spec 4653 4470 4659
subst 4495 4498 3477 4670 4671
refl 4492
law 4673
subst 4494 4486 3477 4672 4674
+ 1 4489
= 4490 4676
= 4488 1
* 168 4464
* 5 4679
* 356 4474
* 17 4681
= 4682 70
= 4681 1
* 168 250
* 5 4685
* 356 412
* 17 4687
= 4688 70
= 4687 1
* 172 626
* 169 680
= 4692 734
refl 4691
law 4694
subst 4693 626 2095 4592 4695
* 2095 172
* 2110 1
* 169 861
= 4698 4699
spec 4121 168 4122
spec 4700 172 4701
* 626 172
* 680 169
= 4704 2982
refl 4703
law 4706
subst 4705 626 2095 4592 4707
= 1 4704
* 680 1
* 356 734
= 4710 4711
spec 3785 172 3786
spec 4712 172 4713
subst 4709 4703 4685 4714 4707
subst 4690 4703 4697 4708 4715
subst 4690 4697 4691 4702 4716
subst 4690 4691 3404 4696 4717
refl 4686
law 4719
subst 4689 4685 3404 4718 4720
* 3629 250
spec 3765 250 3766
* 791 250
* 848 412
* 1 412
= 4725 4726
refl 4724
law 4728
subst 4727 791 3629 3774 4729
= 1 4725
spec 3781 250 3787
subst 4731 4724 4679 4732 4729
subst 4684 4724 4722 4730 4733
subst 4684 4722 4686 4723 4734
subst 4684 4686 3405 4721 4735
refl 4680
law 4737
subst 4683 4679 3405 4736 4738
* 3629 4464
spec 3765 4464 3766
* 791 4464
* 848 4474
* 1 4474
= 4743 4744
refl 4742
law 4746
subst 4745 791 3629 3774 4747
= 1 4743
spec 3781 4464 3787
subst 4749 4742 4485 4750 4747
subst 4678 4742 4740 4748 4751
subst 4678 4740 4680 4741 4752
subst 4678 4680 3406 4739 4753
refl 4487
law 4755
subst 4677 4485 3406 4754 4756
subst 4491 4492 3478 4675 4757
+ 4475 1
* 356 4759
+ 4488 861
= 4760 4761
spec 4657 4465 4658
spec 4762 4471 4763
subst 4484 4487 3478 4758 4764
= 3466 861
= 3376 1
+ 4472 0
add0 4472
law 4769
+ 4472 3439
+ 4482 3375
+ 4482 1
= 4772 4773
= 3375 1
* 0 3438
* 0 3374
= 4777 48
refl 4776
law 4779
subst 4778 3438 0 4370 4780
= 3375 4374
refl 3439
law 4783
subst 4782 3438 0 4370 4784
subst 4775 4776 1348 4781 4785
subst 4775 1348 0 1630 4786
refl 4771
law 4788
subst 4774 3439 0 4787 4789
+ 1 3375
= 3376 4791
= 3372 1
* 4333 4333
* 4339 4339
= 4795 1
+ 4465 4467
+ 4797 4470
+ 4475 4477
+ 4799 1
+ 4475 4650
= 4800 4801
* 128 494
* 128 4803
+ 4804 5
+ 4805 1
+ 4804 8
= 4806 4807
all 4808
spec 23 4465 349
spec 4809 4467 4810
spec 4802 4470 4811
* 4332 4333
* 1796 4333
+ 4813 4814
* 4338 4339
* 1810 4339
+ 4816 4817
= 4818 1
+ 4797 4814
+ 4799 4817
= 4821 4800
= 4817 1
* 1796 4332
* 1796 1796
+ 4824 4825
* 1810 4338
* 1810 1810
+ 4827 4828
= 4829 1
+ 4467 4825
+ 4477 4828
= 4832 4650
= 4828 1
* 145 1796
* 128 4835
* 173 1810
* 147 4837
= 4838 184
= 4837 1
* 1796 145
* 1810 1
* 147 204
= 4842 4843
spec 4101 145 4102
spec 4844 145 4845
* 206 145
* 375 173
= 4848 1952
refl 4847
law 4850
subst 4849 206 1796 2033 4851
= 1 4848
* 375 1
* 173 184
= 4854 4855
spec 3674 128 3675
spec 4856 145 4857
subst 4853 4847 4835 4858 4851
subst 4840 4847 4841 4852 4859
subst 4840 4841 4468 4846 4860
refl 4836
law 4862
subst 4839 4835 4468 4861 4863
spec 4844 1796 4845
subst 4834 4836 4469 4864 4865
refl 4831
law 4867
subst 4833 4825 4469 4866 4868
+ 1 4828
= 4829 4870
= 4827 1
* 5 1822
* 128 4873
* 17 1833
* 147 4875
= 4876 1
* 2381 1822
* 1797 1
* 17 184
= 4879 4880
spec 3656 128 3657
spec 4881 1822 4882
* 296 1822
* 207 1833
= 4885 4617
refl 4884
law 4887
subst 4886 296 2381 2453 4888
= 1 4885
* 207 1
* 147 70
= 4891 4892
spec 4101 5 4102
spec 4893 1822 4894
subst 4890 4884 4874 4895 4888
subst 4877 4884 4878 4889 4896
subst 4877 4878 4467 4883 4897
* 145 4332
* 128 4899
* 173 4338
* 147 4901
= 4902 184
= 4901 1
* 2045 172
spec 3652 172 3658
* 183 172
* 181 169
= 4908 2982
refl 4907
law 4910
subst 4909 183 2045 2255 4911
= 1 4908
spec 3670 172 3676
subst 4913 4907 4899 4914 4911
subst 4904 4907 4905 4912 4915
subst 4904 4905 4873 4906 4916
refl 4900
law 4918
subst 4903 4899 4873 4917 4919
spec 4844 4332 4845
subst 4872 4900 4874 4920 4921
subst 4872 4874 4467 4898 4922
refl 4826
law 4924
subst 4871 4824 4467 4923 4925
subst 4830 4831 4470 4869 4926
* 1810 4379
+ 4827 4842
= 4928 4929
* 1822 8
* 1822 5
* 1822 1
+ 4932 4933
= 4931 4934
all 4935
spec 74 1796 349
spec 4936 4332 4937
spec 4930 1796 4938
subst 4823 4826 4470 4927 4939
refl 4820
law 4941
subst 4822 4814 4470 4940 4942
+ 1 4817
= 4818 4944
= 4816 1
* 4332 4332
* 4332 1796
+ 4947 4948
* 4338 4338
* 4338 1810
+ 4950 4951
= 4952 1
+ 4465 4948
+ 4475 4951
= 4955 4759
= 4951 1
* 172 1796
* 5 4958
* 169 1810
* 17 4960
= 4961 70
= 4960 1
* 128 466
* 147 547
= 4965 184
spec 4108 145 4109
refl 4964
law 4968
subst 4966 466 1822 4967 4969
* 2070 145
spec 4097 145 4103
* 180 145
* 354 173
= 4974 1952
refl 4973
law 4976
subst 4975 180 2070 4110 4977
= 1 4974
spec 4117 145 4123
subst 4979 4973 4958 4980 4977
subst 4963 4973 4971 4978 4981
subst 4963 4971 4964 4972 4982
subst 4963 4964 4466 4970 4983
refl 4959
law 4985
subst 4962 4958 4466 4984 4986
* 4338 1
* 17 734
= 4988 4989
spec 3656 172 3657
spec 4990 1796 4991
subst 4957 4959 4467 4987 4992
refl 4954
law 4994
subst 4956 4948 4467 4993 4995
+ 1 4951
= 4952 4997
= 4950 1
* 172 4332
* 5 5000
* 169 4338
* 17 5002
= 5003 70
= 5002 1
* 4332 172
spec 4990 172 4991
* 203 172
* 373 169
= 5009 2982
refl 5008
law 5011
subst 5010 203 4332 4413 5012
= 1 5009
* 373 1
* 169 70
= 5015 5016
spec 4121 5 4122
spec 5017 172 5018
subst 5014 5008 5000 5019 5012
subst 5005 5008 5006 5013 5020
subst 5005 5006 4464 5007 5021
refl 5001
law 5023
subst 5004 5000 4464 5022 5024
spec 4990 4332 4991
subst 4999 5001 4465 5025 5026
refl 4949
law 5028
subst 4998 4947 4465 5027 5029
subst 4953 4954 4797 4996 5030
* 4338 4379
+ 4950 4988
= 5032 5033
* 4528 8
* 4528 5
* 4528 1
+ 5036 5037
= 5035 5038
all 5039
spec 74 4332 349
spec 5040 4332 5041
spec 5034 1796 5042
subst 4946 4949 4797 5031 5043
refl 4815
law 5045
subst 4945 4813 4797 5044 5046
subst 4819 4820 4798 4943 5047
+ 4988 4842
= 4341 5049
+ 4528 5
* 5051 1
+ 5037 59
= 5052 5053
all 5054
spec 80 4332 349
spec 5055 1796 5056
spec 5050 4333 5057
subst 4796 4815 4798 5048 5058
subst 4796 4798 4472 4812 5059
* 4333 3435
* 4339 3371
= 5062 4341
refl 5061
law 5064
subst 5063 3435 4333 4422 5065
= 3372 4442
refl 3436
law 5068
subst 5067 3435 4333 4422 5069
subst 4793 5061 4794 5066 5070
subst 4793 4794 4472 5060 5071
refl 3440
law 5073
subst 4792 3436 4472 5072 5074
subst 4767 4771 4768 4790 5075
subst 4767 4768 4472 4770 5076
refl 3441
law 5078
subst 4766 3440 4472 5077 5079
subst 4463 4473 3478 4765 5080
refl 3446
law 5082
subst 4462 3441 3478 5081 5083
subst 4318 4322 4319 4460 5084
subst 4318 4319 3478 4321 5085
refl 4315
law 5087
subst 4317 3446 3478 5086 5088
+ 1 3468
= 3469 5090
= 3465 1
+ 0 3432
+ 0 3464
= 5094 2
= 3464 1
* 5 3410
+ 5097 2070
* 5098 0
mul0 5098
law 5100
* 5098 3426
* 17 3487
+ 5103 2083
* 5104 3367
* 5104 1
= 5105 5106
= 3367 1
+ 0 3425
+ 0 3366
= 5110 2
= 3366 1
+ 0 3424
+ 0 3365
= 5114 2
= 3365 1
= 3365 861
= 3359 1
= 3359 3976
refl 3423
law 5120
subst 5119 1466 0 3860 5121
subst 5118 3968 1597 3975 5122
subst 5118 1597 0 1599 5123
refl 3424
law 5125
subst 5117 3423 0 5124 5126
subst 5116 4198 0 4200 5127
refl 5113
law 5129
subst 5115 3424 0 5128 5130
+ 1 3365
= 3366 5132
= 3364 1
* 0 2045
spec 49 2045 349
= 3364 48
= 3357 1
+ 2045 0
add0 2045
law 5140
+ 2045 1348
+ 879 1348
= 5143 2241
refl 5142
law 5145
subst 5144 1348 0 1630 5146
= 3357 1634
refl 3421
law 5149
subst 5148 183 2045 2255 5150
subst 5138 5142 5139 5147 5151
subst 5138 5139 2045 5141 5152
refl 3422
law 5154
subst 5137 3421 2045 5153 5155
subst 5134 5135 0 5136 5156
refl 3425
law 5158
subst 5133 3422 0 5157 5159
subst 5112 5113 1597 5131 5160
subst 5112 1597 0 1599 5161
refl 5109
law 5163
subst 5111 3425 0 5162 5164
+ 1 3366
= 3367 5166
= 3305 1
= 3305 4056
refl 3258
law 5170
subst 5169 3023 0 3935 5171
subst 5168 4048 1597 4055 5172
subst 5168 1597 0 1599 5173
refl 3426
law 5175
subst 5167 3258 0 5174 5176
subst 5108 5109 1597 5165 5177
subst 5108 1597 0 1599 5178
refl 5102
law 5180
subst 5107 3426 0 5179 5181
* 1 3367
= 3464 5183
= 3362 1
+ 2070 5097
+ 2083 1
+ 1 2083
= 5187 5188
spec 15 2070 349
spec 5189 5097 5190
+ 2070 3429
+ 2083 3361
= 5193 5187
= 3361 1
+ 5097 0
add0 5097
law 5197
+ 5097 3428
+ 5103 3360
+ 5103 1
= 5200 5201
= 3360 1
= 3360 48
refl 3428
law 5205
subst 5204 3423 0 5124 5206
subst 5203 1348 0 1630 5207
refl 5199
law 5209
subst 5202 3428 0 5208 5210
+ 1 3360
= 3361 5212
= 3358 1
* 168 2045
* 356 879
= 5216 1
* 5 447
* 17 528
= 5219 70
refl 5218
law 5221
subst 5220 447 3410 4000 5222
* 3629 145
spec 3765 145 3766
* 791 145
* 848 173
= 5227 1952
refl 5226
law 5229
subst 5228 791 3629 3774 5230
= 1 5227
spec 3781 145 3787
subst 5232 5226 5215 5233 5230
subst 5217 5226 5224 5231 5234
subst 5217 5224 5218 5225 5235
subst 5217 5218 5097 5223 5236
= 3358 861
refl 3427
law 5239
subst 5238 3421 2045 5153 5240
subst 5214 5215 5097 5237 5241
refl 3429
law 5243
subst 5213 3427 5097 5242 5244
subst 5195 5199 5196 5211 5245
subst 5195 5196 5097 5198 5246
refl 5192
law 5248
subst 5194 3429 5097 5247 5249
+ 1 3361
= 3362 5251
= 3297 1
+ 2070 0
add0 2070
law 5255
+ 2070 1348
+ 2083 1348
= 5258 5187
refl 5257
law 5260
subst 5259 1348 0 1630 5261
= 3297 1634
refl 3255
law 5264
subst 5263 180 2070 4110 5265
subst 5253 5257 5254 5262 5266
subst 5253 5254 2070 5256 5267
refl 3430
law 5269
subst 5252 3255 2070 5268 5270
subst 5185 5192 5186 5250 5271
subst 5185 5186 5098 5191 5272
refl 3432
law 5274
subst 5184 3430 5098 5273 5275
subst 5096 5102 5099 5182 5276
subst 5096 5099 0 5101 5277
refl 5093
law 5279
subst 5095 3432 0 5278 5280
+ 1 3464
= 3465 5282
= 3463 1
* 0 5098
spec 49 5098 349
* 0 3430
* 0 3362
= 5288 48
refl 5287
law 5290
subst 5289 3430 5098 5273 5291
* 1 3362
= 3463 5293
refl 3431
law 5295
subst 5294 3426 0 5179 5296
subst 5284 5287 5285 5292 5297
subst 5284 5285 0 5286 5298
refl 3433
law 5300
subst 5283 3431 0 5299 5301
subst 5092 5093 1597 5281 5302
subst 5092 1597 0 1599 5303
refl 3447
law 5305
subst 5091 3433 0 5304 5306
subst 4312 4315 4313 5089 5307
subst 4312 4313 3478 4314 5308
refl 3462
law 5310
subst 4311 3447 3478 5309 5311
subst 3475 3615 3480 4309 5312
subst 3475 3480 3420 3614 5313
subst 3474 3462 3420 5314 5311
+ 3409 3415
+ 3409 5316
+ 3403 5317
+ 3406 3413
+ 5318 5319
+ 3486 3499
+ 3486 5321
+ 3497 5322
+ 3483 3490
+ 5323 5324
= 5325 1
+ 5317 5319
+ 3403 5327
+ 5322 5324
+ 3497 5329
= 5330 3505
= 5329 1
+ 3406 3417
+ 3409 5333
+ 3486 3507
+ 3483 3531
= 5335 5336
spec 3541 3406 3542
spec 5337 3417 5338
+ 5316 5319
+ 3409 5340
+ 5321 5324
+ 3486 5342
= 5343 3531
= 5342 1
+ 3406 3416
+ 3409 5346
spec 5337 3416 5338
+ 3415 5319
+ 3409 5349
+ 3499 5324
+ 3486 5351
= 5352 3531
= 5351 1
+ 3415 3413
+ 3406 5355
+ 3499 3490
+ 3483 5357
= 5358 3507
spec 3622 3413 3623
refl 5356
law 5361
subst 5359 5355 3416 5360 5362
+ 3499 3507
+ 3483 3620
= 5364 5365
+ 3401 8
+ 3401 1
+ 5 5368
= 5367 5369
all 5370
spec 34 3415 349
spec 5371 3406 5372
spec 5366 3413 5373
subst 5354 5356 5346 5363 5374
refl 5350
law 5376
subst 5353 5349 5346 5375 5377
+ 5321 1
+ 3486 3620
= 5379 5380
spec 3584 3415 3585
spec 5381 5319 5382
subst 5345 5350 5347 5378 5383
subst 5345 5347 5333 5348 5384
refl 5341
law 5386
subst 5344 5340 5333 5385 5387
+ 5322 1
+ 3486 5379
= 5389 5390
spec 3584 5316 3585
spec 5391 5319 5392
subst 5332 5341 5334 5388 5393
subst 5332 5334 3419 5339 5394
refl 5328
law 5396
subst 5331 5327 3419 5395 5397
+ 5323 1
+ 3497 5389
= 5399 5400
* 172 949
* 172 5402
* 128 5403
* 128 5404
+ 5405 5
+ 5406 1
+ 5405 8
= 5407 5408
all 5409
spec 23 3403 349
spec 5410 5317 5411
spec 5401 5319 5412
subst 5326 5328 3420 5398 5413
* 3167 3454
* 3172 3459
+ 5415 5416
+ 5318 5417
+ 5323 3397
= 5419 5399
= 3397 1
+ 3413 3406
+ 1 3490
= 3560 5423
spec 15 3413 349
spec 5424 3406 5425
+ 3413 5416
+ 3490 3396
= 5428 3560
= 3396 1
* 250 3630
* 412 3633
= 5432 1
* 5 2095
* 5 5434
* 172 5435
* 17 2110
* 17 5437
* 169 5438
= 5439 1
* 172 5434
* 5 5441
* 169 5437
* 17 5443
= 5444 70
= 5443 1
* 4332 2095
spec 4990 2095 4991
* 203 2095
* 373 2110
* 1 2110
= 5450 5451
refl 5449
law 5453
subst 5452 203 4332 4413 5454
= 1 5450
spec 5017 2095 5018
subst 5456 5449 5441 5457 5454
subst 5446 5449 5447 5455 5458
subst 5446 5447 3405 5448 5459
refl 5442
law 5461
subst 5445 5441 3405 5460 5462
* 4332 5434
spec 4990 5434 4991
* 203 5434
* 373 5437
* 1 5437
= 5467 5468
refl 5466
law 5470
subst 5469 203 4332 4413 5471
= 1 5467
spec 5017 5434 5018
subst 5473 5466 5436 5474 5471
subst 5440 5466 5464 5472 5475
subst 5440 5464 5442 5465 5476
subst 5440 5442 3406 5463 5477
* 172 3630
* 172 5479
* 169 3633
* 169 5481
= 5482 734
= 5481 1
* 172 3629
* 5 5485
* 169 3632
* 17 5487
= 5488 70
= 5487 1
* 4332 168
spec 4990 168 4991
* 203 168
* 373 356
= 5494 3770
refl 5493
law 5496
subst 5495 203 4332 4413 5497
= 1 5494
spec 5017 168 5018
subst 5499 5493 5485 5500 5497
subst 5490 5493 5491 5498 5501
subst 5490 5491 5434 5492 5502
refl 5486
law 5504
subst 5489 5485 5434 5503 5505
* 4332 3629
spec 4990 3629 4991
* 203 3629
* 373 3632
= 5510 3799
refl 5509
law 5512
subst 5511 203 4332 4413 5513
= 1 5510
spec 5017 3629 5018
subst 5515 5509 5479 5516 5513
subst 5484 5509 5507 5514 5517
subst 5484 5507 5486 5508 5518
subst 5484 5486 5435 5506 5519
refl 5480
law 5521
subst 5483 5479 5435 5520 5522
spec 4177 3630 4178
subst 5433 5480 5436 5523 5524
subst 5433 5436 3406 5478 5525
* 250 3459
* 412 3395
= 5528 4175
refl 5527
law 5530
subst 5529 3459 3630 3945 5531
= 3396 3949
refl 5416
law 5534
subst 5533 3172 250 4296 5535
subst 5430 5527 5431 5532 5536
subst 5430 5431 3406 5526 5537
refl 5427
law 5539
subst 5429 5416 3406 5538 5540
+ 1 3396
= 3397 5542
= 3391 1
* 3411 238
* 3488 230
= 5546 1
* 128 3410
* 128 5548
* 145 5549
* 147 3487
* 147 5551
* 173 5552
= 5553 1
* 145 5548
* 128 5555
* 173 5551
* 147 5557
= 5558 184
= 5557 1
* 1796 3410
spec 4844 3410 4845
* 206 3410
* 375 3487
* 1 3487
= 5564 5565
refl 5563
law 5567
subst 5566 206 1796 2033 5568
= 1 5564
spec 4856 3410 4857
subst 5570 5563 5555 5571 5568
subst 5560 5563 5561 5569 5572
subst 5560 5561 3412 5562 5573
refl 5556
law 5575
subst 5559 5555 3412 5574 5576
* 1796 5548
spec 4844 5548 4845
* 206 5548
* 375 5551
* 1 5551
= 5581 5582
refl 5580
law 5584
subst 5583 206 1796 2033 5585
= 1 5581
spec 4856 5548 4857
subst 5587 5580 5550 5588 5585
subst 5554 5580 5578 5586 5589
subst 5554 5578 5556 5579 5590
subst 5554 5556 3413 5577 5591
* 3410 238
* 145 5593
* 3487 230
* 173 5595
= 5596 204
= 5595 1
* 128 4528
* 145 5599
* 147 1023
* 173 5601
= 5602 1
* 145 4528
* 128 5604
* 173 1023
* 147 5606
= 5607 184
= 5606 1
* 1796 168
spec 4844 168 4845
* 206 168
* 375 356
= 5613 3770
refl 5612
law 5615
subst 5614 206 1796 2033 5616
= 1 5613
spec 4856 168 4857
subst 5618 5612 5604 5619 5616
subst 5609 5612 5610 5617 5620
subst 5609 5610 5548 5611 5621
refl 5605
law 5623
subst 5608 5604 5548 5622 5624
* 1796 4528
spec 4844 4528 4845
* 206 4528
* 375 1023
* 1 1023
= 5629 5630
refl 5628
law 5632
subst 5631 206 1796 2033 5633
= 1 5629
spec 4856 4528 4857
subst 5635 5628 5600 5636 5633
subst 5603 5628 5626 5634 5637
subst 5603 5626 5605 5627 5638
subst 5603 5605 5549 5625 5639
* 168 238
* 145 5641
* 356 230
* 173 5643
= 5644 204
= 5643 1
* 128 464
* 147 545
= 5648 184
refl 5647
law 5650
subst 5649 464 4528 4539 5651
* 4528 128
spec 4532 128 4533
* 464 128
* 545 147
= 5656 2046
refl 5655
law 5658
subst 5657 464 4528 4539 5659
= 1 5656
spec 4546 128 4547
subst 5661 5655 5641 5662 5659
subst 5646 5655 5653 5660 5663
subst 5646 5653 5647 5654 5664
subst 5646 5647 5599 5652 5665
refl 5642
law 5667
subst 5645 5641 5599 5666 5668
spec 3815 238 3816
subst 5598 5642 5600 5669 5670
subst 5598 5600 5549 5640 5671
refl 5594
law 5673
subst 5597 5593 5549 5672 5674
spec 3825 238 3826
subst 5547 5594 5550 5675 5676
subst 5547 5550 3413 5592 5677
* 3411 3454
* 3488 3390
= 5680 3823
refl 5679
law 5682
subst 5681 3454 238 4239 5683
= 3391 4243
refl 5415
law 5686
subst 5685 3167 3411 4068 5687
subst 5544 5679 5545 5684 5688
subst 5544 5545 3413 5678 5689
refl 5417
law 5691
subst 5543 5415 3413 5690 5692
subst 5421 5427 5422 5541 5693
subst 5421 5422 5319 5426 5694
refl 5418
law 5696
subst 5420 5417 5319 5695 5697
+ 1 3397
= 3398 5699
* 3430 3430
* 3426 3426
+ 5701 5702
* 0 3440
* 168 3444
+ 5704 5705
+ 5703 5706
= 3383 1
+ 5318 0
add0 5318
law 5710
+ 5318 5706
+ 5323 3382
= 5713 5399
= 3382 1
+ 0 5705
+ 0 3381
= 5717 2
= 3381 1
= 3381 861
refl 5705
law 5721
subst 5720 3444 0 4453 5722
subst 5719 4198 0 4200 5723
refl 5716
law 5725
subst 5718 5705 0 5724 5726
+ 1 3381
= 3382 5728
= 3377 1
* 0 4472
spec 49 4472 349
= 3377 48
refl 5704
law 5734
subst 5733 3440 4472 5077 5735
subst 5730 5731 0 5732 5736
refl 5706
law 5738
subst 5729 5704 0 5737 5739
subst 5715 5716 1597 5727 5740
subst 5715 1597 0 1599 5741
refl 5712
law 5743
subst 5714 5706 0 5742 5744
+ 1 3382
= 3383 5746
= 3369 1
+ 5318 5702
+ 5323 3368
= 5750 5399
= 3368 1
* 0 3426
* 0 3367
= 5754 48
refl 5753
law 5756
subst 5755 3426 0 5179 5757
= 3368 5183
refl 5702
law 5760
subst 5759 3426 0 5179 5761
subst 5752 5753 1348 5758 5762
subst 5752 1348 0 1630 5763
refl 5749
law 5765
subst 5751 5702 0 5764 5766
+ 1 3368
= 3369 5768
= 3363 1
* 5098 5098
* 5104 5104
= 5772 1
+ 3403 3409
+ 5774 5316
+ 3497 3486
+ 5776 1
= 5777 3532
spec 5410 3409 5411
spec 5778 5316 5779
* 5097 5098
* 2070 5098
+ 5781 5782
* 5103 5104
* 2083 5104
+ 5784 5785
= 5786 1
+ 5774 5782
+ 5776 5785
= 5789 5777
= 5785 1
* 2070 5097
+ 5792 4131
* 2083 5103
* 2083 2083
+ 5794 5795
= 5796 1
+ 3409 4131
+ 3486 5795
= 5799 3531
= 5795 1
subst 5801 4089 3415 4130 4132
refl 5798
law 5803
subst 5800 4131 3415 5802 5804
+ 1 5795
= 5796 5806
= 5794 1
* 5 3407
* 128 5809
* 17 3484
* 147 5811
= 5812 1
* 2381 3407
spec 4881 3407 4882
* 296 3407
* 207 3484
* 1 3484
= 5817 5818
refl 5816
law 5820
subst 5819 296 2381 2453 5821
= 1 5817
spec 4893 3407 4894
subst 5823 5816 5810 5824 5821
subst 5813 5816 5814 5822 5825
subst 5813 5814 3409 5815 5826
* 172 5097
* 128 5828
* 169 5103
* 147 5830
= 5831 184
= 5830 1
* 172 3410
* 5 5834
* 169 3487
* 17 5836
= 5837 70
= 5836 1
* 1822 168
* 1833 1
* 173 734
= 5841 5842
spec 3674 172 3675
spec 5843 168 5844
* 466 168
* 547 356
= 5847 3770
refl 5846
law 5849
subst 5848 466 1822 4967 5850
= 1 5847
* 547 1
* 169 204
= 5853 5854
spec 4121 145 4122
spec 5855 168 5856
subst 5852 5846 5834 5857 5850
subst 5839 5846 5840 5851 5858
subst 5839 5840 3407 5845 5859
refl 5835
law 5861
subst 5838 5834 3407 5860 5862
* 4332 3410
spec 4990 3410 4991
* 203 3410
* 373 3487
= 5867 5565
refl 5866
law 5869
subst 5868 203 4332 4413 5870
= 1 5867
spec 5017 3410 5018
subst 5872 5866 5828 5873 5870
subst 5833 5866 5864 5871 5874
subst 5833 5864 5835 5865 5875
subst 5833 5835 5809 5863 5876
refl 5829
law 5878
subst 5832 5828 5809 5877 5879
spec 4097 5097 4103
subst 5808 5829 5810 5880 5881
subst 5808 5810 3409 5827 5882
refl 5793
law 5884
subst 5807 5792 3409 5883 5885
subst 5797 5798 5316 5805 5886
* 2083 5201
+ 5794 4095
= 5888 5889
* 3410 8
* 3410 5
* 3410 1
+ 5892 5893
= 5891 5894
all 5895
spec 74 2070 349
spec 5896 5097 5897
spec 5890 2070 5898
subst 5791 5793 5316 5887 5899
refl 5788
law 5901
subst 5790 5782 5316 5900 5902
+ 1 5785
= 5786 5904
= 5784 1
* 5097 5097
* 5097 2070
+ 5907 5908
* 5103 5103
* 5103 2083
+ 5910 5911
= 5912 1
+ 3403 5908
+ 3497 5911
= 5915 3505
= 5911 1
* 3410 2070
* 5 5918
* 3487 2083
* 17 5920
= 5921 70
= 5920 1
* 128 2095
* 145 5924
* 147 2110
* 173 5926
= 5927 1
* 1796 2095
spec 4844 2095 4845
* 206 2095
* 375 2110
= 5932 5451
refl 5931
law 5934
subst 5933 206 1796 2033 5935
= 1 5932
spec 4856 2095 4857
subst 5937 5931 5925 5938 5935
subst 5928 5931 5929 5936 5939
subst 5928 5929 3408 5930 5940
* 168 2070
* 145 5942
* 356 2083
* 173 5944
= 5945 204
= 5944 1
* 128 626
* 147 680
= 5949 184
refl 5948
law 5951
subst 5950 626 2095 4592 5952
* 4528 172
spec 4532 172 4533
* 464 172
* 545 169
= 5957 2982
refl 5956
law 5959
subst 5958 464 4528 4539 5960
= 1 5957
spec 4546 172 4547
subst 5962 5956 5942 5963 5960
subst 5947 5956 5954 5961 5964
subst 5947 5954 5948 5955 5965
subst 5947 5948 5924 5953 5966
refl 5943
law 5968
subst 5946 5942 5924 5967 5969
spec 3815 2070 3816
subst 5923 5943 5925 5970 5971
subst 5923 5925 3408 5941 5972
refl 5919
law 5974
subst 5922 5918 3408 5973 5975
* 5103 1
* 17 3813
= 5977 5978
spec 3656 3410 3657
spec 5979 2070 5980
subst 5917 5919 3409 5976 5981
refl 5914
law 5983
subst 5916 5908 3409 5982 5984
+ 1 5911
= 5912 5986
= 5910 1
* 3410 5097
* 5 5989
* 3487 5103
* 17 5991
= 5992 70
= 5991 1
* 168 5097
* 145 5995
* 356 5103
* 173 5997
= 5998 204
= 5997 1
* 168 3410
* 5 6001
* 356 3487
* 17 6003
= 6004 70
= 6003 1
* 3410 168
spec 3815 168 3816
* 447 168
* 528 356
= 6010 3770
refl 6009
law 6012
subst 6011 447 3410 4000 6013
= 1 6010
spec 4015 168 4016
subst 6015 6009 6001 6016 6013
subst 6006 6009 6007 6014 6017
subst 6006 6007 3400 6008 6018
refl 6002
law 6020
subst 6005 6001 3400 6019 6021
* 3629 3410
spec 3765 3410 3766
* 791 3410
* 848 3487
= 6026 5565
refl 6025
law 6028
subst 6027 791 3629 3774 6029
= 1 6026
spec 3781 3410 3787
subst 6031 6025 5995 6032 6029
subst 6000 6025 6023 6030 6033
subst 6000 6023 6002 6024 6034
subst 6000 6002 3636 6022 6035
refl 5996
law 6037
subst 5999 5995 3636 6036 6038
spec 3815 5097 3816
subst 5994 5996 3643 6039 6040
subst 5994 3643 3402 3680 6041
refl 5990
law 6043
subst 5993 5989 3402 6042 6044
spec 5979 5097 5980
subst 5988 5990 3403 6045 6046
refl 5909
law 6048
subst 5987 5907 3403 6047 6049
subst 5913 5914 5774 5985 6050
* 5103 5201
+ 5910 5977
= 6052 6053
* 128 3563
* 6055 8
* 6055 5
* 6055 1
+ 6057 6058
= 6056 6059
all 6060
spec 74 5097 349
spec 6061 5097 6062
spec 6054 2070 6063
subst 5906 5909 5774 6051 6064
refl 5783
law 6066
subst 5905 5781 5774 6065 6067
subst 5787 5788 5775 5903 6068
+ 5977 4095
= 5106 6070
+ 6055 5
* 6072 1
+ 6058 59
= 6073 6074
all 6075
spec 80 5097 349
spec 6076 2070 6077
spec 6071 5098 6078
subst 5773 5783 5775 6069 6079
subst 5773 5775 5318 5780 6080
* 5098 3430
* 5104 3362
= 6083 5106
refl 6082
law 6085
subst 6084 3430 5098 5273 6086
= 3363 5293
refl 5701
law 6089
subst 6088 3430 5098 5273 6090
subst 5770 6082 5771 6087 6091
subst 5770 5771 5318 6081 6092
refl 5703
law 6094
subst 5769 5701 5318 6093 6095
subst 5748 5749 5709 5767 6096
subst 5748 5709 5318 5711 6097
refl 5707
law 6099
subst 5747 5703 5318 6098 6100
subst 5708 5712 5709 5745 6101
subst 5708 5709 5318 5711 6102
+ 5707 5417
refl 6104
law 6105
subst 5700 5707 5318 6103 6106
subst 3399 5418 5320 5698 6107
subst 3399 5320 3420 5414 6108
subst 3399 3420 3462 5315 6109
subst 3352 0 1 3356 6110
intro 6111
= 64 0
spec 166 1 349
spec 165 5 6114
= 406 1
= 1 69
= 70 748
spec 66 5 349
spec 6118 1 6119
refl 59
law 6121
subst 6117 59 64 6120 6122
subst 6116 59 0 349 6123
mp 6113 6115 6124
mp 3254 6125 349
mp 107 6112 6126
mp 3296 349 6127
intro 6128
+ 204 1466
* 356 6130
+ 48 211
* 0 6132
+ 6131 6133
+ 3297 6134
* 6135 6135
* 0 6130
* 356 6132
+ 6137 6138
+ 3305 6139
* 6140 6140
+ 6136 6141
+ 734 1466
+ 6143 3313
* 6144 6144
+ 48 379
+ 6146 3317
* 6147 6147
+ 6145 6148
* 0 6149
* 6147 6144
* 6144 6147
+ 6151 6152
* 356 6153
+ 6150 6154
+ 6142 6155
+ 242 241
* 0 6157
+ 59 64
* 356 6159
+ 6158 6160
+ 3328 6161
* 3225 6162
* 356 6157
* 0 6159
+ 6164 6165
+ 3334 6166
* 3232 6167
+ 6163 6168
+ 6156 6169
* 6140 6135
* 6135 6140
+ 6171 6172
* 356 6149
* 0 6153
+ 6174 6175
+ 6173 6176
* 3232 6162
* 3225 6167
+ 6178 6179
+ 6177 6180
= 6170 6181
= 1 17
refl 5
law 6184
subst 6183 5 0 349 6185
+ 3221 1466
* 356 6187
+ 1348 211
* 0 6189
+ 6188 6190
+ 3297 6191
* 6192 6192
* 0 6187
* 356 6189
+ 6194 6195
+ 3305 6196
* 6197 6197
+ 6193 6198
+ 3098 1466
+ 6200 3313
* 6201 6201
+ 1348 379
+ 6203 3317
* 6204 6204
+ 6202 6205
* 0 6206
* 6204 6201
* 6201 6204
+ 6208 6209
* 356 6210
+ 6207 6211
+ 6199 6212
+ 1348 241
* 0 6214
+ 3450 1466
* 356 6216
+ 6215 6217
+ 3328 6218
* 3225 6219
* 356 6214
* 0 6216
+ 6221 6222
+ 3334 6223
* 3232 6224
+ 6220 6225
+ 6213 6226
= 6227 1
* 1 3401
* 1 6229
* 1 3404
* 1 6231
* 1 3408
+ 6233 3416
+ 6233 6234
+ 6232 6235
+ 6230 6236
+ 3163 48
* 0 6238
+ 1348 188
* 168 6240
+ 6239 6241
+ 3258 6242
* 168 6238
* 0 6240
+ 6244 6245
+ 3255 6246
* 6243 6247
* 6247 6243
+ 6248 6249
+ 3043 48
+ 6251 3262
* 6252 6252
+ 1348 212
+ 6254 3265
* 6255 6255
+ 6253 6256
* 168 6257
* 6255 6252
* 6252 6255
+ 6259 6260
* 0 6261
+ 6258 6262
+ 6250 6263
+ 1348 242
* 0 6265
* 1 0
+ 6267 48
* 168 6268
+ 6266 6269
+ 3276 6270
* 3172 6271
* 168 6265
* 0 6268
+ 6273 6274
+ 3280 6275
* 3167 6276
+ 6272 6277
+ 6264 6278
* 6197 6192
* 6192 6197
+ 6280 6281
* 356 6206
* 0 6210
+ 6283 6284
+ 6282 6285
* 3232 6219
* 3225 6224
+ 6287 6288
+ 6286 6289
= 1 6290
= 6290 1
+ 6233 3413
+ 6233 6293
+ 6232 6294
+ 6230 3415
+ 6295 6296
* 5 3481
* 5 6298
* 5 3485
+ 6300 3490
+ 6300 6301
+ 6299 6302
* 5 3495
* 5 6304
+ 6305 3499
+ 6303 6306
= 6307 1
+ 6230 6235
+ 6232 6309
+ 6305 1
+ 6299 6311
+ 6299 1
+ 6305 6313
= 6312 6314
* 17 3511
* 17 6316
+ 6317 8
+ 6317 1
+ 5 6319
= 6318 6320
all 6321
spec 34 6232 349
spec 6322 6230 6323
spec 6315 6235 6324
+ 6294 6296
+ 6232 6326
+ 6302 6306
+ 6299 6328
= 6329 6313
= 6328 1
+ 6230 6234
+ 6233 6332
+ 6300 6311
+ 6300 1
+ 6305 6335
= 6334 6336
* 17 3535
+ 6338 8
+ 6338 1
+ 5 6340
= 6339 6341
all 6342
spec 34 6233 349
spec 6343 6230 6344
spec 6337 6234 6345
+ 6293 6296
+ 6233 6347
+ 6301 6306
+ 6300 6349
= 6350 6335
= 6349 1
+ 6230 3416
+ 6233 6353
spec 6337 3416 6345
+ 3413 6296
+ 6233 6356
+ 3490 6306
+ 6300 6358
= 6359 6335
+ 3490 6311
+ 6305 3560
= 6361 6362
spec 3571 6230 3572
spec 6363 3415 6364
refl 6357
law 6366
subst 6360 6356 6353 6365 6367
+ 6301 1
+ 6300 3560
= 6369 6370
+ 6338 5
+ 6372 1
= 6373 6339
all 6374
spec 23 6233 349
spec 6375 3413 6376
spec 6371 6296 6377
subst 6352 6357 6354 6368 6378
subst 6352 6354 6332 6355 6379
refl 6348
law 6381
subst 6351 6347 6332 6380 6382
+ 6302 1
+ 6300 6369
= 6384 6385
spec 6375 6293 6376
spec 6386 6296 6387
subst 6331 6348 6333 6383 6388
subst 6331 6333 6309 6346 6389
refl 6327
law 6391
subst 6330 6326 6309 6390 6392
+ 6303 1
+ 6299 6384
= 6394 6395
+ 6317 5
+ 6397 1
= 6398 6318
all 6399
spec 23 6232 349
spec 6400 6294 6401
spec 6396 6296 6402
subst 6308 6327 6310 6393 6403
subst 6308 6310 6237 6325 6404
+ 6295 6278
+ 6303 6289
= 6407 6394
= 6289 1
+ 3415 6230
spec 3622 6230 3623
+ 3415 6277
+ 3499 6288
= 6413 3620
= 6288 1
* 1 168
* 1 6416
* 3411 6417
* 5 356
* 5 6419
* 3488 6420
= 6421 1
* 1 3400
* 1 6423
* 145 6424
* 5 3494
* 5 6426
* 173 6427
= 6428 1
* 145 6423
* 1 6430
* 173 6426
* 5 6432
= 6433 59
= 6432 1
* 1961 3400
* 2056 1
* 5 204
= 6437 6438
spec 86 1 349
spec 85 145 6440
spec 6439 3400 6441
* 188 3400
* 211 3494
= 6444 3662
refl 6443
law 6446
subst 6445 188 1961 2323 6447
= 1 6444
* 211 1
* 173 59
= 6450 6451
spec 3674 1 3675
spec 6452 3400 6453
subst 6449 6443 6430 6454 6447
subst 6435 6443 6436 6448 6455
subst 6435 6436 6229 6442 6456
refl 6431
law 6458
subst 6434 6430 6229 6457 6459
* 1961 6423
spec 6439 6423 6441
* 188 6423
* 211 6426
* 1 6426
= 6464 6465
refl 6463
law 6467
subst 6466 188 1961 2323 6468
= 1 6464
spec 6452 6423 6453
subst 6470 6463 6425 6471 6468
subst 6429 6463 6461 6469 6472
subst 6429 6461 6431 6462 6473
subst 6429 6431 6230 6460 6474
* 3410 6417
* 145 6476
* 3487 6420
* 173 6478
= 6479 204
= 6478 1
* 1 494
* 1 6482
* 145 6483
* 5 572
* 5 6485
* 173 6486
= 6487 1
* 145 6482
* 1 6489
* 173 6485
* 5 6491
= 6492 59
= 6491 1
* 1961 494
spec 6439 494 6441
* 188 494
* 211 572
= 6498 3722
refl 6497
law 6500
subst 6499 188 1961 2323 6501
= 1 6498
spec 6452 494 6453
subst 6503 6497 6489 6504 6501
subst 6494 6497 6495 6502 6505
subst 6494 6495 6423 6496 6506
refl 6490
law 6508
subst 6493 6489 6423 6507 6509
* 1961 6482
spec 6439 6482 6441
* 188 6482
* 211 6485
* 1 6485
= 6514 6515
refl 6513
law 6517
subst 6516 188 1961 2323 6518
= 1 6514
spec 6452 6482 6453
subst 6520 6513 6484 6521 6518
subst 6488 6513 6511 6519 6522
subst 6488 6511 6490 6512 6523
subst 6488 6490 6424 6510 6524
* 168 6417
* 145 6526
* 356 6420
* 173 6528
= 6529 204
= 6528 1
* 168 6416
* 1 6532
* 356 6419
* 5 6534
= 6535 59
= 6534 1
* 6416 168
* 6419 1
* 5 861
= 6539 6540
spec 85 168 6440
spec 6541 168 6542
* 795 168
* 856 356
= 6545 3770
spec 3772 1 3773
refl 6544
law 6548
subst 6546 795 6416 6547 6549
= 1 6545
* 856 1
* 356 59
= 6552 6553
spec 3785 1 3786
spec 6554 168 6555
subst 6551 6544 6532 6556 6549
subst 6537 6544 6538 6550 6557
subst 6537 6538 6482 6543 6558
refl 6533
law 6560
subst 6536 6532 6482 6559 6561
* 6416 6416
spec 6541 6416 6542
* 795 6416
* 856 6419
* 1 6419
= 6566 6567
refl 6565
law 6569
subst 6568 795 6416 6547 6570
= 1 6566
spec 6554 6416 6555
subst 6572 6565 6526 6573 6570
subst 6531 6565 6563 6571 6574
subst 6531 6563 6533 6564 6575
subst 6531 6533 6483 6562 6576
refl 6527
law 6578
subst 6530 6526 6483 6577 6579
spec 3815 6417 3816
subst 6481 6527 6484 6580 6581
subst 6481 6484 6424 6525 6582
refl 6477
law 6584
subst 6480 6476 6424 6583 6585
spec 3825 6417 3826
subst 6422 6477 6425 6586 6587
subst 6422 6425 6230 6475 6588
* 3411 6276
* 3488 6224
= 6591 3823
= 6224 1
+ 0 6417
spec 3 6417 349
+ 0 6275
+ 0 6223
= 6597 2
= 6223 1
+ 6417 0
add0 6417
law 6601
+ 6417 6274
+ 6420 6222
+ 6420 1
= 6604 6605
= 6222 1
= 6222 48
= 6216 1
+ 0 48
+ 0 1466
= 6611 2
spec 49 1 349
refl 6610
law 6614
subst 6612 48 0 6613 6615
+ 1 1466
= 6216 6617
mul0 1
law 6619
refl 6268
law 6621
subst 6618 6267 0 6620 6622
subst 6609 6610 1597 6616 6623
subst 6609 1597 0 1599 6624
refl 6274
law 6626
subst 6608 6268 0 6625 6627
subst 6607 1348 0 1630 6628
refl 6603
law 6630
subst 6606 6274 0 6629 6631
+ 1 6222
= 6223 6633
= 6221 1
* 168 242
* 356 241
= 6637 1
* 1 795
* 5 856
= 6640 59
refl 6639
law 6642
subst 6641 795 6416 6547 6643
* 6416 1
spec 6541 1 6542
* 795 1
* 856 5
= 6648 64
refl 6647
law 6650
subst 6649 795 6416 6547 6651
= 1 6648
spec 6554 1 6555
subst 6653 6647 6636 6654 6651
subst 6638 6647 6645 6652 6655
subst 6638 6645 6639 6646 6656
subst 6638 6639 6417 6644 6657
= 6221 861
= 6214 1
+ 0 242
spec 3 242 349
+ 1 241
= 6214 6663
refl 6265
law 6665
subst 6664 1348 0 1630 6666
subst 6660 6661 242 6662 6667
refl 6273
law 6669
subst 6659 6265 242 6668 6670
subst 6635 6636 6417 6658 6671
refl 6275
law 6673
subst 6634 6273 6417 6672 6674
subst 6599 6603 6600 6632 6675
subst 6599 6600 6417 6602 6676
refl 6596
law 6678
subst 6598 6275 6417 6677 6679
+ 1 6223
= 6224 6681
refl 6276
law 6683
subst 6682 3280 0 3940 6684
subst 6593 6596 6594 6680 6685
subst 6593 6594 6417 6595 6686
refl 6590
law 6688
subst 6592 6276 6417 6687 6689
* 1 6224
= 6288 6691
refl 6277
law 6693
subst 6692 3167 3411 4068 6694
subst 6415 6590 6418 6690 6695
subst 6415 6418 6230 6589 6696
refl 6412
law 6698
subst 6414 6277 6230 6697 6699
+ 1 6288
= 6289 6701
= 6287 1
* 250 6271
* 412 6219
= 6705 4175
= 6219 1
+ 238 6270
+ 230 6218
= 6709 4191
= 6218 1
+ 0 6269
+ 0 6217
= 6713 2
= 6217 1
= 6217 861
refl 6269
law 6717
subst 6716 6268 0 6625 6718
subst 6715 4198 0 4200 6719
refl 6712
law 6721
subst 6714 6269 0 6720 6722
+ 1 6217
= 6218 6724
= 6215 1
* 0 242
spec 49 242 349
= 6215 48
refl 6266
law 6730
subst 6729 6265 242 6668 6731
subst 6726 6727 0 6728 6732
refl 6270
law 6734
subst 6725 6266 0 6733 6735
subst 6711 6712 1597 6723 6736
subst 6711 1597 0 1599 6737
refl 6708
law 6739
subst 6710 6270 0 6738 6740
+ 1 6218
= 6219 6742
refl 6271
law 6744
subst 6743 3276 238 4234 6745
subst 6707 6708 4186 6741 6746
subst 6707 4186 238 4188 6747
refl 6704
law 6749
subst 6706 6271 238 6748 6750
* 1 6219
= 6287 6752
refl 6272
law 6754
subst 6753 3172 250 4296 6755
subst 6703 6704 4080 6751 6756
subst 6703 4080 3415 4181 6757
refl 6278
law 6759
subst 6702 6272 3415 6758 6760
subst 6409 6412 6410 6700 6761
subst 6409 6410 6296 6411 6762
refl 6406
law 6764
subst 6408 6278 6296 6763 6765
+ 1 6289
= 6290 6767
= 6286 1
+ 6233 6233
+ 6232 3413
+ 6770 6771
+ 6300 6300
+ 6299 3490
+ 6773 6774
= 6775 1
+ 6232 6293
+ 6233 6777
+ 6300 6313
+ 6299 6335
= 6779 6780
spec 6343 6232 6344
spec 6781 6293 6782
+ 6233 6771
+ 6233 6784
+ 6300 6774
+ 6300 6786
= 6787 6335
spec 6781 3413 6782
refl 6785
law 6790
subst 6788 6784 6777 6789 6791
+ 6773 1
+ 6300 6335
= 6793 6794
spec 6375 6233 6376
spec 6795 6771 6796
subst 6776 6785 6778 6792 6797
subst 6776 6778 6295 6783 6798
+ 6770 6263
+ 6773 6285
= 6801 6793
= 6285 1
+ 6771 0
add0 6771
law 6805
+ 6771 6262
+ 6774 6284
+ 6774 1
= 6808 6809
= 6284 1
* 1 4466
+ 6812 6812
* 0 6813
spec 49 6813 349
= 6284 48
= 6210 1
+ 6812 6260
* 5 4476
+ 6819 6209
+ 6819 1
= 6820 6821
= 6209 1
* 1 172
* 1796 6824
* 5 169
* 1810 6826
= 6827 1
* 1 1822
* 128 6829
* 5 1833
* 147 6831
= 6832 1
* 2442 1822
* 2049 1
* 5 184
= 6835 6836
spec 85 128 6440
spec 6837 1822 6838
* 293 1822
* 187 1833
= 6841 4617
refl 6840
law 6843
subst 6842 293 2442 2739 6844
= 1 6841
* 187 1
* 147 59
= 6847 6848
spec 4101 1 4102
spec 6849 1822 6850
subst 6846 6840 6830 6851 6844
subst 6833 6840 6834 6845 6852
subst 6833 6834 6812 6839 6853
* 145 6824
* 128 6855
* 173 6826
* 147 6857
= 6858 184
= 6857 1
* 1961 172
spec 6439 172 6441
* 188 172
* 211 169
= 6864 2982
refl 6863
law 6866
subst 6865 188 1961 2323 6867
= 1 6864
spec 6452 172 6453
subst 6869 6863 6855 6870 6867
subst 6860 6863 6861 6868 6871
subst 6860 6861 6829 6862 6872
refl 6856
law 6874
subst 6859 6855 6829 6873 6875
spec 4844 6824 4845
subst 6828 6856 6830 6876 6877
subst 6828 6830 6812 6854 6878
* 1796 6255
* 1810 6204
= 6881 4842
= 6204 1
+ 6824 0
add0 6824
law 6885
+ 6824 3265
+ 6826 3317
+ 6826 1
= 6888 6889
refl 6887
law 6891
subst 6890 3265 0 4353 6892
= 6204 4357
= 6203 1
+ 0 6824
spec 3 6824 349
+ 0 212
+ 0 379
= 6899 2
spec 4108 1 4109
refl 6898
law 6902
subst 6900 212 6824 6901 6903
+ 1 379
= 6203 6905
refl 6254
law 6907
subst 6906 1348 0 1630 6908
subst 6895 6898 6896 6904 6909
subst 6895 6896 6824 6897 6910
refl 6255
law 6912
subst 6894 6254 6824 6911 6913
subst 6883 6887 6884 6893 6914
subst 6883 6884 6824 6886 6915
refl 6880
law 6917
subst 6882 6255 6824 6916 6918
* 1 6204
= 6209 6920
= 6201 1
+ 0 1796
spec 3 1796 349
+ 0 3262
+ 0 3313
= 6926 2
refl 6925
law 6928
subst 6927 3262 1796 4396 6929
= 6201 4400
= 6200 1
= 6200 6617
refl 6251
law 6934
subst 6933 3043 0 4052 6935
subst 6932 6610 1597 6616 6936
subst 6932 1597 0 1599 6937
refl 6252
law 6939
subst 6931 6251 0 6938 6940
subst 6922 6925 6923 6930 6941
subst 6922 6923 1796 6924 6942
refl 6260
law 6944
subst 6921 6252 1796 6943 6945
subst 6823 6880 6825 6919 6946
subst 6823 6825 6812 6879 6947
refl 6818
law 6949
subst 6822 6260 6812 6948 6950
+ 1 6209
= 6210 6952
= 6208 1
* 6824 1796
* 6826 1810
= 6956 1
* 1 4958
* 5 4960
= 6959 59
refl 6958
law 6961
subst 6960 4958 4466 4984 6962
* 6826 1
* 5 734
= 6964 6965
spec 85 172 6440
spec 6966 1796 6967
subst 6957 6958 6812 6963 6968
* 6824 6252
* 6826 6201
= 6971 6964
refl 6970
law 6973
subst 6972 6252 1796 6943 6974
* 1 6201
= 6208 6976
refl 6259
law 6978
subst 6977 6255 6824 6916 6979
subst 6954 6970 6955 6975 6980
subst 6954 6955 6812 6969 6981
refl 6261
law 6983
subst 6953 6259 6812 6982 6984
subst 6817 6818 6813 6951 6985
refl 6262
law 6987
subst 6816 6261 6813 6986 6988
subst 6811 6814 0 6815 6989
refl 6807
law 6991
subst 6810 6262 0 6990 6992
+ 1 6284
= 6285 6994
= 6283 1
* 1 250
* 1 6997
+ 6998 4469
* 168 6999
* 5 412
* 5 7001
+ 7002 4479
* 356 7003
= 7004 1
* 168 6998
+ 7006 4507
* 356 7002
+ 7008 4509
= 7009 1
+ 6232 4507
+ 6299 4509
= 7012 6313
refl 7011
law 7014
subst 7013 4507 3413 4570 7015
= 7009 4574
= 7008 1
* 168 6997
* 1 7019
* 356 7001
* 5 7021
= 7022 59
= 7021 1
* 1 4685
* 5 4687
= 7026 59
refl 7025
law 7028
subst 7027 4685 3404 4718 7029
* 6416 250
spec 6541 250 6542
* 795 250
* 856 412
= 7034 4726
refl 7033
law 7036
subst 7035 795 6416 6547 7037
= 1 7034
spec 6554 250 6555
subst 7039 7033 7019 7040 7037
subst 7024 7033 7031 7038 7041
subst 7024 7031 7025 7032 7042
subst 7024 7025 6231 7030 7043
refl 7020
law 7045
subst 7023 7019 6231 7044 7046
* 6416 6997
spec 6541 6997 6542
* 795 6997
* 856 7001
* 1 7001
= 7051 7052
refl 7050
law 7054
subst 7053 795 6416 6547 7055
= 1 7051
spec 6554 6997 6555
subst 7057 7050 7006 7058 7055
subst 7018 7050 7048 7056 7059
subst 7018 7048 7020 7049 7060
subst 7018 7020 6232 7047 7061
refl 7007
law 7063
subst 7017 7006 6232 7062 7064
subst 7010 7011 6771 7016 7065
+ 7002 1
* 356 7067
+ 7008 861
= 7068 7069
spec 4657 6998 4658
spec 7070 4469 7071
subst 7005 7007 6771 7066 7072
= 6283 861
= 6206 1
+ 4469 6998
+ 4479 1
+ 1 4479
= 7077 7078
spec 15 4469 349
spec 7079 6998 7080
+ 4469 6256
+ 4479 6205
= 7083 7077
= 6205 1
* 6824 6824
* 6826 6826
= 7087 1
* 172 6824
* 1 7089
* 169 6826
* 5 7091
= 7092 59
= 7091 1
* 6824 172
spec 6966 172 6967
* 212 172
* 379 169
= 7098 2982
refl 7097
law 7100
subst 7099 212 6824 6901 7101
= 1 7098
* 379 1
* 169 59
= 7104 7105
spec 4121 1 4122
spec 7106 172 7107
subst 7103 7097 7089 7108 7101
subst 7094 7097 7095 7102 7109
subst 7094 7095 6997 7096 7110
refl 7090
law 7112
subst 7093 7089 6997 7111 7113
spec 6966 6824 6967
subst 7088 7090 6998 7114 7115
* 6824 6255
* 6826 6204
= 7118 6964
refl 7117
law 7120
subst 7119 6255 6824 6916 7121
= 6205 6920
refl 6256
law 7124
subst 7123 6255 6824 6916 7125
subst 7085 7117 7086 7122 7126
subst 7085 7086 6998 7116 7127
refl 7082
law 7129
subst 7084 6256 6998 7128 7130
+ 1 6205
= 6206 7132
= 6202 1
* 1796 6252
* 1810 6201
= 7136 4842
refl 7135
law 7138
subst 7137 6252 1796 6943 7139
= 6202 6976
refl 6253
law 7142
subst 7141 6252 1796 6943 7143
subst 7134 7135 4825 7140 7144
subst 7134 4825 4469 4866 7145
refl 6257
law 7147
subst 7133 6253 4469 7146 7148
subst 7075 7082 7076 7131 7149
subst 7075 7076 6999 7081 7150
refl 6258
law 7152
subst 7074 6257 6999 7151 7153
subst 6996 7000 6771 7073 7154
refl 6263
law 7156
subst 6995 6258 6771 7155 7157
subst 6803 6807 6804 6993 7158
subst 6803 6804 6771 6806 7159
refl 6800
law 7161
subst 6802 6263 6771 7160 7162
+ 1 6285
= 6286 7164
= 6282 1
+ 6233 6249
+ 6300 6281
= 7168 6335
= 6281 1
* 1 3410
* 2070 7171
* 5 3487
* 2083 7173
= 7174 1
* 1 3407
* 128 7176
* 5 3484
* 147 7178
= 7179 1
* 2442 3407
spec 6837 3407 6838
* 293 3407
* 187 3484
= 7184 5818
refl 7183
law 7186
subst 7185 293 2442 2739 7187
= 1 7184
spec 6849 3407 6850
subst 7189 7183 7177 7190 7187
subst 7180 7183 7181 7188 7191
subst 7180 7181 6233 7182 7192
* 172 7171
* 128 7194
* 169 7173
* 147 7196
= 7197 184
= 7196 1
* 1 5834
* 5 5836
= 7201 59
refl 7200
law 7203
subst 7202 5834 3407 5860 7204
* 6824 3410
spec 6966 3410 6967
* 212 3410
* 379 3487
= 7209 5565
refl 7208
law 7211
subst 7210 212 6824 6901 7212
= 1 7209
spec 7106 3410 7107
subst 7214 7208 7194 7215 7212
subst 7199 7208 7206 7213 7216
subst 7199 7206 7200 7207 7217
subst 7199 7200 7176 7205 7218
refl 7195
law 7220
subst 7198 7194 7176 7219 7221
spec 4097 7171 4103
subst 7175 7195 7177 7222 7223
subst 7175 7177 6233 7193 7224
* 2070 6243
* 2083 6197
= 7227 4095
= 6197 1
+ 0 7171
spec 3 7171 349
+ 0 6242
+ 0 6196
= 7233 2
= 6196 1
+ 0 6241
+ 0 6195
= 7237 2
= 6195 1
* 168 1961
* 356 2056
= 7241 1
* 1 447
* 5 528
= 7244 59
refl 7243
law 7246
subst 7245 447 3410 4000 7247
* 6416 145
spec 6541 145 6542
* 795 145
* 856 173
= 7252 1952
refl 7251
law 7254
subst 7253 795 6416 6547 7255
= 1 7252
spec 6554 145 6555
subst 7257 7251 7240 7258 7255
subst 7242 7251 7249 7256 7259
subst 7242 7249 7243 7250 7260
subst 7242 7243 7171 7248 7261
= 6195 861
= 6189 1
+ 0 1961
spec 3 1961 349
+ 0 188
+ 0 211
= 7268 2
refl 7267
law 7270
subst 7269 188 1961 2323 7271
= 6189 2327
refl 6240
law 7274
subst 7273 1348 0 1630 7275
subst 7264 7267 7265 7272 7276
subst 7264 7265 1961 7266 7277
refl 6241
law 7279
subst 7263 6240 1961 7278 7280
subst 7239 7240 7171 7262 7281
refl 7236
law 7283
subst 7238 6241 7171 7282 7284
+ 1 6195
= 6196 7286
= 6194 1
= 6194 48
= 6187 1
= 6187 6617
refl 6238
law 7292
subst 7291 3163 0 3972 7293
subst 7290 6610 1597 6616 7294
subst 7290 1597 0 1599 7295
refl 6239
law 7297
subst 7289 6238 0 7296 7298
subst 7288 1348 0 1630 7299
refl 6242
law 7301
subst 7287 6239 0 7300 7302
subst 7235 7236 7230 7285 7303
subst 7235 7230 7171 7231 7304
refl 7232
law 7306
subst 7234 6242 7171 7305 7307
+ 1 6196
= 6197 7309
refl 6243
law 7311
subst 7310 3258 0 5174 7312
subst 7229 7232 7230 7308 7313
subst 7229 7230 7171 7231 7314
refl 7226
law 7316
subst 7228 6243 7171 7315 7317
* 1 6197
= 6281 7319
= 6192 1
+ 2070 6246
+ 2083 6191
= 7323 5187
= 6191 1
+ 0 6245
+ 0 6190
= 7327 2
= 6190 1
* 0 1961
spec 49 1961 349
= 6190 48
refl 6245
law 7333
subst 7332 6240 1961 7278 7334
subst 7329 7330 0 7331 7335
refl 7326
law 7337
subst 7328 6245 0 7336 7338
+ 1 6190
= 6191 7340
= 6188 1
= 6188 861
refl 6244
law 7344
subst 7343 6238 0 7296 7345
subst 7342 4198 0 4200 7346
refl 6246
law 7348
subst 7341 6244 0 7347 7349
subst 7325 7326 1597 7339 7350
subst 7325 1597 0 1599 7351
refl 7322
law 7353
subst 7324 6246 0 7352 7354
+ 1 6191
= 6192 7356
refl 6247
law 7358
subst 7357 3255 2070 5268 7359
subst 7321 7322 5254 7355 7360
subst 7321 5254 2070 5256 7361
refl 6249
law 7363
subst 7320 6247 2070 7362 7364
subst 7170 7226 7172 7318 7365
subst 7170 7172 6233 7225 7366
refl 7167
law 7368
subst 7169 6249 6233 7367 7369
+ 1 6281
= 6282 7371
= 6280 1
* 7171 2070
* 7173 2083
= 7375 1
* 1 5918
* 5 5920
= 7378 59
refl 7377
law 7380
subst 7379 5918 3408 5973 7381
* 7173 1
* 5 3813
= 7383 7384
spec 85 3410 6440
spec 7385 2070 7386
subst 7376 7377 6233 7382 7387
* 7171 6247
* 7173 6192
= 7390 7383
refl 7389
law 7392
subst 7391 6247 2070 7362 7393
* 1 6192
= 6280 7395
refl 6248
law 7397
subst 7396 6243 7171 7315 7398
subst 7373 7389 7374 7394 7399
subst 7373 7374 6233 7388 7400
refl 6250
law 7402
subst 7372 6248 6233 7401 7403
subst 7166 7167 6770 7370 7404
refl 6264
law 7406
subst 7165 6250 6770 7405 7407
subst 6769 6800 6772 7163 7408
subst 6769 6772 6295 6799 7409
refl 6279
law 7411
subst 6768 6264 6295 7410 7412
subst 6292 6406 6297 6766 7413
subst 6292 6297 6237 6405 7414
subst 6291 6279 6237 7415 7412
+ 6233 3415
+ 6233 7417
+ 6230 7418
+ 7419 6771
+ 6300 3499
+ 6300 7421
+ 6305 7422
+ 7423 6774
= 7424 1
+ 7418 6771
+ 6230 7426
+ 7422 6774
+ 6305 7428
= 7429 6311
= 7428 1
+ 6232 6234
+ 6233 7432
spec 6781 6234 6782
+ 7417 6771
+ 6233 7435
+ 7421 6774
+ 6300 7437
= 7438 6335
= 7437 1
+ 6232 3416
+ 6233 7441
spec 6781 3416 6782
+ 3415 6771
+ 6233 7444
+ 3499 6774
+ 6300 7446
= 7447 6335
= 7446 1
+ 6232 5355
+ 6299 5357
= 7451 6313
refl 7450
law 7453
subst 7452 5355 3416 5360 7454
+ 3499 6313
+ 6299 3620
= 7456 7457
spec 5371 6232 5372
spec 7458 3413 7459
subst 7449 7450 7441 7455 7460
refl 7445
law 7462
subst 7448 7444 7441 7461 7463
+ 7421 1
+ 6300 3620
= 7465 7466
spec 6375 3415 6376
spec 7467 6771 7468
subst 7440 7445 7442 7464 7469
subst 7440 7442 7432 7443 7470
refl 7436
law 7472
subst 7439 7435 7432 7471 7473
+ 7422 1
+ 6300 7465
= 7475 7476
spec 6375 7417 6376
spec 7477 6771 7478
subst 7431 7436 7433 7474 7479
subst 7431 7433 6236 7434 7480
refl 7427
law 7482
subst 7430 7426 6236 7481 7483
+ 7423 1
+ 6305 7475
= 7485 7486
* 17 5403
* 17 7488
+ 7489 5
+ 7490 1
+ 7489 8
= 7491 7492
all 7493
spec 23 6230 349
spec 7494 7418 7495
spec 7487 6771 7496
subst 7425 7427 6237 7484 7497
* 3167 6271
* 3172 6276
+ 7499 7500
+ 7419 7501
+ 7423 6226
= 7503 7485
= 6226 1
+ 3413 6232
spec 5424 6232 5425
+ 3413 7500
+ 3490 6225
= 7509 3560
= 6225 1
* 250 6417
* 412 6420
= 7513 1
* 1 2095
* 1 7515
* 172 7516
* 5 2110
* 5 7518
* 169 7519
= 7520 1
* 172 7515
* 1 7522
* 169 7518
* 5 7524
= 7525 59
= 7524 1
* 6824 2095
spec 6966 2095 6967
* 212 2095
* 379 2110
= 7531 5451
refl 7530
law 7533
subst 7532 212 6824 6901 7534
= 1 7531
spec 7106 2095 7107
subst 7536 7530 7522 7537 7534
subst 7527 7530 7528 7535 7538
subst 7527 7528 6231 7529 7539
refl 7523
law 7541
subst 7526 7522 6231 7540 7542
* 6824 7515
spec 6966 7515 6967
* 212 7515
* 379 7518
* 1 7518
= 7547 7548
refl 7546
law 7550
subst 7549 212 6824 6901 7551
= 1 7547
spec 7106 7515 7107
subst 7553 7546 7517 7554 7551
subst 7521 7546 7544 7552 7555
subst 7521 7544 7523 7545 7556
subst 7521 7523 6232 7543 7557
* 172 6417
* 172 7559
* 169 6420
* 169 7561
= 7562 734
= 7561 1
* 172 6416
* 1 7565
* 169 6419
* 5 7567
= 7568 59
= 7567 1
* 6824 168
spec 6966 168 6967
* 212 168
* 379 356
= 7574 3770
refl 7573
law 7576
subst 7575 212 6824 6901 7577
= 1 7574
spec 7106 168 7107
subst 7579 7573 7565 7580 7577
subst 7570 7573 7571 7578 7581
subst 7570 7571 7515 7572 7582
refl 7566
law 7584
subst 7569 7565 7515 7583 7585
* 6824 6416
spec 6966 6416 6967
* 212 6416
* 379 6419
= 7590 6567
refl 7589
law 7592
subst 7591 212 6824 6901 7593
= 1 7590
spec 7106 6416 7107
subst 7595 7589 7559 7596 7593
subst 7564 7589 7587 7594 7597
subst 7564 7587 7566 7588 7598
subst 7564 7566 7516 7586 7599
refl 7560
law 7601
subst 7563 7559 7516 7600 7602
spec 4177 6417 4178
subst 7514 7560 7517 7603 7604
subst 7514 7517 6232 7558 7605
* 250 6276
* 412 6224
= 7608 4175
refl 7607
law 7610
subst 7609 6276 6417 6687 7611
= 6225 6691
refl 7500
law 7614
subst 7613 3172 250 4296 7615
subst 7511 7607 7512 7612 7616
subst 7511 7512 6232 7606 7617
refl 7508
law 7619
subst 7510 7500 6232 7618 7620
+ 1 6225
= 6226 7622
= 6220 1
* 3411 6271
* 3488 6219
= 7626 3823
refl 7625
law 7628
subst 7627 6271 238 6748 7629
= 6220 6752
refl 7499
law 7632
subst 7631 3167 3411 4068 7633
subst 7624 7625 5545 7630 7634
subst 7624 5545 3413 5678 7635
refl 7501
law 7637
subst 7623 7499 3413 7636 7638
subst 7505 7508 7506 7621 7639
subst 7505 7506 6771 7507 7640
refl 7502
law 7642
subst 7504 7501 6771 7641 7643
+ 1 6226
= 6227 7645
* 6247 6247
* 6243 6243
+ 7647 7648
* 0 6257
* 168 6261
+ 7650 7651
+ 7649 7652
= 6213 1
+ 6296 6770
+ 6306 6773
= 7656 1
+ 3415 6770
+ 6230 7658
+ 3499 6773
+ 6305 7660
= 7661 6311
= 7660 1
+ 3415 6233
+ 6233 7664
+ 3499 6300
+ 6300 7666
= 7667 6335
spec 3622 6233 3623
refl 7665
law 7670
subst 7668 7664 7417 7669 7671
+ 3499 6335
= 7673 7466
spec 5371 6233 5372
spec 7674 6233 7675
subst 7663 7665 7418 7672 7676
refl 7659
law 7678
subst 7662 7658 7418 7677 7679
+ 6306 1
+ 6305 3620
= 7681 7682
spec 7494 3415 7495
spec 7683 6770 7684
subst 7657 7659 7419 7680 7685
+ 6296 7652
+ 6306 6212
= 7688 7681
= 6212 1
+ 0 6770
spec 3 6770 349
+ 0 7651
+ 0 6211
= 7694 2
= 6211 1
* 168 6813
+ 6819 6819
* 356 7698
= 7699 1
* 168 6812
+ 7701 7701
* 356 6819
+ 7703 7703
= 7704 1
+ 6233 7701
+ 6300 7703
= 7707 6335
= 7703 1
* 1 4577
* 5 4579
= 7711 59
refl 7710
law 7713
subst 7712 4577 3408 4627 7714
* 6416 4466
spec 6541 4466 6542
* 795 4466
* 856 4476
= 7719 4635
refl 7718
law 7721
subst 7720 795 6416 6547 7722
= 1 7719
spec 6554 4466 6555
subst 7724 7718 7701 7725 7722
subst 7709 7718 7716 7723 7726
subst 7709 7716 7710 7717 7727
subst 7709 7710 6233 7715 7728
refl 7706
law 7730
subst 7708 7701 6233 7729 7731
+ 1 7703
= 7704 7733
refl 7702
law 7735
subst 7734 7701 6233 7729 7736
subst 7705 7706 6770 7732 7737
* 356 6821
+ 7703 861
= 7739 7740
spec 4657 6812 4658
spec 7741 6812 7742
subst 7700 7702 6770 7738 7743
= 6211 861
refl 7651
law 7746
subst 7745 6261 6813 6986 7747
subst 7696 7697 6770 7744 7748
refl 7693
law 7750
subst 7695 7651 6770 7749 7751
+ 1 6211
= 6212 7753
= 6207 1
* 0 6999
spec 49 6999 349
= 6207 48
refl 7650
law 7759
subst 7758 6257 6999 7151 7760
subst 7755 7756 0 7757 7761
refl 7652
law 7763
subst 7754 7650 0 7762 7764
subst 7690 7693 7691 7752 7765
subst 7690 7691 6770 7692 7766
refl 7687
law 7768
subst 7689 7652 6770 7767 7769
+ 1 6212
= 6213 7771
= 6199 1
+ 3415 7648
+ 3499 6198
= 7775 3620
= 6198 1
* 7171 7171
* 7173 7173
= 7779 1
* 3410 7171
* 1 7781
* 3487 7173
* 5 7783
= 7784 59
= 7783 1
* 168 7171
* 145 7787
* 356 7173
* 173 7789
= 7790 204
= 7789 1
* 1 6001
* 5 6003
= 7794 59
refl 7793
law 7796
subst 7795 6001 3400 6019 7797
* 6416 3410
spec 6541 3410 6542
* 795 3410
* 856 3487
= 7802 5565
refl 7801
law 7804
subst 7803 795 6416 6547 7805
= 1 7802
spec 6554 3410 6555
subst 7807 7801 7787 7808 7805
subst 7792 7801 7799 7806 7809
subst 7792 7799 7793 7800 7810
subst 7792 7793 6423 7798 7811
refl 7788
law 7813
subst 7791 7787 6423 7812 7814
spec 3815 7171 3816
subst 7786 7788 6430 7815 7816
subst 7786 6430 6229 6457 7817
refl 7782
law 7819
subst 7785 7781 6229 7818 7820
spec 7385 7171 7386
subst 7780 7782 6230 7821 7822
* 7171 6243
* 7173 6197
= 7825 7383
refl 7824
law 7827
subst 7826 6243 7171 7315 7828
= 6198 7319
refl 7648
law 7831
subst 7830 6243 7171 7315 7832
subst 7777 7824 7778 7829 7833
subst 7777 7778 6230 7823 7834
refl 7774
law 7836
subst 7776 7648 6230 7835 7837
+ 1 6198
= 6199 7839
= 6193 1
* 2070 6247
* 2083 6192
= 7843 4095
refl 7842
law 7845
subst 7844 6247 2070 7362 7846
= 6193 7395
refl 7647
law 7849
subst 7848 6247 2070 7362 7850
subst 7841 7842 4131 7847 7851
subst 7841 4131 3415 5802 7852
refl 7649
law 7854
subst 7840 7647 3415 7853 7855
subst 7773 7774 6410 7838 7856
subst 7773 6410 6296 6411 7857
refl 7653
law 7859
subst 7772 7649 6296 7858 7860
subst 7654 7687 7655 7770 7861
subst 7654 7655 7419 7686 7862
+ 7653 7501
refl 7864
law 7865
subst 7646 7653 7419 7863 7866
subst 6228 7502 7420 7644 7867
subst 6228 7420 6237 7498 7868
subst 6228 6237 6279 7416 7869
subst 6182 0 5 6186 7870
mp 3296 349 7871
intro 7872
mp 3254 6129 7873
intro 7874
dne 7875
subst 3249 0 17 3253 7876
intro 7877
= 257 0
= 293 0
imp 108 3131
imp 7880 7881
spec 166 17 349
spec 7882 128 7883
= 418 1
= 1 214
spec 2451 17 2452
refl 178
law 7888
subst 7886 178 257 7887 7889
subst 7885 178 0 349 7890
mp 7879 7884 7891
mp 3132 7892 349
mp 3188 7878 7893
mp 3187 349 7894
intro 7895
+ 734 3023
+ 7897 3194
* 7898 7898
+ 48 365
+ 7900 3200
* 7901 7901
+ 7899 7902
+ 204 3023
+ 3081 7904
* 7905 7905
+ 48 194
+ 3085 7907
* 7908 7908
+ 7906 7909
* 0 7910
* 7908 7905
* 7905 7908
+ 7912 7913
* 356 7914
+ 7911 7915
+ 7903 7916
+ 242 238
+ 7918 2988
* 3225 7919
+ 293 2442
+ 7921 2996
* 3232 7922
+ 7920 7923
+ 7917 7924
* 7901 7898
* 7898 7901
+ 7926 7927
* 356 7910
* 0 7914
+ 7929 7930
+ 7928 7931
* 3232 7919
* 3225 7922
+ 7933 7934
+ 7932 7935
= 7925 7936
= 1 147
refl 128
law 7939
subst 7938 128 0 349 7940
+ 3043 3019
+ 7942 3137
* 7943 7943
+ 1348 195
+ 7945 3142
* 7946 7946
+ 7944 7947
+ 3163 3019
+ 3028 7949
* 7950 7950
+ 1348 215
+ 3031 7952
* 7953 7953
+ 7951 7954
* 0 7955
* 7953 7950
* 7950 7953
+ 7957 7958
* 168 7959
+ 7956 7960
+ 7948 7961
+ 1348 239
+ 7963 2933
* 3167 7964
+ 3386 3019
+ 7966 2940
* 3172 7967
+ 7965 7968
+ 7962 7969
* 7946 7943
* 7943 7946
+ 7971 7972
* 168 7955
* 0 7959
+ 7974 7975
+ 7973 7976
* 3172 7964
* 3167 7967
+ 7978 7979
+ 7977 7980
= 7970 7981
+ 3098 3023
+ 7983 3302
* 7984 7984
+ 1348 365
+ 7986 3308
* 7987 7987
+ 7985 7988
+ 3221 3023
+ 3312 7990
* 7991 7991
+ 1348 194
+ 3316 7993
* 7994 7994
+ 7992 7995
* 0 7996
* 7994 7991
* 7991 7994
+ 7998 7999
* 356 8000
+ 7997 8001
+ 7989 8002
+ 1348 238
+ 8004 3330
* 3225 8005
+ 3279 3023
+ 8007 3336
* 3232 8008
+ 8006 8009
+ 8003 8010
* 7987 7984
* 7984 7987
+ 8012 8013
* 356 7996
* 0 8000
+ 8015 8016
+ 8014 8017
* 3232 8005
* 3225 8008
+ 8019 8020
+ 8018 8021
= 8011 8022
+ 7983 3361
* 8024 8024
+ 7986 3366
* 8026 8026
+ 8025 8027
+ 3370 7990
* 8029 8029
+ 3373 7993
* 8031 8031
+ 8030 8032
* 0 8033
* 8031 8029
* 8029 8031
+ 8035 8036
* 356 8037
+ 8034 8038
+ 8028 8039
+ 8004 3389
* 3225 8041
+ 8007 3394
* 3232 8043
+ 8042 8044
+ 8040 8045
= 8046 1
* 17 3407
* 5 8048
* 17 3411
* 17 8050
* 17 250
* 17 8052
+ 8051 8053
+ 8049 8054
+ 8049 8055
+ 3406 8056
+ 3403 8057
+ 7945 3425
+ 7942 3429
* 8059 8060
* 8060 8059
+ 8061 8062
+ 3434 7949
* 8064 8064
+ 3437 7952
* 8066 8066
+ 8065 8067
* 168 8068
* 8066 8064
* 8064 8066
+ 8070 8071
* 0 8072
+ 8069 8073
+ 8063 8074
+ 7963 3453
* 3172 8076
+ 7966 3458
* 3167 8078
+ 8077 8079
+ 8075 8080
* 8026 8024
* 8024 8026
+ 8082 8083
* 356 8033
* 0 8037
+ 8085 8086
+ 8084 8087
* 3232 8041
* 3225 8043
+ 8089 8090
+ 8088 8091
= 1 8092
= 8092 1
+ 8049 8051
+ 8049 8095
+ 3406 8096
+ 3403 8053
+ 8097 8098
* 128 3484
* 17 8100
* 128 3488
* 128 8102
+ 8101 8103
+ 8101 8104
+ 3483 8105
* 128 412
* 128 8107
+ 3497 8108
+ 8106 8109
= 8110 1
+ 3403 8056
+ 3406 8112
spec 3509 8056 3520
+ 8096 8098
+ 3406 8115
+ 8105 8109
+ 3483 8117
= 8118 3507
= 8117 1
+ 3403 8055
+ 8049 8121
+ 8101 3505
+ 8101 1
+ 3497 8124
= 8123 8125
* 147 3534
* 128 8127
+ 8128 8
+ 8128 1
+ 5 8130
= 8129 8131
all 8132
spec 34 8049 349
spec 8133 3403 8134
spec 8126 8055 8135
+ 8095 8098
+ 8049 8137
+ 8104 8109
+ 8101 8139
= 8140 8124
= 8139 1
+ 3403 8054
+ 8049 8143
spec 8126 8054 8135
+ 8051 8098
+ 8049 8146
+ 8103 8109
+ 8101 8148
= 8149 8124
+ 8103 3505
+ 8103 1
+ 3497 8152
= 8151 8153
* 147 3564
* 147 8155
+ 8156 8
+ 8156 1
+ 5 8158
= 8157 8159
all 8160
spec 34 8051 349
spec 8161 3403 8162
spec 8154 8053 8163
refl 8147
law 8165
subst 8150 8146 8143 8164 8166
+ 8104 1
+ 8101 8152
= 8168 8169
+ 8128 5
+ 8171 1
= 8172 8129
all 8173
spec 23 8049 349
spec 8174 8051 8175
spec 8170 8098 8176
subst 8142 8147 8144 8167 8177
subst 8142 8144 8121 8145 8178
refl 8138
law 8180
subst 8141 8137 8121 8179 8181
+ 8105 1
+ 8101 8168
= 8183 8184
spec 8174 8095 8175
spec 8185 8098 8186
subst 8120 8138 8122 8182 8187
subst 8120 8122 8112 8136 8188
refl 8116
law 8190
subst 8119 8115 8112 8189 8191
+ 8106 1
+ 3483 8183
= 8193 8194
spec 3609 8096 3610
spec 8195 8098 8196
subst 8111 8116 8113 8192 8197
subst 8111 8113 8058 8114 8198
+ 8097 8080
+ 8106 8091
= 8201 8193
= 8091 1
+ 8053 3403
+ 8108 1
+ 1 8108
= 8205 8206
spec 15 8053 349
spec 8207 3403 8208
+ 8053 8079
+ 8108 8090
= 8211 8205
= 8090 1
* 3411 8078
* 3488 8043
= 8215 3823
= 8043 1
= 8043 3922
= 8007 1
+ 0 3019
+ 0 3023
= 8221 2
spec 49 17 349
refl 8220
law 8224
subst 8222 3019 0 8223 8225
+ 1 3023
= 8007 8227
mul0 17
law 8229
refl 7966
law 8231
subst 8228 3386 0 8230 8232
subst 8219 8220 1597 8226 8233
subst 8219 1597 0 1599 8234
refl 8078
law 8236
subst 8218 7966 0 8235 8237
subst 8217 3836 3834 3921 8238
subst 8217 3834 3630 3835 8239
refl 8214
law 8241
subst 8216 8078 3630 8240 8242
* 1 8043
= 8090 8244
refl 8079
law 8246
subst 8245 3167 3411 4068 8247
subst 8213 8214 3631 8243 8248
subst 8213 3631 3403 3829 8249
refl 8210
law 8251
subst 8212 8079 3403 8250 8252
+ 1 8090
= 8091 8254
= 8089 1
* 250 239
* 412 238
= 8258 1
* 17 2067
* 172 8260
* 128 169
* 128 8262
* 169 8263
= 8264 1
* 172 2067
* 17 8266
* 169 8262
* 128 8268
= 8269 293
= 8268 1
* 2067 172
* 8262 1
* 128 734
= 8273 8274
all 6849
spec 86 17 349
spec 8276 172 8277
spec 8275 172 8278
* 195 172
* 365 169
= 8281 2982
spec 4108 17 4109
refl 8280
law 8284
subst 8282 195 2067 8283 8285
= 1 8281
* 365 1
* 169 293
= 8288 8289
spec 4121 17 4122
spec 8290 172 8291
subst 8287 8280 8266 8292 8285
subst 8271 8280 8272 8286 8293
subst 8271 8272 8052 8279 8294
refl 8267
law 8296
subst 8270 8266 8052 8295 8297
* 2067 2067
spec 8275 2067 8278
* 195 2067
* 365 8262
* 1 8262
= 8302 8303
refl 8301
law 8305
subst 8304 195 2067 8283 8306
= 1 8302
spec 8290 2067 8291
subst 8308 8301 8261 8309 8306
subst 8265 8301 8299 8307 8310
subst 8265 8299 8267 8300 8311
subst 8265 8267 8053 8298 8312
* 172 239
* 172 8314
* 169 238
* 169 8316
= 8317 734
= 8316 1
* 17 195
* 128 365
= 8321 293
refl 8320
law 8323
subst 8322 195 2067 8283 8324
* 2067 17
spec 8275 17 8278
* 195 17
* 365 128
= 8329 2442
refl 8328
law 8331
subst 8330 195 2067 8283 8332
= 1 8329
spec 8290 17 8291
subst 8334 8328 8314 8335 8332
subst 8319 8328 8326 8333 8336
subst 8319 8326 8320 8327 8337
subst 8319 8320 8260 8325 8338
refl 8315
law 8340
subst 8318 8314 8260 8339 8341
spec 4177 239 4178
subst 8259 8315 8261 8342 8343
subst 8259 8261 8053 8313 8344
* 250 8076
* 412 8041
= 8347 4175
= 8041 1
+ 239 0
add0 239
law 8351
+ 239 3453
+ 238 3389
+ 238 1
= 8354 8355
refl 8353
law 8357
subst 8356 3453 0 4223 8358
= 8041 4227
= 8004 1
+ 0 239
spec 3 239 349
+ 1 238
= 8004 8364
refl 7963
law 8366
subst 8365 1348 0 1630 8367
subst 8361 8362 239 8363 8368
refl 8076
law 8370
subst 8360 7963 239 8369 8371
subst 8349 8353 8350 8359 8372
subst 8349 8350 239 8352 8373
refl 8346
law 8375
subst 8348 8076 239 8374 8376
* 1 8041
= 8089 8378
refl 8077
law 8380
subst 8379 3172 250 4296 8381
subst 8256 8346 8257 8377 8382
subst 8256 8257 8053 8345 8383
refl 8080
law 8385
subst 8255 8077 8053 8384 8386
subst 8203 8210 8204 8253 8387
subst 8203 8204 8098 8209 8388
refl 8200
law 8390
subst 8202 8080 8098 8389 8391
+ 1 8091
= 8092 8393
= 8088 1
+ 8049 8049
+ 3406 8051
+ 8396 8397
+ 8101 8101
+ 3483 8103
+ 8399 8400
= 8401 1
+ 3406 8095
+ 8049 8403
+ 8101 3507
+ 3483 8124
= 8405 8406
spec 8133 3406 8134
spec 8407 8095 8408
+ 8049 8397
+ 8049 8410
+ 8101 8400
+ 8101 8412
= 8413 8124
spec 8407 8051 8408
refl 8411
law 8416
subst 8414 8410 8403 8415 8417
+ 8399 1
+ 8101 8124
= 8419 8420
spec 8174 8049 8175
spec 8421 8397 8422
subst 8402 8411 8404 8418 8423
subst 8402 8404 8097 8409 8424
+ 8396 8074
+ 8399 8087
= 8427 8419
= 8087 1
+ 8397 0
add0 8397
law 8431
+ 8397 8073
+ 8400 8086
+ 8400 1
= 8434 8435
= 8086 1
* 17 1822
* 5 8438
+ 8439 8439
* 0 8440
spec 49 8440 349
= 8086 48
= 8037 1
+ 8439 8071
* 128 1833
* 17 8446
+ 8447 8036
+ 8447 1
= 8448 8449
= 8036 1
* 4332 1800
* 4338 1807
= 8453 1
* 172 1800
* 5 8455
* 169 1807
* 17 8457
= 8458 70
= 8457 1
* 17 466
* 128 547
= 8462 293
refl 8461
law 8464
subst 8463 466 1822 4967 8465
* 2067 145
spec 8275 145 8278
* 195 145
* 365 173
= 8470 1952
refl 8469
law 8472
subst 8471 195 2067 8283 8473
= 1 8470
spec 8290 145 8291
subst 8475 8469 8455 8476 8473
subst 8460 8469 8467 8474 8477
subst 8460 8467 8461 8468 8478
subst 8460 8461 8438 8466 8479
refl 8456
law 8481
subst 8459 8455 8438 8480 8482
spec 4990 1800 4991
subst 8454 8456 8439 8483 8484
* 4332 8066
* 4338 8031
= 8487 4988
= 8031 1
+ 0 1800
spec 3 1800 349
+ 0 7952
+ 0 7993
= 8493 2
= 7993 1
+ 0 215
+ 0 194
= 8497 2
refl 8496
law 8499
subst 8498 215 1800 1955 8500
= 7993 1959
refl 7952
law 8503
subst 8502 1348 0 1630 8504
subst 8495 8496 8490 8501 8505
subst 8495 8490 1800 8491 8506
refl 8492
law 8508
subst 8494 7952 1800 8507 8509
+ 1 7993
= 8031 8511
refl 8066
law 8513
subst 8512 3437 0 4365 8514
subst 8489 8492 8490 8510 8515
subst 8489 8490 1800 8491 8516
refl 8486
law 8518
subst 8488 8066 1800 8517 8519
* 1 8031
= 8036 8521
= 8029 1
+ 4332 7949
+ 4338 7990
= 8525 4379
= 7990 1
= 7990 8227
refl 7949
law 8529
subst 8528 3163 0 3972 8530
subst 8527 8220 1597 8226 8531
subst 8527 1597 0 1599 8532
refl 8524
law 8534
subst 8526 7949 0 8533 8535
+ 1 7990
= 8029 8537
refl 8064
law 8539
subst 8538 3434 4332 4418 8540
subst 8523 8524 4403 8536 8541
subst 8523 4403 4332 4405 8542
refl 8071
law 8544
subst 8522 8064 4332 8543 8545
subst 8451 8486 8452 8520 8546
subst 8451 8452 8439 8485 8547
refl 8445
law 8549
subst 8450 8071 8439 8548 8550
+ 1 8036
= 8037 8552
= 8035 1
* 1800 4332
* 1807 4338
= 8556 1
* 17 4873
* 128 4875
= 8559 1
* 406 1822
* 257 1
* 17 293
= 8562 8563
spec 3656 17 3657
spec 8564 1822 8565
* 69 1822
* 178 1833
= 8568 4617
refl 8567
law 8570
subst 8569 69 406 2771 8571
= 1 8568
* 178 1
* 128 70
= 8574 8575
spec 8276 5 8277
spec 8576 1822 8577
subst 8573 8567 8558 8578 8571
subst 8560 8567 8561 8572 8579
subst 8560 8561 8439 8566 8580
* 17 4899
* 128 4901
= 8583 293
refl 8582
law 8585
subst 8584 4899 4873 4917 8586
* 1807 1
* 128 204
= 8588 8589
spec 8276 145 8277
spec 8590 4332 8591
subst 8557 8582 8558 8587 8592
subst 8557 8558 8439 8581 8593
* 1800 8064
* 1807 8029
= 8596 8588
refl 8595
law 8598
subst 8597 8064 4332 8543 8599
* 1 8029
= 8035 8601
refl 8070
law 8603
subst 8602 8066 1800 8517 8604
subst 8554 8595 8555 8600 8605
subst 8554 8555 8439 8594 8606
refl 8072
law 8608
subst 8553 8070 8439 8607 8609
subst 8444 8445 8440 8551 8610
refl 8073
law 8612
subst 8443 8072 8440 8611 8613
subst 8437 8441 0 8442 8614
refl 8433
law 8616
subst 8436 8073 0 8615 8617
+ 1 8086
= 8087 8619
= 8085 1
* 17 229
* 17 8622
+ 4465 8623
* 168 8624
* 128 251
* 128 8626
+ 4475 8627
* 356 8628
= 8629 1
* 168 8623
+ 4485 8631
* 356 8627
+ 4488 8633
= 8634 1
+ 3406 8631
+ 3483 8633
= 8637 3507
= 8633 1
* 168 8622
* 17 8640
* 356 8626
* 128 8642
= 8643 293
= 8642 1
* 17 3994
* 128 3995
= 8647 293
refl 8646
law 8649
subst 8648 3994 3411 4021 8650
* 17 168
* 8652 229
* 128 356
* 8654 1
* 128 861
= 8655 8656
spec 8276 168 8277
spec 8657 229 8658
* 470 229
* 551 251
= 8661 4537
spec 3772 17 3773
refl 8660
law 8664
subst 8662 470 8652 8663 8665
= 1 8661
* 551 1
* 356 293
= 8668 8669
spec 3785 17 3786
spec 8670 229 8671
subst 8667 8660 8640 8672 8665
subst 8645 8660 8653 8666 8673
subst 8645 8653 8646 8659 8674
subst 8645 8646 8050 8651 8675
refl 8641
law 8677
subst 8644 8640 8050 8676 8678
* 8652 8622
spec 8657 8622 8658
* 470 8622
* 551 8626
* 1 8626
= 8683 8684
refl 8682
law 8686
subst 8685 470 8652 8663 8687
= 1 8683
spec 8670 8622 8671
subst 8689 8682 8631 8690 8687
subst 8639 8682 8680 8688 8691
subst 8639 8680 8641 8681 8692
subst 8639 8641 8051 8679 8693
refl 8636
law 8695
subst 8638 8631 8051 8694 8696
+ 1 8633
= 8634 8698
refl 8632
law 8700
subst 8699 4485 3406 4754 8701
subst 8635 8636 8397 8697 8702
spec 4762 8623 4763
subst 8630 8632 8397 8703 8704
= 8085 861
= 8033 1
+ 4465 8067
+ 4475 8032
= 8709 4759
= 8032 1
* 1800 1800
* 1807 1807
= 8713 1
* 145 1800
* 17 8715
* 173 1807
* 128 8717
= 8718 293
= 8717 1
* 1800 145
spec 8590 145 8591
* 215 145
* 194 173
= 8724 1952
refl 8723
law 8726
subst 8725 215 1800 1955 8727
= 1 8724
* 194 1
* 173 293
= 8730 8731
spec 3674 17 3675
spec 8732 145 8733
subst 8729 8723 8715 8734 8727
subst 8720 8723 8721 8728 8735
subst 8720 8721 8622 8722 8736
refl 8716
law 8738
subst 8719 8715 8622 8737 8739
spec 8590 1800 8591
subst 8714 8716 8623 8740 8741
* 1800 8066
* 1807 8031
= 8744 8588
refl 8743
law 8746
subst 8745 8066 1800 8517 8747
= 8032 8521
refl 8067
law 8750
subst 8749 8066 1800 8517 8751
subst 8711 8743 8712 8748 8752
subst 8711 8712 8623 8742 8753
refl 8708
law 8755
subst 8710 8067 8623 8754 8756
+ 1 8032
= 8033 8758
= 8030 1
* 4332 8064
* 4338 8029
= 8762 4988
refl 8761
law 8764
subst 8763 8064 4332 8543 8765
= 8030 8601
refl 8065
law 8768
subst 8767 8064 4332 8543 8769
subst 8760 8761 4947 8766 8770
subst 8760 4947 4465 5027 8771
refl 8068
law 8773
subst 8759 8065 4465 8772 8774
subst 8707 8708 8624 8757 8775
refl 8069
law 8777
subst 8706 8068 8624 8776 8778
subst 8621 8625 8397 8705 8779
refl 8074
law 8781
subst 8620 8069 8397 8780 8782
subst 8429 8433 8430 8618 8783
subst 8429 8430 8397 8432 8784
refl 8426
law 8786
subst 8428 8074 8397 8785 8787
+ 1 8087
= 8088 8789
= 8084 1
+ 8049 8062
+ 8101 8083
= 8793 8124
= 8083 1
* 5097 2067
* 5103 8262
= 8797 1
* 3410 2067
* 5 8799
* 3487 8262
* 17 8801
= 8802 70
= 8801 1
* 17 2095
* 145 8805
* 128 2110
* 173 8807
= 8808 1
* 1800 2095
spec 8590 2095 8591
* 215 2095
* 194 2110
= 8813 5451
refl 8812
law 8815
subst 8814 215 1800 1955 8816
= 1 8813
spec 8732 2095 8733
subst 8818 8812 8806 8819 8816
subst 8809 8812 8810 8817 8820
subst 8809 8810 8048 8811 8821
* 168 2067
* 145 8823
* 356 8262
* 173 8825
= 8826 204
= 8825 1
* 17 626
* 128 680
= 8830 293
refl 8829
law 8832
subst 8831 626 2095 4592 8833
* 8652 172
spec 8657 172 8658
* 470 172
* 551 169
= 8838 2982
refl 8837
law 8840
subst 8839 470 8652 8663 8841
= 1 8838
spec 8670 172 8671
subst 8843 8837 8823 8844 8841
subst 8828 8837 8835 8842 8845
subst 8828 8835 8829 8836 8846
subst 8828 8829 8805 8834 8847
refl 8824
law 8849
subst 8827 8823 8805 8848 8850
spec 3815 2067 3816
subst 8804 8824 8806 8851 8852
subst 8804 8806 8048 8822 8853
refl 8800
law 8855
subst 8803 8799 8048 8854 8856
spec 5979 2067 5980
subst 8798 8800 8049 8857 8858
* 5097 8059
* 5103 8026
= 8861 5977
= 8026 1
+ 2067 0
add0 2067
law 8865
+ 2067 3425
+ 8262 3366
+ 8262 1
= 8868 8869
refl 8867
law 8871
subst 8870 3425 0 5162 8872
= 8026 5166
= 7986 1
+ 0 2067
spec 3 2067 349
+ 0 195
+ 0 365
= 8879 2
refl 8878
law 8881
subst 8880 195 2067 8283 8882
+ 1 365
= 7986 8884
refl 7945
law 8886
subst 8885 1348 0 1630 8887
subst 8875 8878 8876 8883 8888
subst 8875 8876 2067 8877 8889
refl 8059
law 8891
subst 8874 7945 2067 8890 8892
subst 8863 8867 8864 8873 8893
subst 8863 8864 2067 8866 8894
refl 8860
law 8896
subst 8862 8059 2067 8895 8897
* 1 8026
= 8083 8899
= 8024 1
+ 0 5097
spec 3 5097 349
+ 0 3429
+ 0 3361
= 8905 2
refl 8904
law 8907
subst 8906 3429 5097 5247 8908
= 8024 5251
= 7983 1
= 7983 8227
refl 7942
law 8913
subst 8912 3043 0 4052 8914
subst 8911 8220 1597 8226 8915
subst 8911 1597 0 1599 8916
refl 8060
law 8918
subst 8910 7942 0 8917 8919
subst 8901 8904 8902 8909 8920
subst 8901 8902 5097 8903 8921
refl 8062
law 8923
subst 8900 8060 5097 8922 8924
subst 8795 8860 8796 8898 8925
subst 8795 8796 8049 8859 8926
refl 8792
law 8928
subst 8794 8062 8049 8927 8929
+ 1 8083
= 8084 8931
= 8082 1
* 2067 5097
* 8262 5103
= 8935 1
* 17 5809
* 128 5811
= 8938 1
* 406 3407
spec 8564 3407 8565
* 69 3407
* 178 3484
= 8943 5818
refl 8942
law 8945
subst 8944 69 406 2771 8946
= 1 8943
spec 8576 3407 8577
subst 8948 8942 8937 8949 8946
subst 8939 8942 8940 8947 8950
subst 8939 8940 8049 8941 8951
* 17 5828
* 128 5830
= 8954 293
refl 8953
law 8956
subst 8955 5828 5809 5877 8957
spec 8275 5097 8278
subst 8936 8953 8937 8958 8959
subst 8936 8937 8049 8952 8960
* 2067 8060
* 8262 8024
= 8963 8273
refl 8962
law 8965
subst 8964 8060 5097 8922 8966
* 1 8024
= 8082 8968
refl 8061
law 8970
subst 8969 8059 2067 8895 8971
subst 8933 8962 8934 8967 8972
subst 8933 8934 8049 8961 8973
refl 8063
law 8975
subst 8932 8061 8049 8974 8976
subst 8791 8792 8396 8930 8977
refl 8075
law 8979
subst 8790 8063 8396 8978 8980
subst 8395 8426 8398 8788 8981
subst 8395 8398 8097 8425 8982
refl 8081
law 8984
subst 8394 8075 8097 8983 8985
subst 8094 8200 8099 8392 8986
subst 8094 8099 8058 8199 8987
subst 8093 8081 8058 8988 8985
+ 8049 8053
+ 8049 8990
+ 3403 8991
+ 8992 8397
+ 8101 8108
+ 8101 8994
+ 3497 8995
+ 8996 8400
= 8997 1
+ 8991 8397
+ 3403 8999
+ 8995 8400
+ 3497 9001
= 9002 3505
= 9001 1
+ 3406 8055
+ 8049 9005
spec 8407 8055 8408
+ 8990 8397
+ 8049 9008
+ 8994 8400
+ 8101 9010
= 9011 8124
= 9010 1
+ 3406 8054
+ 8049 9014
spec 8407 8054 8408
+ 8053 8397
+ 8049 9017
+ 8108 8400
+ 8101 9019
= 9020 8124
= 9019 1
+ 8053 8051
+ 3406 9023
+ 8108 8103
+ 3483 9025
= 9026 3507
spec 8207 8051 8208
refl 9024
law 9029
subst 9027 9023 8054 9028 9030
+ 8108 3507
+ 3483 8205
= 9032 9033
* 147 494
* 147 9035
+ 9036 8
+ 9036 1
+ 5 9038
= 9037 9039
all 9040
spec 34 8053 349
spec 9041 3406 9042
spec 9034 8051 9043
subst 9022 9024 9014 9031 9044
refl 9018
law 9046
subst 9021 9017 9014 9045 9047
+ 8994 1
+ 8101 8205
= 9049 9050
spec 8174 8053 8175
spec 9051 8397 9052
subst 9013 9018 9015 9048 9053
subst 9013 9015 9005 9016 9054
refl 9009
law 9056
subst 9012 9008 9005 9055 9057
+ 8995 1
+ 8101 9049
= 9059 9060
spec 8174 8990 8175
spec 9061 8397 9062
subst 9004 9009 9006 9058 9063
subst 9004 9006 8057 9007 9064
refl 9000
law 9066
subst 9003 8999 8057 9065 9067
+ 8996 1
+ 3497 9059
= 9069 9070
spec 5410 8991 5411
spec 9071 8397 9072
subst 8998 9000 8058 9068 9073
* 3167 8076
* 3172 8078
+ 9075 9076
+ 8992 9077
+ 8996 8045
= 9079 9069
= 8045 1
+ 8051 3406
+ 1 8103
= 8152 9083
spec 15 8051 349
spec 9084 3406 9085
+ 8051 9076
+ 8103 8044
= 9088 8152
= 8044 1
* 250 8078
* 412 8043
= 9092 4175
refl 9091
law 9094
subst 9093 8078 3630 8240 9095
= 8044 8244
refl 9076
law 9098
subst 9097 3172 250 4296 9099
subst 9090 9091 5431 9096 9100
subst 9090 5431 3406 5526 9101
refl 9087
law 9103
subst 9089 9076 3406 9102 9104
+ 1 8044
= 8045 9106
= 8042 1
* 3411 239
* 3488 238
= 9110 1
* 17 3410
* 17 9112
* 145 9113
* 128 3487
* 128 9115
* 173 9116
= 9117 1
* 145 9112
* 17 9119
* 173 9115
* 128 9121
= 9122 293
= 9121 1
* 1800 3410
spec 8590 3410 8591
* 215 3410
* 194 3487
= 9128 5565
refl 9127
law 9130
subst 9129 215 1800 1955 9131
= 1 9128
spec 8732 3410 8733
subst 9133 9127 9119 9134 9131
subst 9124 9127 9125 9132 9135
subst 9124 9125 8050 9126 9136
refl 9120
law 9138
subst 9123 9119 8050 9137 9139
* 1800 9112
spec 8590 9112 8591
* 215 9112
* 194 9115
* 1 9115
= 9144 9145
refl 9143
law 9147
subst 9146 215 1800 1955 9148
= 1 9144
spec 8732 9112 8733
subst 9150 9143 9114 9151 9148
subst 9118 9143 9141 9149 9152
subst 9118 9141 9120 9142 9153
subst 9118 9120 8051 9140 9154
* 3410 239
* 145 9156
* 3487 238
* 173 9158
= 9159 204
= 9158 1
* 17 8652
* 145 9162
* 128 8654
* 173 9164
= 9165 1
* 145 8652
* 17 9167
* 173 8654
* 128 9169
= 9170 293
= 9169 1
* 1800 168
spec 8590 168 8591
* 215 168
* 194 356
= 9176 3770
refl 9175
law 9178
subst 9177 215 1800 1955 9179
= 1 9176
spec 8732 168 8733
subst 9181 9175 9167 9182 9179
subst 9172 9175 9173 9180 9183
subst 9172 9173 9112 9174 9184
refl 9168
law 9186
subst 9171 9167 9112 9185 9187
* 1800 8652
spec 8590 8652 8591
* 215 8652
* 194 8654
* 1 8654
= 9192 9193
refl 9191
law 9195
subst 9194 215 1800 1955 9196
= 1 9192
spec 8732 8652 8733
subst 9198 9191 9163 9199 9196
subst 9166 9191 9189 9197 9200
subst 9166 9189 9168 9190 9201
subst 9166 9168 9113 9188 9202
* 168 239
* 145 9204
* 356 238
* 173 9206
= 9207 204
= 9206 1
* 17 470
* 128 551
= 9211 293
refl 9210
law 9213
subst 9212 470 8652 8663 9214
* 8652 17
spec 8657 17 8658
* 470 17
* 551 128
= 9219 2442
refl 9218
law 9221
subst 9220 470 8652 8663 9222
= 1 9219
spec 8670 17 8671
subst 9224 9218 9204 9225 9222
subst 9209 9218 9216 9223 9226
subst 9209 9216 9210 9217 9227
subst 9209 9210 9162 9215 9228
refl 9205
law 9230
subst 9208 9204 9162 9229 9231
spec 3815 239 3816
subst 9161 9205 9163 9232 9233
subst 9161 9163 9113 9203 9234
refl 9157
law 9236
subst 9160 9156 9113 9235 9237
spec 3825 239 3826
subst 9111 9157 9114 9238 9239
subst 9111 9114 8051 9155 9240
* 3411 8076
* 3488 8041
= 9243 3823
refl 9242
law 9245
subst 9244 8076 239 8374 9246
= 8042 8378
refl 9075
law 9249
subst 9248 3167 3411 4068 9250
subst 9108 9242 9109 9247 9251
subst 9108 9109 8051 9241 9252
refl 9077
law 9254
subst 9107 9075 8051 9253 9255
subst 9081 9087 9082 9105 9256
subst 9081 9082 8397 9086 9257
refl 9078
law 9259
subst 9080 9077 8397 9258 9260
+ 1 8045
= 8046 9262
* 8060 8060
* 8059 8059
+ 9264 9265
* 0 8068
* 168 8072
+ 9267 9268
+ 9266 9269
= 8040 1
+ 8098 8396
+ 8109 8399
= 9273 1
+ 8053 8396
+ 3403 9275
+ 8108 8399
+ 3497 9277
= 9278 3505
= 9277 1
+ 8053 8049
+ 8049 9281
+ 8108 8101
+ 8101 9283
= 9284 8124
spec 8207 8049 8208
refl 9282
law 9287
subst 9285 9281 8990 9286 9288
+ 8108 8124
= 9290 9050
spec 9041 8049 9042
spec 9291 8049 9292
subst 9280 9282 8991 9289 9293
refl 9276
law 9295
subst 9279 9275 8991 9294 9296
+ 8109 1
+ 3497 8205
= 9298 9299
spec 5410 8053 5411
spec 9300 8396 9301
subst 9274 9276 8992 9297 9302
+ 8098 9269
+ 8109 8039
= 9305 9298
= 8039 1
+ 0 8396
spec 3 8396 349
+ 0 9268
+ 0 8038
= 9311 2
= 8038 1
* 168 8440
+ 8447 8447
* 356 9315
= 9316 1
* 168 8439
+ 9318 9318
* 356 8447
+ 9320 9320
= 9321 1
+ 8049 9318
+ 8101 9320
= 9324 8124
= 9320 1
* 168 8438
* 5 9327
* 356 8446
* 17 9329
= 9330 70
= 9329 1
* 17 4583
* 128 4585
= 9334 293
refl 9333
law 9336
subst 9335 4583 3407 4609 9337
* 8652 1822
spec 8657 1822 8658
* 470 1822
* 551 1833
= 9342 4617
refl 9341
law 9344
subst 9343 470 8652 8663 9345
= 1 9342
spec 8670 1822 8671
subst 9347 9341 9327 9348 9345
subst 9332 9341 9339 9346 9349
subst 9332 9339 9333 9340 9350
subst 9332 9333 8048 9338 9351
refl 9328
law 9353
subst 9331 9327 8048 9352 9354
* 3629 8438
spec 3765 8438 3766
* 791 8438
* 848 8446
* 1 8446
= 9359 9360
refl 9358
law 9362
subst 9361 791 3629 3774 9363
= 1 9359
spec 3781 8438 3787
subst 9365 9358 9318 9366 9363
subst 9326 9358 9356 9364 9367
subst 9326 9356 9328 9357 9368
subst 9326 9328 8049 9355 9369
refl 9323
law 9371
subst 9325 9318 8049 9370 9372
+ 1 9320
= 9321 9374
refl 9319
law 9376
subst 9375 9318 8049 9370 9377
subst 9322 9323 8396 9373 9378
* 356 8449
+ 9320 861
= 9380 9381
spec 4657 8439 4658
spec 9382 8439 9383
subst 9317 9319 8396 9379 9384
= 8038 861
refl 9268
law 9387
subst 9386 8072 8440 8611 9388
subst 9313 9314 8396 9385 9389
refl 9310
law 9391
subst 9312 9268 8396 9390 9392
+ 1 8038
= 8039 9394
= 8034 1
* 0 8624
spec 49 8624 349
= 8034 48
refl 9267
law 9400
subst 9399 8068 8624 8776 9401
subst 9396 9397 0 9398 9402
refl 9269
law 9404
subst 9395 9267 0 9403 9405
subst 9307 9310 9308 9393 9406
subst 9307 9308 8396 9309 9407
refl 9304
law 9409
subst 9306 9269 8396 9408 9410
+ 1 8039
= 8040 9412
= 8028 1
+ 3403 9265
+ 3497 8027
= 9416 3505
= 8027 1
* 8262 8262
= 9419 1
subst 9420 8267 8053 8298 8300
* 2067 8059
* 8262 8026
= 9423 8273
refl 9422
law 9425
subst 9424 8059 2067 8895 9426
= 8027 8899
refl 9265
law 9429
subst 9428 8059 2067 8895 9430
subst 9418 9422 8299 9427 9431
subst 9418 8299 8053 9421 9432
refl 9415
law 9434
subst 9417 9265 8053 9433 9435
+ 1 8027
= 8028 9437
= 8025 1
* 5097 8060
* 5103 8024
= 9441 5977
refl 9440
law 9443
subst 9442 8060 5097 8922 9444
= 8025 8968
refl 9264
law 9447
subst 9446 8060 5097 8922 9448
subst 9439 9440 5907 9445 9449
subst 9439 5907 3403 6047 9450
refl 9266
law 9452
subst 9438 9264 3403 9451 9453
subst 9414 9415 8098 9436 9454
refl 9270
law 9456
subst 9413 9266 8098 9455 9457
subst 9271 9304 9272 9411 9458
subst 9271 9272 8992 9303 9459
+ 9270 9077
refl 9461
law 9462
subst 9263 9270 8992 9460 9463
subst 8047 9078 8993 9261 9464
subst 8047 8993 8058 9074 9465
subst 8047 8058 8081 8989 9466
subst 8023 0 1 3356 9467
intro 9468
mp 107 9469 6126
mp 7982 349 9470
intro 9471
+ 7983 6134
* 9473 9473
+ 7986 6139
* 9475 9475
+ 9474 9476
+ 6143 7990
* 9478 9478
+ 6146 7993
* 9480 9480
+ 9479 9481
* 0 9482
* 9480 9478
* 9478 9480
+ 9484 9485
* 356 9486
+ 9483 9487
+ 9477 9488
+ 8004 6161
* 3225 9490
+ 8007 6166
* 3232 9492
+ 9491 9493
+ 9489 9494
* 9475 9473
* 9473 9475
+ 9496 9497
* 356 9482
* 0 9486
+ 9499 9500
+ 9498 9501
* 3232 9490
* 3225 9492
+ 9503 9504
+ 9502 9505
= 9495 9506
+ 7983 6191
* 9508 9508
+ 7986 6196
* 9510 9510
+ 9509 9511
+ 6200 7990
* 9513 9513
+ 6203 7993
* 9515 9515
+ 9514 9516
* 0 9517
* 9515 9513
* 9513 9515
+ 9519 9520
* 356 9521
+ 9518 9522
+ 9512 9523
+ 8004 6218
* 3225 9525
+ 8007 6223
* 3232 9527
+ 9526 9528
+ 9524 9529
= 9530 1
* 1 8048
+ 9532 8054
+ 9532 9533
+ 6232 9534
+ 6230 9535
+ 7945 6242
+ 7942 6246
* 9537 9538
* 9538 9537
+ 9539 9540
+ 6251 7949
* 9542 9542
+ 6254 7952
* 9544 9544
+ 9543 9545
* 168 9546
* 9544 9542
* 9542 9544
+ 9548 9549
* 0 9550
+ 9547 9551
+ 9541 9552
+ 7963 6270
* 3172 9554
+ 7966 6275
* 3167 9556
+ 9555 9557
+ 9553 9558
* 9510 9508
* 9508 9510
+ 9560 9561
* 356 9517
* 0 9521
+ 9563 9564
+ 9562 9565
* 3232 9525
* 3225 9527
+ 9567 9568
+ 9566 9569
= 1 9570
= 9570 1
+ 9532 8051
+ 9532 9573
+ 6232 9574
+ 6230 8053
+ 9575 9576
* 5 8100
+ 9578 8103
+ 9578 9579
+ 6299 9580
+ 6305 8108
+ 9581 9582
= 9583 1
+ 6230 9534
+ 6232 9585
spec 6315 9534 6324
+ 9574 9576
+ 6232 9588
+ 9580 9582
+ 6299 9590
= 9591 6313
= 9590 1
+ 6230 9533
+ 9532 9594
+ 9578 6311
+ 9578 1
+ 6305 9597
= 9596 9598
* 17 8127
+ 9600 8
+ 9600 1
+ 5 9602
= 9601 9603
all 9604
spec 34 9532 349
spec 9605 6230 9606
spec 9599 9533 9607
+ 9573 9576
+ 9532 9609
+ 9579 9582
+ 9578 9611
= 9612 9597
= 9611 1
+ 6230 8054
+ 9532 9615
spec 9599 8054 9607
+ 8051 9576
+ 9532 9618
+ 8103 9582
+ 9578 9620
= 9621 9597
+ 8103 6311
+ 6305 8152
= 9623 9624
spec 8161 6230 8162
spec 9625 8053 9626
refl 9619
law 9628
subst 9622 9618 9615 9627 9629
+ 9579 1
+ 9578 8152
= 9631 9632
+ 9600 5
+ 9634 1
= 9635 9601
all 9636
spec 23 9532 349
spec 9637 8051 9638
spec 9633 9576 9639
subst 9614 9619 9616 9630 9640
subst 9614 9616 9594 9617 9641
refl 9610
law 9643
subst 9613 9609 9594 9642 9644
+ 9580 1
+ 9578 9631
= 9646 9647
spec 9637 9573 9638
spec 9648 9576 9649
subst 9593 9610 9595 9645 9650
subst 9593 9595 9585 9608 9651
refl 9589
law 9653
subst 9592 9588 9585 9652 9654
+ 9581 1
+ 6299 9646
= 9656 9657
spec 6400 9574 6401
spec 9658 9576 9659
subst 9584 9589 9586 9655 9660
subst 9584 9586 9536 9587 9661
+ 9575 9558
+ 9581 9569
= 9664 9656
= 9569 1
+ 8053 6230
spec 8207 6230 8208
+ 8053 9557
+ 8108 9568
= 9670 8205
= 9568 1
* 3411 9556
* 3488 9527
= 9674 3823
= 9527 1
= 9527 6681
refl 9556
law 9678
subst 9677 7966 0 8235 9679
subst 9676 6596 6594 6680 9680
subst 9676 6594 6417 6595 9681
refl 9673
law 9683
subst 9675 9556 6417 9682 9684
* 1 9527
= 9568 9686
refl 9557
law 9688
subst 9687 3167 3411 4068 9689
subst 9672 9673 6418 9685 9690
subst 9672 6418 6230 6589 9691
refl 9669
law 9693
subst 9671 9557 6230 9692 9694
+ 1 9568
= 9569 9696
= 9567 1
* 250 9554
* 412 9525
= 9700 4175
= 9525 1
+ 239 6270
+ 238 6218
= 9704 8355
refl 9703
law 9706
subst 9705 6270 0 6738 9707
= 9525 6742
refl 9554
law 9710
subst 9709 7963 239 8369 9711
subst 9702 9703 8350 9708 9712
subst 9702 8350 239 8352 9713
refl 9699
law 9715
subst 9701 9554 239 9714 9716
* 1 9525
= 9567 9718
refl 9555
law 9720
subst 9719 3172 250 4296 9721
subst 9698 9699 8257 9717 9722
subst 9698 8257 8053 8345 9723
refl 9558
law 9725
subst 9697 9555 8053 9724 9726
subst 9666 9669 9667 9695 9727
subst 9666 9667 9576 9668 9728
refl 9663
law 9730
subst 9665 9558 9576 9729 9731
+ 1 9569
= 9570 9733
= 9566 1
+ 0 9575
spec 3 9575 349
+ 0 9552
+ 0 9565
= 9739 2
= 9565 1
+ 9575 0
add0 9575
law 9743
+ 9575 9551
+ 9581 9564
= 9746 9656
= 9564 1
= 9564 48
= 9521 1
+ 0 9549
+ 0 9520
= 9752 2
= 9520 1
+ 6824 1800
* 0 9755
spec 49 9755 349
* 0 9544
* 0 9515
= 9759 48
= 9515 1
+ 6824 7952
+ 6826 7993
= 9763 6889
refl 9762
law 9765
subst 9764 7952 1800 8507 9766
= 9515 8511
refl 9544
law 9769
subst 9768 6254 6824 6911 9770
subst 9761 9762 9755 9767 9771
refl 9758
law 9773
subst 9760 9544 9755 9772 9774
* 1 9515
= 9520 9776
= 9513 1
+ 0 7949
+ 0 7990
= 9780 2
refl 9779
law 9782
subst 9781 7949 0 8533 9783
= 9513 8537
refl 9542
law 9786
subst 9785 6251 0 6938 9787
subst 9778 9779 1597 9784 9788
subst 9778 1597 0 1599 9789
refl 9549
law 9791
subst 9777 9542 0 9790 9792
subst 9754 9758 9756 9775 9793
subst 9754 9756 0 9757 9794
refl 9751
law 9796
subst 9753 9549 0 9795 9797
+ 1 9520
= 9521 9799
= 9519 1
* 9755 0
mul0 9755
law 9803
* 9755 9542
+ 6826 1807
* 9806 9513
* 9806 1
= 9807 9808
refl 9805
law 9810
subst 9809 9542 0 9790 9811
* 1 9513
= 9519 9813
refl 9548
law 9815
subst 9814 9544 9755 9772 9816
subst 9801 9805 9802 9812 9817
subst 9801 9802 0 9804 9818
refl 9550
law 9820
subst 9800 9548 0 9819 9821
subst 9750 9751 1597 9798 9822
subst 9750 1597 0 1599 9823
refl 9551
law 9825
subst 9749 9550 0 9824 9826
subst 9748 1348 0 1630 9827
refl 9745
law 9829
subst 9747 9551 0 9828 9830
+ 1 9564
= 9565 9832
= 9563 1
* 1 8438
+ 9835 8623
+ 9835 9836
+ 6998 9837
* 168 9838
* 5 8446
+ 9840 8627
+ 9840 9841
+ 7002 9842
* 356 9843
= 9844 1
* 168 9837
+ 7006 9846
* 356 9842
+ 7008 9848
= 9849 1
+ 6232 9846
+ 6299 9848
= 9852 6313
= 9848 1
* 168 9835
* 168 9836
+ 9855 9856
* 356 9840
* 356 9841
+ 9858 9859
= 9860 1
+ 9532 9856
+ 9578 9859
= 9863 9597
= 9859 1
+ 9855 8631
+ 9858 8633
= 9867 1
+ 9532 8631
+ 9578 8633
= 9870 9597
refl 9869
law 9872
subst 9871 8631 8051 8694 9873
= 9867 8698
= 9858 1
* 1 9327
* 5 9329
= 9878 59
refl 9877
law 9880
subst 9879 9327 8048 9352 9881
* 6416 8438
spec 6541 8438 6542
* 795 8438
* 856 8446
= 9886 9360
refl 9885
law 9888
subst 9887 795 6416 6547 9889
= 1 9886
spec 6554 8438 6555
subst 9891 9885 9855 9892 9889
subst 9876 9885 9883 9890 9893
subst 9876 9883 9877 9884 9894
subst 9876 9877 9532 9882 9895
refl 9866
law 9897
subst 9875 9855 9532 9896 9898
subst 9868 9869 9573 9874 9899
+ 9840 1
* 356 9901
+ 9858 861
= 9902 9903
spec 4657 9835 4658
spec 9904 8623 9905
subst 9865 9866 9573 9900 9906
refl 9862
law 9908
subst 9864 9856 9573 9907 9909
+ 1 9859
= 9860 9911
refl 9857
law 9913
subst 9912 9855 9532 9896 9914
subst 9861 9862 9574 9910 9915
spec 9904 9836 9905
subst 9854 9857 9574 9916 9917
refl 9851
law 9919
subst 9853 9846 9574 9918 9920
+ 1 9848
= 9849 9922
refl 9847
law 9924
subst 9923 7006 6232 7062 9925
subst 9850 9851 9575 9921 9926
spec 7070 9837 7071
subst 9845 9847 9575 9927 9928
= 9563 861
= 9517 1
+ 0 9838
spec 3 9838 349
+ 0 9545
+ 0 9516
= 9935 2
= 9516 1
* 9755 9755
* 9806 9806
= 9939 1
+ 6998 9835
+ 9941 9836
+ 7002 9840
+ 9943 1
+ 7002 9901
= 9944 9945
* 17 494
* 17 9947
+ 9948 5
+ 9949 1
+ 9948 8
= 9950 9951
all 9952
spec 23 6998 349
spec 9953 9835 9954
spec 9946 9836 9955
* 6824 9755
* 1800 9755
+ 9957 9958
* 6826 9806
* 1807 9806
+ 9960 9961
= 9962 1
+ 9941 9958
+ 9943 9961
= 9965 9944
= 9961 1
* 1800 6824
+ 9968 8712
* 1807 6826
+ 9970 8713
= 9971 1
+ 9835 8712
+ 9840 8713
= 9974 9901
refl 9973
law 9976
subst 9975 8712 8623 8742 9977
+ 1 8713
= 9971 9979
= 9970 1
* 17 6829
* 128 6831
= 9983 1
* 748 1822
* 2381 1
* 5 293
= 9986 9987
spec 85 17 6440
spec 9988 1822 9989
* 70 1822
* 296 1833
= 9992 4617
refl 9991
law 9994
subst 9993 70 748 2445 9995
= 1 9992
spec 8276 1 8277
spec 3655 1822 9998
subst 9997 9991 9982 9999 9995
subst 9984 9991 9985 9996 10000
subst 9984 9985 9835 9990 10001
* 17 6855
* 128 6857
= 10004 293
refl 10003
law 10006
subst 10005 6855 6829 6873 10007
spec 8590 6824 8591
subst 9981 10003 9982 10008 10009
subst 9981 9982 9835 10002 10010
refl 9969
law 10012
subst 9980 9968 9835 10011 10013
subst 9972 9973 9836 9978 10014
* 1807 6889
+ 9970 8588
= 10016 10017
* 1819 8
* 1819 5
* 1819 1
+ 10020 10021
= 10019 10022
all 10023
spec 74 1800 349
spec 10024 6824 10025
spec 10018 1800 10026
subst 9967 9969 9836 10015 10027
refl 9964
law 10029
subst 9966 9958 9836 10028 10030
+ 1 9961
= 9962 10032
= 9960 1
* 6824 1800
+ 7086 10035
* 6826 1807
+ 7087 10037
= 10038 1
+ 6998 10035
+ 7002 10037
= 10041 7067
= 10037 1
* 1 8455
* 5 8457
= 10045 59
refl 10044
law 10047
subst 10046 8455 8438 8480 10048
spec 6966 1800 6967
subst 10043 10044 9835 10049 10050
refl 10040
law 10052
subst 10042 10035 9835 10051 10053
+ 1 10037
= 10038 10055
refl 10036
law 10057
subst 10056 7086 6998 7116 10058
subst 10039 10040 9941 10054 10059
* 6826 6889
+ 7087 6964
= 10061 10062
* 8652 8
* 8652 5
* 8652 1
+ 10065 10066
= 10064 10067
all 10068
spec 74 6824 349
spec 10069 6824 10070
spec 10063 1800 10071
subst 10034 10036 9941 10060 10072
refl 9959
law 10074
subst 10033 9957 9941 10073 10075
subst 9963 9964 9942 10031 10076
+ 6964 8588
= 9808 10078
+ 8652 5
* 10080 1
+ 10066 59
= 10081 10082
all 10083
spec 80 6824 349
spec 10084 1800 10085
spec 10079 9755 10086
subst 9940 9959 9942 10077 10087
subst 9940 9942 9838 9956 10088
* 9755 9544
* 9806 9515
= 10091 9808
refl 10090
law 10093
subst 10092 9544 9755 9772 10094
= 9516 9776
refl 9545
law 10097
subst 10096 9544 9755 9772 10098
subst 9937 10090 9938 10095 10099
subst 9937 9938 9838 10089 10100
refl 9934
law 10102
subst 9936 9545 9838 10101 10103
+ 1 9516
= 9517 10105
= 9514 1
* 0 9542
* 0 9513
= 10109 48
refl 10108
law 10111
subst 10110 9542 0 9790 10112
= 9514 9813
refl 9543
law 10115
subst 10114 9542 0 9790 10116
subst 10107 10108 1348 10113 10117
subst 10107 1348 0 1630 10118
refl 9546
law 10120
subst 10106 9543 0 10119 10121
subst 9931 9934 9932 10104 10122
subst 9931 9932 9838 9933 10123
refl 9547
law 10125
subst 9930 9546 9838 10124 10126
subst 9834 9839 9575 9929 10127
refl 9552
law 10129
subst 9833 9547 9575 10128 10130
subst 9741 9745 9742 9831 10131
subst 9741 9742 9575 9744 10132
refl 9738
law 10134
subst 9740 9552 9575 10133 10135
+ 1 9565
= 9566 10137
= 9562 1
+ 0 9540
+ 0 9561
= 10141 2
= 9561 1
+ 7171 2067
* 0 10144
spec 49 10144 349
* 0 9537
* 0 9510
= 10148 48
= 9510 1
+ 2067 7171
+ 1 8262
= 8869 10152
spec 15 2067 349
spec 10153 7171 10154
+ 2067 6242
+ 8262 6196
= 10157 8869
refl 10156
law 10159
subst 10158 6242 7171 7305 10160
= 9510 7309
refl 9537
law 10163
subst 10162 7945 2067 8890 10164
subst 10150 10156 10151 10161 10165
subst 10150 10151 10144 10155 10166
refl 10147
law 10168
subst 10149 9537 10144 10167 10169
* 1 9510
= 9561 10171
= 9508 1
+ 0 6246
+ 0 6191
= 10175 2
refl 10174
law 10177
subst 10176 6246 0 7352 10178
= 9508 7356
refl 9538
law 10181
subst 10180 7942 0 8917 10182
subst 10173 10174 1597 10179 10183
subst 10173 1597 0 1599 10184
refl 9540
law 10186
subst 10172 9538 0 10185 10187
subst 10143 10147 10145 10170 10188
subst 10143 10145 0 10146 10189
refl 10140
law 10191
subst 10142 9540 0 10190 10192
+ 1 9561
= 9562 10194
= 9560 1
* 10144 0
mul0 10144
law 10198
* 10144 9538
+ 7173 8262
* 10201 9508
* 10201 1
= 10202 10203
refl 10200
law 10205
subst 10204 9538 0 10185 10206
* 1 9508
= 9560 10208
refl 9539
law 10210
subst 10209 9537 10144 10167 10211
subst 10196 10200 10197 10207 10212
subst 10196 10197 0 10199 10213
refl 9541
law 10215
subst 10195 9539 0 10214 10216
subst 10139 10140 1597 10193 10217
subst 10139 1597 0 1599 10218
refl 9553
law 10220
subst 10138 9541 0 10219 10221
subst 9735 9738 9736 10136 10222
subst 9735 9736 9575 9737 10223
refl 9559
law 10225
subst 9734 9553 9575 10224 10226
subst 9572 9663 9577 9732 10227
subst 9572 9577 9536 9662 10228
subst 9571 9559 9536 10229 10226
+ 9532 8053
+ 9532 10231
+ 6230 10232
+ 6232 8051
+ 10233 10234
+ 9578 8108
+ 9578 10236
+ 6305 10237
+ 6299 8103
+ 10238 10239
= 10240 1
+ 10232 10234
+ 6230 10242
+ 10237 10239
+ 6305 10244
= 10245 6311
= 10244 1
+ 6232 9533
+ 9532 10248
+ 9578 6313
+ 6299 9597
= 10250 10251
spec 9605 6232 9606
spec 10252 9533 10253
+ 10231 10234
+ 9532 10255
+ 10236 10239
+ 9578 10257
= 10258 9597
= 10257 1
+ 6232 8054
+ 9532 10261
spec 10252 8054 10253
+ 8053 10234
+ 9532 10264
+ 8108 10239
+ 9578 10266
= 10267 9597
= 10266 1
+ 6232 9023
+ 6299 9025
= 10271 6313
refl 10270
law 10273
subst 10272 9023 8054 9028 10274
+ 8108 6313
+ 6299 8205
= 10276 10277
spec 9041 6232 9042
spec 10278 8051 10279
subst 10269 10270 10261 10275 10280
refl 10265
law 10282
subst 10268 10264 10261 10281 10283
+ 10236 1
+ 9578 8205
= 10285 10286
spec 9637 8053 9638
spec 10287 10234 10288
subst 10260 10265 10262 10284 10289
subst 10260 10262 10248 10263 10290
refl 10256
law 10292
subst 10259 10255 10248 10291 10293
+ 10237 1
+ 9578 10285
= 10295 10296
spec 9637 10231 9638
spec 10297 10234 10298
subst 10247 10256 10249 10294 10299
subst 10247 10249 9535 10254 10300
refl 10243
law 10302
subst 10246 10242 9535 10301 10303
+ 10238 1
+ 6305 10295
= 10305 10306
spec 7494 10232 7495
spec 10307 10234 10308
subst 10241 10243 9536 10304 10309
* 3167 9554
* 3172 9556
+ 10311 10312
+ 10233 10313
+ 10238 9529
= 10315 10305
= 9529 1
+ 8051 6232
spec 9084 6232 9085
+ 8051 10312
+ 8103 9528
= 10321 8152
= 9528 1
* 250 9556
* 412 9527
= 10325 4175
refl 10324
law 10327
subst 10326 9556 6417 9682 10328
= 9528 9686
refl 10312
law 10331
subst 10330 3172 250 4296 10332
subst 10323 10324 7512 10329 10333
subst 10323 7512 6232 7606 10334
refl 10320
law 10336
subst 10322 10312 6232 10335 10337
+ 1 9528
= 9529 10339
= 9526 1
* 3411 9554
* 3488 9525
= 10343 3823
refl 10342
law 10345
subst 10344 9554 239 9714 10346
= 9526 9718
refl 10311
law 10349
subst 10348 3167 3411 4068 10350
subst 10341 10342 9109 10347 10351
subst 10341 9109 8051 9241 10352
refl 10313
law 10354
subst 10340 10311 8051 10353 10355
subst 10317 10320 10318 10338 10356
subst 10317 10318 10234 10319 10357
refl 10314
law 10359
subst 10316 10313 10234 10358 10360
+ 1 9529
= 9530 10362
* 9538 9538
* 9537 9537
+ 10364 10365
* 0 9546
* 168 9550
+ 10367 10368
+ 10366 10369
= 9524 1
+ 10233 0
add0 10233
law 10373
+ 10233 10369
+ 10238 9523
= 10376 10305
= 9523 1
+ 0 10368
+ 0 9522
= 10380 2
= 9522 1
= 9522 861
refl 10368
law 10384
subst 10383 9550 0 9824 10385
subst 10382 4198 0 4200 10386
refl 10379
law 10388
subst 10381 10368 0 10387 10389
+ 1 9522
= 9523 10391
= 9518 1
* 0 9838
spec 49 9838 349
= 9518 48
refl 10367
law 10397
subst 10396 9546 9838 10124 10398
subst 10393 10394 0 10395 10399
refl 10369
law 10401
subst 10392 10367 0 10400 10402
subst 10378 10379 1597 10390 10403
subst 10378 1597 0 1599 10404
refl 10375
law 10406
subst 10377 10369 0 10405 10407
+ 1 9523
= 9524 10409
= 9512 1
+ 0 10233
spec 3 10233 349
+ 0 10365
+ 0 9511
= 10415 2
= 9511 1
* 10144 10144
* 10201 10201
= 10419 1
+ 6230 9532
+ 10421 10231
+ 6305 9578
+ 10423 1
= 10424 9598
spec 7494 9532 7495
spec 10425 10231 10426
* 7171 10144
* 2067 10144
+ 10428 10429
* 7173 10201
* 8262 10201
+ 10431 10432
= 10433 1
+ 10421 10429
+ 10423 10432
= 10436 10424
= 10432 1
* 2067 7171
+ 10439 8299
* 8262 7173
+ 10441 9419
= 10442 1
+ 9532 8299
+ 9578 9419
= 10445 9597
refl 10444
law 10447
subst 10446 8299 8053 9421 10448
+ 1 9419
= 10442 10450
= 10441 1
* 17 7176
* 128 7178
= 10454 1
* 748 3407
spec 9988 3407 9989
* 70 3407
* 296 3484
= 10459 5818
refl 10458
law 10461
subst 10460 70 748 2445 10462
= 1 10459
spec 3655 3407 9998
subst 10464 10458 10453 10465 10462
subst 10455 10458 10456 10463 10466
subst 10455 10456 9532 10457 10467
* 17 7194
* 128 7196
= 10470 293
refl 10469
law 10472
subst 10471 7194 7176 7219 10473
spec 8275 7171 8278
subst 10452 10469 10453 10474 10475
subst 10452 10453 9532 10468 10476
refl 10440
law 10478
subst 10451 10439 9532 10477 10479
subst 10443 10444 10231 10449 10480
+ 7173 1
* 8262 10482
+ 10441 8273
= 10483 10484
* 147 168
* 10486 8
* 10486 5
* 10486 1
+ 10488 10489
= 10487 10490
all 10491
spec 74 2067 349
spec 10492 7171 10493
spec 10485 2067 10494
subst 10438 10440 10231 10481 10495
refl 10435
law 10497
subst 10437 10429 10231 10496 10498
+ 1 10432
= 10433 10500
= 10431 1
* 7171 2067
+ 7778 10503
* 7173 8262
+ 7779 10505
= 10506 1
+ 6230 10503
+ 6305 10505
= 10509 6311
= 10505 1
* 1 8799
* 5 8801
= 10513 59
refl 10512
law 10515
subst 10514 8799 8048 8854 10516
spec 7385 2067 7386
subst 10511 10512 9532 10517 10518
refl 10508
law 10520
subst 10510 10503 9532 10519 10521
+ 1 10505
= 10506 10523
refl 10504
law 10525
subst 10524 7778 6230 7823 10526
subst 10507 10508 10421 10522 10527
* 7173 10482
+ 7779 7383
= 10529 10530
* 17 3563
* 10532 8
* 10532 5
* 10532 1
+ 10534 10535
= 10533 10536
all 10537
spec 74 7171 349
spec 10538 7171 10539
spec 10531 2067 10540
subst 10502 10504 10421 10528 10541
refl 10430
law 10543
subst 10501 10428 10421 10542 10544
subst 10434 10435 10422 10499 10545
+ 7383 8273
= 10203 10547
+ 10532 5
* 10549 1
+ 10535 59
= 10550 10551
all 10552
spec 80 7171 349
spec 10553 2067 10554
spec 10548 10144 10555
subst 10420 10430 10422 10546 10556
subst 10420 10422 10233 10427 10557
* 10144 9537
* 10201 9510
= 10560 10203
refl 10559
law 10562
subst 10561 9537 10144 10167 10563
= 9511 10171
refl 10365
law 10566
subst 10565 9537 10144 10167 10567
subst 10417 10559 10418 10564 10568
subst 10417 10418 10233 10558 10569
refl 10414
law 10571
subst 10416 10365 10233 10570 10572
+ 1 9511
= 9512 10574
= 9509 1
* 0 9538
* 0 9508
= 10578 48
refl 10577
law 10580
subst 10579 9538 0 10185 10581
= 9509 10208
refl 10364
law 10584
subst 10583 9538 0 10185 10585
subst 10576 10577 1348 10582 10586
subst 10576 1348 0 1630 10587
refl 10366
law 10589
subst 10575 10364 0 10588 10590
subst 10411 10414 10412 10573 10591
subst 10411 10412 10233 10413 10592
refl 10370
law 10594
subst 10410 10366 10233 10593 10595
subst 10371 10375 10372 10408 10596
subst 10371 10372 10233 10374 10597
+ 10370 10313
refl 10599
law 10600
subst 10363 10370 10233 10598 10601
subst 9531 10314 10235 10361 10602
subst 9531 10235 9536 10310 10603
subst 9531 9536 9559 10230 10604
subst 9507 0 5 6186 10605
mp 7982 349 10606
intro 10607
mp 3254 9472 10608
intro 10609
dne 10610
subst 7937 0 128 7941 10611
mp 3187 349 10612
intro 10613
mp 3132 7896 10614
intro 10615
dne 10616
subst 3126 0 147 3130 10617
intro 10618
= 233 0
= 188 0
imp 108 3017
imp 10621 10622
spec 166 147 349
spec 10623 145 10624
= 397 1
= 1 398
spec 1953 147 1954
refl 176
law 10629
subst 10627 176 233 10628 10630
subst 10626 176 0 349 10631
mp 10620 10625 10632
mp 3018 10633 349
mp 3064 10619 10634
mp 3063 349 10635
intro 10636
+ 748 183
* 356 10638
+ 215 64
* 0 10640
+ 10639 10641
+ 3065 10642
* 10643 10643
* 0 10638
* 356 10640
+ 10645 10646
+ 3074 10647
* 10648 10648
+ 10644 10649
+ 2046 206
+ 3081 10651
* 10652 10652
+ 176 2442
+ 3085 10654
* 10655 10655
+ 10653 10656
* 0 10657
* 10655 10652
* 10652 10655
+ 10659 10660
* 356 10661
+ 10658 10662
+ 10650 10663
+ 242 229
* 356 10665
+ 188 1961
* 0 10667
+ 10666 10668
+ 3099 10669
* 10670 2989
* 0 10665
* 356 10667
+ 10672 10673
+ 3107 10674
* 10675 2997
+ 10671 10676
+ 10664 10677
* 10648 10643
* 10643 10648
+ 10679 10680
* 356 10657
* 0 10661
+ 10682 10683
+ 10681 10684
* 10675 2989
* 10670 2997
+ 10686 10687
+ 10685 10688
= 10678 10689
= 1 173
refl 145
law 10692
subst 10691 145 0 349 10693
+ 1466 184
* 168 10695
+ 187 48
* 0 10697
+ 10696 10698
+ 3020 10699
* 10700 10700
* 0 10695
* 168 10697
+ 10702 10703
+ 3024 10704
* 10705 10705
+ 10701 10706
+ 3023 207
+ 3028 10708
* 10709 10709
+ 214 3019
+ 3031 10711
* 10712 10712
+ 10710 10713
* 0 10714
* 10712 10709
* 10709 10712
+ 10716 10717
* 168 10718
+ 10715 10719
+ 10707 10720
+ 1348 230
* 168 10722
+ 3333 3073
* 0 10724
+ 10723 10725
+ 3044 10726
* 10727 2934
* 0 10722
* 168 10724
+ 10729 10730
+ 3047 10731
* 10732 2941
+ 10728 10733
+ 10721 10734
* 10705 10700
* 10700 10705
+ 10736 10737
* 168 10714
* 0 10718
+ 10739 10740
+ 10738 10741
* 10732 2934
* 10727 2941
+ 10743 10744
+ 10742 10745
= 10735 10746
+ 3019 183
* 356 10748
+ 215 1466
* 0 10750
+ 10749 10751
+ 3189 10752
* 10753 10753
* 0 10748
* 356 10750
+ 10755 10756
+ 3197 10757
* 10758 10758
+ 10754 10759
+ 3073 188
+ 3081 10761
* 10762 10762
+ 176 48
+ 3085 10764
* 10765 10765
+ 10763 10766
* 0 10767
* 10765 10762
* 10762 10765
+ 10769 10770
* 356 10771
+ 10768 10772
+ 10760 10773
+ 1348 229
* 356 10775
+ 3163 3162
* 0 10777
+ 10776 10778
+ 3099 10779
* 10780 3227
* 0 10775
* 356 10777
+ 10782 10783
+ 3107 10784
* 10785 3234
+ 10781 10786
+ 10774 10787
* 10758 10753
* 10753 10758
+ 10789 10790
* 356 10767
* 0 10771
+ 10792 10793
+ 10791 10794
* 10785 3227
* 10780 3234
+ 10796 10797
+ 10795 10798
= 10788 10799
+ 3255 10699
* 10801 10801
+ 3258 10704
* 10803 10803
+ 10802 10804
+ 3023 3333
+ 3028 10806
* 10807 10807
+ 214 1348
+ 3031 10809
* 10810 10810
+ 10808 10811
* 0 10812
* 10810 10807
* 10807 10810
+ 10814 10815
* 168 10816
+ 10813 10817
+ 10805 10818
* 10727 3277
* 10732 3281
+ 10820 10821
+ 10819 10822
* 10803 10801
* 10801 10803
+ 10824 10825
* 168 10812
* 0 10816
+ 10827 10828
+ 10826 10829
* 10732 3277
* 10727 3281
+ 10831 10832
+ 10830 10833
= 10823 10834
+ 3019 188
* 356 10836
+ 215 48
* 0 10838
+ 10837 10839
+ 3297 10840
* 10841 10841
* 0 10836
* 356 10838
+ 10843 10844
+ 3305 10845
* 10846 10846
+ 10842 10847
+ 3073 3163
+ 3312 10849
* 10850 10850
+ 176 1348
+ 3316 10852
* 10853 10853
+ 10851 10854
* 0 10855
* 10853 10850
* 10850 10853
+ 10857 10858
* 356 10859
+ 10856 10860
+ 10848 10861
* 10780 3331
* 10785 3337
+ 10863 10864
+ 10862 10865
* 10846 10841
* 10841 10846
+ 10867 10868
* 356 10855
* 0 10859
+ 10870 10871
+ 10869 10872
* 10785 3331
* 10780 3337
+ 10874 10875
+ 10873 10876
= 10866 10877
+ 3019 3163
* 356 10879
+ 215 1348
* 0 10881
+ 10880 10882
+ 3297 10883
* 10884 10884
* 0 10879
* 356 10881
+ 10886 10887
+ 3305 10888
* 10889 10889
+ 10885 10890
+ 3370 10849
* 10892 10892
+ 3373 10852
* 10894 10894
+ 10893 10895
* 0 10896
* 10894 10892
* 10892 10894
+ 10898 10899
* 356 10900
+ 10897 10901
+ 10891 10902
* 10780 3390
* 10785 3395
+ 10904 10905
+ 10903 10906
= 10907 1
* 5 9036
* 5 10909
* 147 2095
* 128 10911
* 5 10912
* 147 10486
* 128 10914
* 128 10915
+ 10916 3415
+ 10913 10917
+ 10913 10918
+ 3406 10919
+ 10910 10920
+ 1466 3333
* 0 10922
+ 187 1348
* 168 10924
+ 10923 10925
+ 3258 10926
* 168 10922
* 0 10924
+ 10928 10929
+ 3255 10930
* 10927 10931
* 10931 10927
+ 10932 10933
+ 3434 10806
* 10935 10935
+ 3437 10809
* 10937 10937
+ 10936 10938
* 168 10939
* 10937 10935
* 10935 10937
+ 10941 10942
* 0 10943
+ 10940 10944
+ 10934 10945
* 10732 3454
* 10727 3459
+ 10947 10948
+ 10946 10949
* 10889 10884
* 10884 10889
+ 10951 10952
* 356 10896
* 0 10900
+ 10954 10955
+ 10953 10956
* 10785 3390
* 10780 3395
+ 10958 10959
+ 10957 10960
= 1 10961
= 10961 1
+ 10913 10916
+ 10913 10964
+ 3406 10965
+ 10910 3415
+ 10966 10967
* 145 2110
* 147 10969
* 17 10970
* 145 356
* 145 10972
* 147 10973
* 147 10974
+ 10971 10975
+ 10971 10976
+ 3483 10977
* 145 572
* 145 10979
* 17 10980
* 17 10981
+ 10982 3499
+ 10978 10983
= 10984 1
+ 10910 10919
+ 3406 10986
+ 10982 1
+ 3483 10988
+ 10982 3507
= 10989 10990
spec 3518 10910 3519
spec 10991 10919 10992
+ 10965 10967
+ 3406 10994
+ 10977 10983
+ 3483 10996
= 10997 3507
= 10996 1
+ 10910 10918
+ 10913 11000
+ 10971 10988
+ 10971 1
+ 10982 11003
= 11002 11004
* 173 3510
* 145 11006
* 128 11007
+ 11008 8
+ 11008 1
+ 5 11010
= 11009 11011
all 11012
spec 34 10913 349
spec 11013 10910 11014
spec 11005 10918 11015
+ 10964 10967
+ 10913 11017
+ 10976 10983
+ 10971 11019
= 11020 11003
= 11019 1
+ 10910 10917
+ 10913 11023
spec 11005 10917 11015
+ 10916 10967
+ 10913 11026
+ 10975 10983
+ 10971 11028
= 11029 11003
+ 10975 10988
+ 10975 1
+ 10982 11032
= 11031 11033
* 173 449
* 173 11035
* 145 11036
* 145 11037
+ 11038 8
+ 11038 1
+ 5 11040
= 11039 11041
all 11042
spec 34 10916 349
spec 11043 10910 11044
spec 11034 3415 11045
refl 11027
law 11047
subst 11030 11026 11023 11046 11048
+ 10976 1
+ 10971 11032
= 11050 11051
+ 11008 5
+ 11053 1
= 11054 11009
all 11055
spec 23 10913 349
spec 11056 10916 11057
spec 11052 10967 11058
subst 11022 11027 11024 11049 11059
subst 11022 11024 11000 11025 11060
refl 11018
law 11062
subst 11021 11017 11000 11061 11063
+ 10977 1
+ 10971 11050
= 11065 11066
spec 11056 10964 11057
spec 11067 10967 11068
subst 10999 11018 11001 11064 11069
subst 10999 11001 10986 11016 11070
refl 10995
law 11072
subst 10998 10994 10986 11071 11073
+ 10978 1
+ 3483 11065
= 11075 11076
spec 3609 10965 3610
spec 11077 10967 11078
subst 10985 10995 10987 11074 11079
subst 10985 10987 10921 10993 11080
+ 10966 10949
+ 10978 10960
= 11083 11075
= 10960 1
+ 3415 10910
spec 3622 10910 3623
+ 3415 10948
+ 3499 10959
= 11089 3620
= 10959 1
* 10914 3630
* 10973 3633
= 11093 1
* 5 9035
* 5 11095
* 147 11096
* 17 10979
* 17 11098
* 145 11099
= 11100 1
* 147 11095
* 5 11102
* 145 11098
* 17 11104
= 11105 70
= 11104 1
* 2049 9035
* 1800 1
* 17 188
= 11109 11110
spec 3656 147 3657
spec 11111 9035 11112
* 187 9035
* 215 10979
* 1 10979
= 11115 11116
refl 11114
law 11118
subst 11117 187 2049 2329 11119
= 1 11115
* 215 1
* 145 70
= 11122 11123
all 6452
spec 86 147 349
spec 11125 5 11126
spec 11124 9035 11127
subst 11121 11114 11102 11128 11119
subst 11107 11114 11108 11120 11129
subst 11107 11108 10909 11113 11130
refl 11103
law 11132
subst 11106 11102 10909 11131 11133
* 2049 11095
spec 11111 11095 11112
* 187 11095
* 215 11098
* 1 11098
= 11138 11139
refl 11137
law 11141
subst 11140 187 2049 2329 11142
= 1 11138
spec 11124 11095 11127
subst 11144 11137 11097 11145 11142
subst 11101 11137 11135 11143 11146
subst 11101 11135 11103 11136 11147
subst 11101 11103 10910 11134 11148
* 10486 3630
* 147 11150
* 10972 3633
* 145 11152
= 11153 188
= 11152 1
* 147 3706
* 145 3709
= 11157 1
* 147 3705
* 5 11159
* 145 3708
* 17 11161
= 11162 70
= 11161 1
* 2049 494
spec 11111 494 11112
* 187 494
* 215 572
= 11168 3722
refl 11167
law 11170
subst 11169 187 2049 2329 11171
= 1 11168
spec 11124 494 11127
subst 11173 11167 11159 11174 11171
subst 11164 11167 11165 11172 11175
subst 11164 11165 11095 11166 11176
refl 11160
law 11178
subst 11163 11159 11095 11177 11179
* 2049 3705
spec 11111 3705 11112
* 187 3705
* 215 3708
= 11184 3739
refl 11183
law 11186
subst 11185 187 2049 2329 11187
= 1 11184
spec 11124 3705 11127
subst 11189 11183 11156 11190 11187
subst 11158 11183 11181 11188 11191
subst 11158 11181 11160 11182 11192
subst 11158 11160 11096 11180 11193
* 147 3750
* 145 3752
= 11196 188
refl 11195
law 11198
subst 11197 3750 3706 3809 11199
* 10972 1
* 145 861
= 11201 11202
spec 11125 168 11126
spec 11203 3630 11204
subst 11155 11195 11156 11200 11205
subst 11155 11156 11096 11194 11206
refl 11151
law 11208
subst 11154 11150 11096 11207 11209
* 10973 1
* 145 11201
= 11211 11212
spec 11125 10486 11126
spec 11213 3630 11214
subst 11094 11151 11097 11210 11215
subst 11094 11097 10910 11149 11216
* 10914 3459
* 10973 3395
= 11219 11211
refl 11218
law 11221
subst 11220 3459 3630 3945 11222
= 10959 3949
= 10780 1
+ 0 10914
spec 3 10914 349
+ 0 10726
+ 0 10779
= 11229 2
= 10779 1
+ 10914 0
add0 10914
law 11233
+ 10914 10725
+ 10973 10778
+ 10973 1
= 11236 11237
= 10778 1
= 10778 48
= 10777 1
+ 0 3073
+ 0 3162
= 11243 2
spec 49 147 349
refl 11242
law 11246
subst 11244 3073 0 11245 11247
+ 1 3162
= 10777 11249
mul0 147
law 11251
refl 10724
law 11253
subst 11250 3333 0 11252 11254
subst 11241 11242 1597 11248 11255
subst 11241 1597 0 1599 11256
refl 10725
law 11258
subst 11240 10724 0 11257 11259
subst 11239 1348 0 1630 11260
refl 11235
law 11262
subst 11238 10725 0 11261 11263
+ 1 10778
= 10779 11265
= 10776 1
* 168 230
* 356 229
= 11269 1
* 147 456
* 145 537
= 11272 188
spec 3772 147 3773
refl 11271
law 11275
subst 11273 456 10486 11274 11276
* 10486 147
spec 11203 147 11204
* 456 147
* 537 145
= 11281 1961
refl 11280
law 11283
subst 11282 456 10486 11274 11284
= 1 11281
* 537 1
* 356 188
= 11287 11288
spec 3785 147 3786
spec 11289 147 11290
subst 11286 11280 11268 11291 11284
subst 11270 11280 11278 11285 11292
subst 11270 11278 11271 11279 11293
subst 11270 11271 10914 11277 11294
= 10776 861
= 10775 1
+ 0 230
spec 3 230 349
+ 1 229
= 10775 11300
refl 10722
law 11302
subst 11301 1348 0 1630 11303
subst 11297 11298 230 11299 11304
refl 10723
law 11306
subst 11296 10722 230 11305 11307
subst 11267 11268 10914 11295 11308
refl 10726
law 11310
subst 11266 10723 10914 11309 11311
subst 11231 11235 11232 11264 11312
subst 11231 11232 10914 11234 11313
refl 11228
law 11315
subst 11230 10726 10914 11314 11316
+ 1 10779
= 10780 11318
refl 10727
law 11320
subst 11319 3044 0 4063 11321
subst 11225 11228 11226 11317 11322
subst 11225 11226 10914 11227 11323
refl 10948
law 11325
subst 11224 10727 10914 11324 11326
subst 11091 11218 11092 11223 11327
subst 11091 11092 10910 11217 11328
refl 11088
law 11330
subst 11090 10948 10910 11329 11331
+ 1 10959
= 10960 11333
= 10958 1
= 10958 4243
= 10785 1
+ 250 10731
+ 412 10784
= 11339 4251
= 10784 1
+ 0 10730
+ 0 10783
= 11343 2
= 10783 1
= 10783 861
refl 10730
law 11347
subst 11346 10724 0 11257 11348
subst 11345 4198 0 4200 11349
refl 11342
law 11351
subst 11344 10730 0 11350 11352
+ 1 10783
= 10784 11354
= 10782 1
* 0 230
spec 49 230 349
= 10782 48
refl 10729
law 11360
subst 11359 10722 230 11305 11361
subst 11356 11357 0 11358 11362
refl 10731
law 11364
subst 11355 10729 0 11363 11365
subst 11341 11342 1597 11353 11366
subst 11341 1597 0 1599 11367
refl 11338
law 11369
subst 11340 10731 0 11368 11370
+ 1 10784
= 10785 11372
refl 10732
law 11374
subst 11373 3047 250 4291 11375
subst 11337 11338 4246 11371 11376
subst 11337 4246 250 4248 11377
refl 10947
law 11379
subst 11336 10732 250 11378 11380
subst 11335 4182 4080 4242 11381
subst 11335 4080 3415 4181 11382
refl 10949
law 11384
subst 11334 10947 3415 11383 11385
subst 11085 11088 11086 11332 11386
subst 11085 11086 10967 11087 11387
refl 11082
law 11389
subst 11084 10949 10967 11388 11390
+ 1 10960
= 10961 11392
= 10957 1
+ 10913 10913
+ 3406 10916
+ 11395 11396
+ 10971 10971
+ 3483 10975
+ 11398 11399
= 11400 1
+ 3406 10964
+ 10913 11402
+ 10971 3507
+ 3483 11003
= 11404 11405
spec 11013 3406 11014
spec 11406 10964 11407
+ 10913 11396
+ 10913 11409
+ 10971 11399
+ 10971 11411
= 11412 11003
spec 11406 10916 11407
refl 11410
law 11415
subst 11413 11409 11402 11414 11416
+ 11398 1
+ 10971 11003
= 11418 11419
spec 11056 10913 11057
spec 11420 11396 11421
subst 11401 11410 11403 11417 11422
subst 11401 11403 10966 11408 11423
+ 11395 10945
+ 11398 10956
= 11426 11418
= 10956 1
+ 11396 0
add0 11396
law 11430
+ 11396 10944
+ 11399 10955
+ 11399 1
= 11433 11434
= 10955 1
* 128 1819
* 5 11437
+ 11438 11438
* 0 11439
spec 49 11439 349
= 10955 48
= 10900 1
+ 11438 10942
* 147 2081
* 17 11445
+ 11446 10899
+ 11446 1
= 11447 11448
= 10899 1
* 4332 418
* 4338 233
= 11452 1
* 172 418
* 5 11454
* 169 233
* 17 11456
= 11457 70
= 11456 1
* 128 364
* 147 455
= 11461 184
spec 4108 147 4109
refl 11460
law 11464
subst 11462 364 1819 11463 11465
* 2070 147
spec 4097 147 4103
* 180 147
* 354 145
= 11470 1961
refl 11469
law 11472
subst 11471 180 2070 4110 11473
= 1 11470
spec 4117 147 4123
subst 11475 11469 11454 11476 11473
subst 11459 11469 11467 11474 11477
subst 11459 11467 11460 11468 11478
subst 11459 11460 11437 11466 11479
refl 11455
law 11481
subst 11458 11454 11437 11480 11482
spec 4990 418 4991
subst 11453 11455 11438 11483 11484
* 4332 10937
* 4338 10894
= 11487 4988
= 10894 1
+ 0 418
spec 3 418 349
+ 0 10809
+ 0 10852
= 11493 2
= 10852 1
+ 418 0
add0 418
law 11497
+ 418 1348
+ 233 1348
= 11500 1904
refl 11499
law 11502
subst 11501 1348 0 1630 11503
= 10852 1634
refl 10809
law 11506
subst 11505 214 418 1964 11507
subst 11495 11499 11496 11504 11508
subst 11495 11496 418 11498 11509
refl 11492
law 11511
subst 11494 10809 418 11510 11512
+ 1 10852
= 10894 11514
refl 10937
law 11516
subst 11515 3437 0 4365 11517
subst 11489 11492 11490 11513 11518
subst 11489 11490 418 11491 11519
refl 11486
law 11521
subst 11488 10937 418 11520 11522
* 1 10894
= 10899 11524
= 10892 1
+ 4332 10806
+ 4338 10849
= 11528 4379
= 10849 1
= 3968 2
refl 3926
law 11532
subst 11531 3333 0 11252 11533
+ 1 3163
= 10849 11535
refl 10806
law 11537
subst 11536 3023 0 3935 11538
subst 11530 3926 1597 11534 11539
subst 11530 1597 0 1599 11540
refl 11527
law 11542
subst 11529 10806 0 11541 11543
+ 1 10849
= 10892 11545
refl 10935
law 11547
subst 11546 3434 4332 4418 11548
subst 11526 11527 4403 11544 11549
subst 11526 4403 4332 4405 11550
refl 10942
law 11552
subst 11525 10935 4332 11551 11553
subst 11450 11486 11451 11523 11554
subst 11450 11451 11438 11485 11555
refl 11444
law 11557
subst 11449 10942 11438 11556 11558
+ 1 10899
= 10900 11560
= 10898 1
* 418 4332
* 233 4338
= 11564 1
* 5 1819
* 128 11566
* 17 2081
* 147 11568
= 11569 1
* 2381 1819
spec 4881 1819 4882
* 296 1819
* 207 2081
* 1 2081
= 11574 11575
refl 11573
law 11577
subst 11576 296 2381 2453 11578
= 1 11574
spec 4893 1819 4894
subst 11580 11573 11567 11581 11578
subst 11570 11573 11571 11579 11582
subst 11570 11571 11438 11572 11583
* 147 4332
* 128 11585
* 145 4338
* 147 11587
= 11588 184
= 11587 1
* 2049 172
spec 11111 172 11112
* 187 172
* 215 169
= 11594 2982
refl 11593
law 11596
subst 11595 187 2049 2329 11597
= 1 11594
spec 11124 172 11127
subst 11599 11593 11585 11600 11597
subst 11590 11593 11591 11598 11601
subst 11590 11591 11566 11592 11602
refl 11586
law 11604
subst 11589 11585 11566 11603 11605
* 233 1
* 147 188
= 11607 11608
spec 4101 147 4102
spec 11609 4332 11610
subst 11565 11586 11567 11606 11611
subst 11565 11567 11438 11584 11612
* 418 10935
* 233 10892
= 11615 11607
refl 11614
law 11617
subst 11616 10935 4332 11551 11618
* 1 10892
= 10898 11620
refl 10941
law 11622
subst 11621 10937 418 11520 11623
subst 11562 11614 11563 11619 11624
subst 11562 11563 11438 11613 11625
refl 10943
law 11627
subst 11561 10941 11438 11626 11628
subst 11443 11444 11439 11559 11629
refl 10944
law 11631
subst 11442 10943 11439 11630 11632
subst 11436 11440 0 11441 11633
refl 11432
law 11635
subst 11435 10944 0 11634 11636
+ 1 10955
= 10956 11638
= 10954 1
* 128 230
* 128 11641
+ 4465 11642
* 168 11643
* 147 229
* 147 11645
+ 4475 11646
* 356 11647
= 11648 1
* 168 11642
+ 4485 11650
* 356 11646
+ 4488 11652
= 11653 1
+ 3406 11650
+ 3483 11652
= 11656 3507
= 11652 1
* 168 11641
* 128 11659
* 356 11645
* 147 11661
= 11662 184
= 11661 1
* 128 11268
* 147 11269
= 11666 184
refl 11665
law 11668
subst 11667 11268 10914 11295 11669
* 4528 230
spec 4532 230 4533
* 464 230
* 545 229
* 1 229
= 11674 11675
refl 11673
law 11677
subst 11676 464 4528 4539 11678
= 1 11674
spec 4546 230 4547
subst 11680 11673 11659 11681 11678
subst 11664 11673 11671 11679 11682
subst 11664 11671 11665 11672 11683
subst 11664 11665 10915 11670 11684
refl 11660
law 11686
subst 11663 11659 10915 11685 11687
* 4528 11641
spec 4532 11641 4533
* 464 11641
* 545 11645
* 1 11645
= 11692 11693
refl 11691
law 11695
subst 11694 464 4528 4539 11696
= 1 11692
spec 4546 11641 4547
subst 11698 11691 11650 11699 11696
subst 11658 11691 11689 11697 11700
subst 11658 11689 11660 11690 11701
subst 11658 11660 10916 11688 11702
refl 11655
law 11704
subst 11657 11650 10916 11703 11705
+ 1 11652
= 11653 11707
refl 11651
law 11709
subst 11708 4485 3406 4754 11710
subst 11654 11655 11396 11706 11711
spec 4762 11642 4763
subst 11649 11651 11396 11712 11713
= 10954 861
= 10896 1
+ 4465 10938
+ 4475 10895
= 11718 4759
= 10895 1
* 418 418
* 233 233
= 11722 1
* 147 418
* 128 11724
* 145 233
* 147 11726
= 11727 184
= 11726 1
* 418 147
spec 11609 147 11610
* 214 147
* 176 145
= 11733 1961
refl 11732
law 11735
subst 11734 214 418 1964 11736
= 1 11733
* 176 1
* 145 184
= 11739 11740
spec 11125 128 11126
spec 11741 147 11742
subst 11738 11732 11724 11743 11736
subst 11729 11732 11730 11737 11744
subst 11729 11730 11641 11731 11745
refl 11725
law 11747
subst 11728 11724 11641 11746 11748
spec 11609 418 11610
subst 11723 11725 11642 11749 11750
* 418 10937
* 233 10894
= 11753 11607
refl 11752
law 11755
subst 11754 10937 418 11520 11756
= 10895 11524
refl 10938
law 11759
subst 11758 10937 418 11520 11760
subst 11720 11752 11721 11757 11761
subst 11720 11721 11642 11751 11762
refl 11717
law 11764
subst 11719 10938 11642 11763 11765
+ 1 10895
= 10896 11767
= 10893 1
* 4332 10935
* 4338 10892
= 11771 4988
refl 11770
law 11773
subst 11772 10935 4332 11551 11774
= 10893 11620
refl 10936
law 11777
subst 11776 10935 4332 11551 11778
subst 11769 11770 4947 11775 11779
subst 11769 4947 4465 5027 11780
refl 10939
law 11782
subst 11768 10936 4465 11781 11783
subst 11716 11717 11643 11766 11784
refl 10940
law 11786
subst 11715 10939 11643 11785 11787
subst 11640 11644 11396 11714 11788
refl 10945
law 11790
subst 11639 10940 11396 11789 11791
subst 11428 11432 11429 11637 11792
subst 11428 11429 11396 11431 11793
refl 11425
law 11795
subst 11427 10945 11396 11794 11796
+ 1 10956
= 10957 11798
= 10953 1
+ 10913 10933
+ 10971 10952
= 11802 11003
= 10952 1
* 5 10486
* 2070 11805
* 17 10972
* 2083 11807
= 11808 1
* 5 10911
* 128 11810
* 17 10969
* 147 11812
= 11813 1
* 2381 10911
spec 4881 10911 4882
* 296 10911
* 207 10969
* 1 10969
= 11818 11819
refl 11817
law 11821
subst 11820 296 2381 2453 11822
= 1 11818
spec 4893 10911 4894
subst 11824 11817 11811 11825 11822
subst 11814 11817 11815 11823 11826
subst 11814 11815 10913 11816 11827
* 172 11805
* 128 11829
* 169 11807
* 147 11831
= 11832 184
= 11831 1
* 172 10486
* 5 11835
* 169 10972
* 17 11837
= 11838 70
= 11837 1
* 1819 168
* 2081 1
* 145 734
= 11842 11843
spec 11125 172 11126
spec 11844 168 11845
* 364 168
* 455 356
= 11848 3770
refl 11847
law 11850
subst 11849 364 1819 11463 11851
= 1 11848
* 455 1
* 169 188
= 11854 11855
spec 4121 147 4122
spec 11856 168 11857
subst 11853 11847 11835 11858 11851
subst 11840 11847 11841 11852 11859
subst 11840 11841 10911 11846 11860
refl 11836
law 11862
subst 11839 11835 10911 11861 11863
* 4332 10486
spec 4990 10486 4991
* 203 10486
* 373 10972
* 1 10972
= 11868 11869
refl 11867
law 11871
subst 11870 203 4332 4413 11872
= 1 11868
spec 5017 10486 5018
subst 11874 11867 11829 11875 11872
subst 11834 11867 11865 11873 11876
subst 11834 11865 11836 11866 11877
subst 11834 11836 11810 11864 11878
refl 11830
law 11880
subst 11833 11829 11810 11879 11881
spec 4097 11805 4103
subst 11809 11830 11811 11882 11883
subst 11809 11811 10913 11828 11884
* 2070 10927
* 2083 10889
= 11887 4095
= 10889 1
+ 0 11805
spec 3 11805 349
+ 0 10926
+ 0 10888
= 11893 2
= 10888 1
+ 0 10925
+ 0 10887
= 11897 2
= 10887 1
* 168 2049
* 356 1800
= 11901 1
* 5 456
* 17 537
= 11904 70
refl 11903
law 11906
subst 11905 456 10486 11274 11907
* 3629 147
spec 3765 147 3766
* 791 147
* 848 145
= 11912 1961
refl 11911
law 11914
subst 11913 791 3629 3774 11915
= 1 11912
spec 3781 147 3787
subst 11917 11911 11900 11918 11915
subst 11902 11911 11909 11916 11919
subst 11902 11909 11903 11910 11920
subst 11902 11903 11805 11908 11921
= 10887 861
= 10881 1
+ 2049 0
add0 2049
law 11926
+ 2049 1348
+ 1800 1348
= 11929 2214
refl 11928
law 11931
subst 11930 1348 0 1630 11932
= 10881 1634
refl 10924
law 11935
subst 11934 187 2049 2329 11936
subst 11924 11928 11925 11933 11937
subst 11924 11925 2049 11927 11938
refl 10925
law 11940
subst 11923 10924 2049 11939 11941
subst 11899 11900 11805 11922 11942
refl 11896
law 11944
subst 11898 10925 11805 11943 11945
+ 1 10887
= 10888 11947
= 10886 1
= 10886 48
= 10879 1
= 10879 11535
refl 10922
law 11953
subst 11952 1466 0 3860 11954
subst 11951 3926 1597 11534 11955
subst 11951 1597 0 1599 11956
refl 10923
law 11958
subst 11950 10922 0 11957 11959
subst 11949 1348 0 1630 11960
refl 10926
law 11962
subst 11948 10923 0 11961 11963
subst 11895 11896 11890 11946 11964
subst 11895 11890 11805 11891 11965
refl 11892
law 11967
subst 11894 10926 11805 11966 11968
+ 1 10888
= 10889 11970
refl 10927
law 11972
subst 11971 3258 0 5174 11973
subst 11889 11892 11890 11969 11974
subst 11889 11890 11805 11891 11975
refl 11886
law 11977
subst 11888 10927 11805 11976 11978
* 1 10889
= 10952 11980
= 10884 1
+ 2070 10930
+ 2083 10883
= 11984 5187
= 10883 1
+ 0 10929
+ 0 10882
= 11988 2
= 10882 1
* 0 2049
spec 49 2049 349
= 10882 48
refl 10929
law 11994
subst 11993 10924 2049 11939 11995
subst 11990 11991 0 11992 11996
refl 11987
law 11998
subst 11989 10929 0 11997 11999
+ 1 10882
= 10883 12001
= 10880 1
= 10880 861
refl 10928
law 12005
subst 12004 10922 0 11957 12006
subst 12003 4198 0 4200 12007
refl 10930
law 12009
subst 12002 10928 0 12008 12010
subst 11986 11987 1597 12000 12011
subst 11986 1597 0 1599 12012
refl 11983
law 12014
subst 11985 10930 0 12013 12015
+ 1 10883
= 10884 12017
refl 10931
law 12019
subst 12018 3255 2070 5268 12020
subst 11982 11983 5254 12016 12021
subst 11982 5254 2070 5256 12022
refl 10933
law 12024
subst 11981 10931 2070 12023 12025
subst 11804 11886 11806 11979 12026
subst 11804 11806 10913 11885 12027
refl 11801
law 12029
subst 11803 10933 10913 12028 12030
+ 1 10952
= 10953 12032
= 10951 1
* 11805 2070
* 11807 2083
= 12036 1
* 10486 2070
* 5 12038
* 10972 2083
* 17 12040
= 12041 70
= 12040 1
* 147 5924
* 145 5926
= 12045 1
* 418 2095
spec 11609 2095 11610
* 214 2095
* 176 2110
= 12050 5451
refl 12049
law 12052
subst 12051 214 418 1964 12053
= 1 12050
spec 11741 2095 11742
subst 12055 12049 12044 12056 12053
subst 12046 12049 12047 12054 12057
subst 12046 12047 10912 12048 12058
* 147 5942
* 145 5944
= 12061 188
refl 12060
law 12063
subst 12062 5942 5924 5967 12064
spec 11203 2070 11204
subst 12043 12060 12044 12065 12066
subst 12043 12044 10912 12059 12067
refl 12039
law 12069
subst 12042 12038 10912 12068 12070
* 11807 1
* 17 11201
= 12072 12073
spec 3656 10486 3657
spec 12074 2070 12075
subst 12037 12039 10913 12071 12076
* 11805 10931
* 11807 10884
= 12079 12072
refl 12078
law 12081
subst 12080 10931 2070 12023 12082
* 1 10884
= 10951 12084
refl 10932
law 12086
subst 12085 10927 11805 11976 12087
subst 12034 12078 12035 12083 12088
subst 12034 12035 10913 12077 12089
refl 10934
law 12091
subst 12033 10932 10913 12090 12092
subst 11800 11801 11395 12031 12093
refl 10946
law 12095
subst 11799 10934 11395 12094 12096
subst 11394 11425 11397 11797 12097
subst 11394 11397 10966 11424 12098
refl 10950
law 12100
subst 11393 10946 10966 12099 12101
subst 10963 11082 10968 11391 12102
subst 10963 10968 10921 11081 12103
subst 10962 10950 10921 12104 12101
+ 10913 3415
+ 10913 12106
+ 10910 12107
+ 12108 11396
+ 10971 3499
+ 10971 12110
+ 10982 12111
+ 12112 11399
= 12113 1
+ 12107 11396
+ 10910 12115
+ 12111 11399
+ 10982 12117
= 12118 10988
= 12117 1
+ 3406 10918
+ 10913 12121
spec 11406 10918 11407
+ 12106 11396
+ 10913 12124
+ 12110 11399
+ 10971 12126
= 12127 11003
= 12126 1
+ 3406 10917
+ 10913 12130
spec 11406 10917 11407
+ 3415 11396
+ 10913 12133
+ 3499 11399
+ 10971 12135
= 12136 11003
= 12135 1
+ 3415 10916
+ 3406 12139
+ 3499 10975
+ 3483 12141
= 12142 3507
spec 3622 10916 3623
refl 12140
law 12145
subst 12143 12139 10917 12144 12146
spec 5366 10916 5373
subst 12138 12140 12130 12147 12148
refl 12134
law 12150
subst 12137 12133 12130 12149 12151
+ 12110 1
+ 10971 3620
= 12153 12154
spec 11056 3415 11057
spec 12155 11396 12156
subst 12129 12134 12131 12152 12157
subst 12129 12131 12121 12132 12158
refl 12125
law 12160
subst 12128 12124 12121 12159 12161
+ 12111 1
+ 10971 12153
= 12163 12164
spec 11056 12106 11057
spec 12165 11396 12166
subst 12120 12125 12122 12162 12167
subst 12120 12122 10920 12123 12168
refl 12116
law 12170
subst 12119 12115 10920 12169 12171
+ 12112 1
+ 10982 12163
= 12173 12174
* 173 949
* 173 12176
* 128 12177
* 128 12178
+ 12179 5
+ 12180 1
+ 12179 8
= 12181 12182
all 12183
spec 23 10910 349
spec 12184 12107 12185
spec 12175 11396 12186
subst 12114 12116 10921 12172 12187
* 10727 3454
* 10732 3459
+ 12189 12190
+ 12108 12191
+ 12112 10906
= 12193 12173
= 10906 1
+ 10916 3406
+ 1 10975
= 11032 12197
spec 15 10916 349
spec 12198 3406 12199
+ 10916 12190
+ 10975 10905
= 12202 11032
= 10905 1
= 10905 3949
refl 12190
law 12206
subst 12205 10732 250 11378 12207
subst 12204 5527 5431 5532 12208
subst 12204 5431 3406 5526 12209
refl 12201
law 12211
subst 12203 12190 3406 12210 12212
+ 1 10905
= 10906 12214
= 10904 1
* 10914 238
* 10973 230
= 12218 1
* 128 10486
* 128 12220
* 147 12221
* 147 10972
* 147 12223
* 145 12224
= 12225 1
* 147 12220
* 128 12227
* 145 12223
* 147 12229
= 12230 184
= 12229 1
* 418 10486
spec 11609 10486 11610
* 214 10486
* 176 10972
= 12236 11869
refl 12235
law 12238
subst 12237 214 418 1964 12239
= 1 12236
spec 11741 10486 11742
subst 12241 12235 12227 12242 12239
subst 12232 12235 12233 12240 12243
subst 12232 12233 10915 12234 12244
refl 12228
law 12246
subst 12231 12227 10915 12245 12247
* 418 12220
spec 11609 12220 11610
* 214 12220
* 176 12223
* 1 12223
= 12252 12253
refl 12251
law 12255
subst 12254 214 418 1964 12256
= 1 12252
spec 11741 12220 11742
subst 12258 12251 12222 12259 12256
subst 12226 12251 12249 12257 12260
subst 12226 12249 12228 12250 12261
subst 12226 12228 10916 12248 12262
* 10486 238
* 147 12264
* 10972 230
* 145 12266
= 12267 188
= 12266 1
* 147 5599
* 145 5601
= 12271 1
* 147 4528
* 128 12273
* 145 1023
* 147 12275
= 12276 184
= 12275 1
* 418 168
spec 11609 168 11610
* 214 168
* 176 356
= 12282 3770
refl 12281
law 12284
subst 12283 214 418 1964 12285
= 1 12282
spec 11741 168 11742
subst 12287 12281 12273 12288 12285
subst 12278 12281 12279 12286 12289
subst 12278 12279 12220 12280 12290
refl 12274
law 12292
subst 12277 12273 12220 12291 12293
* 418 4528
spec 11609 4528 11610
* 214 4528
* 176 1023
= 12298 5630
refl 12297
law 12300
subst 12299 214 418 1964 12301
= 1 12298
spec 11741 4528 11742
subst 12303 12297 12270 12304 12301
subst 12272 12297 12295 12302 12305
subst 12272 12295 12274 12296 12306
subst 12272 12274 12221 12294 12307
* 147 5641
* 145 5643
= 12310 188
refl 12309
law 12312
subst 12311 5641 5599 5666 12313
spec 11203 238 11204
subst 12269 12309 12270 12314 12315
subst 12269 12270 12221 12308 12316
refl 12265
law 12318
subst 12268 12264 12221 12317 12319
spec 11213 238 11214
subst 12219 12265 12222 12320 12321
subst 12219 12222 10916 12263 12322
* 10914 3454
* 10973 3390
= 12325 11211
refl 12324
law 12327
subst 12326 3454 238 4239 12328
= 10904 4243
refl 12189
law 12331
subst 12330 10727 10914 11324 12332
subst 12216 12324 12217 12329 12333
subst 12216 12217 10916 12323 12334
refl 12191
law 12336
subst 12215 12189 10916 12335 12337
subst 12195 12201 12196 12213 12338
subst 12195 12196 11396 12200 12339
refl 12192
law 12341
subst 12194 12191 11396 12340 12342
+ 1 10906
= 10907 12344
* 10931 10931
* 10927 10927
+ 12346 12347
* 0 10939
* 168 10943
+ 12349 12350
+ 12348 12351
= 10903 1
+ 10967 11395
+ 10983 11398
= 12355 1
+ 3415 11395
+ 10910 12357
+ 3499 11398
+ 10982 12359
= 12360 10988
= 12359 1
+ 3415 10913
+ 10913 12363
+ 3499 10971
+ 10971 12365
= 12366 11003
spec 3622 10913 3623
refl 12364
law 12369
subst 12367 12363 12106 12368 12370
+ 3499 11003
= 12372 12154
spec 5371 10913 5372
spec 12373 10913 12374
subst 12362 12364 12107 12371 12375
refl 12358
law 12377
subst 12361 12357 12107 12376 12378
+ 10983 1
+ 10982 3620
= 12380 12381
spec 12184 3415 12185
spec 12382 11395 12383
subst 12356 12358 12108 12379 12384
+ 10967 12351
+ 10983 10902
= 12387 12380
= 10902 1
+ 0 11395
spec 3 11395 349
+ 0 12350
+ 0 10901
= 12393 2
= 10901 1
* 168 11439
+ 11446 11446
* 356 12397
= 12398 1
* 168 11438
+ 12400 12400
* 356 11446
+ 12402 12402
= 12403 1
+ 10913 12400
+ 10971 12402
= 12406 11003
= 12402 1
* 168 11437
* 5 12409
* 356 11445
* 17 12411
= 12412 70
= 12411 1
* 168 1819
* 128 12415
* 356 2081
* 147 12417
= 12418 184
= 12417 1
* 147 626
* 145 680
= 12422 188
refl 12421
law 12424
subst 12423 626 2095 4592 12425
* 10486 172
spec 11203 172 11204
* 456 172
* 537 169
= 12430 2982
refl 12429
law 12432
subst 12431 456 10486 11274 12433
= 1 12430
spec 11289 172 11290
subst 12435 12429 12415 12436 12433
subst 12420 12429 12427 12434 12437
subst 12420 12427 12421 12428 12438
subst 12420 12421 10911 12426 12439
refl 12416
law 12441
subst 12419 12415 10911 12440 12442
* 4528 1819
spec 4532 1819 4533
* 464 1819
* 545 2081
= 12447 11575
refl 12446
law 12449
subst 12448 464 4528 4539 12450
= 1 12447
spec 4546 1819 4547
subst 12452 12446 12409 12453 12450
subst 12414 12446 12444 12451 12454
subst 12414 12444 12416 12445 12455
subst 12414 12416 10912 12443 12456
refl 12410
law 12458
subst 12413 12409 10912 12457 12459
* 3629 11437
spec 3765 11437 3766
* 791 11437
* 848 11445
* 1 11445
= 12464 12465
refl 12463
law 12467
subst 12466 791 3629 3774 12468
= 1 12464
spec 3781 11437 3787
subst 12470 12463 12400 12471 12468
subst 12408 12463 12461 12469 12472
subst 12408 12461 12410 12462 12473
subst 12408 12410 10913 12460 12474
refl 12405
law 12476
subst 12407 12400 10913 12475 12477
+ 1 12402
= 12403 12479
refl 12401
law 12481
subst 12480 12400 10913 12475 12482
subst 12404 12405 11395 12478 12483
* 356 11448
+ 12402 861
= 12485 12486
spec 4657 11438 4658
spec 12487 11438 12488
subst 12399 12401 11395 12484 12489
= 10901 861
refl 12350
law 12492
subst 12491 10943 11439 11630 12493
subst 12395 12396 11395 12490 12494
refl 12392
law 12496
subst 12394 12350 11395 12495 12497
+ 1 10901
= 10902 12499
= 10897 1
* 0 11643
spec 49 11643 349
= 10897 48
refl 12349
law 12505
subst 12504 10939 11643 11785 12506
subst 12501 12502 0 12503 12507
refl 12351
law 12509
subst 12500 12349 0 12508 12510
subst 12389 12392 12390 12498 12511
subst 12389 12390 11395 12391 12512
refl 12386
law 12514
subst 12388 12351 11395 12513 12515
+ 1 10902
= 10903 12517
= 10891 1
+ 3415 12347
+ 3499 10890
= 12521 3620
= 10890 1
* 11805 11805
* 11807 11807
= 12525 1
* 10486 11805
* 5 12527
* 10972 11807
* 17 12529
= 12530 70
= 12529 1
* 168 11805
* 147 12533
* 356 11807
* 145 12535
= 12536 188
= 12535 1
* 168 10486
* 5 12539
* 356 10972
* 17 12541
= 12542 70
= 12541 1
* 10486 168
spec 11203 168 11204
* 456 168
* 537 356
= 12548 3770
refl 12547
law 12550
subst 12549 456 10486 11274 12551
= 1 12548
spec 11289 168 11290
subst 12553 12547 12539 12554 12551
subst 12544 12547 12545 12552 12555
subst 12544 12545 9035 12546 12556
refl 12540
law 12558
subst 12543 12539 9035 12557 12559
* 3629 10486
spec 3765 10486 3766
* 791 10486
* 848 10972
= 12564 11869
refl 12563
law 12566
subst 12565 791 3629 3774 12567
= 1 12564
spec 3781 10486 3787
subst 12569 12563 12533 12570 12567
subst 12538 12563 12561 12568 12571
subst 12538 12561 12540 12562 12572
subst 12538 12540 11095 12560 12573
refl 12534
law 12575
subst 12537 12533 11095 12574 12576
spec 11203 11805 11204
subst 12532 12534 11102 12577 12578
subst 12532 11102 10909 11131 12579
refl 12528
law 12581
subst 12531 12527 10909 12580 12582
spec 12074 11805 12075
subst 12526 12528 10910 12583 12584
* 11805 10927
* 11807 10889
= 12587 12072
refl 12586
law 12589
subst 12588 10927 11805 11976 12590
= 10890 11980
refl 12347
law 12593
subst 12592 10927 11805 11976 12594
subst 12523 12586 12524 12591 12595
subst 12523 12524 10910 12585 12596
refl 12520
law 12598
subst 12522 12347 10910 12597 12599
+ 1 10890
= 10891 12601
= 10885 1
* 2070 10931
* 2083 10884
= 12605 4095
refl 12604
law 12607
subst 12606 10931 2070 12023 12608
= 10885 12084
refl 12346
law 12611
subst 12610 10931 2070 12023 12612
subst 12603 12604 4131 12609 12613
subst 12603 4131 3415 5802 12614
refl 12348
law 12616
subst 12602 12346 3415 12615 12617
subst 12519 12520 11086 12600 12618
subst 12519 11086 10967 11087 12619
refl 12352
law 12621
subst 12518 12348 10967 12620 12622
subst 12353 12386 12354 12516 12623
subst 12353 12354 12108 12385 12624
+ 12352 12191
refl 12626
law 12627
subst 12345 12352 12108 12625 12628
subst 10908 12192 12109 12343 12629
subst 10908 12109 10921 12188 12630
subst 10908 10921 10950 12105 12631
subst 10878 0 1 3356 12632
intro 12633
mp 107 12634 6126
mp 10835 349 12635
intro 12636
+ 48 183
* 356 12638
+ 188 1466
* 0 12640
+ 12639 12641
+ 3297 12642
* 12643 12643
* 0 12638
* 356 12640
+ 12645 12646
+ 3305 12647
* 12648 12648
+ 12644 12649
+ 6143 10849
* 12651 12651
+ 6146 10852
* 12653 12653
+ 12652 12654
* 0 12655
* 12653 12651
* 12651 12653
+ 12657 12658
* 356 12659
+ 12656 12660
+ 12650 12661
* 10780 6162
* 10785 6167
+ 12663 12664
+ 12662 12665
* 12648 12643
* 12643 12648
+ 12667 12668
* 356 12655
* 0 12659
+ 12670 12671
+ 12669 12672
* 10785 6162
* 10780 6167
+ 12674 12675
+ 12673 12676
= 12666 12677
+ 1348 183
* 356 12679
+ 3163 1466
* 0 12681
+ 12680 12682
+ 3297 12683
* 12684 12684
* 0 12679
* 356 12681
+ 12686 12687
+ 3305 12688
* 12689 12689
+ 12685 12690
+ 6200 10849
* 12692 12692
+ 6203 10852
* 12694 12694
+ 12693 12695
* 0 12696
* 12694 12692
* 12692 12694
+ 12698 12699
* 356 12700
+ 12697 12701
+ 12691 12702
* 10780 6219
* 10785 6224
+ 12704 12705
+ 12703 12706
= 12707 1
* 1 9036
* 1 12709
* 1 10912
+ 12711 10917
+ 12711 12712
+ 6232 12713
+ 12710 12714
+ 1348 184
* 0 12716
+ 3333 48
* 168 12718
+ 12717 12719
+ 3258 12720
* 168 12716
* 0 12718
+ 12722 12723
+ 3255 12724
* 12721 12725
* 12725 12721
+ 12726 12727
+ 6251 10806
* 12729 12729
+ 6254 10809
* 12731 12731
+ 12730 12732
* 168 12733
* 12731 12729
* 12729 12731
+ 12735 12736
* 0 12737
+ 12734 12738
+ 12728 12739
* 10732 6271
* 10727 6276
+ 12741 12742
+ 12740 12743
* 12689 12684
* 12684 12689
+ 12745 12746
* 356 12696
* 0 12700
+ 12748 12749
+ 12747 12750
* 10785 6219
* 10780 6224
+ 12752 12753
+ 12751 12754
= 1 12755
= 12755 1
+ 12711 10916
+ 12711 12758
+ 6232 12759
+ 12710 3415
+ 12760 12761
* 5 10970
+ 12763 10975
+ 12763 12764
+ 6299 12765
* 5 10980
* 5 12767
+ 12768 3499
+ 12766 12769
= 12770 1
+ 12710 12713
+ 6232 12772
+ 12768 1
+ 6299 12774
+ 12768 6313
= 12775 12776
spec 6322 12710 6323
spec 12777 12713 12778
+ 12759 12761
+ 6232 12780
+ 12765 12769
+ 6299 12782
= 12783 6313
= 12782 1
+ 12710 12712
+ 12711 12786
+ 12763 12774
+ 12763 1
+ 12768 12789
= 12788 12790
* 17 11007
+ 12792 8
+ 12792 1
+ 5 12794
= 12793 12795
all 12796
spec 34 12711 349
spec 12797 12710 12798
spec 12791 12712 12799
+ 12758 12761
+ 12711 12801
+ 12764 12769
+ 12763 12803
= 12804 12789
= 12803 1
+ 12710 10917
+ 12711 12807
spec 12791 10917 12799
+ 10916 12761
+ 12711 12810
+ 10975 12769
+ 12763 12812
= 12813 12789
+ 10975 12774
+ 12768 11032
= 12815 12816
spec 11043 12710 11044
spec 12817 3415 12818
refl 12811
law 12820
subst 12814 12810 12807 12819 12821
+ 12764 1
+ 12763 11032
= 12823 12824
+ 12792 5
+ 12826 1
= 12827 12793
all 12828
spec 23 12711 349
spec 12829 10916 12830
spec 12825 12761 12831
subst 12806 12811 12808 12822 12832
subst 12806 12808 12786 12809 12833
refl 12802
law 12835
subst 12805 12801 12786 12834 12836
+ 12765 1
+ 12763 12823
= 12838 12839
spec 12829 12758 12830
spec 12840 12761 12841
subst 12785 12802 12787 12837 12842
subst 12785 12787 12772 12800 12843
refl 12781
law 12845
subst 12784 12780 12772 12844 12846
+ 12766 1
+ 6299 12838
= 12848 12849
spec 6400 12759 6401
spec 12850 12761 12851
subst 12771 12781 12773 12847 12852
subst 12771 12773 12715 12779 12853
+ 12760 12743
+ 12766 12754
= 12856 12848
= 12754 1
+ 3415 12710
spec 3622 12710 3623
+ 3415 12742
+ 3499 12753
= 12862 3620
= 12753 1
* 10914 6417
* 10973 6420
= 12866 1
* 1 9035
* 1 12868
* 147 12869
* 5 10979
* 5 12871
* 145 12872
= 12873 1
* 147 12868
* 1 12875
* 145 12871
* 5 12877
= 12878 59
= 12877 1
* 2046 9035
* 2045 1
* 5 188
= 12882 12883
spec 85 147 6440
spec 12884 9035 12885
* 184 9035
* 183 10979
= 12888 11116
refl 12887
law 12890
subst 12889 184 2046 2249 12891
= 1 12888
spec 11125 1 11126
spec 4100 9035 12894
subst 12893 12887 12875 12895 12891
subst 12880 12887 12881 12892 12896
subst 12880 12881 12709 12886 12897
refl 12876
law 12899
subst 12879 12875 12709 12898 12900
* 2046 12868
spec 12884 12868 12885
* 184 12868
* 183 12871
* 1 12871
= 12905 12906
refl 12904
law 12908
subst 12907 184 2046 2249 12909
= 1 12905
spec 4100 12868 12894
subst 12911 12904 12870 12912 12909
subst 12874 12904 12902 12910 12913
subst 12874 12902 12876 12903 12914
subst 12874 12876 12710 12901 12915
* 10486 6417
* 147 12917
* 10972 6420
* 145 12919
= 12920 188
= 12919 1
* 147 6483
* 145 6486
= 12924 1
* 147 6482
* 1 12926
* 145 6485
* 5 12928
= 12929 59
= 12928 1
* 2046 494
spec 12884 494 12885
* 184 494
* 183 572
= 12935 3722
refl 12934
law 12937
subst 12936 184 2046 2249 12938
= 1 12935
spec 4100 494 12894
subst 12940 12934 12926 12941 12938
subst 12931 12934 12932 12939 12942
subst 12931 12932 12868 12933 12943
refl 12927
law 12945
subst 12930 12926 12868 12944 12946
* 2046 6482
spec 12884 6482 12885
* 184 6482
* 183 6485
= 12951 6515
refl 12950
law 12953
subst 12952 184 2046 2249 12954
= 1 12951
spec 4100 6482 12894
subst 12956 12950 12923 12957 12954
subst 12925 12950 12948 12955 12958
subst 12925 12948 12927 12949 12959
subst 12925 12927 12869 12947 12960
* 147 6526
* 145 6528
= 12963 188
refl 12962
law 12965
subst 12964 6526 6483 6577 12966
spec 11203 6417 11204
subst 12922 12962 12923 12967 12968
subst 12922 12923 12869 12961 12969
refl 12918
law 12971
subst 12921 12917 12869 12970 12972
spec 11213 6417 11214
subst 12867 12918 12870 12973 12974
subst 12867 12870 12710 12916 12975
* 10914 6276
* 10973 6224
= 12978 11211
refl 12977
law 12980
subst 12979 6276 6417 6687 12981
= 12753 6691
refl 12742
law 12984
subst 12983 10727 10914 11324 12985
subst 12864 12977 12865 12982 12986
subst 12864 12865 12710 12976 12987
refl 12861
law 12989
subst 12863 12742 12710 12988 12990
+ 1 12753
= 12754 12992
= 12752 1
= 12752 6752
refl 12741
law 12996
subst 12995 10732 250 11378 12997
subst 12994 6704 4080 6751 12998
subst 12994 4080 3415 4181 12999
refl 12743
law 13001
subst 12993 12741 3415 13000 13002
subst 12858 12861 12859 12991 13003
subst 12858 12859 12761 12860 13004
refl 12855
law 13006
subst 12857 12743 12761 13005 13007
+ 1 12754
= 12755 13009
= 12751 1
+ 0 12760
spec 3 12760 349
+ 0 12739
+ 0 12750
= 13015 2
= 12750 1
+ 12760 0
add0 12760
law 13019
+ 12760 12738
+ 12766 12749
= 13022 12848
= 12749 1
= 12749 48
= 12700 1
+ 0 12736
+ 0 12699
= 13028 2
= 12699 1
+ 6824 418
* 0 13031
spec 49 13031 349
* 0 12731
* 0 12694
= 13035 48
= 12694 1
+ 6824 10809
+ 6826 10852
= 13039 6889
refl 13038
law 13041
subst 13040 10809 418 11510 13042
= 12694 11514
refl 12731
law 13045
subst 13044 6254 6824 6911 13046
subst 13037 13038 13031 13043 13047
refl 13034
law 13049
subst 13036 12731 13031 13048 13050
* 1 12694
= 12699 13052
= 12692 1
+ 0 10806
+ 0 10849
= 13056 2
refl 13055
law 13058
subst 13057 10806 0 11541 13059
= 12692 11545
refl 12729
law 13062
subst 13061 6251 0 6938 13063
subst 13054 13055 1597 13060 13064
subst 13054 1597 0 1599 13065
refl 12736
law 13067
subst 13053 12729 0 13066 13068
subst 13030 13034 13032 13051 13069
subst 13030 13032 0 13033 13070
refl 13027
law 13072
subst 13029 12736 0 13071 13073
+ 1 12699
= 12700 13075
= 12698 1
* 13031 0
mul0 13031
law 13079
* 13031 12729
+ 6826 233
* 13082 12692
* 13082 1
= 13083 13084
refl 13081
law 13086
subst 13085 12729 0 13066 13087
* 1 12692
= 12698 13089
refl 12735
law 13091
subst 13090 12731 13031 13048 13092
subst 13077 13081 13078 13088 13093
subst 13077 13078 0 13080 13094
refl 12737
law 13096
subst 13076 12735 0 13095 13097
subst 13026 13027 1597 13074 13098
subst 13026 1597 0 1599 13099
refl 12738
law 13101
subst 13025 12737 0 13100 13102
subst 13024 1348 0 1630 13103
refl 13021
law 13105
subst 13023 12738 0 13104 13106
+ 1 12749
= 12750 13108
= 12748 1
* 1 11437
+ 13111 11642
+ 13111 13112
+ 6998 13113
* 168 13114
* 5 11445
+ 13116 11646
+ 13116 13117
+ 7002 13118
* 356 13119
= 13120 1
* 168 13113
+ 7006 13122
* 356 13118
+ 7008 13124
= 13125 1
+ 6232 13122
+ 6299 13124
= 13128 6313
= 13124 1
* 168 13111
* 168 13112
+ 13131 13132
* 356 13116
* 356 13117
+ 13134 13135
= 13136 1
+ 12711 13132
+ 12763 13135
= 13139 12789
= 13135 1
+ 13131 11650
+ 13134 11652
= 13143 1
+ 12711 11650
+ 12763 11652
= 13146 12789
refl 13145
law 13148
subst 13147 11650 10916 11703 13149
= 13143 11707
= 13134 1
* 1 12409
* 5 12411
= 13154 59
refl 13153
law 13156
subst 13155 12409 10912 12457 13157
* 6416 11437
spec 6541 11437 6542
* 795 11437
* 856 11445
= 13162 12465
refl 13161
law 13164
subst 13163 795 6416 6547 13165
= 1 13162
spec 6554 11437 6555
subst 13167 13161 13131 13168 13165
subst 13152 13161 13159 13166 13169
subst 13152 13159 13153 13160 13170
subst 13152 13153 12711 13158 13171
refl 13142
law 13173
subst 13151 13131 12711 13172 13174
subst 13144 13145 12758 13150 13175
+ 13116 1
* 356 13177
+ 13134 861
= 13178 13179
spec 4657 13111 4658
spec 13180 11642 13181
subst 13141 13142 12758 13176 13182
refl 13138
law 13184
subst 13140 13132 12758 13183 13185
+ 1 13135
= 13136 13187
refl 13133
law 13189
subst 13188 13131 12711 13172 13190
subst 13137 13138 12759 13186 13191
spec 13180 13112 13181
subst 13130 13133 12759 13192 13193
refl 13127
law 13195
subst 13129 13122 12759 13194 13196
+ 1 13124
= 13125 13198
refl 13123
law 13200
subst 13199 7006 6232 7062 13201
subst 13126 13127 12760 13197 13202
spec 7070 13113 7071
subst 13121 13123 12760 13203 13204
= 12748 861
= 12696 1
+ 0 13114
spec 3 13114 349
+ 0 12732
+ 0 12695
= 13211 2
= 12695 1
* 13031 13031
* 13082 13082
= 13215 1
+ 6998 13111
+ 13217 13112
+ 7002 13116
+ 13219 1
+ 7002 13177
= 13220 13221
spec 9953 13111 9954
spec 13222 13112 13223
* 6824 13031
* 418 13031
+ 13225 13226
* 6826 13082
* 233 13082
+ 13228 13229
= 13230 1
+ 13217 13226
+ 13219 13229
= 13233 13220
= 13229 1
* 418 6824
+ 13236 11721
* 233 6826
+ 13238 11722
= 13239 1
+ 13111 11721
+ 13116 11722
= 13242 13177
refl 13241
law 13244
subst 13243 11721 11642 11751 13245
+ 1 11722
= 13239 13247
= 13238 1
* 1 1819
* 128 13250
* 5 2081
* 147 13252
= 13253 1
* 2442 1819
spec 6837 1819 6838
* 293 1819
* 187 2081
= 13258 11575
refl 13257
law 13260
subst 13259 293 2442 2739 13261
= 1 13258
spec 6849 1819 6850
subst 13263 13257 13251 13264 13261
subst 13254 13257 13255 13262 13265
subst 13254 13255 13111 13256 13266
* 147 6824
* 128 13268
* 145 6826
* 147 13270
= 13271 184
= 13270 1
* 2046 172
spec 12884 172 12885
* 184 172
* 183 169
= 13277 2982
refl 13276
law 13279
subst 13278 184 2046 2249 13280
= 1 13277
spec 4100 172 12894
subst 13282 13276 13268 13283 13280
subst 13273 13276 13274 13281 13284
subst 13273 13274 13250 13275 13285
refl 13269
law 13287
subst 13272 13268 13250 13286 13288
spec 11609 6824 11610
subst 13249 13269 13251 13289 13290
subst 13249 13251 13111 13267 13291
refl 13237
law 13293
subst 13248 13236 13111 13292 13294
subst 13240 13241 13112 13246 13295
* 233 6889
+ 13238 11607
= 13297 13298
* 397 8
* 397 5
* 397 1
+ 13301 13302
= 13300 13303
all 13304
spec 74 418 349
spec 13305 6824 13306
spec 13299 418 13307
subst 13235 13237 13112 13296 13308
refl 13232
law 13310
subst 13234 13226 13112 13309 13311
+ 1 13229
= 13230 13313
= 13228 1
* 6824 418
+ 7086 13316
* 6826 233
+ 7087 13318
= 13319 1
+ 6998 13316
+ 7002 13318
= 13322 7067
= 13318 1
* 1 11454
* 5 11456
= 13326 59
refl 13325
law 13328
subst 13327 11454 11437 11480 13329
spec 6966 418 6967
subst 13324 13325 13111 13330 13331
refl 13321
law 13333
subst 13323 13316 13111 13332 13334
+ 1 13318
= 13319 13336
refl 13317
law 13338
subst 13337 7086 6998 7116 13339
subst 13320 13321 13217 13335 13340
spec 10063 418 10071
subst 13315 13317 13217 13341 13342
refl 13227
law 13344
subst 13314 13225 13217 13343 13345
subst 13231 13232 13218 13312 13346
+ 6964 11607
= 13084 13348
spec 10084 418 10085
spec 13349 13031 13350
subst 13216 13227 13218 13347 13351
subst 13216 13218 13114 13224 13352
* 13031 12731
* 13082 12694
= 13355 13084
refl 13354
law 13357
subst 13356 12731 13031 13048 13358
= 12695 13052
refl 12732
law 13361
subst 13360 12731 13031 13048 13362
subst 13213 13354 13214 13359 13363
subst 13213 13214 13114 13353 13364
refl 13210
law 13366
subst 13212 12732 13114 13365 13367
+ 1 12695
= 12696 13369
= 12693 1
* 0 12729
* 0 12692
= 13373 48
refl 13372
law 13375
subst 13374 12729 0 13066 13376
= 12693 13089
refl 12730
law 13379
subst 13378 12729 0 13066 13380
subst 13371 13372 1348 13377 13381
subst 13371 1348 0 1630 13382
refl 12733
law 13384
subst 13370 12730 0 13383 13385
subst 13207 13210 13208 13368 13386
subst 13207 13208 13114 13209 13387
refl 12734
law 13389
subst 13206 12733 13114 13388 13390
subst 13110 13115 12760 13205 13391
refl 12739
law 13393
subst 13109 12734 12760 13392 13394
subst 13017 13021 13018 13107 13395
subst 13017 13018 12760 13020 13396
refl 13014
law 13398
subst 13016 12739 12760 13397 13399
+ 1 12750
= 12751 13401
= 12747 1
+ 0 12727
+ 0 12746
= 13405 2
= 12746 1
* 1 10486
+ 13408 2070
* 13409 0
mul0 13409
law 13411
* 13409 12721
* 5 10972
+ 13414 2083
* 13415 12689
* 13415 1
= 13416 13417
= 12689 1
+ 0 12720
+ 0 12688
= 13421 2
= 12688 1
+ 0 12719
+ 0 12687
= 13425 2
= 12687 1
= 12687 861
= 12681 1
= 12681 6617
refl 12718
law 13431
subst 13430 3333 0 11252 13432
subst 13429 6610 1597 6616 13433
subst 13429 1597 0 1599 13434
refl 12719
law 13436
subst 13428 12718 0 13435 13437
subst 13427 4198 0 4200 13438
refl 13424
law 13440
subst 13426 12719 0 13439 13441
+ 1 12687
= 12688 13443
= 12686 1
* 0 2046
spec 49 2046 349
= 12686 48
= 12679 1
+ 0 2046
spec 3 2046 349
+ 0 184
+ 0 183
= 13453 2
refl 13452
law 13455
subst 13454 184 2046 2249 13456
= 12679 2253
refl 12716
law 13459
subst 13458 1348 0 1630 13460
subst 13449 13452 13450 13457 13461
subst 13449 13450 2046 13451 13462
refl 12717
law 13464
subst 13448 12716 2046 13463 13465
subst 13445 13446 0 13447 13466
refl 12720
law 13468
subst 13444 12717 0 13467 13469
subst 13423 13424 1597 13442 13470
subst 13423 1597 0 1599 13471
refl 13420
law 13473
subst 13422 12720 0 13472 13474
+ 1 12688
= 12689 13476
refl 12721
law 13478
subst 13477 3258 0 5174 13479
subst 13419 13420 1597 13475 13480
subst 13419 1597 0 1599 13481
refl 13413
law 13483
subst 13418 12721 0 13482 13484
* 1 12689
= 12746 13486
= 12684 1
+ 2070 13408
spec 5189 13408 5190
+ 2070 12724
+ 2083 12683
= 13492 5187
= 12683 1
+ 13408 0
add0 13408
law 13496
+ 13408 12723
+ 13414 12682
+ 13414 1
= 13499 13500
= 12682 1
= 12682 48
refl 12723
law 13504
subst 13503 12718 0 13435 13505
subst 13502 1348 0 1630 13506
refl 13498
law 13508
subst 13501 12723 0 13507 13509
+ 1 12682
= 12683 13511
= 12680 1
* 168 2046
* 356 2045
= 13515 1
* 1 456
* 5 537
= 13518 59
refl 13517
law 13520
subst 13519 456 10486 11274 13521
* 6416 147
spec 6541 147 6542
* 795 147
* 856 145
= 13526 1961
refl 13525
law 13528
subst 13527 795 6416 6547 13529
= 1 13526
spec 6554 147 6555
subst 13531 13525 13514 13532 13529
subst 13516 13525 13523 13530 13533
subst 13516 13523 13517 13524 13534
subst 13516 13517 13408 13522 13535
= 12680 861
refl 12722
law 13538
subst 13537 12716 2046 13463 13539
subst 13513 13514 13408 13536 13540
refl 12724
law 13542
subst 13512 12722 13408 13541 13543
subst 13494 13498 13495 13510 13544
subst 13494 13495 13408 13497 13545
refl 13491
law 13547
subst 13493 12724 13408 13546 13548
+ 1 12683
= 12684 13550
refl 12725
law 13552
subst 13551 3255 2070 5268 13553
subst 13488 13491 13489 13549 13554
subst 13488 13489 13409 13490 13555
refl 12727
law 13557
subst 13487 12725 13409 13556 13558
subst 13407 13413 13410 13485 13559
subst 13407 13410 0 13412 13560
refl 13404
law 13562
subst 13406 12727 0 13561 13563
+ 1 12746
= 12747 13565
= 12745 1
* 0 13409
spec 49 13409 349
* 0 12725
* 0 12684
= 13571 48
refl 13570
law 13573
subst 13572 12725 13409 13556 13574
* 1 12684
= 12745 13576
refl 12726
law 13578
subst 13577 12721 0 13482 13579
subst 13567 13570 13568 13575 13580
subst 13567 13568 0 13569 13581
refl 12728
law 13583
subst 13566 12726 0 13582 13584
subst 13403 13404 1597 13564 13585
subst 13403 1597 0 1599 13586
refl 12740
law 13588
subst 13402 12728 0 13587 13589
subst 13011 13014 13012 13400 13590
subst 13011 13012 12760 13013 13591
refl 12744
law 13593
subst 13010 12740 12760 13592 13594
subst 12757 12855 12762 13008 13595
subst 12757 12762 12715 12854 13596
subst 12756 12744 12715 13597 13594
+ 12711 3415
+ 12711 13599
+ 12710 13600
+ 6232 10916
+ 13601 13602
+ 12763 3499
+ 12763 13604
+ 12768 13605
+ 6299 10975
+ 13606 13607
= 13608 1
+ 13600 13602
+ 12710 13610
+ 13605 13607
+ 12768 13612
= 13613 12774
= 13612 1
+ 6232 12712
+ 12711 13616
+ 12763 6313
+ 6299 12789
= 13618 13619
spec 12797 6232 12798
spec 13620 12712 13621
+ 13599 13602
+ 12711 13623
+ 13604 13607
+ 12763 13625
= 13626 12789
= 13625 1
+ 6232 10917
+ 12711 13629
spec 13620 10917 13621
+ 3415 13602
+ 12711 13632
+ 3499 13607
+ 12763 13634
= 13635 12789
= 13634 1
+ 6232 12139
+ 6299 12141
= 13639 6313
refl 13638
law 13641
subst 13640 12139 10917 12144 13642
spec 7458 10916 7459
subst 13637 13638 13629 13643 13644
refl 13633
law 13646
subst 13636 13632 13629 13645 13647
+ 13604 1
+ 12763 3620
= 13649 13650
spec 12829 3415 12830
spec 13651 13602 13652
subst 13628 13633 13630 13648 13653
subst 13628 13630 13616 13631 13654
refl 13624
law 13656
subst 13627 13623 13616 13655 13657
+ 13605 1
+ 12763 13649
= 13659 13660
spec 12829 13599 12830
spec 13661 13602 13662
subst 13615 13624 13617 13658 13663
subst 13615 13617 12714 13622 13664
refl 13611
law 13666
subst 13614 13610 12714 13665 13667
+ 13606 1
+ 12768 13659
= 13669 13670
* 17 12177
* 17 13672
+ 13673 5
+ 13674 1
+ 13673 8
= 13675 13676
all 13677
spec 23 12710 349
spec 13678 13600 13679
spec 13671 13602 13680
subst 13609 13611 12715 13668 13681
* 10727 6271
* 10732 6276
+ 13683 13684
+ 13601 13685
+ 13606 12706
= 13687 13669
= 12706 1
+ 10916 6232
spec 12198 6232 12199
+ 10916 13684
+ 10975 12705
= 13693 11032
= 12705 1
= 12705 6691
refl 13684
law 13697
subst 13696 10732 250 11378 13698
subst 13695 7607 7512 7612 13699
subst 13695 7512 6232 7606 13700
refl 13692
law 13702
subst 13694 13684 6232 13701 13703
+ 1 12705
= 12706 13705
= 12704 1
* 10914 6271
* 10973 6219
= 13709 11211
refl 13708
law 13711
subst 13710 6271 238 6748 13712
= 12704 6752
refl 13683
law 13715
subst 13714 10727 10914 11324 13716
subst 13707 13708 12217 13713 13717
subst 13707 12217 10916 12323 13718
refl 13685
law 13720
subst 13706 13683 10916 13719 13721
subst 13689 13692 13690 13704 13722
subst 13689 13690 13602 13691 13723
refl 13686
law 13725
subst 13688 13685 13602 13724 13726
+ 1 12706
= 12707 13728
* 12725 12725
* 12721 12721
+ 13730 13731
* 0 12733
* 168 12737
+ 13733 13734
+ 13732 13735
= 12703 1
+ 13601 0
add0 13601
law 13739
+ 13601 13735
+ 13606 12702
= 13742 13669
= 12702 1
+ 0 13734
+ 0 12701
= 13746 2
= 12701 1
= 12701 861
refl 13734
law 13750
subst 13749 12737 0 13100 13751
subst 13748 4198 0 4200 13752
refl 13745
law 13754
subst 13747 13734 0 13753 13755
+ 1 12701
= 12702 13757
= 12697 1
* 0 13114
spec 49 13114 349
= 12697 48
refl 13733
law 13763
subst 13762 12733 13114 13388 13764
subst 13759 13760 0 13761 13765
refl 13735
law 13767
subst 13758 13733 0 13766 13768
subst 13744 13745 1597 13756 13769
subst 13744 1597 0 1599 13770
refl 13741
law 13772
subst 13743 13735 0 13771 13773
+ 1 12702
= 12703 13775
= 12691 1
+ 13601 13731
+ 13606 12690
= 13779 13669
= 12690 1
* 0 12721
* 0 12689
= 13783 48
refl 13782
law 13785
subst 13784 12721 0 13482 13786
= 12690 13486
refl 13731
law 13789
subst 13788 12721 0 13482 13790
subst 13781 13782 1348 13787 13791
subst 13781 1348 0 1630 13792
refl 13778
law 13794
subst 13780 13731 0 13793 13795
+ 1 12690
= 12691 13797
= 12685 1
* 13409 13409
* 13415 13415
= 13801 1
+ 12710 12711
+ 13803 13599
+ 12768 12763
+ 13805 1
= 13806 12790
spec 13678 12711 13679
spec 13807 13599 13808
* 13408 13409
* 2070 13409
+ 13810 13811
* 13414 13415
* 2083 13415
+ 13813 13814
= 13815 1
+ 13803 13811
+ 13805 13814
= 13818 13806
= 13814 1
* 2070 13408
+ 13821 4131
* 2083 13414
+ 13823 5795
= 13824 1
+ 12711 4131
+ 12763 5795
= 13827 12789
refl 13826
law 13829
subst 13828 4131 3415 5802 13830
= 13824 5806
= 13823 1
* 1 10911
* 128 13834
* 5 10969
* 147 13836
= 13837 1
* 2442 10911
spec 6837 10911 6838
* 293 10911
* 187 10969
= 13842 11819
refl 13841
law 13844
subst 13843 293 2442 2739 13845
= 1 13842
spec 6849 10911 6850
subst 13847 13841 13835 13848 13845
subst 13838 13841 13839 13846 13849
subst 13838 13839 12711 13840 13850
* 172 13408
* 128 13852
* 169 13414
* 147 13854
= 13855 184
= 13854 1
* 1 11835
* 5 11837
= 13859 59
refl 13858
law 13861
subst 13860 11835 10911 11861 13862
* 6824 10486
spec 6966 10486 6967
* 212 10486
* 379 10972
= 13867 11869
refl 13866
law 13869
subst 13868 212 6824 6901 13870
= 1 13867
spec 7106 10486 7107
subst 13872 13866 13852 13873 13870
subst 13857 13866 13864 13871 13874
subst 13857 13864 13858 13865 13875
subst 13857 13858 13834 13863 13876
refl 13853
law 13878
subst 13856 13852 13834 13877 13879
spec 4097 13408 4103
subst 13833 13853 13835 13880 13881
subst 13833 13835 12711 13851 13882
refl 13822
law 13884
subst 13832 13821 12711 13883 13885
subst 13825 13826 13599 13831 13886
* 2083 13500
+ 13823 4095
= 13888 13889
spec 5896 13408 5897
spec 13890 2070 13891
subst 13820 13822 13599 13887 13892
refl 13817
law 13894
subst 13819 13811 13599 13893 13895
+ 1 13814
= 13815 13897
= 13813 1
* 13408 13408
* 13408 2070
+ 13900 13901
* 13414 13414
* 13414 2083
+ 13903 13904
= 13905 1
+ 12710 13901
+ 12768 13904
= 13908 12774
= 13904 1
* 1 12038
* 5 12040
= 13912 59
refl 13911
law 13914
subst 13913 12038 10912 12068 13915
* 13414 1
* 5 11201
= 13917 13918
spec 85 10486 6440
spec 13919 2070 13920
subst 13910 13911 12711 13916 13921
refl 13907
law 13923
subst 13909 13901 12711 13922 13924
+ 1 13904
= 13905 13926
= 13903 1
* 10486 13408
* 1 13929
* 10972 13414
* 5 13931
= 13932 59
= 13931 1
* 168 13408
* 147 13935
* 356 13414
* 145 13937
= 13938 188
= 13937 1
* 1 12539
* 5 12541
= 13942 59
refl 13941
law 13944
subst 13943 12539 9035 12557 13945
* 6416 10486
spec 6541 10486 6542
* 795 10486
* 856 10972
= 13950 11869
refl 13949
law 13952
subst 13951 795 6416 6547 13953
= 1 13950
spec 6554 10486 6555
subst 13955 13949 13935 13956 13953
subst 13940 13949 13947 13954 13957
subst 13940 13947 13941 13948 13958
subst 13940 13941 12868 13946 13959
refl 13936
law 13961
subst 13939 13935 12868 13960 13962
spec 11203 13408 11204
subst 13934 13936 12875 13963 13964
subst 13934 12875 12709 12898 13965
refl 13930
law 13967
subst 13933 13929 12709 13966 13968
spec 13919 13408 13920
subst 13928 13930 12710 13969 13970
refl 13902
law 13972
subst 13927 13900 12710 13971 13973
subst 13906 13907 13803 13925 13974
* 13414 13500
+ 13903 13917
= 13976 13977
* 17 11035
* 13979 8
* 13979 5
* 13979 1
+ 13981 13982
= 13980 13983
all 13984
spec 74 13408 349
spec 13985 13408 13986
spec 13978 2070 13987
subst 13899 13902 13803 13975 13988
refl 13812
law 13990
subst 13898 13810 13803 13989 13991
subst 13816 13817 13804 13896 13992
+ 13917 4095
= 13417 13994
+ 13979 5
* 13996 1
+ 13982 59
= 13997 13998
all 13999
spec 80 13408 349
spec 14000 2070 14001
spec 13995 13409 14002
subst 13802 13812 13804 13993 14003
subst 13802 13804 13601 13809 14004
* 13409 12725
* 13415 12684
= 14007 13417
refl 14006
law 14009
subst 14008 12725 13409 13556 14010
= 12685 13576
refl 13730
law 14013
subst 14012 12725 13409 13556 14014
subst 13799 14006 13800 14011 14015
subst 13799 13800 13601 14005 14016
refl 13732
law 14018
subst 13798 13730 13601 14017 14019
subst 13777 13778 13738 13796 14020
subst 13777 13738 13601 13740 14021
refl 13736
law 14023
subst 13776 13732 13601 14022 14024
subst 13737 13741 13738 13774 14025
subst 13737 13738 13601 13740 14026
+ 13736 13685
refl 14028
law 14029
subst 13729 13736 13601 14027 14030
subst 12708 13686 13603 13727 14031
subst 12708 13603 12715 13682 14032
subst 12708 12715 12744 13598 14033
subst 12678 0 5 6186 14034
mp 10835 349 14035
intro 14036
mp 3254 12637 14037
intro 14038
dne 14039
subst 10800 0 17 3253 14040
intro 14041
mp 3188 14042 7893
mp 10747 349 14043
intro 14044
+ 7897 10752
* 14046 14046
+ 7900 10757
* 14048 14048
+ 14047 14049
+ 48 206
+ 3081 14051
* 14052 14052
+ 188 3023
+ 3085 14054
* 14055 14055
+ 14053 14056
* 0 14057
* 14055 14052
* 14052 14055
+ 14059 14060
* 356 14061
+ 14058 14062
+ 14050 14063
* 10780 7919
* 10785 7922
+ 14065 14066
+ 14064 14067
* 14048 14046
* 14046 14048
+ 14069 14070
* 356 14057
* 0 14061
+ 14072 14073
+ 14071 14074
* 10785 7919
* 10780 7922
+ 14076 14077
+ 14075 14078
= 14068 14079
+ 7942 10699
* 14081 14081
+ 7945 10704
* 14083 14083
+ 14082 14084
+ 1348 207
+ 3028 14086
* 14087 14087
+ 3333 3019
+ 3031 14089
* 14090 14090
+ 14088 14091
* 0 14092
* 14090 14087
* 14087 14090
+ 14094 14095
* 168 14096
+ 14093 14097
+ 14085 14098
* 10727 7964
* 10732 7967
+ 14100 14101
+ 14099 14102
* 14083 14081
* 14081 14083
+ 14104 14105
* 168 14092
* 0 14096
+ 14107 14108
+ 14106 14109
* 10732 7964
* 10727 7967
+ 14111 14112
+ 14110 14113
= 14103 14114
+ 7983 10840
* 14116 14116
+ 7986 10845
* 14118 14118
+ 14117 14119
+ 1348 206
+ 3312 14121
* 14122 14122
+ 3163 3023
+ 3316 14124
* 14125 14125
+ 14123 14126
* 0 14127
* 14125 14122
* 14122 14125
+ 14129 14130
* 356 14131
+ 14128 14132
+ 14120 14133
* 10780 8005
* 10785 8008
+ 14135 14136
+ 14134 14137
* 14118 14116
* 14116 14118
+ 14139 14140
* 356 14127
* 0 14131
+ 14142 14143
+ 14141 14144
* 10785 8005
* 10780 8008
+ 14146 14147
+ 14145 14148
= 14138 14149
+ 7983 10883
* 14151 14151
+ 7986 10888
* 14153 14153
+ 14152 14154
+ 3370 14121
* 14156 14156
+ 3373 14124
* 14158 14158
+ 14157 14159
* 0 14160
* 14158 14156
* 14156 14158
+ 14162 14163
* 356 14164
+ 14161 14165
+ 14155 14166
* 10780 8041
* 10785 8043
+ 14168 14169
+ 14167 14170
= 14171 1
* 17 10911
* 5 14173
* 17 10914
* 17 14175
+ 14176 8053
+ 14174 14177
+ 14174 14178
+ 3406 14179
+ 10910 14180
+ 7945 10926
+ 7942 10930
* 14182 14183
* 14183 14182
+ 14184 14185
+ 3434 14086
* 14187 14187
+ 3437 14089
* 14189 14189
+ 14188 14190
* 168 14191
* 14189 14187
* 14187 14189
+ 14193 14194
* 0 14195
+ 14192 14196
+ 14186 14197
* 10732 8076
* 10727 8078
+ 14199 14200
+ 14198 14201
* 14153 14151
* 14151 14153
+ 14203 14204
* 356 14160
* 0 14164
+ 14206 14207
+ 14205 14208
* 10785 8041
* 10780 8043
+ 14210 14211
+ 14209 14212
= 1 14213
= 14213 1
+ 14174 14176
+ 14174 14216
+ 3406 14217
+ 10910 8053
+ 14218 14219
* 128 10969
* 17 14221
* 128 10973
* 128 14223
+ 14222 14224
+ 14222 14225
+ 3483 14226
+ 10982 8108
+ 14227 14228
= 14229 1
+ 10910 14179
+ 3406 14231
spec 10991 14179 10992
+ 14217 14219
+ 3406 14234
+ 14226 14228
+ 3483 14236
= 14237 3507
= 14236 1
+ 10910 14178
+ 14174 14240
+ 14222 10988
+ 14222 1
+ 10982 14243
= 14242 14244
* 147 11006
* 128 14246
+ 14247 8
+ 14247 1
+ 5 14249
= 14248 14250
all 14251
spec 34 14174 349
spec 14252 10910 14253
spec 14245 14178 14254
+ 14216 14219
+ 14174 14256
+ 14225 14228
+ 14222 14258
= 14259 14243
= 14258 1
+ 10910 14177
+ 14174 14262
spec 14245 14177 14254
+ 14176 14219
+ 14174 14265
+ 14224 14228
+ 14222 14267
= 14268 14243
+ 14224 10988
+ 14224 1
+ 10982 14271
= 14270 14272
* 147 11036
* 147 14274
+ 14275 8
+ 14275 1
+ 5 14277
= 14276 14278
all 14279
spec 34 14176 349
spec 14280 10910 14281
spec 14273 8053 14282
refl 14266
law 14284
subst 14269 14265 14262 14283 14285
+ 14225 1
+ 14222 14271
= 14287 14288
+ 14247 5
+ 14290 1
= 14291 14248
all 14292
spec 23 14174 349
spec 14293 14176 14294
spec 14289 14219 14295
subst 14261 14266 14263 14286 14296
subst 14261 14263 14240 14264 14297
refl 14257
law 14299
subst 14260 14256 14240 14298 14300
+ 14226 1
+ 14222 14287
= 14302 14303
spec 14293 14216 14294
spec 14304 14219 14305
subst 14239 14257 14241 14301 14306
subst 14239 14241 14231 14255 14307
refl 14235
law 14309
subst 14238 14234 14231 14308 14310
+ 14227 1
+ 3483 14302
= 14312 14313
spec 3609 14217 3610
spec 14314 14219 14315
subst 14230 14235 14232 14311 14316
subst 14230 14232 14181 14233 14317
+ 14218 14201
+ 14227 14212
= 14320 14312
= 14212 1
+ 8053 10910
spec 8207 10910 8208
+ 8053 14200
+ 8108 14211
= 14326 8205
= 14211 1
* 10914 8078
* 10973 8043
= 14330 11211
refl 14329
law 14332
subst 14331 8078 3630 8240 14333
= 14211 8244
refl 14200
law 14336
subst 14335 10727 10914 11324 14337
subst 14328 14329 11092 14334 14338
subst 14328 11092 10910 11217 14339
refl 14325
law 14341
subst 14327 14200 10910 14340 14342
+ 1 14211
= 14212 14344
= 14210 1
= 14210 8378
refl 14199
law 14348
subst 14347 10732 250 11378 14349
subst 14346 8346 8257 8377 14350
subst 14346 8257 8053 8345 14351
refl 14201
law 14353
subst 14345 14199 8053 14352 14354
subst 14322 14325 14323 14343 14355
subst 14322 14323 14219 14324 14356
refl 14319
law 14358
subst 14321 14201 14219 14357 14359
+ 1 14212
= 14213 14361
= 14209 1
+ 0 14218
spec 3 14218 349
+ 0 14197
+ 0 14208
= 14367 2
= 14208 1
+ 14218 0
add0 14218
law 14371
+ 14218 14196
+ 14227 14207
= 14374 14312
= 14207 1
= 14207 48
= 14164 1
+ 0 14194
+ 0 14163
= 14380 2
= 14163 1
+ 4332 1797
* 14383 0
mul0 14383
law 14385
* 14383 14189
+ 4338 1796
* 14388 14158
* 14388 1
= 14389 14390
= 14158 1
+ 0 14089
+ 0 14124
= 14394 2
= 14124 1
= 14124 8227
refl 14089
law 14398
subst 14397 3333 0 11252 14399
subst 14396 8220 1597 8226 14400
subst 14396 1597 0 1599 14401
refl 14393
law 14403
subst 14395 14089 0 14402 14404
+ 1 14124
= 14158 14406
refl 14189
law 14408
subst 14407 3437 0 4365 14409
subst 14392 14393 1597 14405 14410
subst 14392 1597 0 1599 14411
refl 14387
law 14413
subst 14391 14189 0 14412 14414
* 1 14158
= 14163 14416
= 14156 1
+ 4332 14086
+ 4338 14121
= 14420 4379
= 14121 1
+ 0 1797
spec 3 1797 349
+ 0 207
+ 0 206
= 14426 2
refl 14425
law 14428
subst 14427 207 1797 2027 14429
= 14121 2031
refl 14086
law 14432
subst 14431 1348 0 1630 14433
subst 14422 14425 14423 14430 14434
subst 14422 14423 1797 14424 14435
refl 14419
law 14437
subst 14421 14086 1797 14436 14438
+ 1 14121
= 14156 14440
refl 14187
law 14442
subst 14441 3434 4332 4418 14443
subst 14418 14419 14383 14439 14444
refl 14194
law 14446
subst 14417 14187 14383 14445 14447
subst 14382 14387 14384 14415 14448
subst 14382 14384 0 14386 14449
refl 14379
law 14451
subst 14381 14194 0 14450 14452
+ 1 14163
= 14164 14454
= 14162 1
* 0 14383
spec 49 14383 349
* 0 14187
* 0 14156
= 14460 48
refl 14459
law 14462
subst 14461 14187 14383 14445 14463
* 1 14156
= 14162 14465
refl 14193
law 14467
subst 14466 14189 0 14412 14468
subst 14456 14459 14457 14464 14469
subst 14456 14457 0 14458 14470
refl 14195
law 14472
subst 14455 14193 0 14471 14473
subst 14378 14379 1597 14453 14474
subst 14378 1597 0 1599 14475
refl 14196
law 14477
subst 14377 14195 0 14476 14478
subst 14376 1348 0 1630 14479
refl 14373
law 14481
subst 14375 14196 0 14480 14482
+ 1 14207
= 14208 14484
= 14206 1
* 17 1819
* 5 14487
* 17 230
* 17 14489
+ 14488 14490
+ 14488 14491
+ 4465 14492
* 168 14493
* 128 2081
* 17 14495
+ 14496 4469
+ 14496 14497
+ 4475 14498
* 356 14499
= 14500 1
* 168 14492
+ 4485 14502
* 356 14498
+ 4488 14504
= 14505 1
+ 3406 14502
+ 3483 14504
= 14508 3507
= 14504 1
* 168 14488
* 168 14491
+ 14511 14512
* 356 14496
* 356 14497
+ 14514 14515
= 14516 1
+ 14174 14512
+ 14222 14515
= 14519 14243
= 14515 1
* 168 14490
+ 14511 14522
* 356 4469
+ 14514 14524
= 14525 1
+ 14174 14522
+ 14222 14524
= 14528 14243
= 14524 1
* 168 14489
* 17 14531
* 356 4468
* 128 14533
= 14534 293
= 14533 1
* 17 11268
* 128 11269
= 14538 293
refl 14537
law 14540
subst 14539 11268 10914 11295 14541
* 8652 230
spec 8657 230 8658
* 470 230
* 551 229
= 14546 11675
refl 14545
law 14548
subst 14547 470 8652 8663 14549
= 1 14546
spec 8670 230 8671
subst 14551 14545 14531 14552 14549
subst 14536 14545 14543 14550 14553
subst 14536 14543 14537 14544 14554
subst 14536 14537 14175 14542 14555
refl 14532
law 14557
subst 14535 14531 14175 14556 14558
* 8652 14489
spec 8657 14489 8658
* 470 14489
* 551 4468
* 1 4468
= 14563 14564
refl 14562
law 14566
subst 14565 470 8652 8663 14567
= 1 14563
spec 8670 14489 8671
subst 14569 14562 14522 14570 14567
subst 14530 14562 14560 14568 14571
subst 14530 14560 14532 14561 14572
subst 14530 14532 14176 14559 14573
refl 14527
law 14575
subst 14529 14522 14176 14574 14576
+ 1 14524
= 14525 14578
= 14514 1
* 168 14487
* 5 14581
* 356 14495
* 17 14583
= 14584 70
= 14583 1
* 17 12415
* 128 12417
= 14588 293
refl 14587
law 14590
subst 14589 12415 10911 12440 14591
* 8652 1819
spec 8657 1819 8658
* 470 1819
* 551 2081
= 14596 11575
refl 14595
law 14598
subst 14597 470 8652 8663 14599
= 1 14596
spec 8670 1819 8671
subst 14601 14595 14581 14602 14599
subst 14586 14595 14593 14600 14603
subst 14586 14593 14587 14594 14604
subst 14586 14587 14173 14592 14605
refl 14582
law 14607
subst 14585 14581 14173 14606 14608
* 3629 14487
spec 3765 14487 3766
* 791 14487
* 848 14495
* 1 14495
= 14613 14614
refl 14612
law 14616
subst 14615 791 3629 3774 14617
= 1 14613
spec 3781 14487 3787
subst 14619 14612 14511 14620 14617
subst 14580 14612 14610 14618 14621
subst 14580 14610 14582 14611 14622
subst 14580 14582 14174 14609 14623
refl 14523
law 14625
subst 14579 14511 14174 14624 14626
subst 14526 14527 14216 14577 14627
+ 14496 1
* 356 14629
+ 14514 861
= 14630 14631
spec 4657 14488 4658
spec 14632 14490 14633
subst 14521 14523 14216 14628 14634
refl 14518
law 14636
subst 14520 14512 14216 14635 14637
+ 1 14515
= 14516 14639
refl 14513
law 14641
subst 14640 14511 14174 14624 14642
subst 14517 14518 14217 14638 14643
spec 14632 14491 14633
subst 14510 14513 14217 14644 14645
refl 14507
law 14647
subst 14509 14502 14217 14646 14648
+ 1 14504
= 14505 14650
refl 14503
law 14652
subst 14651 4485 3406 4754 14653
subst 14506 14507 14218 14649 14654
spec 4762 14492 4763
subst 14501 14503 14218 14655 14656
= 14206 861
= 14160 1
+ 14493 0
add0 14493
law 14661
+ 14493 14190
+ 14499 14159
+ 14499 1
= 14664 14665
= 14159 1
* 0 14189
* 0 14158
= 14669 48
refl 14668
law 14671
subst 14670 14189 0 14412 14672
= 14159 14416
refl 14190
law 14675
subst 14674 14189 0 14412 14676
subst 14667 14668 1348 14673 14677
subst 14667 1348 0 1630 14678
refl 14663
law 14680
subst 14666 14190 0 14679 14681
+ 1 14159
= 14160 14683
= 14157 1
* 14383 14383
* 14388 14388
= 14687 1
+ 4465 14488
+ 14689 14491
+ 4475 14496
+ 14691 1
+ 4475 14629
= 14692 14693
spec 4809 14488 4810
spec 14694 14491 14695
* 4332 14383
* 1797 14383
+ 14697 14698
* 4338 14388
* 1796 14388
+ 14700 14701
= 14702 1
+ 14689 14698
+ 14691 14701
= 14705 14692
= 14701 1
* 1797 4332
* 1797 1797
+ 14708 14709
* 1796 4338
+ 14711 4825
= 14712 1
+ 14488 14709
+ 14496 4825
= 14715 14629
= 4825 1
* 147 1797
* 17 14718
= 4836 293
= 4835 1
* 1797 147
* 1796 1
* 128 188
= 14723 14724
spec 8276 147 8277
spec 14725 147 14726
* 207 147
= 4847 1961
refl 14728
law 14730
subst 14729 207 1797 2027 14731
= 1 4847
* 206 1
* 145 293
= 14734 14735
spec 11125 17 11126
spec 14736 147 14737
subst 14733 14728 14718 14738 14731
subst 14721 14728 14722 14732 14739
subst 14721 14722 14489 14727 14740
refl 14719
law 14742
subst 14720 14718 14489 14741 14743
spec 14725 1797 14726
subst 14717 14719 14490 14744 14745
refl 14714
law 14747
subst 14716 14709 14490 14746 14748
+ 1 4825
= 14712 14750
= 14711 1
* 17 11566
* 128 11568
= 14754 1
* 406 1819
spec 8564 1819 8565
* 69 1819
* 178 2081
= 14759 11575
refl 14758
law 14761
subst 14760 69 406 2771 14762
= 1 14759
spec 8576 1819 8577
subst 14764 14758 14753 14765 14762
subst 14755 14758 14756 14763 14766
subst 14755 14756 14488 14757 14767
* 17 11585
* 128 11587
= 14770 293
refl 14769
law 14772
subst 14771 11585 11566 11603 14773
spec 14725 4332 14726
subst 14752 14769 14753 14774 14775
subst 14752 14753 14488 14768 14776
refl 14710
law 14778
subst 14751 14708 14488 14777 14779
subst 14713 14714 14491 14749 14780
* 1796 4379
+ 14711 14723
= 14782 14783
* 1810 8
* 1810 5
+ 14786 4842
= 14785 14787
all 14788
spec 74 1797 349
spec 14789 4332 14790
spec 14784 1797 14791
subst 14707 14710 14491 14781 14792
refl 14704
law 14794
subst 14706 14698 14491 14793 14795
+ 1 14701
= 14702 14797
= 14700 1
* 4332 1797
+ 4947 14800
* 4338 1796
+ 4950 14802
= 14803 1
+ 4465 14800
+ 4475 14802
= 14806 4759
= 14802 1
* 172 1797
* 5 14809
* 169 1796
* 17 14811
= 14812 70
= 14811 1
* 17 364
* 128 455
= 14816 293
refl 14815
law 14818
subst 14817 364 1819 11463 14819
* 2067 147
spec 8275 147 8278
* 195 147
* 365 145
= 14824 1961
refl 14823
law 14826
subst 14825 195 2067 8283 14827
= 1 14824
spec 8290 147 8291
subst 14829 14823 14809 14830 14827
subst 14814 14823 14821 14828 14831
subst 14814 14821 14815 14822 14832
subst 14814 14815 14487 14820 14833
refl 14810
law 14835
subst 14813 14809 14487 14834 14836
spec 4990 1797 4991
subst 14808 14810 14488 14837 14838
refl 14805
law 14840
subst 14807 14800 14488 14839 14841
+ 1 14802
= 14803 14843
refl 14801
law 14845
subst 14844 4947 4465 5027 14846
subst 14804 14805 14689 14842 14847
spec 5034 1797 5042
subst 14799 14801 14689 14848 14849
refl 14699
law 14851
subst 14798 14697 14689 14850 14852
subst 14703 14704 14690 14796 14853
+ 4988 14723
= 14390 14855
spec 5055 1797 5056
spec 14856 14383 14857
subst 14688 14699 14690 14854 14858
subst 14688 14690 14493 14696 14859
* 14383 14187
* 14388 14156
= 14862 14390
refl 14861
law 14864
subst 14863 14187 14383 14445 14865
= 14157 14465
refl 14188
law 14868
subst 14867 14187 14383 14445 14869
subst 14685 14861 14686 14866 14870
subst 14685 14686 14493 14860 14871
refl 14191
law 14873
subst 14684 14188 14493 14872 14874
subst 14659 14663 14660 14682 14875
subst 14659 14660 14493 14662 14876
refl 14192
law 14878
subst 14658 14191 14493 14877 14879
subst 14486 14494 14218 14657 14880
refl 14197
law 14882
subst 14485 14192 14218 14881 14883
subst 14369 14373 14370 14483 14884
subst 14369 14370 14218 14372 14885
refl 14366
law 14887
subst 14368 14197 14218 14886 14888
+ 1 14208
= 14209 14890
= 14205 1
+ 0 14185
+ 0 14204
= 14894 2
= 14204 1
+ 11805 2067
* 0 14897
spec 49 14897 349
* 0 14182
* 0 14153
= 14901 48
= 14153 1
+ 2067 11805
spec 10153 11805 10154
+ 2067 10926
+ 8262 10888
= 14907 8869
refl 14906
law 14909
subst 14908 10926 11805 11966 14910
= 14153 11970
refl 14182
law 14913
subst 14912 7945 2067 8890 14914
subst 14903 14906 14904 14911 14915
subst 14903 14904 14897 14905 14916
refl 14900
law 14918
subst 14902 14182 14897 14917 14919
* 1 14153
= 14204 14921
= 14151 1
+ 0 10930
+ 0 10883
= 14925 2
refl 14924
law 14927
subst 14926 10930 0 12013 14928
= 14151 12017
refl 14183
law 14931
subst 14930 7942 0 8917 14932
subst 14923 14924 1597 14929 14933
subst 14923 1597 0 1599 14934
refl 14185
law 14936
subst 14922 14183 0 14935 14937
subst 14896 14900 14898 14920 14938
subst 14896 14898 0 14899 14939
refl 14893
law 14941
subst 14895 14185 0 14940 14942
+ 1 14204
= 14205 14944
= 14203 1
* 14897 0
mul0 14897
law 14948
* 14897 14183
+ 11807 8262
* 14951 14151
* 14951 1
= 14952 14953
refl 14950
law 14955
subst 14954 14183 0 14935 14956
* 1 14151
= 14203 14958
refl 14184
law 14960
subst 14959 14182 14897 14917 14961
subst 14946 14950 14947 14957 14962
subst 14946 14947 0 14949 14963
refl 14186
law 14965
subst 14945 14184 0 14964 14966
subst 14892 14893 1597 14943 14967
subst 14892 1597 0 1599 14968
refl 14198
law 14970
subst 14891 14186 0 14969 14971
subst 14363 14366 14364 14889 14972
subst 14363 14364 14218 14365 14973
refl 14202
law 14975
subst 14362 14198 14218 14974 14976
subst 14215 14319 14220 14360 14977
subst 14215 14220 14181 14318 14978
subst 14214 14202 14181 14979 14976
+ 14174 8053
+ 14174 14981
+ 10910 14982
+ 3406 14176
+ 14983 14984
+ 14222 8108
+ 14222 14986
+ 10982 14987
+ 3483 14224
+ 14988 14989
= 14990 1
+ 14982 14984
+ 10910 14992
+ 14987 14989
+ 10982 14994
= 14995 10988
= 14994 1
+ 3406 14178
+ 14174 14998
+ 14222 3507
+ 3483 14243
= 15000 15001
spec 14252 3406 14253
spec 15002 14178 15003
+ 14981 14984
+ 14174 15005
+ 14986 14989
+ 14222 15007
= 15008 14243
= 15007 1
+ 3406 14177
+ 14174 15011
spec 15002 14177 15003
+ 8053 14984
+ 14174 15014
+ 8108 14989
+ 14222 15016
= 15017 14243
= 15016 1
+ 8053 14176
+ 3406 15020
+ 8108 14224
+ 3483 15022
= 15023 3507
spec 8207 14176 8208
refl 15021
law 15026
subst 15024 15020 14177 15025 15027
spec 9034 14176 9043
subst 15019 15021 15011 15028 15029
refl 15015
law 15031
subst 15018 15014 15011 15030 15032
+ 14986 1
+ 14222 8205
= 15034 15035
spec 14293 8053 14294
spec 15036 14984 15037
subst 15010 15015 15012 15033 15038
subst 15010 15012 14998 15013 15039
refl 15006
law 15041
subst 15009 15005 14998 15040 15042
+ 14987 1
+ 14222 15034
= 15044 15045
spec 14293 14981 14294
spec 15046 14984 15047
subst 14997 15006 14999 15043 15048
subst 14997 14999 14180 15004 15049
refl 14993
law 15051
subst 14996 14992 14180 15050 15052
+ 14988 1
+ 10982 15044
= 15054 15055
spec 12184 14982 12185
spec 15056 14984 15057
subst 14991 14993 14181 15053 15058
* 10727 8076
* 10732 8078
+ 15060 15061
+ 14983 15062
+ 14988 14170
= 15064 15054
= 14170 1
+ 14176 3406
+ 1 14224
= 14271 15068
spec 15 14176 349
spec 15069 3406 15070
+ 14176 15061
+ 14224 14169
= 15073 14271
= 14169 1
= 14169 8244
refl 15061
law 15077
subst 15076 10732 250 11378 15078
subst 15075 9091 5431 9096 15079
subst 15075 5431 3406 5526 15080
refl 15072
law 15082
subst 15074 15061 3406 15081 15083
+ 1 14169
= 14170 15085
= 14168 1
* 10914 239
* 10973 238
= 15089 1
* 17 10486
* 17 15091
* 147 15092
* 128 10972
* 128 15094
* 145 15095
= 15096 1
* 147 15091
* 17 15098
* 145 15094
* 128 15100
= 15101 293
= 15100 1
* 1797 10486
spec 14725 10486 14726
* 207 10486
* 206 10972
= 15107 11869
refl 15106
law 15109
subst 15108 207 1797 2027 15110
= 1 15107
spec 14736 10486 14737
subst 15112 15106 15098 15113 15110
subst 15103 15106 15104 15111 15114
subst 15103 15104 14175 15105 15115
refl 15099
law 15117
subst 15102 15098 14175 15116 15118
* 1797 15091
spec 14725 15091 14726
* 207 15091
* 206 15094
* 1 15094
= 15123 15124
refl 15122
law 15126
subst 15125 207 1797 2027 15127
= 1 15123
spec 14736 15091 14737
subst 15129 15122 15093 15130 15127
subst 15097 15122 15120 15128 15131
subst 15097 15120 15099 15121 15132
subst 15097 15099 14176 15119 15133
* 10486 239
* 147 15135
* 10972 238
* 145 15137
= 15138 188
= 15137 1
* 147 9162
* 145 9164
= 15142 1
* 147 8652
* 17 15144
* 145 8654
* 128 15146
= 15147 293
= 15146 1
* 1797 168
spec 14725 168 14726
* 207 168
* 206 356
= 15153 3770
refl 15152
law 15155
subst 15154 207 1797 2027 15156
= 1 15153
spec 14736 168 14737
subst 15158 15152 15144 15159 15156
subst 15149 15152 15150 15157 15160
subst 15149 15150 15091 15151 15161
refl 15145
law 15163
subst 15148 15144 15091 15162 15164
* 1797 8652
spec 14725 8652 14726
* 207 8652
* 206 8654
= 15169 9193
refl 15168
law 15171
subst 15170 207 1797 2027 15172
= 1 15169
spec 14736 8652 14737
subst 15174 15168 15141 15175 15172
subst 15143 15168 15166 15173 15176
subst 15143 15166 15145 15167 15177
subst 15143 15145 15092 15165 15178
* 147 9204
* 145 9206
= 15181 188
refl 15180
law 15183
subst 15182 9204 9162 9229 15184
spec 11203 239 11204
subst 15140 15180 15141 15185 15186
subst 15140 15141 15092 15179 15187
refl 15136
law 15189
subst 15139 15135 15092 15188 15190
spec 11213 239 11214
subst 15090 15136 15093 15191 15192
subst 15090 15093 14176 15134 15193
* 10914 8076
* 10973 8041
= 15196 11211
refl 15195
law 15198
subst 15197 8076 239 8374 15199
= 14168 8378
refl 15060
law 15202
subst 15201 10727 10914 11324 15203
subst 15087 15195 15088 15200 15204
subst 15087 15088 14176 15194 15205
refl 15062
law 15207
subst 15086 15060 14176 15206 15208
subst 15066 15072 15067 15084 15209
subst 15066 15067 14984 15071 15210
refl 15063
law 15212
subst 15065 15062 14984 15211 15213
+ 1 14170
= 14171 15215
* 14183 14183
* 14182 14182
+ 15217 15218
* 0 14191
* 168 14195
+ 15220 15221
+ 15219 15222
= 14167 1
+ 14983 0
add0 14983
law 15226
+ 14983 15222
+ 14988 14166
= 15229 15054
= 14166 1
+ 0 15221
+ 0 14165
= 15233 2
= 14165 1
= 14165 861
refl 15221
law 15237
subst 15236 14195 0 14476 15238
subst 15235 4198 0 4200 15239
refl 15232
law 15241
subst 15234 15221 0 15240 15242
+ 1 14165
= 14166 15244
= 14161 1
* 0 14493
spec 49 14493 349
= 14161 48
refl 15220
law 15250
subst 15249 14191 14493 14877 15251
subst 15246 15247 0 15248 15252
refl 15222
law 15254
subst 15245 15220 0 15253 15255
subst 15231 15232 1597 15243 15256
subst 15231 1597 0 1599 15257
refl 15228
law 15259
subst 15230 15222 0 15258 15260
+ 1 14166
= 14167 15262
= 14155 1
+ 0 14983
spec 3 14983 349
+ 0 15218
+ 0 14154
= 15268 2
= 14154 1
* 14897 14897
* 14951 14951
= 15272 1
+ 10910 14174
+ 15274 14981
+ 10982 14222
+ 15276 1
= 15277 14244
spec 12184 14174 12185
spec 15278 14981 15279
* 11805 14897
* 2067 14897
+ 15281 15282
* 11807 14951
* 8262 14951
+ 15284 15285
= 15286 1
+ 15274 15282
+ 15276 15285
= 15289 15277
= 15285 1
* 2067 11805
+ 15292 8299
* 8262 11807
+ 15294 9419
= 15295 1
+ 14174 8299
+ 14222 9419
= 15298 14243
refl 15297
law 15300
subst 15299 8299 8053 9421 15301
= 15295 10450
= 15294 1
* 17 11810
* 128 11812
= 15306 1
* 406 10911
spec 8564 10911 8565
* 69 10911
* 178 10969
= 15311 11819
refl 15310
law 15313
subst 15312 69 406 2771 15314
= 1 15311
spec 8576 10911 8577
subst 15316 15310 15305 15317 15314
subst 15307 15310 15308 15315 15318
subst 15307 15308 14174 15309 15319
* 17 11829
* 128 11831
= 15322 293
refl 15321
law 15324
subst 15323 11829 11810 11879 15325
spec 8275 11805 8278
subst 15304 15321 15305 15326 15327
subst 15304 15305 14174 15320 15328
refl 15293
law 15330
subst 15303 15292 14174 15329 15331
subst 15296 15297 14981 15302 15332
+ 11807 1
* 8262 15334
+ 15294 8273
= 15335 15336
spec 10492 11805 10493
spec 15337 2067 15338
subst 15291 15293 14981 15333 15339
refl 15288
law 15341
subst 15290 15282 14981 15340 15342
+ 1 15285
= 15286 15344
= 15284 1
* 11805 2067
+ 12524 15347
* 11807 8262
+ 12525 15349
= 15350 1
+ 10910 15347
+ 10982 15349
= 15353 10988
= 15349 1
* 10486 2067
* 5 15356
* 10972 8262
* 17 15358
= 15359 70
= 15358 1
* 147 8805
* 145 8807
= 15363 1
* 1797 2095
spec 14725 2095 14726
* 207 2095
* 206 2110
= 15368 5451
refl 15367
law 15370
subst 15369 207 1797 2027 15371
= 1 15368
spec 14736 2095 14737
subst 15373 15367 15362 15374 15371
subst 15364 15367 15365 15372 15375
subst 15364 15365 14173 15366 15376
* 147 8823
* 145 8825
= 15379 188
refl 15378
law 15381
subst 15380 8823 8805 8848 15382
spec 11203 2067 11204
subst 15361 15378 15362 15383 15384
subst 15361 15362 14173 15377 15385
refl 15357
law 15387
subst 15360 15356 14173 15386 15388
spec 12074 2067 12075
subst 15355 15357 14174 15389 15390
refl 15352
law 15392
subst 15354 15347 14174 15391 15393
+ 1 15349
= 15350 15395
refl 15348
law 15397
subst 15396 12524 10910 12585 15398
subst 15351 15352 15274 15394 15399
* 11807 15334
+ 12525 12072
= 15401 15402
* 128 11035
* 15404 8
* 15404 5
* 15404 1
+ 15406 15407
= 15405 15408
all 15409
spec 74 11805 349
spec 15410 11805 15411
spec 15403 2067 15412
subst 15346 15348 15274 15400 15413
refl 15283
law 15415
subst 15345 15281 15274 15414 15416
subst 15287 15288 15275 15343 15417
+ 12072 8273
= 14953 15419
+ 15404 5
* 15421 1
+ 15407 59
= 15422 15423
all 15424
spec 80 11805 349
spec 15425 2067 15426
spec 15420 14897 15427
subst 15273 15283 15275 15418 15428
subst 15273 15275 14983 15280 15429
* 14897 14182
* 14951 14153
= 15432 14953
refl 15431
law 15434
subst 15433 14182 14897 14917 15435
= 14154 14921
refl 15218
law 15438
subst 15437 14182 14897 14917 15439
subst 15270 15431 15271 15436 15440
subst 15270 15271 14983 15430 15441
refl 15267
law 15443
subst 15269 15218 14983 15442 15444
+ 1 14154
= 14155 15446
= 14152 1
* 0 14183
* 0 14151
= 15450 48
refl 15449
law 15452
subst 15451 14183 0 14935 15453
= 14152 14958
refl 15217
law 15456
subst 15455 14183 0 14935 15457
subst 15448 15449 1348 15454 15458
subst 15448 1348 0 1630 15459
refl 15219
law 15461
subst 15447 15217 0 15460 15462
subst 15264 15267 15265 15445 15463
subst 15264 15265 14983 15266 15464
refl 15223
law 15466
subst 15263 15219 14983 15465 15467
subst 15224 15228 15225 15261 15468
subst 15224 15225 14983 15227 15469
+ 15223 15062
refl 15471
law 15472
subst 15216 15223 14983 15470 15473
subst 14172 15063 14985 15214 15474
subst 14172 14985 14181 15059 15475
subst 14172 14181 14202 14980 15476
subst 14150 0 1 3356 15477
intro 15478
mp 107 15479 6126
mp 14115 349 15480
intro 15481
+ 7983 12642
* 15483 15483
+ 7986 12647
* 15485 15485
+ 15484 15486
+ 6143 14121
* 15488 15488
+ 6146 14124
* 15490 15490
+ 15489 15491
* 0 15492
* 15490 15488
* 15488 15490
+ 15494 15495
* 356 15496
+ 15493 15497
+ 15487 15498
* 10780 9490
* 10785 9492
+ 15500 15501
+ 15499 15502
* 15485 15483
* 15483 15485
+ 15504 15505
* 356 15492
* 0 15496
+ 15507 15508
+ 15506 15509
* 10785 9490
* 10780 9492
+ 15511 15512
+ 15510 15513
= 15503 15514
+ 7983 12683
* 15516 15516
+ 7986 12688
* 15518 15518
+ 15517 15519
+ 6200 14121
* 15521 15521
+ 6203 14124
* 15523 15523
+ 15522 15524
* 0 15525
* 15523 15521
* 15521 15523
+ 15527 15528
* 356 15529
+ 15526 15530
+ 15520 15531
* 10780 9525
* 10785 9527
+ 15533 15534
+ 15532 15535
= 15536 1
* 1 14173
+ 15538 14177
+ 15538 15539
+ 6232 15540
+ 12710 15541
+ 7945 12720
+ 7942 12724
* 15543 15544
* 15544 15543
+ 15545 15546
+ 6251 14086
* 15548 15548
+ 6254 14089
* 15550 15550
+ 15549 15551
* 168 15552
* 15550 15548
* 15548 15550
+ 15554 15555
* 0 15556
+ 15553 15557
+ 15547 15558
* 10732 9554
* 10727 9556
+ 15560 15561
+ 15559 15562
* 15518 15516
* 15516 15518
+ 15564 15565
* 356 15525
* 0 15529
+ 15567 15568
+ 15566 15569
* 10785 9525
* 10780 9527
+ 15571 15572
+ 15570 15573
= 1 15574
= 15574 1
+ 15538 14176
+ 15538 15577
+ 6232 15578
+ 12710 8053
+ 15579 15580
* 5 14221
+ 15582 14224
+ 15582 15583
+ 6299 15584
+ 12768 8108
+ 15585 15586
= 15587 1
+ 12710 15540
+ 6232 15589
spec 12777 15540 12778
+ 15578 15580
+ 6232 15592
+ 15584 15586
+ 6299 15594
= 15595 6313
= 15594 1
+ 12710 15539
+ 15538 15598
+ 15582 12774
+ 15582 1
+ 12768 15601
= 15600 15602
* 17 14246
+ 15604 8
+ 15604 1
+ 5 15606
= 15605 15607
all 15608
spec 34 15538 349
spec 15609 12710 15610
spec 15603 15539 15611
+ 15577 15580
+ 15538 15613
+ 15583 15586
+ 15582 15615
= 15616 15601
= 15615 1
+ 12710 14177
+ 15538 15619
spec 15603 14177 15611
+ 14176 15580
+ 15538 15622
+ 14224 15586
+ 15582 15624
= 15625 15601
+ 14224 12774
+ 12768 14271
= 15627 15628
spec 14280 12710 14281
spec 15629 8053 15630
refl 15623
law 15632
subst 15626 15622 15619 15631 15633
+ 15583 1
+ 15582 14271
= 15635 15636
+ 15604 5
+ 15638 1
= 15639 15605
all 15640
spec 23 15538 349
spec 15641 14176 15642
spec 15637 15580 15643
subst 15618 15623 15620 15634 15644
subst 15618 15620 15598 15621 15645
refl 15614
law 15647
subst 15617 15613 15598 15646 15648
+ 15584 1
+ 15582 15635
= 15650 15651
spec 15641 15577 15642
spec 15652 15580 15653
subst 15597 15614 15599 15649 15654
subst 15597 15599 15589 15612 15655
refl 15593
law 15657
subst 15596 15592 15589 15656 15658
+ 15585 1
+ 6299 15650
= 15660 15661
spec 6400 15578 6401
spec 15662 15580 15663
subst 15588 15593 15590 15659 15664
subst 15588 15590 15542 15591 15665
+ 15579 15562
+ 15585 15573
= 15668 15660
= 15573 1
+ 8053 12710
spec 8207 12710 8208
+ 8053 15561
+ 8108 15572
= 15674 8205
= 15572 1
* 10914 9556
* 10973 9527
= 15678 11211
refl 15677
law 15680
subst 15679 9556 6417 9682 15681
= 15572 9686
refl 15561
law 15684
subst 15683 10727 10914 11324 15685
subst 15676 15677 12865 15682 15686
subst 15676 12865 12710 12976 15687
refl 15673
law 15689
subst 15675 15561 12710 15688 15690
+ 1 15572
= 15573 15692
= 15571 1
= 15571 9718
refl 15560
law 15696
subst 15695 10732 250 11378 15697
subst 15694 9699 8257 9717 15698
subst 15694 8257 8053 8345 15699
refl 15562
law 15701
subst 15693 15560 8053 15700 15702
subst 15670 15673 15671 15691 15703
subst 15670 15671 15580 15672 15704
refl 15667
law 15706
subst 15669 15562 15580 15705 15707
+ 1 15573
= 15574 15709
= 15570 1
+ 15538 15538
+ 6232 14176
+ 15712 15713
+ 15582 15582
+ 6299 14224
+ 15715 15716
= 15717 1
+ 6232 15577
+ 15538 15719
+ 15582 6313
+ 6299 15601
= 15721 15722
spec 15609 6232 15610
spec 15723 15577 15724
+ 15538 15713
+ 15538 15726
+ 15582 15716
+ 15582 15728
= 15729 15601
spec 15723 14176 15724
refl 15727
law 15732
subst 15730 15726 15719 15731 15733
+ 15715 1
+ 15582 15601
= 15735 15736
spec 15641 15538 15642
spec 15737 15713 15738
subst 15718 15727 15720 15734 15739
subst 15718 15720 15579 15725 15740
+ 15712 15558
+ 15715 15569
= 15743 15735
= 15569 1
+ 15713 0
add0 15713
law 15747
+ 15713 15557
+ 15716 15568
+ 15716 1
= 15750 15751
= 15568 1
* 1 14487
+ 15754 15754
* 0 15755
spec 49 15755 349
= 15568 48
= 15529 1
+ 15754 15555
* 5 14495
+ 15761 15528
+ 15761 1
= 15762 15763
= 15528 1
* 1797 6824
* 1796 6826
= 15767 1
* 17 13250
* 128 13252
= 15770 1
* 748 1819
spec 9988 1819 9989
* 70 1819
* 296 2081
= 15775 11575
refl 15774
law 15777
subst 15776 70 748 2445 15778
= 1 15775
spec 3655 1819 9998
subst 15780 15774 15769 15781 15778
subst 15771 15774 15772 15779 15782
subst 15771 15772 15754 15773 15783
* 17 13268
* 128 13270
= 15786 293
refl 15785
law 15788
subst 15787 13268 13250 13286 15789
spec 14725 6824 14726
subst 15768 15785 15769 15790 15791
subst 15768 15769 15754 15784 15792
* 1797 15550
* 1796 15523
= 15795 14723
= 15523 1
+ 6824 14089
+ 6826 14124
= 15799 6889
refl 15798
law 15801
subst 15800 14089 0 14402 15802
= 15523 14406
refl 15550
law 15805
subst 15804 6254 6824 6911 15806
subst 15797 15798 6884 15803 15807
subst 15797 6884 6824 6886 15808
refl 15794
law 15810
subst 15796 15550 6824 15809 15811
* 1 15523
= 15528 15813
= 15521 1
+ 0 14086
+ 0 14121
= 15817 2
refl 15816
law 15819
subst 15818 14086 1797 14436 15820
= 15521 14440
refl 15548
law 15823
subst 15822 6251 0 6938 15824
subst 15815 15816 14423 15821 15825
subst 15815 14423 1797 14424 15826
refl 15555
law 15828
subst 15814 15548 1797 15827 15829
subst 15765 15794 15766 15812 15830
subst 15765 15766 15754 15793 15831
refl 15760
law 15833
subst 15764 15555 15754 15832 15834
+ 1 15528
= 15529 15836
= 15527 1
* 6824 1797
* 6826 1796
= 15840 1
* 1 14809
* 5 14811
= 15843 59
refl 15842
law 15845
subst 15844 14809 14487 14834 15846
spec 6966 1797 6967
subst 15841 15842 15754 15847 15848
* 6824 15548
* 6826 15521
= 15851 6964
refl 15850
law 15853
subst 15852 15548 1797 15827 15854
* 1 15521
= 15527 15856
refl 15554
law 15858
subst 15857 15550 6824 15809 15859
subst 15838 15850 15839 15855 15860
subst 15838 15839 15754 15849 15861
refl 15556
law 15863
subst 15837 15554 15754 15862 15864
subst 15759 15760 15755 15835 15865
refl 15557
law 15867
subst 15758 15556 15755 15866 15868
subst 15753 15756 0 15757 15869
refl 15749
law 15871
subst 15752 15557 0 15870 15872
+ 1 15568
= 15569 15874
= 15567 1
+ 6998 14490
* 168 15877
+ 7002 4469
* 356 15879
= 15880 1
+ 7006 14522
+ 7008 14524
= 15883 1
+ 6232 14522
+ 6299 14524
= 15886 6313
refl 15885
law 15888
subst 15887 14522 14176 14574 15889
= 15883 14578
refl 15882
law 15892
subst 15891 7006 6232 7062 15893
subst 15884 15885 15713 15890 15894
spec 7070 14490 7071
subst 15881 15882 15713 15895 15896
= 15567 861
= 15525 1
+ 14490 6998
+ 4469 1
+ 1 4469
= 15901 15902
spec 15 14490 349
spec 15903 6998 15904
+ 14490 15551
+ 4469 15524
= 15907 15901
= 15524 1
* 6824 15550
* 6826 15523
= 15911 6964
refl 15910
law 15913
subst 15912 15550 6824 15809 15914
= 15524 15813
refl 15551
law 15917
subst 15916 15550 6824 15809 15918
subst 15909 15910 7086 15915 15919
subst 15909 7086 6998 7116 15920
refl 15906
law 15922
subst 15908 15551 6998 15921 15923
+ 1 15524
= 15525 15925
= 15522 1
* 1797 15548
* 1796 15521
= 15929 14723
refl 15928
law 15931
subst 15930 15548 1797 15827 15932
= 15522 15856
refl 15549
law 15935
subst 15934 15548 1797 15827 15936
subst 15927 15928 14709 15933 15937
subst 15927 14709 14490 14746 15938
refl 15552
law 15940
subst 15926 15549 14490 15939 15941
subst 15899 15906 15900 15924 15942
subst 15899 15900 15877 15905 15943
refl 15553
law 15945
subst 15898 15552 15877 15944 15946
subst 15876 15878 15713 15897 15947
refl 15558
law 15949
subst 15875 15553 15713 15948 15950
subst 15745 15749 15746 15873 15951
subst 15745 15746 15713 15748 15952
refl 15742
law 15954
subst 15744 15558 15713 15953 15955
+ 1 15569
= 15570 15957
= 15566 1
+ 15538 15546
+ 15582 15565
= 15961 15601
= 15565 1
* 13408 2067
* 13414 8262
= 15965 1
* 1 15356
* 5 15358
= 15968 59
refl 15967
law 15970
subst 15969 15356 14173 15386 15971
spec 13919 2067 13920
subst 15966 15967 15538 15972 15973
* 13408 15543
* 13414 15518
= 15976 13917
= 15518 1
+ 2067 12720
+ 8262 12688
= 15980 8869
refl 15979
law 15982
subst 15981 12720 0 13472 15983
= 15518 13476
refl 15543
law 15986
subst 15985 7945 2067 8890 15987
subst 15978 15979 8864 15984 15988
subst 15978 8864 2067 8866 15989
refl 15975
law 15991
subst 15977 15543 2067 15990 15992
* 1 15518
= 15565 15994
= 15516 1
+ 0 13408
spec 3 13408 349
+ 0 12724
+ 0 12683
= 16000 2
refl 15999
law 16002
subst 16001 12724 13408 13546 16003
= 15516 13550
refl 15544
law 16006
subst 16005 7942 0 8917 16007
subst 15996 15999 15997 16004 16008
subst 15996 15997 13408 15998 16009
refl 15546
law 16011
subst 15995 15544 13408 16010 16012
subst 15963 15975 15964 15993 16013
subst 15963 15964 15538 15974 16014
refl 15960
law 16016
subst 15962 15546 15538 16015 16017
+ 1 15565
= 15566 16019
= 15564 1
* 2067 13408
* 8262 13414
= 16023 1
* 17 13834
* 128 13836
= 16026 1
* 748 10911
spec 9988 10911 9989
* 70 10911
* 296 10969
= 16031 11819
refl 16030
law 16033
subst 16032 70 748 2445 16034
= 1 16031
spec 3655 10911 9998
subst 16036 16030 16025 16037 16034
subst 16027 16030 16028 16035 16038
subst 16027 16028 15538 16029 16039
* 17 13852
* 128 13854
= 16042 293
refl 16041
law 16044
subst 16043 13852 13834 13877 16045
spec 8275 13408 8278
subst 16024 16041 16025 16046 16047
subst 16024 16025 15538 16040 16048
* 2067 15544
* 8262 15516
= 16051 8273
refl 16050
law 16053
subst 16052 15544 13408 16010 16054
* 1 15516
= 15564 16056
refl 15545
law 16058
subst 16057 15543 2067 15990 16059
subst 16021 16050 16022 16055 16060
subst 16021 16022 15538 16049 16061
refl 15547
law 16063
subst 16020 15545 15538 16062 16064
subst 15959 15960 15712 16018 16065
refl 15559
law 16067
subst 15958 15547 15712 16066 16068
subst 15711 15742 15714 15956 16069
subst 15711 15714 15579 15741 16070
refl 15563
law 16072
subst 15710 15559 15579 16071 16073
subst 15576 15667 15581 15708 16074
subst 15576 15581 15542 15666 16075
subst 15575 15563 15542 16076 16073
+ 15538 8053
+ 15538 16078
+ 12710 16079
+ 16080 15713
+ 15582 8108
+ 15582 16082
+ 12768 16083
+ 16084 15716
= 16085 1
+ 16079 15713
+ 12710 16087
+ 16083 15716
+ 12768 16089
= 16090 12774
= 16089 1
+ 6232 15539
+ 15538 16093
spec 15723 15539 15724
+ 16078 15713
+ 15538 16096
+ 16082 15716
+ 15582 16098
= 16099 15601
= 16098 1
+ 6232 14177
+ 15538 16102
spec 15723 14177 15724
+ 8053 15713
+ 15538 16105
+ 8108 15716
+ 15582 16107
= 16108 15601
= 16107 1
+ 6232 15020
+ 6299 15022
= 16112 6313
refl 16111
law 16114
subst 16113 15020 14177 15025 16115
spec 10278 14176 10279
subst 16110 16111 16102 16116 16117
refl 16106
law 16119
subst 16109 16105 16102 16118 16120
+ 16082 1
+ 15582 8205
= 16122 16123
spec 15641 8053 15642
spec 16124 15713 16125
subst 16101 16106 16103 16121 16126
subst 16101 16103 16093 16104 16127
refl 16097
law 16129
subst 16100 16096 16093 16128 16130
+ 16083 1
+ 15582 16122
= 16132 16133
spec 15641 16078 15642
spec 16134 15713 16135
subst 16092 16097 16094 16131 16136
subst 16092 16094 15541 16095 16137
refl 16088
law 16139
subst 16091 16087 15541 16138 16140
+ 16084 1
+ 12768 16132
= 16142 16143
spec 13678 16079 13679
spec 16144 15713 16145
subst 16086 16088 15542 16141 16146
* 10727 9554
* 10732 9556
+ 16148 16149
+ 16080 16150
+ 16084 15535
= 16152 16142
= 15535 1
+ 14176 6232
spec 15069 6232 15070
+ 14176 16149
+ 14224 15534
= 16158 14271
= 15534 1
= 15534 9686
refl 16149
law 16162
subst 16161 10732 250 11378 16163
subst 16160 10324 7512 10329 16164
subst 16160 7512 6232 7606 16165
refl 16157
law 16167
subst 16159 16149 6232 16166 16168
+ 1 15534
= 15535 16170
= 15533 1
* 10914 9554
* 10973 9525
= 16174 11211
refl 16173
law 16176
subst 16175 9554 239 9714 16177
= 15533 9718
refl 16148
law 16180
subst 16179 10727 10914 11324 16181
subst 16172 16173 15088 16178 16182
subst 16172 15088 14176 15194 16183
refl 16150
law 16185
subst 16171 16148 14176 16184 16186
subst 16154 16157 16155 16169 16187
subst 16154 16155 15713 16156 16188
refl 16151
law 16190
subst 16153 16150 15713 16189 16191
+ 1 15535
= 15536 16193
* 15544 15544
* 15543 15543
+ 16195 16196
* 0 15552
* 168 15556
+ 16198 16199
+ 16197 16200
= 15532 1
+ 15580 15712
+ 15586 15715
= 16204 1
+ 8053 15712
+ 12710 16206
+ 8108 15715
+ 12768 16208
= 16209 12774
= 16208 1
+ 8053 15538
+ 15538 16212
+ 8108 15582
+ 15582 16214
= 16215 15601
spec 8207 15538 8208
refl 16213
law 16218
subst 16216 16212 16078 16217 16219
+ 8108 15601
= 16221 16123
spec 9041 15538 9042
spec 16222 15538 16223
subst 16211 16213 16079 16220 16224
refl 16207
law 16226
subst 16210 16206 16079 16225 16227
+ 15586 1
+ 12768 8205
= 16229 16230
spec 13678 8053 13679
spec 16231 15712 16232
subst 16205 16207 16080 16228 16233
+ 15580 16200
+ 15586 15531
= 16236 16229
= 15531 1
+ 0 15712
spec 3 15712 349
+ 0 16199
+ 0 15530
= 16242 2
= 15530 1
* 168 15755
+ 15761 15761
* 356 16246
= 16247 1
* 168 15754
+ 16249 16249
* 356 15761
+ 16251 16251
= 16252 1
+ 15538 16249
+ 15582 16251
= 16255 15601
= 16251 1
* 1 14581
* 5 14583
= 16259 59
refl 16258
law 16261
subst 16260 14581 14173 14606 16262
* 6416 14487
spec 6541 14487 6542
* 795 14487
* 856 14495
= 16267 14614
refl 16266
law 16269
subst 16268 795 6416 6547 16270
= 1 16267
spec 6554 14487 6555
subst 16272 16266 16249 16273 16270
subst 16257 16266 16264 16271 16274
subst 16257 16264 16258 16265 16275
subst 16257 16258 15538 16263 16276
refl 16254
law 16278
subst 16256 16249 15538 16277 16279
+ 1 16251
= 16252 16281
refl 16250
law 16283
subst 16282 16249 15538 16277 16284
subst 16253 16254 15712 16280 16285
* 356 15763
+ 16251 861
= 16287 16288
spec 4657 15754 4658
spec 16289 15754 16290
subst 16248 16250 15712 16286 16291
= 15530 861
refl 16199
law 16294
subst 16293 15556 15755 15866 16295
subst 16244 16245 15712 16292 16296
refl 16241
law 16298
subst 16243 16199 15712 16297 16299
+ 1 15530
= 15531 16301
= 15526 1
* 0 15877
spec 49 15877 349
= 15526 48
refl 16198
law 16307
subst 16306 15552 15877 15944 16308
subst 16303 16304 0 16305 16309
refl 16200
law 16311
subst 16302 16198 0 16310 16312
subst 16238 16241 16239 16300 16313
subst 16238 16239 15712 16240 16314
refl 16235
law 16316
subst 16237 16200 15712 16315 16317
+ 1 15531
= 15532 16319
= 15520 1
+ 12710 16196
+ 12768 15519
= 16323 12774
= 15519 1
* 2067 15543
* 8262 15518
= 16327 8273
refl 16326
law 16329
subst 16328 15543 2067 15990 16330
= 15519 15994
refl 16196
law 16333
subst 16332 15543 2067 15990 16334
subst 16325 16326 8299 16331 16335
subst 16325 8299 8053 9421 16336
refl 16322
law 16338
subst 16324 16196 8053 16337 16339
+ 1 15519
= 15520 16341
= 15517 1
* 13408 15544
* 13414 15516
= 16345 13917
refl 16344
law 16347
subst 16346 15544 13408 16010 16348
= 15517 16056
refl 16195
law 16351
subst 16350 15544 13408 16010 16352
subst 16343 16344 13900 16349 16353
subst 16343 13900 12710 13971 16354
refl 16197
law 16356
subst 16342 16195 12710 16355 16357
subst 16321 16322 15580 16340 16358
refl 16201
law 16360
subst 16320 16197 15580 16359 16361
subst 16202 16235 16203 16318 16362
subst 16202 16203 16080 16234 16363
+ 16201 16150
refl 16365
law 16366
subst 16194 16201 16080 16364 16367
subst 15537 16151 16081 16192 16368
subst 15537 16081 15542 16147 16369
subst 15537 15542 15563 16077 16370
subst 15515 0 5 6186 16371
mp 14115 349 16372
intro 16373
mp 3254 15482 16374
intro 16375
dne 16376
subst 14080 0 128 7941 16377
mp 10747 349 16378
intro 16379
mp 3132 14045 16380
intro 16381
dne 16382
subst 10690 0 145 10694 16383
mp 3063 349 16384
intro 16385
mp 3018 10637 16386
intro 16387
dne 16388
subst 3012 0 173 3016 16389
intro 16390
= 227 0
= 212 0
imp 108 2915
imp 16393 16394
spec 166 173 349
spec 16395 172 16396
= 392 1
= 1 393
spec 4108 173 4109
refl 174
law 16401
subst 16399 174 227 16400 16402
subst 16398 174 0 349 16403
mp 16392 16397 16404
mp 2916 16405 349
mp 2956 16391 16406
mp 2955 349 16407
intro 16408
+ 2046 180
+ 16410 2959
* 16411 16411
+ 364 2442
+ 16413 2964
* 16414 16414
+ 16412 16415
+ 748 203
+ 16417 376
* 16418 16418
+ 195 64
+ 16420 381
* 16421 16421
+ 16419 16422
* 0 16423
* 16421 16418
* 16418 16421
+ 16425 16426
* 356 16427
+ 16424 16428
+ 16416 16429
+ 212 6824
+ 16431 2985
* 16432 2989
+ 242 250
+ 16434 2993
* 16435 2997
+ 16433 16436
+ 16430 16437
* 16414 16411
* 16411 16414
+ 16439 16440
* 356 16423
* 0 16427
+ 16442 16443
+ 16441 16444
* 16435 2989
* 16432 2997
+ 16446 16447
+ 16445 16448
= 16438 16449
= 1 169
refl 172
law 16452
subst 16451 172 0 349 16453
+ 3023 181
+ 16455 2918
* 16456 16456
+ 194 3019
+ 16458 2922
* 16459 16459
+ 16457 16460
+ 1466 204
+ 16462 208
* 16463 16463
+ 211 48
+ 16465 216
* 16466 16466
+ 16464 16467
* 0 16468
* 16466 16463
* 16463 16466
+ 16470 16471
* 168 16472
+ 16469 16473
+ 16461 16474
+ 3221 3220
+ 16476 2930
* 16477 2934
+ 1348 251
+ 16479 2937
* 16480 2941
+ 16478 16481
+ 16475 16482
* 16459 16456
* 16456 16459
+ 16484 16485
* 168 16468
* 0 16472
+ 16487 16488
+ 16486 16489
* 16480 2934
* 16477 2941
+ 16491 16492
+ 16490 16493
= 16483 16494
+ 3073 180
+ 16496 3070
* 16497 16497
+ 364 3023
+ 16499 3077
* 16500 16500
+ 16498 16501
+ 3019 203
+ 16503 3082
* 16504 16504
+ 195 1466
+ 16506 3086
* 16507 16507
+ 16505 16508
* 0 16509
* 16507 16504
* 16504 16507
+ 16511 16512
* 356 16513
+ 16510 16514
+ 16502 16515
+ 3043 3042
+ 16517 3104
* 16518 2989
+ 1348 250
+ 16520 3110
* 16521 2997
+ 16519 16522
+ 16516 16523
* 16500 16497
* 16497 16500
+ 16525 16526
* 356 16509
* 0 16513
+ 16528 16529
+ 16527 16530
* 16521 2989
* 16518 2997
+ 16532 16533
+ 16531 16534
= 16524 16535
+ 16455 3137
* 16537 16537
+ 16458 3142
* 16539 16539
+ 16538 16540
+ 16462 3146
* 16542 16542
+ 16465 3149
* 16544 16544
+ 16543 16545
* 0 16546
* 16544 16542
* 16542 16544
+ 16548 16549
* 168 16550
+ 16547 16551
+ 16541 16552
+ 16476 3166
* 16554 2934
+ 16479 3171
* 16556 2941
+ 16555 16557
+ 16553 16558
* 16539 16537
* 16537 16539
+ 16560 16561
* 168 16546
* 0 16550
+ 16563 16564
+ 16562 16565
* 16556 2934
* 16554 2941
+ 16567 16568
+ 16566 16569
= 16559 16570
+ 3073 212
+ 16572 3194
* 16573 16573
+ 364 48
+ 16575 3200
* 16576 16576
+ 16574 16577
+ 16503 3204
* 16579 16579
+ 16506 3207
* 16581 16581
+ 16580 16582
* 0 16583
* 16581 16579
* 16579 16581
+ 16585 16586
* 356 16587
+ 16584 16588
+ 16578 16589
+ 16517 3224
* 16591 3227
+ 16520 3231
* 16593 3234
+ 16592 16594
+ 16590 16595
* 16576 16573
* 16573 16576
+ 16597 16598
* 356 16583
* 0 16587
+ 16600 16601
+ 16599 16602
* 16593 3227
* 16591 3234
+ 16604 16605
+ 16603 16606
= 16596 16607
+ 3023 3221
+ 16609 3137
* 16610 16610
+ 194 1348
+ 16612 3142
* 16613 16613
+ 16611 16614
+ 16462 3262
* 16616 16616
+ 16465 3265
* 16618 16618
+ 16617 16619
* 0 16620
* 16618 16616
* 16616 16618
+ 16622 16623
* 168 16624
+ 16621 16625
+ 16615 16626
* 16554 3277
* 16556 3281
+ 16628 16629
+ 16627 16630
* 16613 16610
* 16610 16613
+ 16632 16633
* 168 16620
* 0 16624
+ 16635 16636
+ 16634 16637
* 16556 3277
* 16554 3281
+ 16639 16640
+ 16638 16641
= 16631 16642
+ 3073 3043
+ 16644 3302
* 16645 16645
+ 364 1348
+ 16647 3308
* 16648 16648
+ 16646 16649
+ 3019 212
+ 16651 3313
* 16652 16652
+ 195 48
+ 16654 3317
* 16655 16655
+ 16653 16656
* 0 16657
* 16655 16652
* 16652 16655
+ 16659 16660
* 356 16661
+ 16658 16662
+ 16650 16663
* 16591 3331
* 16593 3337
+ 16665 16666
+ 16664 16667
* 16648 16645
* 16645 16648
+ 16669 16670
* 356 16657
* 0 16661
+ 16672 16673
+ 16671 16674
* 16593 3331
* 16591 3337
+ 16676 16677
+ 16675 16678
= 16668 16679
+ 16644 3361
* 16681 16681
+ 16647 3366
* 16683 16683
+ 16682 16684
+ 3019 3043
+ 16686 3313
* 16687 16687
+ 195 1348
+ 16689 3317
* 16690 16690
+ 16688 16691
* 0 16692
* 16690 16687
* 16687 16690
+ 16694 16695
* 356 16696
+ 16693 16697
+ 16685 16698
* 16591 3390
* 16593 3395
+ 16700 16701
+ 16699 16702
= 16703 1
* 173 2098
* 5 16705
* 5 16706
* 145 2098
* 128 16708
* 5 16709
+ 3413 8627
+ 16710 16711
+ 16710 16712
+ 16707 16713
+ 3403 16714
+ 16612 3425
+ 16609 3429
* 16716 16717
* 16717 16716
+ 16718 16719
+ 1466 3221
+ 16721 3262
* 16722 16722
+ 211 1348
+ 16724 3265
* 16725 16725
+ 16723 16726
* 168 16727
* 16725 16722
* 16722 16725
+ 16729 16730
* 0 16731
+ 16728 16732
+ 16720 16733
* 16556 3454
* 16554 3459
+ 16735 16736
+ 16734 16737
* 16683 16681
* 16681 16683
+ 16739 16740
* 356 16692
* 0 16696
+ 16742 16743
+ 16741 16744
* 16593 3390
* 16591 3395
+ 16746 16747
+ 16745 16748
= 1 16749
= 16749 1
+ 16710 3413
+ 16710 16752
+ 16707 16753
+ 3403 8627
+ 16754 16755
* 172 356
* 172 16757
* 17 16758
* 17 16759
* 173 16757
* 147 16761
* 17 16762
+ 16763 3490
+ 16763 16764
+ 16760 16765
* 147 250
* 147 16767
+ 3497 16768
+ 16766 16769
= 16770 1
+ 3403 16713
+ 16707 16772
+ 16760 3505
+ 16760 1
+ 3497 16775
= 16774 16776
* 169 449
* 169 16778
* 128 16779
* 128 16780
+ 16781 8
+ 16781 1
+ 5 16783
= 16782 16784
all 16785
spec 34 16707 349
spec 16786 3403 16787
spec 16777 16713 16788
+ 16753 16755
+ 16707 16790
+ 16765 16769
+ 16760 16792
= 16793 16775
= 16792 1
+ 3403 16712
+ 16710 16796
+ 16763 3505
+ 16763 1
+ 3497 16799
= 16798 16800
* 172 16778
* 145 16802
* 128 16803
+ 16804 8
+ 16804 1
+ 5 16806
= 16805 16807
all 16808
spec 34 16710 349
spec 16809 3403 16810
spec 16801 16712 16811
+ 16752 16755
+ 16710 16813
+ 16764 16769
+ 16763 16815
= 16816 16799
= 16815 1
+ 3403 16711
+ 16710 16819
spec 16801 16711 16811
+ 3413 16755
+ 16710 16822
+ 3490 16769
+ 16763 16824
= 16825 16799
spec 3562 8627 3573
refl 16823
law 16828
subst 16826 16822 16819 16827 16829
+ 16764 1
+ 16763 3560
= 16831 16832
+ 16804 5
+ 16834 1
= 16835 16805
all 16836
spec 23 16710 349
spec 16837 3413 16838
spec 16833 16755 16839
subst 16818 16823 16820 16830 16840
subst 16818 16820 16796 16821 16841
refl 16814
law 16843
subst 16817 16813 16796 16842 16844
+ 16765 1
+ 16763 16831
= 16846 16847
spec 16837 16752 16838
spec 16848 16755 16849
subst 16795 16814 16797 16845 16850
subst 16795 16797 16772 16812 16851
refl 16791
law 16853
subst 16794 16790 16772 16852 16854
+ 16766 1
+ 16760 16846
= 16856 16857
+ 16781 5
+ 16859 1
= 16860 16782
all 16861
spec 23 16707 349
spec 16862 16753 16863
spec 16858 16755 16864
subst 16771 16791 16773 16855 16865
subst 16771 16773 16715 16789 16866
+ 16754 16737
+ 16766 16748
= 16869 16856
= 16748 1
+ 8627 3403
+ 16768 1
+ 1 16768
= 16873 16874
spec 15 8627 349
spec 16875 3403 16876
+ 8627 16736
+ 16768 16747
= 16879 16873
= 16747 1
= 16747 3949
= 16591 1
= 16591 4045
= 16517 1
+ 0 3220
+ 0 3042
= 16887 2
spec 49 173 349
refl 16886
law 16890
subst 16888 3220 0 16889 16891
+ 1 3042
= 16517 16893
mul0 173
law 16895
refl 16476
law 16897
subst 16894 3221 0 16896 16898
subst 16885 16886 1597 16892 16899
subst 16885 1597 0 1599 16900
refl 16554
law 16902
subst 16884 16476 0 16901 16903
subst 16883 3954 3952 4044 16904
subst 16883 3952 3411 3953 16905
refl 16736
law 16907
subst 16882 16554 3411 16906 16908
subst 16881 3830 3631 3948 16909
subst 16881 3631 3403 3829 16910
refl 16878
law 16912
subst 16880 16736 3403 16911 16913
+ 1 16747
= 16748 16915
= 16746 1
* 251 238
* 250 230
= 16919 1
* 128 1807
* 173 16921
* 147 1819
* 172 16923
= 16924 1
* 172 1819
* 147 16926
= 16927 184
= 16926 1
* 1807 173
* 147 212
= 10021 16931
spec 4101 173 4102
spec 16932 173 16933
* 364 172
= 16935 6824
= 212 6824
spec 66 173 349
spec 16937 128 16938
refl 8724
law 16940
subst 16936 194 1807 16939 16941
= 1 16935
* 364 1
* 172 184
= 16944 16945
all 7106
spec 86 173 349
spec 16947 128 16948
spec 16946 173 16949
subst 16943 8724 8717 16950 16941
subst 16929 8724 16930 16942 16951
subst 16929 16930 8626 16934 16952
refl 8718
law 16954
subst 16928 8717 8626 16953 16955
spec 16932 1807 16933
* 194 1807
* 364 1819
= 16959 13250
refl 16958
law 16961
subst 16960 194 1807 16939 16962
= 1 16959
spec 16946 1807 16949
subst 16964 16958 16922 16965 16962
subst 16925 16958 8713 16963 16966
subst 16925 8713 8718 16957 16967
subst 16925 8718 8627 16956 16968
* 173 238
* 173 16970
* 172 230
* 172 16972
= 16973 212
= 16972 1
* 128 194
* 147 364
= 16977 184
refl 16976
law 16979
subst 16978 194 1807 16939 16980
* 1807 128
spec 16932 128 16933
* 194 128
* 364 147
= 16985 2046
refl 16984
law 16987
subst 16986 194 1807 16939 16988
= 1 16985
spec 16946 128 16949
subst 16990 16984 16970 16991 16988
subst 16975 16984 16982 16989 16992
subst 16975 16982 16976 16983 16993
subst 16975 16976 16921 16981 16994
refl 16971
law 16996
subst 16974 16970 16921 16995 16997
* 250 1
* 172 212
= 16999 17000
spec 16947 173 16948
spec 17001 238 17002
subst 16920 16971 16922 16998 17003
subst 16920 16922 8627 16969 17004
* 251 3454
* 250 3390
= 17007 16999
refl 17006
law 17009
subst 17008 3454 238 4239 17010
= 16746 4243
= 16593 1
+ 251 0
add0 251
law 17015
+ 251 3171
+ 250 3231
+ 250 1
= 17018 17019
refl 17017
law 17021
subst 17020 3171 0 4280 17022
= 16593 4284
= 16520 1
+ 0 251
spec 3 251 349
+ 1 250
= 16520 17028
refl 16479
law 17030
subst 17029 1348 0 1630 17031
subst 17025 17026 251 17027 17032
refl 16556
law 17034
subst 17024 16479 251 17033 17035
subst 17013 17017 17014 17023 17036
subst 17013 17014 251 17016 17037
refl 16735
law 17039
subst 17012 16556 251 17038 17040
subst 16917 17006 16918 17011 17041
subst 16917 16918 8627 17005 17042
refl 16737
law 17044
subst 16916 16735 8627 17043 17045
subst 16871 16878 16872 16914 17046
subst 16871 16872 16755 16877 17047
refl 16868
law 17049
subst 16870 16737 16755 17048 17050
+ 1 16748
= 16749 17052
= 16745 1
+ 16710 16710
+ 16707 3413
+ 17055 17056
+ 16763 16763
+ 16760 3490
+ 17058 17059
= 17060 1
+ 16707 16752
+ 16710 17062
+ 16763 16775
+ 16760 16799
= 17064 17065
spec 16809 16707 16810
spec 17066 16752 17067
+ 16710 17056
+ 16710 17069
+ 16763 17059
+ 16763 17071
= 17072 16799
spec 17066 3413 17067
refl 17070
law 17075
subst 17073 17069 17062 17074 17076
+ 17058 1
+ 16763 16799
= 17078 17079
spec 16837 16710 16838
spec 17080 17056 17081
subst 17061 17070 17063 17077 17082
subst 17061 17063 16754 17068 17083
+ 17055 16733
+ 17058 16744
= 17086 17078
= 16744 1
+ 17056 0
add0 17056
law 17090
+ 17056 16732
+ 17059 16743
+ 17059 1
= 17093 17094
= 16743 1
* 128 397
* 5 17097
+ 17098 17098
* 0 17099
spec 49 17099 349
= 16743 48
= 16696 1
+ 17098 16730
* 147 227
* 17 17105
+ 17106 16695
+ 17106 1
= 17107 17108
= 16695 1
* 1796 2056
* 1810 2067
= 17112 1
* 5 397
* 128 17114
* 17 227
* 147 17116
= 17117 1
* 2381 397
spec 4881 397 4882
* 296 397
* 207 227
* 1 227
= 17122 17123
refl 17121
law 17125
subst 17124 296 2381 2453 17126
= 1 17122
spec 4893 397 4894
subst 17128 17121 17115 17129 17126
subst 17118 17121 17119 17127 17130
subst 17118 17119 17098 17120 17131
* 145 2056
* 128 17133
* 173 2067
* 147 17135
= 17136 184
= 17135 1
* 2045 173
spec 3652 173 3658
* 183 173
* 181 172
= 17142 6824
refl 17141
law 17144
subst 17143 183 2045 2255 17145
= 1 17142
spec 3670 173 3676
subst 17147 17141 17133 17148 17145
subst 17138 17141 17139 17146 17149
subst 17138 17139 17114 17140 17150
refl 17134
law 17152
subst 17137 17133 17114 17151 17153
spec 4844 2056 4845
subst 17113 17134 17115 17154 17155
subst 17113 17115 17098 17132 17156
* 1796 16725
* 1810 16690
= 17159 4842
= 16690 1
+ 2056 0
add0 2056
law 17163
+ 2056 3265
+ 2067 3317
= 17166 2201
refl 17165
law 17168
subst 17167 3265 0 4353 17169
= 16690 4357
= 16689 1
+ 2056 1348
+ 2067 1348
= 17174 2201
refl 17173
law 17176
subst 17175 1348 0 1630 17177
= 16689 1634
spec 16937 5 16938
refl 16724
law 17181
subst 17179 211 2056 17180 17182
subst 17172 17173 17162 17178 17183
subst 17172 17162 2056 17164 17184
refl 16725
law 17186
subst 17171 16724 2056 17185 17187
subst 17161 17165 17162 17170 17188
subst 17161 17162 2056 17164 17189
refl 17158
law 17191
subst 17160 16725 2056 17190 17192
* 1 16690
= 16695 17194
= 16687 1
= 16687 4400
= 16686 1
= 4048 2
refl 3969
law 17200
subst 17199 3221 0 16896 17201
+ 1 3043
= 16686 17203
refl 16721
law 17205
subst 17204 1466 0 3860 17206
subst 17198 3969 1597 17202 17207
subst 17198 1597 0 1599 17208
refl 16722
law 17210
subst 17197 16721 0 17209 17211
subst 17196 6925 6923 6930 17212
subst 17196 6923 1796 6924 17213
refl 16730
law 17215
subst 17195 16722 1796 17214 17216
subst 17110 17158 17111 17193 17217
subst 17110 17111 17098 17157 17218
refl 17104
law 17220
subst 17109 16730 17098 17219 17221
+ 1 16695
= 16696 17223
= 16694 1
* 2056 1796
* 2067 1810
= 17227 1
* 173 1796
* 5 17229
* 172 1810
* 17 17231
= 17232 70
= 17231 1
* 128 398
* 147 174
= 17236 184
spec 16937 145 16938
refl 17235
law 17239
subst 17237 398 397 17238 17240
* 1807 145
spec 16932 145 16933
* 194 145
* 364 173
= 17245 1952
refl 17244
law 17247
subst 17246 194 1807 16939 17248
= 1 17245
spec 16946 145 16949
subst 17250 17244 17229 17251 17248
subst 17234 17244 17242 17249 17252
subst 17234 17242 17235 17243 17253
subst 17234 17235 17097 17241 17254
refl 17230
law 17256
subst 17233 17229 17097 17255 17257
* 2067 1
* 17 212
= 17259 17260
spec 3656 173 3657
spec 17261 1796 17262
subst 17228 17230 17098 17258 17263
* 2056 16722
* 2067 16687
= 17266 17259
refl 17265
law 17268
subst 17267 16722 1796 17214 17269
* 1 16687
= 16694 17271
refl 16729
law 17273
subst 17272 16725 2056 17190 17274
subst 17225 17265 17226 17270 17275
subst 17225 17226 17098 17264 17276
refl 16731
law 17278
subst 17224 16729 17098 17277 17279
subst 17103 17104 17099 17222 17280
refl 16732
law 17282
subst 17102 16731 17099 17281 17283
subst 17096 17100 0 17101 17284
refl 17092
law 17286
subst 17095 16732 0 17285 17287
+ 1 16743
= 16744 17289
= 16742 1
* 5 251
* 5 17292
+ 17293 4469
* 168 17294
+ 8053 4479
* 356 17296
= 17297 1
* 168 17293
+ 17299 4507
* 356 8053
+ 17301 4509
= 17302 1
+ 16707 4507
+ 16760 4509
= 17305 16775
refl 17304
law 17307
subst 17306 4507 3413 4570 17308
= 17302 4574
= 17301 1
* 168 17292
* 5 17312
* 356 8052
* 17 17314
= 17315 70
= 17314 1
* 168 251
* 5 17318
* 356 250
* 17 17320
= 17321 70
= 17320 1
* 173 536
* 172 615
= 17325 212
spec 3772 173 3773
refl 17324
law 17328
subst 17326 536 2098 17327 17329
* 2098 173
* 16757 1
* 172 861
= 17332 17333
spec 16947 168 16948
spec 17334 173 17335
* 536 173
* 615 172
= 17338 6824
refl 17337
law 17340
subst 17339 536 2098 17327 17341
= 1 17338
* 615 1
* 356 212
= 17344 17345
spec 3785 173 3786
spec 17346 173 17347
subst 17343 17337 17318 17348 17341
subst 17323 17337 17331 17342 17349
subst 17323 17331 17324 17336 17350
subst 17323 17324 16705 17330 17351
refl 17319
law 17353
subst 17322 17318 16705 17352 17354
* 3629 251
spec 3765 251 3766
* 791 251
* 848 250
= 17359 6997
refl 17358
law 17361
subst 17360 791 3629 3774 17362
= 1 17359
spec 3781 251 3787
subst 17364 17358 17312 17365 17362
subst 17317 17358 17356 17363 17366
subst 17317 17356 17319 17357 17367
subst 17317 17319 16706 17355 17368
refl 17313
law 17370
subst 17316 17312 16706 17369 17371
* 3629 17292
spec 3765 17292 3766
* 791 17292
* 848 8052
* 1 8052
= 17376 17377
refl 17375
law 17379
subst 17378 791 3629 3774 17380
= 1 17376
spec 3781 17292 3787
subst 17382 17375 17299 17383 17380
subst 17311 17375 17373 17381 17384
subst 17311 17373 17313 17374 17385
subst 17311 17313 16707 17372 17386
refl 17300
law 17388
subst 17310 17299 16707 17387 17389
subst 17303 17304 17056 17309 17390
+ 8053 1
* 356 17392
+ 17301 861
= 17393 17394
spec 4657 17293 4658
spec 17395 4469 17396
subst 17298 17300 17056 17391 17397
= 16742 861
= 16692 1
+ 4469 17293
spec 7079 17293 7080
+ 4469 16726
+ 4479 16691
= 17404 7077
= 16691 1
* 2056 2056
= 8299 1
* 173 2056
* 5 17409
= 8267 70
= 8266 1
* 2056 173
spec 17261 173 17262
* 211 173
= 8280 6824
refl 17415
law 17417
subst 17416 211 2056 17180 17418
= 1 8280
* 195 1
* 172 70
= 17421 17422
spec 16947 5 16948
spec 17423 173 17424
subst 17420 17415 17409 17425 17418
subst 17412 17415 17413 17419 17426
subst 17412 17413 17292 17414 17427
refl 17410
law 17429
subst 17411 17409 17292 17428 17430
spec 17261 2056 17262
subst 17408 17410 17293 17431 17432
* 2056 16725
* 2067 16690
= 17435 17259
refl 17434
law 17437
subst 17436 16725 2056 17190 17438
= 16691 17194
refl 16726
law 17441
subst 17440 16725 2056 17190 17442
subst 17406 17434 17407 17439 17443
subst 17406 17407 17293 17433 17444
refl 17403
law 17446
subst 17405 16726 17293 17445 17447
+ 1 16691
= 16692 17449
= 16688 1
* 1796 16722
* 1810 16687
= 17453 4842
refl 17452
law 17455
subst 17454 16722 1796 17214 17456
= 16688 17271
refl 16723
law 17459
subst 17458 16722 1796 17214 17460
subst 17451 17452 4825 17457 17461
subst 17451 4825 4469 4866 17462
refl 16727
law 17464
subst 17450 16723 4469 17463 17465
subst 17400 17403 17401 17448 17466
subst 17400 17401 17294 17402 17467
refl 16728
law 17469
subst 17399 16727 17294 17468 17470
subst 17291 17295 17056 17398 17471
refl 16733
law 17473
subst 17290 16728 17056 17472 17474
subst 17088 17092 17089 17288 17475
subst 17088 17089 17056 17091 17476
refl 17085
law 17478
subst 17087 16733 17056 17477 17479
+ 1 16744
= 16745 17481
= 16741 1
+ 16710 16719
+ 16763 16740
= 17485 16799
= 16740 1
* 5097 1807
* 5103 1819
= 17489 1
* 3410 1807
* 5 17491
* 3487 1819
* 17 17493
= 17494 70
= 17493 1
* 128 2098
* 145 17497
* 147 16757
* 173 17499
= 17500 1
* 1796 2098
spec 4844 2098 4845
* 206 2098
* 375 16757
* 1 16757
= 17505 17506
refl 17504
law 17508
subst 17507 206 1796 2033 17509
= 1 17505
spec 4856 2098 4857
subst 17511 17504 17498 17512 17509
subst 17501 17504 17502 17510 17513
subst 17501 17502 16709 17503 17514
* 168 1807
* 145 17516
* 356 1819
* 173 17518
= 17519 204
= 17518 1
* 128 536
* 147 615
= 17523 184
refl 17522
law 17525
subst 17524 536 2098 17327 17526
* 4528 173
spec 4532 173 4533
* 464 173
* 545 172
= 17531 6824
refl 17530
law 17533
subst 17532 464 4528 4539 17534
= 1 17531
spec 4546 173 4547
subst 17536 17530 17516 17537 17534
subst 17521 17530 17528 17535 17538
subst 17521 17528 17522 17529 17539
subst 17521 17522 17497 17527 17540
refl 17517
law 17542
subst 17520 17516 17497 17541 17543
spec 3815 1807 3816
subst 17496 17517 17498 17544 17545
subst 17496 17498 16709 17515 17546
refl 17492
law 17548
subst 17495 17491 16709 17547 17549
spec 5979 1807 5980
subst 17490 17492 16710 17550 17551
* 5097 16716
* 5103 16683
= 17554 5977
= 16683 1
+ 1807 0
add0 1807
law 17558
+ 1807 3425
+ 1819 3366
= 17561 1891
refl 17560
law 17563
subst 17562 3425 0 5162 17564
= 16683 5166
= 16647 1
+ 1807 1348
+ 1819 1348
= 17569 1891
refl 17568
law 17571
subst 17570 1348 0 1630 17572
= 16647 1634
refl 16612
law 17575
subst 17574 194 1807 16939 17576
subst 17567 17568 17557 17573 17577
subst 17567 17557 1807 17559 17578
refl 16716
law 17580
subst 17566 16612 1807 17579 17581
subst 17556 17560 17557 17565 17582
subst 17556 17557 1807 17559 17583
refl 17553
law 17585
subst 17555 16716 1807 17584 17586
* 1 16683
= 16740 17588
= 16681 1
= 16681 5251
= 16644 1
= 16644 17203
refl 16609
law 17594
subst 17593 3023 0 3935 17595
subst 17592 3969 1597 17202 17596
subst 17592 1597 0 1599 17597
refl 16717
law 17599
subst 17591 16609 0 17598 17600
subst 17590 8904 8902 8909 17601
subst 17590 8902 5097 8903 17602
refl 16719
law 17604
subst 17589 16717 5097 17603 17605
subst 17487 17553 17488 17587 17606
subst 17487 17488 16710 17552 17607
refl 17484
law 17609
subst 17486 16719 16710 17608 17610
+ 1 16740
= 16741 17612
= 16739 1
* 1807 5097
* 1819 5103
= 17616 1
* 5 16708
* 128 17618
* 17 16761
* 147 17620
= 17621 1
* 2381 16708
spec 4881 16708 4882
* 296 16708
* 207 16761
* 1 16761
= 17626 17627
refl 17625
law 17629
subst 17628 296 2381 2453 17630
= 1 17626
spec 4893 16708 4894
subst 17632 17625 17619 17633 17630
subst 17622 17625 17623 17631 17634
subst 17622 17623 16710 17624 17635
* 173 5097
* 128 17637
* 172 5103
* 147 17639
= 17640 184
= 17639 1
* 173 3410
* 5 17643
* 172 3487
* 17 17645
= 17646 70
= 17645 1
* 397 168
* 227 1
* 173 212
= 17650 17651
spec 3674 173 3675
spec 17652 168 17653
* 398 168
* 174 356
= 17656 3770
refl 17655
law 17658
subst 17657 398 397 17238 17659
= 1 17656
* 174 1
* 172 204
= 17662 17663
spec 16947 145 16948
spec 17664 168 17665
subst 17661 17655 17643 17666 17659
subst 17648 17655 17649 17660 17667
subst 17648 17649 16708 17654 17668
refl 17644
law 17670
subst 17647 17643 16708 17669 17671
* 2056 3410
spec 17261 3410 17262
* 211 3410
* 195 3487
= 17676 5565
refl 17675
law 17678
subst 17677 211 2056 17180 17679
= 1 17676
spec 17423 3410 17424
subst 17681 17675 17637 17682 17679
subst 17642 17675 17673 17680 17683
subst 17642 17673 17644 17674 17684
subst 17642 17644 17618 17672 17685
refl 17638
law 17687
subst 17641 17637 17618 17686 17688
spec 16932 5097 16933
subst 17617 17638 17619 17689 17690
subst 17617 17619 16710 17636 17691
* 1807 16717
* 1819 16681
= 17694 10021
refl 17693
law 17696
subst 17695 16717 5097 17603 17697
* 1 16681
= 16739 17699
refl 16718
law 17701
subst 17700 16716 1807 17584 17702
subst 17614 17693 17615 17698 17703
subst 17614 17615 16710 17692 17704
refl 16720
law 17706
subst 17613 16718 16710 17705 17707
subst 17483 17484 17055 17611 17708
refl 16734
law 17710
subst 17482 16720 17055 17709 17711
subst 17054 17085 17057 17480 17712
subst 17054 17057 16754 17084 17713
refl 16738
law 17715
subst 17053 16734 16754 17714 17716
subst 16751 16868 16756 17051 17717
subst 16751 16756 16715 16867 17718
subst 16750 16738 16715 17719 17716
+ 16710 8627
+ 16710 17721
+ 3403 17722
+ 17723 17056
+ 16763 16768
+ 16763 17725
+ 3497 17726
+ 17727 17059
= 17728 1
+ 17722 17056
+ 3403 17730
+ 17726 17059
+ 3497 17732
= 17733 3505
= 17732 1
+ 16707 16712
+ 16710 17736
spec 17066 16712 17067
+ 17721 17056
+ 16710 17739
+ 17725 17059
+ 16763 17741
= 17742 16799
= 17741 1
+ 16707 16711
+ 16710 17745
spec 17066 16711 17067
+ 8627 17056
+ 16710 17748
+ 16768 17059
+ 16763 17750
= 17751 16799
= 17750 1
+ 8627 3413
+ 16707 17754
+ 16768 3490
+ 16760 17756
= 17757 16775
spec 16875 3413 16876
refl 17755
law 17760
subst 17758 17754 16711 17759 17761
+ 16768 16775
+ 16760 16873
= 17763 17764
* 145 412
* 145 17766
+ 17767 8
+ 17767 1
+ 5 17769
= 17768 17770
all 17771
spec 34 8627 349
spec 17772 16707 17773
spec 17765 3413 17774
subst 17753 17755 17745 17762 17775
refl 17749
law 17777
subst 17752 17748 17745 17776 17778
+ 17725 1
+ 16763 16873
= 17780 17781
spec 16837 8627 16838
spec 17782 17056 17783
subst 17744 17749 17746 17779 17784
subst 17744 17746 17736 17747 17785
refl 17740
law 17787
subst 17743 17739 17736 17786 17788
+ 17726 1
+ 16763 17780
= 17790 17791
spec 16837 17721 16838
spec 17792 17056 17793
subst 17735 17740 17737 17789 17794
subst 17735 17737 16714 17738 17795
refl 17731
law 17797
subst 17734 17730 16714 17796 17798
+ 17727 1
+ 3497 17790
= 17800 17801
spec 5410 17722 5411
spec 17802 17056 17803
subst 17729 17731 16715 17799 17804
* 16554 3454
* 16556 3459
+ 17806 17807
+ 17723 17808
+ 17727 16702
= 17810 17800
= 16702 1
+ 3413 16707
spec 5424 16707 5425
+ 3413 17807
+ 3490 16701
= 17816 3560
= 16701 1
* 251 3630
* 250 3633
= 17820 1
* 5 2098
* 5 17822
* 173 17823
* 17 16757
* 17 17825
* 172 17826
= 17827 1
* 173 17822
* 5 17829
* 172 17825
* 17 17831
= 17832 70
= 17831 1
* 2056 2098
spec 17261 2098 17262
* 211 2098
* 195 16757
= 17838 17506
refl 17837
law 17840
subst 17839 211 2056 17180 17841
= 1 17838
spec 17423 2098 17424
subst 17843 17837 17829 17844 17841
subst 17834 17837 17835 17842 17845
subst 17834 17835 16706 17836 17846
refl 17830
law 17848
subst 17833 17829 16706 17847 17849
* 2056 17822
spec 17261 17822 17262
* 211 17822
* 195 17825
* 1 17825
= 17854 17855
refl 17853
law 17857
subst 17856 211 2056 17180 17858
= 1 17854
spec 17423 17822 17424
subst 17860 17853 17824 17861 17858
subst 17828 17853 17851 17859 17862
subst 17828 17851 17830 17852 17863
subst 17828 17830 16707 17850 17864
* 173 3630
* 173 17866
* 172 3633
* 172 17868
= 17869 212
= 17868 1
* 173 3629
* 5 17872
* 172 3632
* 17 17874
= 17875 70
= 17874 1
* 2056 168
spec 17261 168 17262
* 211 168
* 195 356
= 17881 3770
refl 17880
law 17883
subst 17882 211 2056 17180 17884
= 1 17881
spec 17423 168 17424
subst 17886 17880 17872 17887 17884
subst 17877 17880 17878 17885 17888
subst 17877 17878 17822 17879 17889
refl 17873
law 17891
subst 17876 17872 17822 17890 17892
* 2056 3629
spec 17261 3629 17262
* 211 3629
* 195 3632
= 17897 3799
refl 17896
law 17899
subst 17898 211 2056 17180 17900
= 1 17897
spec 17423 3629 17424
subst 17902 17896 17866 17903 17900
subst 17871 17896 17894 17901 17904
subst 17871 17894 17873 17895 17905
subst 17871 17873 17823 17893 17906
refl 17867
law 17908
subst 17870 17866 17823 17907 17909
spec 17001 3630 17002
subst 17821 17867 17824 17910 17911
subst 17821 17824 16707 17865 17912
* 251 3459
* 250 3395
= 17915 16999
refl 17914
law 17917
subst 17916 3459 3630 3945 17918
= 16701 3949
refl 17807
law 17921
subst 17920 16556 251 17038 17922
subst 17818 17914 17819 17919 17923
subst 17818 17819 16707 17913 17924
refl 17815
law 17926
subst 17817 17807 16707 17925 17927
+ 1 16701
= 16702 17929
= 16700 1
= 16700 4243
refl 17806
law 17933
subst 17932 16554 3411 16906 17934
subst 17931 5679 5545 5684 17935
subst 17931 5545 3413 5678 17936
refl 17808
law 17938
subst 17930 17806 3413 17937 17939
subst 17812 17815 17813 17928 17940
subst 17812 17813 17056 17814 17941
refl 17809
law 17943
subst 17811 17808 17056 17942 17944
+ 1 16702
= 16703 17946
* 16717 16717
* 16716 16716
+ 17948 17949
* 0 16727
* 168 16731
+ 17951 17952
+ 17950 17953
= 16699 1
+ 16755 17055
+ 16769 17058
= 17957 1
+ 8627 17055
+ 3403 17959
+ 16768 17058
+ 3497 17961
= 17962 3505
= 17961 1
+ 8627 16710
+ 16710 17965
+ 16768 16763
+ 16763 17967
= 17968 16799
spec 16875 16710 16876
refl 17966
law 17971
subst 17969 17965 17721 17970 17972
+ 16768 16799
= 17974 17781
spec 17772 16710 17773
spec 17975 16710 17976
subst 17964 17966 17722 17973 17977
refl 17960
law 17979
subst 17963 17959 17722 17978 17980
+ 16769 1
+ 3497 16873
= 17982 17983
spec 5410 8627 5411
spec 17984 17055 17985
subst 17958 17960 17723 17981 17986
+ 16755 17953
+ 16769 16698
= 17989 17982
= 16698 1
+ 0 17055
spec 3 17055 349
+ 0 17952
+ 0 16697
= 17995 2
= 16697 1
* 168 17099
+ 17106 17106
* 356 17999
= 18000 1
* 168 17098
+ 18002 18002
* 356 17106
+ 18004 18004
= 18005 1
+ 16710 18002
+ 16763 18004
= 18008 16799
= 18004 1
* 168 17097
* 5 18011
* 356 17105
* 17 18013
= 18014 70
= 18013 1
* 168 397
* 128 18017
* 356 227
* 147 18019
= 18020 184
= 18019 1
* 145 536
* 173 615
= 18024 204
refl 18023
law 18026
subst 18025 536 2098 17327 18027
* 3410 173
spec 3815 173 3816
* 447 173
* 528 172
= 18032 6824
refl 18031
law 18034
subst 18033 447 3410 4000 18035
= 1 18032
spec 4015 173 4016
subst 18037 18031 18017 18038 18035
subst 18022 18031 18029 18036 18039
subst 18022 18029 18023 18030 18040
subst 18022 18023 16708 18028 18041
refl 18018
law 18043
subst 18021 18017 16708 18042 18044
* 4528 397
spec 4532 397 4533
* 464 397
* 545 227
= 18049 17123
refl 18048
law 18051
subst 18050 464 4528 4539 18052
= 1 18049
spec 4546 397 4547
subst 18054 18048 18011 18055 18052
subst 18016 18048 18046 18053 18056
subst 18016 18046 18018 18047 18057
subst 18016 18018 16709 18045 18058
refl 18012
law 18060
subst 18015 18011 16709 18059 18061
* 3629 17097
spec 3765 17097 3766
* 791 17097
* 848 17105
* 1 17105
= 18066 18067
refl 18065
law 18069
subst 18068 791 3629 3774 18070
= 1 18066
spec 3781 17097 3787
subst 18072 18065 18002 18073 18070
subst 18010 18065 18063 18071 18074
subst 18010 18063 18012 18064 18075
subst 18010 18012 16710 18062 18076
refl 18007
law 18078
subst 18009 18002 16710 18077 18079
+ 1 18004
= 18005 18081
refl 18003
law 18083
subst 18082 18002 16710 18077 18084
subst 18006 18007 17055 18080 18085
* 356 17108
+ 18004 861
= 18087 18088
spec 4657 17098 4658
spec 18089 17098 18090
subst 18001 18003 17055 18086 18091
= 16697 861
refl 17952
law 18094
subst 18093 16731 17099 17281 18095
subst 17997 17998 17055 18092 18096
refl 17994
law 18098
subst 17996 17952 17055 18097 18099
+ 1 16697
= 16698 18101
= 16693 1
* 0 17294
spec 49 17294 349
= 16693 48
refl 17951
law 18107
subst 18106 16727 17294 17468 18108
subst 18103 18104 0 18105 18109
refl 17953
law 18111
subst 18102 17951 0 18110 18112
subst 17991 17994 17992 18100 18113
subst 17991 17992 17055 17993 18114
refl 17988
law 18116
subst 17990 17953 17055 18115 18117
+ 1 16698
= 16699 18119
= 16685 1
+ 3403 17949
+ 3497 16684
= 18123 3505
= 16684 1
* 1819 1819
= 18126 1
subst 18127 8718 8627 16956 16957
* 1807 16716
* 1819 16683
= 18130 10021
refl 18129
law 18132
subst 18131 16716 1807 17584 18133
= 16684 17588
refl 17949
law 18136
subst 18135 16716 1807 17584 18137
subst 18125 18129 8713 18134 18138
subst 18125 8713 8627 18128 18139
refl 18122
law 18141
subst 18124 17949 8627 18140 18142
+ 1 16684
= 16685 18144
= 16682 1
* 5097 16717
* 5103 16681
= 18148 5977
refl 18147
law 18150
subst 18149 16717 5097 17603 18151
= 16682 17699
refl 17948
law 18154
subst 18153 16717 5097 17603 18155
subst 18146 18147 5907 18152 18156
subst 18146 5907 3403 6047 18157
refl 17950
law 18159
subst 18145 17948 3403 18158 18160
subst 18121 18122 16755 18143 18161
refl 17954
law 18163
subst 18120 17950 16755 18162 18164
subst 17955 17988 17956 18118 18165
subst 17955 17956 17723 17987 18166
+ 17954 17808
refl 18168
law 18169
subst 17947 17954 17723 18167 18170
subst 16704 17809 17724 17945 18171
subst 16704 17724 16715 17805 18172
subst 16704 16715 16738 17720 18173
subst 16680 0 1 3356 18174
intro 18175
mp 107 18176 6126
mp 16643 349 18177
intro 18178
+ 16644 6134
* 18180 18180
+ 16647 6139
* 18182 18182
+ 18181 18183
+ 48 203
+ 18185 3313
* 18186 18186
+ 212 1466
+ 18188 3317
* 18189 18189
+ 18187 18190
* 0 18191
* 18189 18186
* 18186 18189
+ 18193 18194
* 356 18195
+ 18192 18196
+ 18184 18197
* 16591 6162
* 16593 6167
+ 18199 18200
+ 18198 18201
* 18182 18180
* 18180 18182
+ 18203 18204
* 356 18191
* 0 18195
+ 18206 18207
+ 18205 18208
* 16593 6162
* 16591 6167
+ 18210 18211
+ 18209 18212
= 18202 18213
+ 16644 6191
* 18215 18215
+ 16647 6196
* 18217 18217
+ 18216 18218
+ 1348 203
+ 18220 3313
* 18221 18221
+ 3043 1466
+ 18223 3317
* 18224 18224
+ 18222 18225
* 0 18226
* 18224 18221
* 18221 18224
+ 18228 18229
* 356 18230
+ 18227 18231
+ 18219 18232
* 16591 6219
* 16593 6224
+ 18234 18235
+ 18233 18236
= 18237 1
* 1 16705
* 1 18239
* 1 16709
+ 18241 16711
+ 18241 18242
+ 18240 18243
+ 6230 18244
+ 16612 6242
+ 16609 6246
* 18246 18247
* 18247 18246
+ 18248 18249
+ 1348 204
+ 18251 3262
* 18252 18252
+ 3221 48
+ 18254 3265
* 18255 18255
+ 18253 18256
* 168 18257
* 18255 18252
* 18252 18255
+ 18259 18260
* 0 18261
+ 18258 18262
+ 18250 18263
* 16556 6271
* 16554 6276
+ 18265 18266
+ 18264 18267
* 18217 18215
* 18215 18217
+ 18269 18270
* 356 18226
* 0 18230
+ 18272 18273
+ 18271 18274
* 16593 6219
* 16591 6224
+ 18276 18277
+ 18275 18278
= 1 18279
= 18279 1
+ 18241 3413
+ 18241 18282
+ 18240 18283
+ 6230 8627
+ 18284 18285
* 5 16758
* 5 18287
* 5 16762
+ 18289 3490
+ 18289 18290
+ 18288 18291
+ 6305 16768
+ 18292 18293
= 18294 1
+ 6230 18243
+ 18240 18296
+ 18288 6311
+ 18288 1
+ 6305 18299
= 18298 18300
* 17 16779
* 17 18302
+ 18303 8
+ 18303 1
+ 5 18305
= 18304 18306
all 18307
spec 34 18240 349
spec 18308 6230 18309
spec 18301 18243 18310
+ 18283 18285
+ 18240 18312
+ 18291 18293
+ 18288 18314
= 18315 18299
= 18314 1
+ 6230 18242
+ 18241 18318
+ 18289 6311
+ 18289 1
+ 6305 18321
= 18320 18322
* 17 16803
+ 18324 8
+ 18324 1
+ 5 18326
= 18325 18327
all 18328
spec 34 18241 349
spec 18329 6230 18330
spec 18323 18242 18331
+ 18282 18285
+ 18241 18333
+ 18290 18293
+ 18289 18335
= 18336 18321
= 18335 1
+ 6230 16711
+ 18241 18339
spec 18323 16711 18331
+ 3413 18285
+ 18241 18342
+ 3490 18293
+ 18289 18344
= 18345 18321
spec 6363 8627 6364
refl 18343
law 18348
subst 18346 18342 18339 18347 18349
+ 18290 1
+ 18289 3560
= 18351 18352
+ 18324 5
+ 18354 1
= 18355 18325
all 18356
spec 23 18241 349
spec 18357 3413 18358
spec 18353 18285 18359
subst 18338 18343 18340 18350 18360
subst 18338 18340 18318 18341 18361
refl 18334
law 18363
subst 18337 18333 18318 18362 18364
+ 18291 1
+ 18289 18351
= 18366 18367
spec 18357 18282 18358
spec 18368 18285 18369
subst 18317 18334 18319 18365 18370
subst 18317 18319 18296 18332 18371
refl 18313
law 18373
subst 18316 18312 18296 18372 18374
+ 18292 1
+ 18288 18366
= 18376 18377
+ 18303 5
+ 18379 1
= 18380 18304
all 18381
spec 23 18240 349
spec 18382 18283 18383
spec 18378 18285 18384
subst 18295 18313 18297 18375 18385
subst 18295 18297 18245 18311 18386
+ 18284 18267
+ 18292 18278
= 18389 18376
= 18278 1
+ 8627 6230
spec 16875 6230 16876
+ 8627 18266
+ 16768 18277
= 18395 16873
= 18277 1
= 18277 6691
refl 18266
law 18399
subst 18398 16554 3411 16906 18400
subst 18397 6590 6418 6690 18401
subst 18397 6418 6230 6589 18402
refl 18394
law 18404
subst 18396 18266 6230 18403 18405
+ 1 18277
= 18278 18407
= 18276 1
* 251 6271
* 250 6219
= 18411 16999
refl 18410
law 18413
subst 18412 6271 238 6748 18414
= 18276 6752
refl 18265
law 18417
subst 18416 16556 251 17038 18418
subst 18409 18410 16918 18415 18419
subst 18409 16918 8627 17005 18420
refl 18267
law 18422
subst 18408 18265 8627 18421 18423
subst 18391 18394 18392 18406 18424
subst 18391 18392 18285 18393 18425
refl 18388
law 18427
subst 18390 18267 18285 18426 18428
+ 1 18278
= 18279 18430
= 18275 1
+ 0 18284
spec 3 18284 349
+ 0 18263
+ 0 18274
= 18436 2
= 18274 1
+ 18284 0
add0 18284
law 18440
+ 18284 18262
+ 18292 18273
= 18443 18376
= 18273 1
= 18273 48
= 18230 1
+ 0 18260
+ 0 18229
= 18449 2
= 18229 1
+ 1952 1796
* 18452 0
mul0 18452
law 18454
* 18452 18255
+ 4332 1810
* 18457 18224
* 18457 1
= 18458 18459
= 18224 1
= 18224 4357
= 18223 1
= 18223 6617
refl 18254
law 18465
subst 18464 3221 0 16896 18466
subst 18463 6610 1597 6616 18467
subst 18463 1597 0 1599 18468
refl 18255
law 18470
subst 18462 18254 0 18469 18471
subst 18461 4344 1597 4356 18472
subst 18461 1597 0 1599 18473
refl 18456
law 18475
subst 18460 18255 0 18474 18476
* 1 18224
= 18229 18478
= 18221 1
+ 1952 3262
+ 4332 3313
+ 4332 1
= 18482 18483
refl 18481
law 18485
subst 18484 3262 1796 4396 18486
= 18221 4400
= 18220 1
+ 0 1952
spec 3 1952 349
+ 0 204
+ 0 203
= 18493 2
spec 16937 1 16938
refl 18492
law 18496
subst 18494 204 1952 18495 18497
+ 1 203
= 18220 18499
refl 18251
law 18501
subst 18500 1348 0 1630 18502
subst 18489 18492 18490 18498 18503
subst 18489 18490 1952 18491 18504
refl 18252
law 18506
subst 18488 18251 1952 18505 18507
subst 18480 18481 18452 18487 18508
refl 18260
law 18510
subst 18479 18252 18452 18509 18511
subst 18451 18456 18453 18477 18512
subst 18451 18453 0 18455 18513
refl 18448
law 18515
subst 18450 18260 0 18514 18516
+ 1 18229
= 18230 18518
= 18228 1
* 0 18452
spec 49 18452 349
* 0 18252
* 0 18221
= 18524 48
refl 18523
law 18526
subst 18525 18252 18452 18509 18527
* 1 18221
= 18228 18529
refl 18259
law 18531
subst 18530 18255 0 18474 18532
subst 18520 18523 18521 18528 18533
subst 18520 18521 0 18522 18534
refl 18261
law 18536
subst 18519 18259 0 18535 18537
subst 18447 18448 1597 18517 18538
subst 18447 1597 0 1599 18539
refl 18262
law 18541
subst 18446 18261 0 18540 18542
subst 18445 1348 0 1630 18543
refl 18442
law 18545
subst 18444 18262 0 18544 18546
+ 1 18273
= 18274 18548
= 18272 1
* 1 4537
* 1 17097
+ 18552 4469
+ 18552 18553
+ 18551 18554
* 168 18555
* 5 17105
+ 18557 4479
+ 18557 18558
+ 4465 18559
* 356 18560
= 18561 1
* 168 18551
* 168 18554
+ 18563 18564
* 356 4465
* 356 18559
+ 18566 18567
= 18568 1
+ 18240 18564
+ 18288 18567
= 18571 18299
= 18567 1
* 168 18552
* 168 18553
+ 18574 18575
* 356 18557
* 356 18558
+ 18577 18578
= 18579 1
+ 18241 18575
+ 18289 18578
= 18582 18321
= 18578 1
+ 18574 4507
+ 18577 4509
= 18586 1
+ 18241 4507
+ 18289 4509
= 18589 18321
refl 18588
law 18591
subst 18590 4507 3413 4570 18592
= 18586 4574
= 18577 1
* 1 18011
* 5 18013
= 18597 59
refl 18596
law 18599
subst 18598 18011 16709 18059 18600
* 6416 17097
spec 6541 17097 6542
* 795 17097
* 856 17105
= 18605 18067
refl 18604
law 18607
subst 18606 795 6416 6547 18608
= 1 18605
spec 6554 17097 6555
subst 18610 18604 18574 18611 18608
subst 18595 18604 18602 18609 18612
subst 18595 18602 18596 18603 18613
subst 18595 18596 18241 18601 18614
refl 18585
law 18616
subst 18594 18574 18241 18615 18617
subst 18587 18588 18282 18593 18618
+ 18557 1
* 356 18620
+ 18577 861
= 18621 18622
spec 4657 18552 4658
spec 18623 4469 18624
subst 18584 18585 18282 18619 18625
refl 18581
law 18627
subst 18583 18575 18282 18626 18628
+ 1 18578
= 18579 18630
refl 18576
law 18632
subst 18631 18574 18241 18615 18633
subst 18580 18581 18283 18629 18634
spec 18623 18553 18624
subst 18573 18576 18283 18635 18636
refl 18570
law 18638
subst 18572 18564 18283 18637 18639
+ 1 18567
= 18568 18641
= 18566 1
* 168 4537
* 1 18644
* 356 4464
* 5 18646
= 18647 59
= 18646 1
* 1 17318
* 5 17320
= 18651 59
refl 18650
law 18653
subst 18652 17318 16705 17352 18654
* 6416 251
spec 6541 251 6542
* 795 251
* 856 250
= 18659 6997
refl 18658
law 18661
subst 18660 795 6416 6547 18662
= 1 18659
spec 6554 251 6555
subst 18664 18658 18644 18665 18662
subst 18649 18658 18656 18663 18666
subst 18649 18656 18650 18657 18667
subst 18649 18650 18239 18655 18668
refl 18645
law 18670
subst 18648 18644 18239 18669 18671
* 6416 4537
spec 6541 4537 6542
* 795 4537
* 856 4464
* 1 4464
= 18676 18677
refl 18675
law 18679
subst 18678 795 6416 6547 18680
= 1 18676
spec 6554 4537 6555
subst 18682 18675 18563 18683 18680
subst 18643 18675 18673 18681 18684
subst 18643 18673 18645 18674 18685
subst 18643 18645 18240 18672 18686
refl 18565
law 18688
subst 18642 18563 18240 18687 18689
subst 18569 18570 18284 18640 18690
+ 4465 1
* 356 18692
+ 18566 861
= 18693 18694
spec 4657 18551 4658
spec 18695 18554 18696
subst 18562 18565 18284 18691 18697
= 18272 861
= 18226 1
+ 18555 0
add0 18555
law 18702
+ 18555 18256
+ 18560 18225
+ 18560 1
= 18705 18706
= 18225 1
* 0 18255
* 0 18224
= 18710 48
refl 18709
law 18712
subst 18711 18255 0 18474 18713
= 18225 18478
refl 18256
law 18716
subst 18715 18255 0 18474 18717
subst 18708 18709 1348 18714 18718
subst 18708 1348 0 1630 18719
refl 18704
law 18721
subst 18707 18256 0 18720 18722
+ 1 18225
= 18226 18724
= 18222 1
* 18452 18452
* 18457 18457
= 18728 1
+ 18551 18552
+ 18730 18553
+ 4465 18557
+ 18732 1
+ 4465 18620
= 18733 18734
+ 4475 5
+ 18736 1
+ 4475 8
= 18737 18738
all 18739
spec 23 18551 349
spec 18740 18552 18741
spec 18735 18553 18742
* 1952 18452
* 1796 18452
+ 18744 18745
* 4332 18457
* 1810 18457
+ 18747 18748
= 18749 1
+ 18730 18745
+ 18732 18748
= 18752 18733
= 18748 1
* 1796 1952
+ 18755 4825
* 1810 4332
+ 18757 4828
= 18758 1
+ 18552 4825
+ 18557 4828
= 18761 18620
refl 18760
law 18763
subst 18762 4825 4469 4866 18764
= 18758 4870
= 18757 1
* 1 397
* 128 18768
* 5 227
* 147 18770
= 18771 1
* 2442 397
spec 6837 397 6838
* 293 397
* 187 227
= 18776 17123
refl 18775
law 18778
subst 18777 293 2442 2739 18779
= 1 18776
spec 6849 397 6850
subst 18781 18775 18769 18782 18779
subst 18772 18775 18773 18780 18783
subst 18772 18773 18552 18774 18784
* 145 1952
* 128 18786
* 173 4332
* 147 18788
= 18789 184
= 18788 1
* 1961 173
spec 6439 173 6441
* 188 173
* 211 172
= 18795 6824
refl 18794
law 18797
subst 18796 188 1961 2323 18798
= 1 18795
spec 6452 173 6453
subst 18800 18794 18786 18801 18798
subst 18791 18794 18792 18799 18802
subst 18791 18792 18768 18793 18803
refl 18787
law 18805
subst 18790 18786 18768 18804 18806
spec 4844 1952 4845
subst 18767 18787 18769 18807 18808
subst 18767 18769 18552 18785 18809
refl 18756
law 18811
subst 18766 18755 18552 18810 18812
subst 18759 18760 18553 18765 18813
* 1810 18483
+ 18757 4842
= 18815 18816
spec 4936 1952 4937
spec 18817 1796 18818
subst 18754 18756 18553 18814 18819
refl 18751
law 18821
subst 18753 18745 18553 18820 18822
+ 1 18748
= 18749 18824
= 18747 1
* 1952 1952
* 1952 1796
+ 18827 18828
* 4332 1810
+ 4947 18830
= 18831 1
+ 18551 18828
+ 4465 18830
= 18834 18692
= 18830 1
* 1 17229
* 5 17231
= 18838 59
refl 18837
law 18840
subst 18839 17229 17097 17255 18841
* 4332 1
* 5 212
= 18843 18844
spec 85 173 6440
spec 18845 1796 18846
subst 18836 18837 18552 18842 18847
refl 18833
law 18849
subst 18835 18828 18552 18848 18850
+ 1 18830
= 18831 18852
= 4947 1
* 173 1952
* 1 18855
= 5001 59
= 5000 1
* 1952 173
spec 18845 173 18846
* 204 173
= 5008 6824
refl 18861
law 18863
subst 18862 204 1952 18495 18864
= 1 5008
spec 16947 1 16948
spec 3673 173 18867
subst 18866 18861 18855 18868 18864
subst 18858 18861 18859 18865 18869
subst 18858 18859 4537 18860 18870
refl 18856
law 18872
subst 18857 18855 4537 18871 18873
spec 18845 1952 18846
subst 18854 18856 18551 18874 18875
refl 18829
law 18877
subst 18853 18827 18551 18876 18878
subst 18832 18833 18730 18851 18879
* 4332 18483
+ 4947 18843
= 18881 18882
* 4338 8
* 4338 5
+ 18885 4988
= 18884 18886
all 18887
spec 74 1952 349
spec 18888 1952 18889
spec 18883 1796 18890
subst 18826 18829 18730 18880 18891
refl 18746
law 18893
subst 18825 18744 18730 18892 18894
subst 18750 18751 18731 18823 18895
+ 18843 4842
= 18459 18897
+ 4338 5
* 18899 1
+ 4988 59
= 18900 18901
all 18902
spec 80 1952 349
spec 18903 1796 18904
spec 18898 18452 18905
subst 18729 18746 18731 18896 18906
subst 18729 18731 18555 18743 18907
* 18452 18252
* 18457 18221
= 18910 18459
refl 18909
law 18912
subst 18911 18252 18452 18509 18913
= 18222 18529
refl 18253
law 18916
subst 18915 18252 18452 18509 18917
subst 18726 18909 18727 18914 18918
subst 18726 18727 18555 18908 18919
refl 18257
law 18921
subst 18725 18253 18555 18920 18922
subst 18700 18704 18701 18723 18923
subst 18700 18701 18555 18703 18924
refl 18258
law 18926
subst 18699 18257 18555 18925 18927
subst 18550 18556 18284 18698 18928
refl 18263
law 18930
subst 18549 18258 18284 18929 18931
subst 18438 18442 18439 18547 18932
subst 18438 18439 18284 18441 18933
refl 18435
law 18935
subst 18437 18263 18284 18934 18936
+ 1 18274
= 18275 18938
= 18271 1
+ 0 18249
+ 0 18270
= 18942 2
= 18270 1
+ 7171 1807
* 0 18945
spec 49 18945 349
* 0 18246
* 0 18217
= 18949 48
= 18217 1
+ 1807 7171
+ 1 1819
= 1891 18953
spec 15 1807 349
spec 18954 7171 18955
+ 1807 6242
+ 1819 6196
= 18958 1891
refl 18957
law 18960
subst 18959 6242 7171 7305 18961
= 18217 7309
refl 18246
law 18964
subst 18963 16612 1807 17579 18965
subst 18951 18957 18952 18962 18966
subst 18951 18952 18945 18956 18967
refl 18948
law 18969
subst 18950 18246 18945 18968 18970
* 1 18217
= 18270 18972
= 18215 1
= 18215 7356
refl 18247
law 18976
subst 18975 16609 0 17598 18977
subst 18974 10174 1597 10179 18978
subst 18974 1597 0 1599 18979
refl 18249
law 18981
subst 18973 18247 0 18980 18982
subst 18944 18948 18946 18971 18983
subst 18944 18946 0 18947 18984
refl 18941
law 18986
subst 18943 18249 0 18985 18987
+ 1 18270
= 18271 18989
= 18269 1
* 18945 0
mul0 18945
law 18993
* 18945 18247
+ 7173 1819
* 18996 18215
* 18996 1
= 18997 18998
refl 18995
law 19000
subst 18999 18247 0 18980 19001
* 1 18215
= 18269 19003
refl 18248
law 19005
subst 19004 18246 18945 18968 19006
subst 18991 18995 18992 19002 19007
subst 18991 18992 0 18994 19008
refl 18250
law 19010
subst 18990 18248 0 19009 19011
subst 18940 18941 1597 18988 19012
subst 18940 1597 0 1599 19013
refl 18264
law 19015
subst 18939 18250 0 19014 19016
subst 18432 18435 18433 18937 19017
subst 18432 18433 18284 18434 19018
refl 18268
law 19020
subst 18431 18264 18284 19019 19021
subst 18281 18388 18286 18429 19022
subst 18281 18286 18245 18387 19023
subst 18280 18268 18245 19024 19021
+ 18241 8627
+ 18241 19026
+ 6230 19027
+ 18240 3413
+ 19028 19029
+ 18289 16768
+ 18289 19031
+ 6305 19032
+ 18288 3490
+ 19033 19034
= 19035 1
+ 19027 19029
+ 6230 19037
+ 19032 19034
+ 6305 19039
= 19040 6311
= 19039 1
+ 18240 18242
+ 18241 19043
+ 18289 18299
+ 18288 18321
= 19045 19046
spec 18329 18240 18330
spec 19047 18242 19048
+ 19026 19029
+ 18241 19050
+ 19031 19034
+ 18289 19052
= 19053 18321
= 19052 1
+ 18240 16711
+ 18241 19056
spec 19047 16711 19048
+ 8627 19029
+ 18241 19059
+ 16768 19034
+ 18289 19061
= 19062 18321
= 19061 1
+ 18240 17754
+ 18288 17756
= 19066 18299
refl 19065
law 19068
subst 19067 17754 16711 17759 19069
+ 16768 18299
+ 18288 16873
= 19071 19072
spec 17772 18240 17773
spec 19073 3413 19074
subst 19064 19065 19056 19070 19075
refl 19060
law 19077
subst 19063 19059 19056 19076 19078
+ 19031 1
+ 18289 16873
= 19080 19081
spec 18357 8627 18358
spec 19082 19029 19083
subst 19055 19060 19057 19079 19084
subst 19055 19057 19043 19058 19085
refl 19051
law 19087
subst 19054 19050 19043 19086 19088
+ 19032 1
+ 18289 19080
= 19090 19091
spec 18357 19026 18358
spec 19092 19029 19093
subst 19042 19051 19044 19089 19094
subst 19042 19044 18244 19049 19095
refl 19038
law 19097
subst 19041 19037 18244 19096 19098
+ 19033 1
+ 6305 19090
= 19100 19101
spec 7494 19027 7495
spec 19102 19029 19103
subst 19036 19038 18245 19099 19104
* 16554 6271
* 16556 6276
+ 19106 19107
+ 19028 19108
+ 19033 18236
= 19110 19100
= 18236 1
+ 3413 18240
spec 5424 18240 5425
+ 3413 19107
+ 3490 18235
= 19116 3560
= 18235 1
* 251 6417
* 250 6420
= 19120 1
* 1 2098
* 1 19122
* 173 19123
* 5 16757
* 5 19125
* 172 19126
= 19127 1
* 173 19122
* 1 19129
* 172 19125
* 5 19131
= 19132 59
= 19131 1
* 1952 2098
spec 18845 2098 18846
* 204 2098
* 203 16757
= 19138 17506
refl 19137
law 19140
subst 19139 204 1952 18495 19141
= 1 19138
spec 3673 2098 18867
subst 19143 19137 19129 19144 19141
subst 19134 19137 19135 19142 19145
subst 19134 19135 18239 19136 19146
refl 19130
law 19148
subst 19133 19129 18239 19147 19149
* 1952 19122
spec 18845 19122 18846
* 204 19122
* 203 19125
* 1 19125
= 19154 19155
refl 19153
law 19157
subst 19156 204 1952 18495 19158
= 1 19154
spec 3673 19122 18867
subst 19160 19153 19124 19161 19158
subst 19128 19153 19151 19159 19162
subst 19128 19151 19130 19152 19163
subst 19128 19130 18240 19150 19164
* 173 6417
* 173 19166
* 172 6420
* 172 19168
= 19169 212
= 19168 1
* 173 6416
* 1 19172
* 172 6419
* 5 19174
= 19175 59
= 19174 1
* 1952 168
spec 18845 168 18846
* 204 168
* 203 356
= 19181 3770
refl 19180
law 19183
subst 19182 204 1952 18495 19184
= 1 19181
spec 3673 168 18867
subst 19186 19180 19172 19187 19184
subst 19177 19180 19178 19185 19188
subst 19177 19178 19122 19179 19189
refl 19173
law 19191
subst 19176 19172 19122 19190 19192
* 1952 6416
spec 18845 6416 18846
* 204 6416
* 203 6419
= 19197 6567
refl 19196
law 19199
subst 19198 204 1952 18495 19200
= 1 19197
spec 3673 6416 18867
subst 19202 19196 19166 19203 19200
subst 19171 19196 19194 19201 19204
subst 19171 19194 19173 19195 19205
subst 19171 19173 19123 19193 19206
refl 19167
law 19208
subst 19170 19166 19123 19207 19209
spec 17001 6417 17002
subst 19121 19167 19124 19210 19211
subst 19121 19124 18240 19165 19212
* 251 6276
* 250 6224
= 19215 16999
refl 19214
law 19217
subst 19216 6276 6417 6687 19218
= 18235 6691
refl 19107
law 19221
subst 19220 16556 251 17038 19222
subst 19118 19214 19119 19219 19223
subst 19118 19119 18240 19213 19224
refl 19115
law 19226
subst 19117 19107 18240 19225 19227
+ 1 18235
= 18236 19229
= 18234 1
= 18234 6752
refl 19106
law 19233
subst 19232 16554 3411 16906 19234
subst 19231 7625 5545 7630 19235
subst 19231 5545 3413 5678 19236
refl 19108
law 19238
subst 19230 19106 3413 19237 19239
subst 19112 19115 19113 19228 19240
subst 19112 19113 19029 19114 19241
refl 19109
law 19243
subst 19111 19108 19029 19242 19244
+ 1 18236
= 18237 19246
* 18247 18247
* 18246 18246
+ 19248 19249
* 0 18257
* 168 18261
+ 19251 19252
+ 19250 19253
= 18233 1
+ 19028 0
add0 19028
law 19257
+ 19028 19253
+ 19033 18232
= 19260 19100
= 18232 1
+ 0 19252
+ 0 18231
= 19264 2
= 18231 1
= 18231 861
refl 19252
law 19268
subst 19267 18261 0 18540 19269
subst 19266 4198 0 4200 19270
refl 19263
law 19272
subst 19265 19252 0 19271 19273
+ 1 18231
= 18232 19275
= 18227 1
* 0 18555
spec 49 18555 349
= 18227 48
refl 19251
law 19281
subst 19280 18257 18555 18925 19282
subst 19277 19278 0 19279 19283
refl 19253
law 19285
subst 19276 19251 0 19284 19286
subst 19262 19263 1597 19274 19287
subst 19262 1597 0 1599 19288
refl 19259
law 19290
subst 19261 19253 0 19289 19291
+ 1 18232
= 18233 19293
= 18219 1
+ 0 19028
spec 3 19028 349
+ 0 19249
+ 0 18218
= 19299 2
= 18218 1
* 18945 18945
* 18996 18996
= 19303 1
+ 6230 18241
+ 19305 19026
+ 6305 18289
+ 19307 1
= 19308 18322
spec 7494 18241 7495
spec 19309 19026 19310
* 7171 18945
* 1807 18945
+ 19312 19313
* 7173 18996
* 1819 18996
+ 19315 19316
= 19317 1
+ 19305 19313
+ 19307 19316
= 19320 19308
= 19316 1
* 1807 7171
+ 19323 8713
* 1819 7173
+ 19325 18126
= 19326 1
+ 18241 8713
+ 18289 18126
= 19329 18321
refl 19328
law 19331
subst 19330 8713 8627 18128 19332
+ 1 18126
= 19326 19334
= 19325 1
* 1 16708
* 128 19337
* 5 16761
* 147 19339
= 19340 1
* 2442 16708
spec 6837 16708 6838
* 293 16708
* 187 16761
= 19345 17627
refl 19344
law 19347
subst 19346 293 2442 2739 19348
= 1 19345
spec 6849 16708 6850
subst 19350 19344 19338 19351 19348
subst 19341 19344 19342 19349 19352
subst 19341 19342 18241 19343 19353
* 173 7171
* 128 19355
* 172 7173
* 147 19357
= 19358 184
= 19357 1
* 1 17643
* 5 17645
= 19362 59
refl 19361
law 19364
subst 19363 17643 16708 17669 19365
* 1952 3410
spec 18845 3410 18846
* 204 3410
* 203 3487
= 19370 5565
refl 19369
law 19372
subst 19371 204 1952 18495 19373
= 1 19370
spec 3673 3410 18867
subst 19375 19369 19355 19376 19373
subst 19360 19369 19367 19374 19377
subst 19360 19367 19361 19368 19378
subst 19360 19361 19337 19366 19379
refl 19356
law 19381
subst 19359 19355 19337 19380 19382
spec 16932 7171 16933
subst 19336 19356 19338 19383 19384
subst 19336 19338 18241 19354 19385
refl 19324
law 19387
subst 19335 19323 18241 19386 19388
subst 19327 19328 19026 19333 19389
* 1819 10482
+ 19325 10021
= 19391 19392
* 2081 8
* 2081 5
+ 19395 11842
= 19394 19396
all 19397
spec 74 1807 349
spec 19398 7171 19399
spec 19393 1807 19400
subst 19322 19324 19026 19390 19401
refl 19319
law 19403
subst 19321 19313 19026 19402 19404
+ 1 19316
= 19317 19406
= 19315 1
* 7171 1807
+ 7778 19409
* 7173 1819
+ 7779 19411
= 19412 1
+ 6230 19409
+ 6305 19411
= 19415 6311
= 19411 1
* 1 17491
* 5 17493
= 19419 59
refl 19418
law 19421
subst 19420 17491 16709 17547 19422
spec 7385 1807 7386
subst 19417 19418 18241 19423 19424
refl 19414
law 19426
subst 19416 19409 18241 19425 19427
+ 1 19411
= 19412 19429
refl 19410
law 19431
subst 19430 7778 6230 7823 19432
subst 19413 19414 19305 19428 19433
spec 10531 1807 10540
subst 19408 19410 19305 19434 19435
refl 19314
law 19437
subst 19407 19312 19305 19436 19438
subst 19318 19319 19306 19405 19439
+ 7383 10021
= 18998 19441
spec 10553 1807 10554
spec 19442 18945 19443
subst 19304 19314 19306 19440 19444
subst 19304 19306 19028 19311 19445
* 18945 18246
* 18996 18217
= 19448 18998
refl 19447
law 19450
subst 19449 18246 18945 18968 19451
= 18218 18972
refl 19249
law 19454
subst 19453 18246 18945 18968 19455
subst 19301 19447 19302 19452 19456
subst 19301 19302 19028 19446 19457
refl 19298
law 19459
subst 19300 19249 19028 19458 19460
+ 1 18218
= 18219 19462
= 18216 1
* 0 18247
* 0 18215
= 19466 48
refl 19465
law 19468
subst 19467 18247 0 18980 19469
= 18216 19003
refl 19248
law 19472
subst 19471 18247 0 18980 19473
subst 19464 19465 1348 19470 19474
subst 19464 1348 0 1630 19475
refl 19250
law 19477
subst 19463 19248 0 19476 19478
subst 19295 19298 19296 19461 19479
subst 19295 19296 19028 19297 19480
refl 19254
law 19482
subst 19294 19250 19028 19481 19483
subst 19255 19259 19256 19292 19484
subst 19255 19256 19028 19258 19485
+ 19254 19108
refl 19487
law 19488
subst 19247 19254 19028 19486 19489
subst 18238 19109 19030 19245 19490
subst 18238 19030 18245 19105 19491
subst 18238 18245 18268 19025 19492
subst 18214 0 5 6186 19493
mp 16643 349 19494
intro 19495
mp 3254 18179 19496
intro 19497
dne 19498
subst 16608 0 17 3253 19499
intro 19500
mp 3188 19501 7893
mp 16571 349 19502
intro 19503
+ 48 180
+ 19505 3194
* 19506 19506
+ 212 3023
+ 19508 3200
* 19509 19509
+ 19507 19510
+ 16503 7904
* 19512 19512
+ 16506 7907
* 19514 19514
+ 19513 19515
* 0 19516
* 19514 19512
* 19512 19514
+ 19518 19519
* 356 19520
+ 19517 19521
+ 19511 19522
* 16591 7919
* 16593 7922
+ 19524 19525
+ 19523 19526
* 19509 19506
* 19506 19509
+ 19528 19529
* 356 19516
* 0 19520
+ 19531 19532
+ 19530 19533
* 16593 7919
* 16591 7922
+ 19535 19536
+ 19534 19537
= 19527 19538
+ 1348 181
+ 19540 3137
* 19541 19541
+ 3221 3019
+ 19543 3142
* 19544 19544
+ 19542 19545
+ 16462 7949
* 19547 19547
+ 16465 7952
* 19549 19549
+ 19548 19550
* 0 19551
* 19549 19547
* 19547 19549
+ 19553 19554
* 168 19555
+ 19552 19556
+ 19546 19557
* 16554 7964
* 16556 7967
+ 19559 19560
+ 19558 19561
* 19544 19541
* 19541 19544
+ 19563 19564
* 168 19551
* 0 19555
+ 19566 19567
+ 19565 19568
* 16556 7964
* 16554 7967
+ 19570 19571
+ 19569 19572
= 19562 19573
+ 1348 180
+ 19575 3302
* 19576 19576
+ 3043 3023
+ 19578 3308
* 19579 19579
+ 19577 19580
+ 16651 7990
* 19582 19582
+ 16654 7993
* 19584 19584
+ 19583 19585
* 0 19586
* 19584 19582
* 19582 19584
+ 19588 19589
* 356 19590
+ 19587 19591
+ 19581 19592
* 16591 8005
* 16593 8008
+ 19594 19595
+ 19593 19596
* 19579 19576
* 19576 19579
+ 19598 19599
* 356 19586
* 0 19590
+ 19601 19602
+ 19600 19603
* 16593 8005
* 16591 8008
+ 19605 19606
+ 19604 19607
= 19597 19608
+ 19575 3361
* 19610 19610
+ 19578 3366
* 19612 19612
+ 19611 19613
+ 16686 7990
* 19615 19615
+ 16689 7993
* 19617 19617
+ 19616 19618
* 0 19619
* 19617 19615
* 19615 19617
+ 19621 19622
* 356 19623
+ 19620 19624
+ 19614 19625
* 16591 8041
* 16593 8043
+ 19627 19628
+ 19626 19629
= 19630 1
* 17 16708
* 5 19632
* 17 251
* 17 19634
+ 8051 19635
+ 19633 19636
+ 19633 19637
+ 16707 19638
+ 3403 19639
+ 19543 3425
+ 19540 3429
* 19641 19642
* 19642 19641
+ 19643 19644
+ 16721 7949
* 19646 19646
+ 16724 7952
* 19648 19648
+ 19647 19649
* 168 19650
* 19648 19646
* 19646 19648
+ 19652 19653
* 0 19654
+ 19651 19655
+ 19645 19656
* 16556 8076
* 16554 8078
+ 19658 19659
+ 19657 19660
* 19612 19610
* 19610 19612
+ 19662 19663
* 356 19619
* 0 19623
+ 19665 19666
+ 19664 19667
* 16593 8041
* 16591 8043
+ 19669 19670
+ 19668 19671
= 1 19672
= 19672 1
+ 19633 8051
+ 19633 19675
+ 16707 19676
+ 3403 19635
+ 19677 19678
* 128 16761
* 17 19680
+ 19681 8103
+ 19681 19682
+ 16760 19683
+ 3497 3415
+ 19684 19685
= 19686 1
+ 3403 19638
+ 16707 19688
spec 16777 19638 16788
+ 19676 19678
+ 16707 19691
+ 19683 19685
+ 16760 19693
= 19694 16775
= 19693 1
+ 3403 19637
+ 19633 19697
+ 19681 3505
+ 19681 1
+ 3497 19700
= 19699 19701
* 147 16802
* 128 19703
+ 19704 8
+ 19704 1
+ 5 19706
= 19705 19707
all 19708
spec 34 19633 349
spec 19709 3403 19710
spec 19702 19637 19711
+ 19675 19678
+ 19633 19713
+ 19682 19685
+ 19681 19715
= 19716 19700
= 19715 1
+ 3403 19636
+ 19633 19719
spec 19702 19636 19711
+ 8051 19678
+ 19633 19722
+ 8103 19685
+ 19681 19724
= 19725 19700
spec 8154 19635 8163
refl 19723
law 19728
subst 19726 19722 19719 19727 19729
+ 19682 1
+ 19681 8152
= 19731 19732
+ 19704 5
+ 19734 1
= 19735 19705
all 19736
spec 23 19633 349
spec 19737 8051 19738
spec 19733 19678 19739
subst 19718 19723 19720 19730 19740
subst 19718 19720 19697 19721 19741
refl 19714
law 19743
subst 19717 19713 19697 19742 19744
+ 19683 1
+ 19681 19731
= 19746 19747
spec 19737 19675 19738
spec 19748 19678 19749
subst 19696 19714 19698 19745 19750
subst 19696 19698 19688 19712 19751
refl 19692
law 19753
subst 19695 19691 19688 19752 19754
+ 19684 1
+ 16760 19746
= 19756 19757
spec 16862 19676 16863
spec 19758 19678 19759
subst 19687 19692 19689 19755 19760
subst 19687 19689 19640 19690 19761
+ 19677 19660
+ 19684 19671
= 19764 19756
= 19671 1
+ 19635 3403
+ 3415 1
+ 1 3415
= 19768 19769
spec 15 19635 349
spec 19770 3403 19771
+ 19635 19659
+ 3415 19670
= 19774 19768
= 19670 1
= 19670 8244
refl 19659
law 19778
subst 19777 16554 3411 16906 19779
subst 19776 8214 3631 8243 19780
subst 19776 3631 3403 3829 19781
refl 19773
law 19783
subst 19775 19659 3403 19782 19784
+ 1 19670
= 19671 19786
= 19669 1
* 251 239
= 4080 1
* 17 879
* 173 19791
= 4084 1
* 173 879
* 17 19794
= 4089 293
= 4088 1
* 879 173
* 2070 1
* 128 212
= 19799 19800
spec 8276 173 8277
spec 19801 173 19802
* 181 173
= 4105 6824
spec 16937 17 16938
refl 19804
law 19807
subst 19805 181 879 19806 19808
= 1 4105
* 180 1
* 172 293
= 19811 19812
spec 16947 17 16948
spec 19813 173 19814
subst 19810 19804 19794 19815 19808
subst 19797 19804 19798 19809 19816
subst 19797 19798 19634 19803 19817
refl 19795
law 19819
subst 19796 19794 19634 19818 19820
* 879 879
spec 19801 879 19802
* 181 879
* 1 2070
= 4133 19825
refl 19824
law 19827
subst 19826 181 879 19806 19828
= 1 4133
spec 19813 879 19814
subst 19830 19824 19792 19831 19828
subst 19793 19824 19822 19829 19832
subst 19793 19822 19795 19823 19833
subst 19793 19795 19635 19821 19834
* 173 239
* 173 19836
= 4147 212
= 4146 1
* 17 181
= 4152 293
refl 19840
law 19842
subst 19841 181 879 19806 19843
* 879 17
spec 19801 17 19802
* 181 17
= 4160 2442
refl 19847
law 19849
subst 19848 181 879 19806 19850
= 1 4160
spec 19813 17 19814
subst 19852 19847 19836 19853 19850
subst 19839 19847 19845 19851 19854
subst 19839 19845 19840 19846 19855
subst 19839 19840 19791 19844 19856
refl 19837
law 19858
subst 19838 19836 19791 19857 19859
spec 17001 239 17002
subst 19790 19837 19792 19860 19861
subst 19790 19792 19635 19835 19862
* 251 8076
* 250 8041
= 19865 16999
refl 19864
law 19867
subst 19866 8076 239 8374 19868
= 19669 8378
refl 19658
law 19871
subst 19870 16556 251 17038 19872
subst 19788 19864 19789 19869 19873
subst 19788 19789 19635 19863 19874
refl 19660
law 19876
subst 19787 19658 19635 19875 19877
subst 19766 19773 19767 19785 19878
subst 19766 19767 19678 19772 19879
refl 19763
law 19881
subst 19765 19660 19678 19880 19882
+ 1 19671
= 19672 19884
= 19668 1
+ 0 19677
spec 3 19677 349
+ 0 19656
+ 0 19667
= 19890 2
= 19667 1
+ 19677 0
add0 19677
law 19894
+ 19677 19655
+ 19684 19666
= 19897 19756
= 19666 1
= 19666 48
= 19623 1
+ 0 19653
+ 0 19622
= 19903 2
= 19622 1
* 0 2057
spec 49 2057 349
* 0 19648
* 0 19617
= 19909 48
= 19617 1
+ 2056 7952
+ 2067 7993
= 19913 2201
refl 19912
law 19915
subst 19914 7952 1800 8507 19916
= 19617 8511
refl 19648
law 19919
subst 19918 16724 2056 17185 19920
subst 19911 19912 2057 19917 19921
refl 19908
law 19923
subst 19910 19648 2057 19922 19924
* 1 19617
= 19622 19926
= 19615 1
= 19615 8537
refl 19646
law 19930
subst 19929 16721 0 17209 19931
subst 19928 9779 1597 9784 19932
subst 19928 1597 0 1599 19933
refl 19653
law 19935
subst 19927 19646 0 19934 19936
subst 19905 19908 19906 19925 19937
subst 19905 19906 0 19907 19938
refl 19902
law 19940
subst 19904 19653 0 19939 19941
+ 1 19622
= 19623 19943
= 19621 1
* 2057 0
mul0 2057
law 19947
* 2057 19646
* 2068 19615
* 2068 1
= 19950 19951
refl 19949
law 19953
subst 19952 19646 0 19934 19954
* 1 19615
= 19621 19956
refl 19652
law 19958
subst 19957 19648 2057 19922 19959
subst 19945 19949 19946 19955 19960
subst 19945 19946 0 19948 19961
refl 19654
law 19963
subst 19944 19652 0 19962 19964
subst 19901 19902 1597 19942 19965
subst 19901 1597 0 1599 19966
refl 19655
law 19968
subst 19900 19654 0 19967 19969
subst 19899 1348 0 1630 19970
refl 19896
law 19972
subst 19898 19655 0 19971 19973
+ 1 19666
= 19667 19975
= 19665 1
* 17 397
* 5 19978
+ 19979 8623
+ 19979 19980
+ 17293 19981
* 168 19982
* 128 227
* 17 19984
+ 19985 8627
+ 19985 19986
+ 8053 19987
* 356 19988
= 19989 1
* 168 19981
+ 17299 19991
* 356 19987
+ 17301 19993
= 19994 1
+ 16707 19991
+ 16760 19993
= 19997 16775
= 19993 1
* 168 19979
* 168 19980
+ 20000 20001
* 356 19985
* 356 19986
+ 20003 20004
= 20005 1
+ 19633 20001
+ 19681 20004
= 20008 19700
= 20004 1
+ 20000 8631
+ 20003 8633
= 20012 1
+ 19633 8631
+ 19681 8633
= 20015 19700
refl 20014
law 20017
subst 20016 8631 8051 8694 20018
= 20012 8698
= 20003 1
* 168 19978
* 5 20022
* 356 19984
* 17 20024
= 20025 70
= 20024 1
* 17 18017
* 128 18019
= 20029 293
refl 20028
law 20031
subst 20030 18017 16708 18042 20032
* 8652 397
spec 8657 397 8658
* 470 397
* 551 227
= 20037 17123
refl 20036
law 20039
subst 20038 470 8652 8663 20040
= 1 20037
spec 8670 397 8671
subst 20042 20036 20022 20043 20040
subst 20027 20036 20034 20041 20044
subst 20027 20034 20028 20035 20045
subst 20027 20028 19632 20033 20046
refl 20023
law 20048
subst 20026 20022 19632 20047 20049
* 3629 19978
spec 3765 19978 3766
* 791 19978
* 848 19984
* 1 19984
= 20054 20055
refl 20053
law 20057
subst 20056 791 3629 3774 20058
= 1 20054
spec 3781 19978 3787
subst 20060 20053 20000 20061 20058
subst 20021 20053 20051 20059 20062
subst 20021 20051 20023 20052 20063
subst 20021 20023 19633 20050 20064
refl 20011
law 20066
subst 20020 20000 19633 20065 20067
subst 20013 20014 19675 20019 20068
+ 19985 1
* 356 20070
+ 20003 861
= 20071 20072
spec 4657 19979 4658
spec 20073 8623 20074
subst 20010 20011 19675 20069 20075
refl 20007
law 20077
subst 20009 20001 19675 20076 20078
+ 1 20004
= 20005 20080
refl 20002
law 20082
subst 20081 20000 19633 20065 20083
subst 20006 20007 19676 20079 20084
spec 20073 19980 20074
subst 19999 20002 19676 20085 20086
refl 19996
law 20088
subst 19998 19991 19676 20087 20089
+ 1 19993
= 19994 20091
refl 19992
law 20093
subst 20092 17299 16707 17387 20094
subst 19995 19996 19677 20090 20095
spec 17395 19981 17396
subst 19990 19992 19677 20096 20097
= 19665 861
= 19619 1
+ 0 19982
spec 3 19982 349
+ 0 19649
+ 0 19618
= 20104 2
= 19618 1
* 2057 2057
* 2068 2068
= 20108 1
+ 17293 19979
+ 20110 19980
+ 8053 19985
+ 20112 1
+ 8053 20070
= 20113 20114
+ 8108 5
+ 20116 1
+ 8108 8
= 20117 20118
all 20119
spec 23 17293 349
spec 20120 19979 20121
spec 20115 19980 20122
* 2056 2057
* 1800 2057
+ 20124 20125
* 2067 2068
* 1807 2068
+ 20127 20128
= 20129 1
+ 20110 20125
+ 20112 20128
= 20132 20113
= 20128 1
* 1800 2056
+ 20135 8712
* 1807 2067
+ 20137 8713
= 20138 1
+ 19979 8712
+ 19985 8713
= 20141 20070
refl 20140
law 20143
subst 20142 8712 8623 8742 20144
= 20138 9979
= 20137 1
* 17 17114
* 128 17116
= 20149 1
* 406 397
spec 8564 397 8565
* 69 397
* 178 227
= 20154 17123
refl 20153
law 20156
subst 20155 69 406 2771 20157
= 1 20154
spec 8576 397 8577
subst 20159 20153 20148 20160 20157
subst 20150 20153 20151 20158 20161
subst 20150 20151 19979 20152 20162
* 17 17133
* 128 17135
= 20165 293
refl 20164
law 20167
subst 20166 17133 17114 17151 20168
spec 8590 2056 8591
subst 20147 20164 20148 20169 20170
subst 20147 20148 19979 20163 20171
refl 20136
law 20173
subst 20146 20135 19979 20172 20174
subst 20139 20140 19980 20145 20175
* 1807 2201
+ 20137 8588
= 20177 20178
spec 10024 2056 10025
spec 20179 1800 20180
subst 20134 20136 19980 20176 20181
refl 20131
law 20183
subst 20133 20125 19980 20182 20184
+ 1 20128
= 20129 20186
= 20127 1
* 2056 1800
+ 17407 20189
* 2067 1807
+ 8299 20191
= 20192 1
+ 17293 20189
+ 8053 20191
= 20195 17392
= 20191 1
* 173 1800
* 5 20198
* 172 1807
* 17 20200
= 20201 70
= 20200 1
* 17 398
* 128 174
= 20205 293
refl 20204
law 20207
subst 20206 398 397 17238 20208
* 879 145
spec 19801 145 19802
* 181 145
* 180 173
= 20213 1952
refl 20212
law 20215
subst 20214 181 879 19806 20216
= 1 20213
spec 19813 145 19814
subst 20218 20212 20198 20219 20216
subst 20203 20212 20210 20217 20220
subst 20203 20210 20204 20211 20221
subst 20203 20204 19978 20209 20222
refl 20199
law 20224
subst 20202 20198 19978 20223 20225
spec 17261 1800 17262
subst 20197 20199 19979 20226 20227
refl 20194
law 20229
subst 20196 20189 19979 20228 20230
+ 1 20191
= 20192 20232
refl 20190
law 20234
subst 20233 17407 17293 17433 20235
subst 20193 20194 20110 20231 20236
* 2067 2201
+ 8299 17259
= 20238 20239
* 8262 8
* 8262 5
+ 20242 8273
= 20241 20243
all 20244
spec 74 2056 349
spec 20245 2056 20246
spec 20240 1800 20247
subst 20188 20190 20110 20237 20248
refl 20126
law 20250
subst 20187 20124 20110 20249 20251
subst 20130 20131 20111 20185 20252
+ 17259 8588
= 19951 20254
+ 8262 5
* 20256 1
+ 8273 59
= 20257 20258
all 20259
spec 80 2056 349
spec 20260 1800 20261
spec 20255 2057 20262
subst 20109 20126 20111 20253 20263
subst 20109 20111 19982 20123 20264
* 2057 19648
* 2068 19617
= 20267 19951
refl 20266
law 20269
subst 20268 19648 2057 19922 20270
= 19618 19926
refl 19649
law 20273
subst 20272 19648 2057 19922 20274
subst 20106 20266 20107 20271 20275
subst 20106 20107 19982 20265 20276
refl 20103
law 20278
subst 20105 19649 19982 20277 20279
+ 1 19618
= 19619 20281
= 19616 1
* 0 19646
* 0 19615
= 20285 48
refl 20284
law 20287
subst 20286 19646 0 19934 20288
= 19616 19956
refl 19647
law 20291
subst 20290 19646 0 19934 20292
subst 20283 20284 1348 20289 20293
subst 20283 1348 0 1630 20294
refl 19650
law 20296
subst 20282 19647 0 20295 20297
subst 20100 20103 20101 20280 20298
subst 20100 20101 19982 20102 20299
refl 19651
law 20301
subst 20099 19650 19982 20300 20302
subst 19977 19983 19677 20098 20303
refl 19656
law 20305
subst 19976 19651 19677 20304 20306
subst 19892 19896 19893 19974 20307
subst 19892 19893 19677 19895 20308
refl 19889
law 20310
subst 19891 19656 19677 20309 20311
+ 1 19667
= 19668 20313
= 19664 1
+ 0 19644
+ 0 19663
= 20317 2
= 19663 1
+ 5097 879
* 20320 0
mul0 20320
law 20322
* 20320 19641
+ 5103 2070
* 20325 19612
* 20325 1
= 20326 20327
= 19612 1
= 19612 5166
= 19578 1
= 19578 8227
refl 19543
law 20333
subst 20332 3221 0 16896 20334
subst 20331 8220 1597 8226 20335
subst 20331 1597 0 1599 20336
refl 19641
law 20338
subst 20330 19543 0 20337 20339
subst 20329 5109 1597 5165 20340
subst 20329 1597 0 1599 20341
refl 20324
law 20343
subst 20328 19641 0 20342 20344
* 1 19612
= 19663 20346
= 19610 1
+ 879 5097
+ 1 2070
= 2288 20350
spec 15 879 349
spec 20351 5097 20352
+ 879 3429
+ 2070 3361
= 20355 2288
refl 20354
law 20357
subst 20356 3429 5097 5247 20358
= 19610 5251
= 19575 1
+ 0 879
spec 3 879 349
+ 0 181
+ 0 180
= 20365 2
refl 20364
law 20367
subst 20366 181 879 19806 20368
+ 1 180
= 19575 20370
refl 19540
law 20372
subst 20371 1348 0 1630 20373
subst 20361 20364 20362 20369 20374
subst 20361 20362 879 20363 20375
refl 19642
law 20377
subst 20360 19540 879 20376 20378
subst 20348 20354 20349 20359 20379
subst 20348 20349 20320 20353 20380
refl 19644
law 20382
subst 20347 19642 20320 20381 20383
subst 20319 20324 20321 20345 20384
subst 20319 20321 0 20323 20385
refl 20316
law 20387
subst 20318 19644 0 20386 20388
+ 1 19663
= 19664 20390
= 19662 1
* 0 20320
spec 49 20320 349
* 0 19642
* 0 19610
= 20396 48
refl 20395
law 20398
subst 20397 19642 20320 20381 20399
* 1 19610
= 19662 20401
refl 19643
law 20403
subst 20402 19641 0 20342 20404
subst 20392 20395 20393 20400 20405
subst 20392 20393 0 20394 20406
refl 19645
law 20408
subst 20391 19643 0 20407 20409
subst 20315 20316 1597 20389 20410
subst 20315 1597 0 1599 20411
refl 19657
law 20413
subst 20314 19645 0 20412 20414
subst 19886 19889 19887 20312 20415
subst 19886 19887 19677 19888 20416
refl 19661
law 20418
subst 19885 19657 19677 20417 20419
subst 19674 19763 19679 19883 20420
subst 19674 19679 19640 19762 20421
subst 19673 19661 19640 20422 20419
+ 19633 19635
+ 19633 20424
+ 3403 20425
+ 16707 8051
+ 20426 20427
+ 19681 3415
+ 19681 20429
+ 3497 20430
+ 16760 8103
+ 20431 20432
= 20433 1
+ 20425 20427
+ 3403 20435
+ 20430 20432
+ 3497 20437
= 20438 3505
= 20437 1
+ 16707 19637
+ 19633 20441
+ 19681 16775
+ 16760 19700
= 20443 20444
spec 19709 16707 19710
spec 20445 19637 20446
+ 20424 20427
+ 19633 20448
+ 20429 20432
+ 19681 20450
= 20451 19700
= 20450 1
+ 16707 19636
+ 19633 20454
spec 20445 19636 20446
+ 19635 20427
+ 19633 20457
+ 3415 20432
+ 19681 20459
= 20460 19700
= 20459 1
+ 19635 8051
+ 16707 20463
+ 3415 8103
+ 16760 20465
= 20466 16775
spec 19770 8051 19771
refl 20464
law 20469
subst 20467 20463 19636 20468 20470
+ 3415 16775
+ 16760 19768
= 20472 20473
+ 3499 8
+ 5 3620
= 20475 20476
all 20477
spec 34 19635 349
spec 20478 16707 20479
spec 20474 8051 20480
subst 20462 20464 20454 20471 20481
refl 20458
law 20483
subst 20461 20457 20454 20482 20484
+ 20429 1
+ 19681 19768
= 20486 20487
spec 19737 19635 19738
spec 20488 20427 20489
subst 20453 20458 20455 20485 20490
subst 20453 20455 20441 20456 20491
refl 20449
law 20493
subst 20452 20448 20441 20492 20494
+ 20430 1
+ 19681 20486
= 20496 20497
spec 19737 20424 19738
spec 20498 20427 20499
subst 20440 20449 20442 20495 20500
subst 20440 20442 19639 20447 20501
refl 20436
law 20503
subst 20439 20435 19639 20502 20504
+ 20431 1
+ 3497 20496
= 20506 20507
spec 5410 20425 5411
spec 20508 20427 20509
subst 20434 20436 19640 20505 20510
* 16554 8076
* 16556 8078
+ 20512 20513
+ 20426 20514
+ 20431 19629
= 20516 20506
= 19629 1
+ 8051 16707
spec 9084 16707 9085
+ 8051 20513
+ 8103 19628
= 20522 8152
= 19628 1
* 251 8078
* 250 8043
= 20526 16999
refl 20525
law 20528
subst 20527 8078 3630 8240 20529
= 19628 8244
refl 20513
law 20532
subst 20531 16556 251 17038 20533
subst 20524 20525 17819 20530 20534
subst 20524 17819 16707 17913 20535
refl 20521
law 20537
subst 20523 20513 16707 20536 20538
+ 1 19628
= 19629 20540
= 19627 1
= 19627 8378
refl 20512
law 20544
subst 20543 16554 3411 16906 20545
subst 20542 9242 9109 9247 20546
subst 20542 9109 8051 9241 20547
refl 20514
law 20549
subst 20541 20512 8051 20548 20550
subst 20518 20521 20519 20539 20551
subst 20518 20519 20427 20520 20552
refl 20515
law 20554
subst 20517 20514 20427 20553 20555
+ 1 19629
= 19630 20557
* 19642 19642
* 19641 19641
+ 20559 20560
* 0 19650
* 168 19654
+ 20562 20563
+ 20561 20564
= 19626 1
+ 20426 0
add0 20426
law 20568
+ 20426 20564
+ 20431 19625
= 20571 20506
= 19625 1
+ 0 20563
+ 0 19624
= 20575 2
= 19624 1
= 19624 861
refl 20563
law 20579
subst 20578 19654 0 19967 20580
subst 20577 4198 0 4200 20581
refl 20574
law 20583
subst 20576 20563 0 20582 20584
+ 1 19624
= 19625 20586
= 19620 1
* 0 19982
spec 49 19982 349
= 19620 48
refl 20562
law 20592
subst 20591 19650 19982 20300 20593
subst 20588 20589 0 20590 20594
refl 20564
law 20596
subst 20587 20562 0 20595 20597
subst 20573 20574 1597 20585 20598
subst 20573 1597 0 1599 20599
refl 20570
law 20601
subst 20572 20564 0 20600 20602
+ 1 19625
= 19626 20604
= 19614 1
+ 20426 20560
+ 20431 19613
= 20608 20506
= 19613 1
* 0 19641
* 0 19612
= 20612 48
refl 20611
law 20614
subst 20613 19641 0 20342 20615
= 19613 20346
refl 20560
law 20618
subst 20617 19641 0 20342 20619
subst 20610 20611 1348 20616 20620
subst 20610 1348 0 1630 20621
refl 20607
law 20623
subst 20609 20560 0 20622 20624
+ 1 19613
= 19614 20626
= 19611 1
* 20320 20320
* 20325 20325
= 20630 1
+ 3403 19633
+ 20632 20424
+ 3497 19681
+ 20634 1
= 20635 19701
spec 5410 19633 5411
spec 20636 20424 20637
* 5097 20320
* 879 20320
+ 20639 20640
* 5103 20325
* 2070 20325
+ 20642 20643
= 20644 1
+ 20632 20640
+ 20634 20643
= 20647 20635
= 20643 1
* 879 5097
+ 20650 19822
* 2070 5103
+ 20652 4131
= 20653 1
+ 19633 19822
+ 19681 4131
= 20656 19700
= 4131 1
subst 20658 19795 19635 19821 19823
refl 20655
law 20660
subst 20657 19822 19635 20659 20661
+ 1 4131
= 20653 20663
= 20652 1
* 17 17618
* 128 17620
= 20667 1
* 406 16708
spec 8564 16708 8565
* 69 16708
* 178 16761
= 20672 17627
refl 20671
law 20674
subst 20673 69 406 2771 20675
= 1 20672
spec 8576 16708 8577
subst 20677 20671 20666 20678 20675
subst 20668 20671 20669 20676 20679
subst 20668 20669 19633 20670 20680
* 17 17637
* 128 17639
= 20683 293
refl 20682
law 20685
subst 20684 17637 17618 17686 20686
spec 19801 5097 19802
subst 20665 20682 20666 20687 20688
subst 20665 20666 19633 20681 20689
refl 20651
law 20691
subst 20664 20650 19633 20690 20692
subst 20654 20655 20424 20662 20693
* 2070 5201
+ 20652 19799
= 20695 20696
* 2083 8
* 2083 5
+ 20699 4095
= 20698 20700
all 20701
spec 74 879 349
spec 20702 5097 20703
spec 20697 879 20704
subst 20649 20651 20424 20694 20705
refl 20646
law 20707
subst 20648 20640 20424 20706 20708
+ 1 20643
= 20644 20710
= 20642 1
* 5097 879
+ 5907 20713
* 5103 2070
+ 5910 20715
= 20716 1
+ 3403 20713
+ 3497 20715
= 20719 3505
= 20715 1
* 3410 879
* 5 20722
* 3487 2070
* 17 20724
= 20725 70
= 20724 1
* 17 2098
* 145 20728
* 128 16757
* 173 20730
= 20731 1
* 1800 2098
spec 8590 2098 8591
* 215 2098
* 194 16757
= 20736 17506
refl 20735
law 20738
subst 20737 215 1800 1955 20739
= 1 20736
spec 8732 2098 8733
subst 20741 20735 20729 20742 20739
subst 20732 20735 20733 20740 20743
subst 20732 20733 19632 20734 20744
* 168 879
* 145 20746
* 356 2070
* 173 20748
= 20749 204
= 20748 1
* 17 536
* 128 615
= 20753 293
refl 20752
law 20755
subst 20754 536 2098 17327 20756
* 8652 173
spec 8657 173 8658
* 470 173
* 551 172
= 20761 6824
refl 20760
law 20763
subst 20762 470 8652 8663 20764
= 1 20761
spec 8670 173 8671
subst 20766 20760 20746 20767 20764
subst 20751 20760 20758 20765 20768
subst 20751 20758 20752 20759 20769
subst 20751 20752 20728 20757 20770
refl 20747
law 20772
subst 20750 20746 20728 20771 20773
spec 3815 879 3816
subst 20727 20747 20729 20774 20775
subst 20727 20729 19632 20745 20776
refl 20723
law 20778
subst 20726 20722 19632 20777 20779
spec 5979 879 5980
subst 20721 20723 19633 20780 20781
refl 20718
law 20783
subst 20720 20713 19633 20782 20784
+ 1 20715
= 20716 20786
refl 20714
law 20788
subst 20787 5907 3403 6047 20789
subst 20717 20718 20632 20785 20790
spec 6054 879 6063
subst 20712 20714 20632 20791 20792
refl 20641
law 20794
subst 20711 20639 20632 20793 20795
subst 20645 20646 20633 20709 20796
+ 5977 19799
= 20327 20798
spec 6076 879 6077
spec 20799 20320 20800
subst 20631 20641 20633 20797 20801
subst 20631 20633 20426 20638 20802
* 20320 19642
* 20325 19610
= 20805 20327
refl 20804
law 20807
subst 20806 19642 20320 20381 20808
= 19611 20401
refl 20559
law 20811
subst 20810 19642 20320 20381 20812
subst 20628 20804 20629 20809 20813
subst 20628 20629 20426 20803 20814
refl 20561
law 20816
subst 20627 20559 20426 20815 20817
subst 20606 20607 20567 20625 20818
subst 20606 20567 20426 20569 20819
refl 20565
law 20821
subst 20605 20561 20426 20820 20822
subst 20566 20570 20567 20603 20823
subst 20566 20567 20426 20569 20824
+ 20565 20514
refl 20826
law 20827
subst 20558 20565 20426 20825 20828
subst 19631 20515 20428 20556 20829
subst 19631 20428 19640 20511 20830
subst 19631 19640 19661 20423 20831
subst 19609 0 1 3356 20832
intro 20833
mp 107 20834 6126
mp 19574 349 20835
intro 20836
+ 19575 6134
* 20838 20838
+ 19578 6139
* 20840 20840
+ 20839 20841
+ 18185 7990
* 20843 20843
+ 18188 7993
* 20845 20845
+ 20844 20846
* 0 20847
* 20845 20843
* 20843 20845
+ 20849 20850
* 356 20851
+ 20848 20852
+ 20842 20853
* 16591 9490
* 16593 9492
+ 20855 20856
+ 20854 20857
* 20840 20838
* 20838 20840
+ 20859 20860
* 356 20847
* 0 20851
+ 20862 20863
+ 20861 20864
* 16593 9490
* 16591 9492
+ 20866 20867
+ 20865 20868
= 20858 20869
+ 19575 6191
* 20871 20871
+ 19578 6196
* 20873 20873
+ 20872 20874
+ 18220 7990
* 20876 20876
+ 18223 7993
* 20878 20878
+ 20877 20879
* 0 20880
* 20878 20876
* 20876 20878
+ 20882 20883
* 356 20884
+ 20881 20885
+ 20875 20886
* 16591 9525
* 16593 9527
+ 20888 20889
+ 20887 20890
= 20891 1
* 1 19632
+ 20893 19636
+ 20893 20894
+ 18240 20895
+ 6230 20896
+ 19543 6242
+ 19540 6246
* 20898 20899
* 20899 20898
+ 20900 20901
+ 18251 7949
* 20903 20903
+ 18254 7952
* 20905 20905
+ 20904 20906
* 168 20907
* 20905 20903
* 20903 20905
+ 20909 20910
* 0 20911
+ 20908 20912
+ 20902 20913
* 16556 9554
* 16554 9556
+ 20915 20916
+ 20914 20917
* 20873 20871
* 20871 20873
+ 20919 20920
* 356 20880
* 0 20884
+ 20922 20923
+ 20921 20924
* 16593 9525
* 16591 9527
+ 20926 20927
+ 20925 20928
= 1 20929
= 20929 1
+ 20893 8051
+ 20893 20932
+ 18240 20933
+ 6230 19635
+ 20934 20935
* 5 19680
+ 20937 8103
+ 20937 20938
+ 18288 20939
+ 6305 3415
+ 20940 20941
= 20942 1
+ 6230 20895
+ 18240 20944
spec 18301 20895 18310
+ 20933 20935
+ 18240 20947
+ 20939 20941
+ 18288 20949
= 20950 18299
= 20949 1
+ 6230 20894
+ 20893 20953
+ 20937 6311
+ 20937 1
+ 6305 20956
= 20955 20957
* 17 19703
+ 20959 8
+ 20959 1
+ 5 20961
= 20960 20962
all 20963
spec 34 20893 349
spec 20964 6230 20965
spec 20958 20894 20966
+ 20932 20935
+ 20893 20968
+ 20938 20941
+ 20937 20970
= 20971 20956
= 20970 1
+ 6230 19636
+ 20893 20974
spec 20958 19636 20966
+ 8051 20935
+ 20893 20977
+ 8103 20941
+ 20937 20979
= 20980 20956
spec 9625 19635 9626
refl 20978
law 20983
subst 20981 20977 20974 20982 20984
+ 20938 1
+ 20937 8152
= 20986 20987
+ 20959 5
+ 20989 1
= 20990 20960
all 20991
spec 23 20893 349
spec 20992 8051 20993
spec 20988 20935 20994
subst 20973 20978 20975 20985 20995
subst 20973 20975 20953 20976 20996
refl 20969
law 20998
subst 20972 20968 20953 20997 20999
+ 20939 1
+ 20937 20986
= 21001 21002
spec 20992 20932 20993
spec 21003 20935 21004
subst 20952 20969 20954 21000 21005
subst 20952 20954 20944 20967 21006
refl 20948
law 21008
subst 20951 20947 20944 21007 21009
+ 20940 1
+ 18288 21001
= 21011 21012
spec 18382 20933 18383
spec 21013 20935 21014
subst 20943 20948 20945 21010 21015
subst 20943 20945 20897 20946 21016
+ 20934 20917
+ 20940 20928
= 21019 21011
= 20928 1
+ 19635 6230
spec 19770 6230 19771
+ 19635 20916
+ 3415 20927
= 21025 19768
= 20927 1
= 20927 9686
refl 20916
law 21029
subst 21028 16554 3411 16906 21030
subst 21027 9673 6418 9685 21031
subst 21027 6418 6230 6589 21032
refl 21024
law 21034
subst 21026 20916 6230 21033 21035
+ 1 20927
= 20928 21037
= 20926 1
* 251 9554
* 250 9525
= 21041 16999
refl 21040
law 21043
subst 21042 9554 239 9714 21044
= 20926 9718
refl 20915
law 21047
subst 21046 16556 251 17038 21048
subst 21039 21040 19789 21045 21049
subst 21039 19789 19635 19863 21050
refl 20917
law 21052
subst 21038 20915 19635 21051 21053
subst 21021 21024 21022 21036 21054
subst 21021 21022 20935 21023 21055
refl 21018
law 21057
subst 21020 20917 20935 21056 21058
+ 1 20928
= 20929 21060
= 20925 1
+ 20893 20893
+ 18240 8051
+ 21063 21064
+ 20937 20937
+ 18288 8103
+ 21066 21067
= 21068 1
+ 18240 20932
+ 20893 21070
+ 20937 18299
+ 18288 20956
= 21072 21073
spec 20964 18240 20965
spec 21074 20932 21075
+ 20893 21064
+ 20893 21077
+ 20937 21067
+ 20937 21079
= 21080 20956
spec 21074 8051 21075
refl 21078
law 21083
subst 21081 21077 21070 21082 21084
+ 21066 1
+ 20937 20956
= 21086 21087
spec 20992 20893 20993
spec 21088 21064 21089
subst 21069 21078 21071 21085 21090
subst 21069 21071 20934 21076 21091
+ 21063 20913
+ 21066 20924
= 21094 21086
= 20924 1
+ 21064 0
add0 21064
law 21098
+ 21064 20912
+ 21067 20923
+ 21067 1
= 21101 21102
= 20923 1
* 1 19978
+ 21105 21105
* 0 21106
spec 49 21106 349
= 20923 48
= 20884 1
+ 21105 20910
* 5 19984
+ 21112 20883
+ 21112 1
= 21113 21114
= 20883 1
* 1952 1800
* 4332 1807
= 21118 1
* 1 20198
* 5 20200
= 21121 59
refl 21120
law 21123
subst 21122 20198 19978 20223 21124
spec 18845 1800 18846
subst 21119 21120 21105 21125 21126
* 1952 20905
* 4332 20878
= 21129 18843
= 20878 1
= 20878 8511
refl 20905
law 21133
subst 21132 18254 0 18469 21134
subst 21131 8492 8490 8510 21135
subst 21131 8490 1800 8491 21136
refl 21128
law 21138
subst 21130 20905 1800 21137 21139
* 1 20878
= 20883 21141
= 20876 1
+ 1952 0
add0 1952
law 21145
+ 1952 7949
+ 4332 7990
= 21148 18483
refl 21147
law 21150
subst 21149 7949 0 8533 21151
= 20876 8537
refl 20903
law 21154
subst 21153 18251 1952 18505 21155
subst 21143 21147 21144 21152 21156
subst 21143 21144 1952 21146 21157
refl 20910
law 21159
subst 21142 20903 1952 21158 21160
subst 21116 21128 21117 21140 21161
subst 21116 21117 21105 21127 21162
refl 21111
law 21164
subst 21115 20910 21105 21163 21165
+ 1 20883
= 20884 21167
= 20882 1
* 1800 1952
* 1807 4332
= 21171 1
* 17 18768
* 128 18770
= 21174 1
* 748 397
spec 9988 397 9989
* 70 397
* 296 227
= 21179 17123
refl 21178
law 21181
subst 21180 70 748 2445 21182
= 1 21179
spec 3655 397 9998
subst 21184 21178 21173 21185 21182
subst 21175 21178 21176 21183 21186
subst 21175 21176 21105 21177 21187
* 17 18786
* 128 18788
= 21190 293
refl 21189
law 21192
subst 21191 18786 18768 18804 21193
spec 8590 1952 8591
subst 21172 21189 21173 21194 21195
subst 21172 21173 21105 21188 21196
* 1800 20903
* 1807 20876
= 21199 8588
refl 21198
law 21201
subst 21200 20903 1952 21158 21202
* 1 20876
= 20882 21204
refl 20909
law 21206
subst 21205 20905 1800 21137 21207
subst 21169 21198 21170 21203 21208
subst 21169 21170 21105 21197 21209
refl 20911
law 21211
subst 21168 20909 21105 21210 21212
subst 21110 21111 21106 21166 21213
refl 20912
law 21215
subst 21109 20911 21106 21214 21216
subst 21104 21107 0 21108 21217
refl 21100
law 21219
subst 21103 20912 0 21218 21220
+ 1 20923
= 20924 21222
= 20922 1
+ 18551 8623
* 168 21225
+ 4465 8627
* 356 21227
= 21228 1
+ 18563 8631
+ 18566 8633
= 21231 1
+ 18240 8631
+ 18288 8633
= 21234 18299
refl 21233
law 21236
subst 21235 8631 8051 8694 21237
= 21231 8698
refl 21230
law 21240
subst 21239 18563 18240 18687 21241
subst 21232 21233 21064 21238 21242
spec 18695 8623 18696
subst 21229 21230 21064 21243 21244
= 20922 861
= 20880 1
+ 18551 20906
+ 4465 20879
= 21249 18692
= 20879 1
* 1800 20905
* 1807 20878
= 21253 8588
refl 21252
law 21255
subst 21254 20905 1800 21137 21256
= 20879 21141
refl 20906
law 21259
subst 21258 20905 1800 21137 21260
subst 21251 21252 8712 21257 21261
subst 21251 8712 8623 8742 21262
refl 21248
law 21264
subst 21250 20906 8623 21263 21265
+ 1 20879
= 20880 21267
= 20877 1
* 1952 20903
* 4332 20876
= 21271 18843
refl 21270
law 21273
subst 21272 20903 1952 21158 21274
= 20877 21204
refl 20904
law 21277
subst 21276 20903 1952 21158 21278
subst 21269 21270 18827 21275 21279
subst 21269 18827 18551 18876 21280
refl 20907
law 21282
subst 21268 20904 18551 21281 21283
subst 21247 21248 21225 21266 21284
refl 20908
law 21286
subst 21246 20907 21225 21285 21287
subst 21224 21226 21064 21245 21288
refl 20913
law 21290
subst 21223 20908 21064 21289 21291
subst 21096 21100 21097 21221 21292
subst 21096 21097 21064 21099 21293
refl 21093
law 21295
subst 21095 20913 21064 21294 21296
+ 1 20924
= 20925 21298
= 20921 1
+ 20893 20901
+ 20937 20920
= 21302 20956
= 20920 1
* 879 7171
* 2070 7173
= 21306 1
* 17 19337
* 128 19339
= 21309 1
* 748 16708
spec 9988 16708 9989
* 70 16708
* 296 16761
= 21314 17627
refl 21313
law 21316
subst 21315 70 748 2445 21317
= 1 21314
spec 3655 16708 9998
subst 21319 21313 21308 21320 21317
subst 21310 21313 21311 21318 21321
subst 21310 21311 20893 21312 21322
* 17 19355
* 128 19357
= 21325 293
refl 21324
law 21327
subst 21326 19355 19337 19380 21328
spec 19801 7171 19802
subst 21307 21324 21308 21329 21330
subst 21307 21308 20893 21323 21331
* 879 20898
* 2070 20873
= 21334 19799
= 20873 1
= 20873 7309
refl 20898
law 21338
subst 21337 19543 0 20337 21339
subst 21336 7232 7230 7308 21340
subst 21336 7230 7171 7231 21341
refl 21333
law 21343
subst 21335 20898 7171 21342 21344
* 1 20873
= 20920 21346
= 20871 1
+ 879 0
add0 879
law 21350
+ 879 6246
+ 2070 6191
= 21353 2288
refl 21352
law 21355
subst 21354 6246 0 7352 21356
= 20871 7356
refl 20899
law 21359
subst 21358 19540 879 20376 21360
subst 21348 21352 21349 21357 21361
subst 21348 21349 879 21351 21362
refl 20901
law 21364
subst 21347 20899 879 21363 21365
subst 21304 21333 21305 21345 21366
subst 21304 21305 20893 21332 21367
refl 21301
law 21369
subst 21303 20901 20893 21368 21370
+ 1 20920
= 20921 21372
= 20919 1
* 7171 879
* 7173 2070
= 21376 1
* 1 20722
* 5 20724
= 21379 59
refl 21378
law 21381
subst 21380 20722 19632 20777 21382
spec 7385 879 7386
subst 21377 21378 20893 21383 21384
* 7171 20899
* 7173 20871
= 21387 7383
refl 21386
law 21389
subst 21388 20899 879 21363 21390
* 1 20871
= 20919 21392
refl 20900
law 21394
subst 21393 20898 7171 21342 21395
subst 21374 21386 21375 21391 21396
subst 21374 21375 20893 21385 21397
refl 20902
law 21399
subst 21373 20900 20893 21398 21400
subst 21300 21301 21063 21371 21401
refl 20914
law 21403
subst 21299 20902 21063 21402 21404
subst 21062 21093 21065 21297 21405
subst 21062 21065 20934 21092 21406
refl 20918
law 21408
subst 21061 20914 20934 21407 21409
subst 20931 21018 20936 21059 21410
subst 20931 20936 20897 21017 21411
subst 20930 20918 20897 21412 21409
+ 20893 19635
+ 20893 21414
+ 6230 21415
+ 21416 21064
+ 20937 3415
+ 20937 21418
+ 6305 21419
+ 21420 21067
= 21421 1
+ 21415 21064
+ 6230 21423
+ 21419 21067
+ 6305 21425
= 21426 6311
= 21425 1
+ 18240 20894
+ 20893 21429
spec 21074 20894 21075
+ 21414 21064
+ 20893 21432
+ 21418 21067
+ 20937 21434
= 21435 20956
= 21434 1
+ 18240 19636
+ 20893 21438
spec 21074 19636 21075
+ 19635 21064
+ 20893 21441
+ 3415 21067
+ 20937 21443
= 21444 20956
= 21443 1
+ 18240 20463
+ 18288 20465
= 21448 18299
refl 21447
law 21450
subst 21449 20463 19636 20468 21451
+ 3415 18299
+ 18288 19768
= 21453 21454
spec 20478 18240 20479
spec 21455 8051 21456
subst 21446 21447 21438 21452 21457
refl 21442
law 21459
subst 21445 21441 21438 21458 21460
+ 21418 1
+ 20937 19768
= 21462 21463
spec 20992 19635 20993
spec 21464 21064 21465
subst 21437 21442 21439 21461 21466
subst 21437 21439 21429 21440 21467
refl 21433
law 21469
subst 21436 21432 21429 21468 21470
+ 21419 1
+ 20937 21462
= 21472 21473
spec 20992 21414 20993
spec 21474 21064 21475
subst 21428 21433 21430 21471 21476
subst 21428 21430 20896 21431 21477
refl 21424
law 21479
subst 21427 21423 20896 21478 21480
+ 21420 1
+ 6305 21472
= 21482 21483
spec 7494 21415 7495
spec 21484 21064 21485
subst 21422 21424 20897 21481 21486
* 16554 9554
* 16556 9556
+ 21488 21489
+ 21416 21490
+ 21420 20890
= 21492 21482
= 20890 1
+ 8051 18240
spec 9084 18240 9085
+ 8051 21489
+ 8103 20889
= 21498 8152
= 20889 1
* 251 9556
* 250 9527
= 21502 16999
refl 21501
law 21504
subst 21503 9556 6417 9682 21505
= 20889 9686
refl 21489
law 21508
subst 21507 16556 251 17038 21509
subst 21500 21501 19119 21506 21510
subst 21500 19119 18240 19213 21511
refl 21497
law 21513
subst 21499 21489 18240 21512 21514
+ 1 20889
= 20890 21516
= 20888 1
= 20888 9718
refl 21488
law 21520
subst 21519 16554 3411 16906 21521
subst 21518 10342 9109 10347 21522
subst 21518 9109 8051 9241 21523
refl 21490
law 21525
subst 21517 21488 8051 21524 21526
subst 21494 21497 21495 21515 21527
subst 21494 21495 21064 21496 21528
refl 21491
law 21530
subst 21493 21490 21064 21529 21531
+ 1 20890
= 20891 21533
* 20899 20899
* 20898 20898
+ 21535 21536
* 0 20907
* 168 20911
+ 21538 21539
+ 21537 21540
= 20887 1
+ 20935 21063
+ 20941 21066
= 21544 1
+ 19635 21063
+ 6230 21546
+ 3415 21066
+ 6305 21548
= 21549 6311
= 21548 1
+ 19635 20893
+ 20893 21552
+ 3415 20937
+ 20937 21554
= 21555 20956
spec 19770 20893 19771
refl 21553
law 21558
subst 21556 21552 21414 21557 21559
+ 3415 20956
= 21561 21463
spec 20478 20893 20479
spec 21562 20893 21563
subst 21551 21553 21415 21560 21564
refl 21547
law 21566
subst 21550 21546 21415 21565 21567
+ 20941 1
+ 6305 19768
= 21569 21570
spec 7494 19635 7495
spec 21571 21063 21572
subst 21545 21547 21416 21568 21573
+ 20935 21540
+ 20941 20886
= 21576 21569
= 20886 1
+ 0 21063
spec 3 21063 349
+ 0 21539
+ 0 20885
= 21582 2
= 20885 1
* 168 21106
+ 21112 21112
* 356 21586
= 21587 1
* 168 21105
+ 21589 21589
* 356 21112
+ 21591 21591
= 21592 1
+ 20893 21589
+ 20937 21591
= 21595 20956
= 21591 1
* 1 20022
* 5 20024
= 21599 59
refl 21598
law 21601
subst 21600 20022 19632 20047 21602
* 6416 19978
spec 6541 19978 6542
* 795 19978
* 856 19984
= 21607 20055
refl 21606
law 21609
subst 21608 795 6416 6547 21610
= 1 21607
spec 6554 19978 6555
subst 21612 21606 21589 21613 21610
subst 21597 21606 21604 21611 21614
subst 21597 21604 21598 21605 21615
subst 21597 21598 20893 21603 21616
refl 21594
law 21618
subst 21596 21589 20893 21617 21619
+ 1 21591
= 21592 21621
refl 21590
law 21623
subst 21622 21589 20893 21617 21624
subst 21593 21594 21063 21620 21625
* 356 21114
+ 21591 861
= 21627 21628
spec 4657 21105 4658
spec 21629 21105 21630
subst 21588 21590 21063 21626 21631
= 20885 861
refl 21539
law 21634
subst 21633 20911 21106 21214 21635
subst 21584 21585 21063 21632 21636
refl 21581
law 21638
subst 21583 21539 21063 21637 21639
+ 1 20885
= 20886 21641
= 20881 1
* 0 21225
spec 49 21225 349
= 20881 48
refl 21538
law 21647
subst 21646 20907 21225 21285 21648
subst 21643 21644 0 21645 21649
refl 21540
law 21651
subst 21642 21538 0 21650 21652
subst 21578 21581 21579 21640 21653
subst 21578 21579 21063 21580 21654
refl 21575
law 21656
subst 21577 21540 21063 21655 21657
+ 1 20886
= 20887 21659
= 20875 1
+ 19635 21536
+ 3415 20874
= 21663 19768
= 20874 1
* 7171 20898
* 7173 20873
= 21667 7383
refl 21666
law 21669
subst 21668 20898 7171 21342 21670
= 20874 21346
refl 21536
law 21673
subst 21672 20898 7171 21342 21674
subst 21665 21666 7778 21671 21675
subst 21665 7778 6230 7823 21676
refl 21662
law 21678
subst 21664 21536 6230 21677 21679
+ 1 20874
= 20875 21681
= 20872 1
* 879 20899
* 2070 20871
= 21685 19799
refl 21684
law 21687
subst 21686 20899 879 21363 21688
= 20872 21392
refl 21535
law 21691
subst 21690 20899 879 21363 21692
subst 21683 21684 19822 21689 21693
subst 21683 19822 19635 20659 21694
refl 21537
law 21696
subst 21682 21535 19635 21695 21697
subst 21661 21662 21022 21680 21698
subst 21661 21022 20935 21023 21699
refl 21541
law 21701
subst 21660 21537 20935 21700 21702
subst 21542 21575 21543 21658 21703
subst 21542 21543 21416 21574 21704
+ 21541 21490
refl 21706
law 21707
subst 21534 21541 21416 21705 21708
subst 20892 21491 21417 21532 21709
subst 20892 21417 20897 21487 21710
subst 20892 20897 20918 21413 21711
subst 20870 0 5 6186 21712
mp 19574 349 21713
intro 21714
mp 3254 20837 21715
intro 21716
dne 21717
subst 19539 0 128 7941 21718
mp 16571 349 21719
intro 21720
mp 3132 19504 21721
intro 21722
dne 21723
subst 16536 0 147 3130 21724
intro 21725
mp 3064 21726 10634
mp 16495 349 21727
intro 21728
+ 16496 10642
* 21730 21730
+ 16499 10647
* 21732 21732
+ 21731 21733
+ 16503 10651
* 21735 21735
+ 16506 10654
* 21737 21737
+ 21736 21738
* 0 21739
* 21737 21735
* 21735 21737
+ 21741 21742
* 356 21743
+ 21740 21744
+ 21734 21745
+ 16517 10669
* 21747 2989
+ 16520 10674
* 21749 2997
+ 21748 21750
+ 21746 21751
* 21732 21730
* 21730 21732
+ 21753 21754
* 356 21739
* 0 21743
+ 21756 21757
+ 21755 21758
* 21749 2989
* 21747 2997
+ 21760 21761
+ 21759 21762
= 21752 21763
+ 16455 10699
* 21765 21765
+ 16458 10704
* 21767 21767
+ 21766 21768
+ 16462 10708
* 21770 21770
+ 16465 10711
* 21772 21772
+ 21771 21773
* 0 21774
* 21772 21770
* 21770 21772
+ 21776 21777
* 168 21778
+ 21775 21779
+ 21769 21780
+ 16476 10726
* 21782 2934
+ 16479 10731
* 21784 2941
+ 21783 21785
+ 21781 21786
* 21767 21765
* 21765 21767
+ 21788 21789
* 168 21774
* 0 21778
+ 21791 21792
+ 21790 21793
* 21784 2934
* 21782 2941
+ 21795 21796
+ 21794 21797
= 21787 21798
+ 16572 10752
* 21800 21800
+ 16575 10757
* 21802 21802
+ 21801 21803
+ 16503 10761
* 21805 21805
+ 16506 10764
* 21807 21807
+ 21806 21808
* 0 21809
* 21807 21805
* 21805 21807
+ 21811 21812
* 356 21813
+ 21810 21814
+ 21804 21815
+ 16517 10779
* 21817 3227
+ 16520 10784
* 21819 3234
+ 21818 21820
+ 21816 21821
* 21802 21800
* 21800 21802
+ 21823 21824
* 356 21809
* 0 21813
+ 21826 21827
+ 21825 21828
* 21819 3227
* 21817 3234
+ 21830 21831
+ 21829 21832
= 21822 21833
+ 16609 10699
* 21835 21835
+ 16612 10704
* 21837 21837
+ 21836 21838
+ 16462 10806
* 21840 21840
+ 16465 10809
* 21842 21842
+ 21841 21843
* 0 21844
* 21842 21840
* 21840 21842
+ 21846 21847
* 168 21848
+ 21845 21849
+ 21839 21850
* 21782 3277
* 21784 3281
+ 21852 21853
+ 21851 21854
* 21837 21835
* 21835 21837
+ 21856 21857
* 168 21844
* 0 21848
+ 21859 21860
+ 21858 21861
* 21784 3277
* 21782 3281
+ 21863 21864
+ 21862 21865
= 21855 21866
+ 16644 10840
* 21868 21868
+ 16647 10845
* 21870 21870
+ 21869 21871
+ 16651 10849
* 21873 21873
+ 16654 10852
* 21875 21875
+ 21874 21876
* 0 21877
* 21875 21873
* 21873 21875
+ 21879 21880
* 356 21881
+ 21878 21882
+ 21872 21883
* 21817 3331
* 21819 3337
+ 21885 21886
+ 21884 21887
* 21870 21868
* 21868 21870
+ 21889 21890
* 356 21877
* 0 21881
+ 21892 21893
+ 21891 21894
* 21819 3331
* 21817 3337
+ 21896 21897
+ 21895 21898
= 21888 21899
+ 16644 10883
* 21901 21901
+ 16647 10888
* 21903 21903
+ 21902 21904
+ 16686 10849
* 21906 21906
+ 16689 10852
* 21908 21908
+ 21907 21909
* 0 21910
* 21908 21906
* 21906 21908
+ 21912 21913
* 356 21914
+ 21911 21915
+ 21905 21916
* 21817 3390
* 21819 3395
+ 21918 21919
+ 21917 21920
= 21921 1
* 147 2098
* 128 21923
* 5 21924
+ 10916 8627
+ 21925 21926
+ 21925 21927
+ 16707 21928
+ 10910 21929
+ 16612 10926
+ 16609 10930
* 21931 21932
* 21932 21931
+ 21933 21934
+ 16721 10806
* 21936 21936
+ 16724 10809
* 21938 21938
+ 21937 21939
* 168 21940
* 21938 21936
* 21936 21938
+ 21942 21943
* 0 21944
+ 21941 21945
+ 21935 21946
* 21784 3454
* 21782 3459
+ 21948 21949
+ 21947 21950
* 21903 21901
* 21901 21903
+ 21952 21953
* 356 21910
* 0 21914
+ 21955 21956
+ 21954 21957
* 21819 3390
* 21817 3395
+ 21959 21960
+ 21958 21961
= 1 21962
= 21962 1
+ 21925 10916
+ 21925 21965
+ 16707 21966
+ 10910 8627
+ 21967 21968
* 145 16757
* 147 21970
* 17 21971
+ 21972 10975
+ 21972 21973
+ 16760 21974
+ 10982 16768
+ 21975 21976
= 21977 1
+ 10910 21928
+ 16707 21979
+ 16760 10988
+ 10982 16775
= 21981 21982
spec 16786 10910 16787
spec 21983 21928 21984
+ 21966 21968
+ 16707 21986
+ 21974 21976
+ 16760 21988
= 21989 16775
= 21988 1
+ 10910 21927
+ 21925 21992
+ 21972 10988
+ 21972 1
+ 10982 21995
= 21994 21996
* 173 16778
* 145 21998
* 128 21999
+ 22000 8
+ 22000 1
+ 5 22002
= 22001 22003
all 22004
spec 34 21925 349
spec 22005 10910 22006
spec 21997 21927 22007
+ 21965 21968
+ 21925 22009
+ 21973 21976
+ 21972 22011
= 22012 21995
= 22011 1
+ 10910 21926
+ 21925 22015
spec 21997 21926 22007
+ 10916 21968
+ 21925 22018
+ 10975 21976
+ 21972 22020
= 22021 21995
spec 11034 8627 11045
refl 22019
law 22024
subst 22022 22018 22015 22023 22025
+ 21973 1
+ 21972 11032
= 22027 22028
+ 22000 5
+ 22030 1
= 22031 22001
all 22032
spec 23 21925 349
spec 22033 10916 22034
spec 22029 21968 22035
subst 22014 22019 22016 22026 22036
subst 22014 22016 21992 22017 22037
refl 22010
law 22039
subst 22013 22009 21992 22038 22040
+ 21974 1
+ 21972 22027
= 22042 22043
spec 22033 21965 22034
spec 22044 21968 22045
subst 21991 22010 21993 22041 22046
subst 21991 21993 21979 22008 22047
refl 21987
law 22049
subst 21990 21986 21979 22048 22050
+ 21975 1
+ 16760 22042
= 22052 22053
spec 16862 21966 16863
spec 22054 21968 22055
subst 21978 21987 21980 22051 22056
subst 21978 21980 21930 21985 22057
+ 21967 21950
+ 21975 21961
= 22060 22052
= 21961 1
+ 8627 10910
spec 16875 10910 16876
+ 8627 21949
+ 16768 21960
= 22066 16873
= 21960 1
= 21960 3949
= 21817 1
= 21817 11318
refl 21782
law 22072
subst 22071 16476 0 16901 22073
subst 22070 11228 11226 11317 22074
subst 22070 11226 10914 11227 22075
refl 21949
law 22077
subst 22069 21782 10914 22076 22078
subst 22068 11218 11092 11223 22079
subst 22068 11092 10910 11217 22080
refl 22065
law 22082
subst 22067 21949 10910 22081 22083
+ 1 21960
= 21961 22085
= 21959 1
= 21959 4243
= 21819 1
+ 251 10731
+ 250 10784
= 22091 17019
refl 22090
law 22093
subst 22092 10731 0 11368 22094
= 21819 11372
refl 21784
law 22097
subst 22096 16479 251 17033 22098
subst 22089 22090 17014 22095 22099
subst 22089 17014 251 17016 22100
refl 21948
law 22102
subst 22088 21784 251 22101 22103
subst 22087 17006 16918 17011 22104
subst 22087 16918 8627 17005 22105
refl 21950
law 22107
subst 22086 21948 8627 22106 22108
subst 22062 22065 22063 22084 22109
subst 22062 22063 21968 22064 22110
refl 22059
law 22112
subst 22061 21950 21968 22111 22113
+ 1 21961
= 21962 22115
= 21958 1
+ 0 21967
spec 3 21967 349
+ 0 21946
+ 0 21957
= 22121 2
= 21957 1
+ 21967 0
add0 21967
law 22125
+ 21967 21945
+ 21975 21956
= 22128 22052
= 21956 1
= 21956 48
= 21914 1
+ 0 21943
+ 0 21913
= 22134 2
= 21913 1
+ 2056 418
* 0 22137
spec 49 22137 349
* 0 21938
* 0 21908
= 22141 48
= 21908 1
+ 2056 10809
+ 2067 10852
= 22145 2201
refl 22144
law 22147
subst 22146 10809 418 11510 22148
= 21908 11514
refl 21938
law 22151
subst 22150 16724 2056 17185 22152
subst 22143 22144 22137 22149 22153
refl 22140
law 22155
subst 22142 21938 22137 22154 22156
* 1 21908
= 21913 22158
= 21906 1
= 21906 11545
refl 21936
law 22162
subst 22161 16721 0 17209 22163
subst 22160 13055 1597 13060 22164
subst 22160 1597 0 1599 22165
refl 21943
law 22167
subst 22159 21936 0 22166 22168
subst 22136 22140 22138 22157 22169
subst 22136 22138 0 22139 22170
refl 22133
law 22172
subst 22135 21943 0 22171 22173
+ 1 21913
= 21914 22175
= 21912 1
* 22137 0
mul0 22137
law 22179
* 22137 21936
+ 2067 233
* 22182 21906
* 22182 1
= 22183 22184
refl 22181
law 22186
subst 22185 21936 0 22166 22187
* 1 21906
= 21912 22189
refl 21942
law 22191
subst 22190 21938 22137 22154 22192
subst 22177 22181 22178 22188 22193
subst 22177 22178 0 22180 22194
refl 21944
law 22196
subst 22176 21942 0 22195 22197
subst 22132 22133 1597 22174 22198
subst 22132 1597 0 1599 22199
refl 21945
law 22201
subst 22131 21944 0 22200 22202
subst 22130 1348 0 1630 22203
refl 22127
law 22205
subst 22129 21945 0 22204 22206
+ 1 21956
= 21957 22208
= 21955 1
* 128 1810
* 5 22211
+ 22212 11642
+ 22212 22213
+ 17293 22214
* 168 22215
* 147 1822
* 17 22217
+ 22218 11646
+ 22218 22219
+ 8053 22220
* 356 22221
= 22222 1
* 168 22214
+ 17299 22224
* 356 22220
+ 17301 22226
= 22227 1
+ 16707 22224
+ 16760 22226
= 22230 16775
= 22226 1
* 168 22212
* 168 22213
+ 22233 22234
* 356 22218
* 356 22219
+ 22236 22237
= 22238 1
+ 21925 22234
+ 21972 22237
= 22241 21995
= 22237 1
+ 22233 11650
+ 22236 11652
= 22245 1
+ 21925 11650
+ 21972 11652
= 22248 21995
refl 22247
law 22250
subst 22249 11650 10916 11703 22251
= 22245 11707
= 22236 1
* 168 22211
* 5 22255
* 356 22217
* 17 22257
= 22258 70
= 22257 1
* 168 1810
* 128 22261
* 356 1822
* 147 22263
= 22264 184
= 22263 1
* 147 536
* 145 615
= 22268 188
refl 22267
law 22270
subst 22269 536 2098 17327 22271
* 10486 173
spec 11203 173 11204
* 456 173
* 537 172
= 22276 6824
refl 22275
law 22278
subst 22277 456 10486 11274 22279
= 1 22276
spec 11289 173 11290
subst 22281 22275 22261 22282 22279
subst 22266 22275 22273 22280 22283
subst 22266 22273 22267 22274 22284
subst 22266 22267 21923 22272 22285
refl 22262
law 22287
subst 22265 22261 21923 22286 22288
* 4528 1810
spec 4532 1810 4533
* 464 1810
* 545 1822
= 22293 6829
refl 22292
law 22295
subst 22294 464 4528 4539 22296
= 1 22293
spec 4546 1810 4547
subst 22298 22292 22255 22299 22296
subst 22260 22292 22290 22297 22300
subst 22260 22290 22262 22291 22301
subst 22260 22262 21924 22289 22302
refl 22256
law 22304
subst 22259 22255 21924 22303 22305
* 3629 22211
spec 3765 22211 3766
* 791 22211
* 848 22217
* 1 22217
= 22310 22311
refl 22309
law 22313
subst 22312 791 3629 3774 22314
= 1 22310
spec 3781 22211 3787
subst 22316 22309 22233 22317 22314
subst 22254 22309 22307 22315 22318
subst 22254 22307 22256 22308 22319
subst 22254 22256 21925 22306 22320
refl 22244
law 22322
subst 22253 22233 21925 22321 22323
subst 22246 22247 21965 22252 22324
+ 22218 1
* 356 22326
+ 22236 861
= 22327 22328
spec 4657 22212 4658
spec 22329 11642 22330
subst 22243 22244 21965 22325 22331
refl 22240
law 22333
subst 22242 22234 21965 22332 22334
+ 1 22237
= 22238 22336
refl 22235
law 22338
subst 22337 22233 21925 22321 22339
subst 22239 22240 21966 22335 22340
spec 22329 22213 22330
subst 22232 22235 21966 22341 22342
refl 22229
law 22344
subst 22231 22224 21966 22343 22345
+ 1 22226
= 22227 22347
refl 22225
law 22349
subst 22348 17299 16707 17387 22350
subst 22228 22229 21967 22346 22351
spec 17395 22214 17396
subst 22223 22225 21967 22352 22353
= 21955 861
= 21910 1
+ 0 22215
spec 3 22215 349
+ 0 21939
+ 0 21909
= 22360 2
= 21909 1
* 22137 22137
* 22182 22182
= 22364 1
+ 17293 22212
+ 22366 22213
+ 8053 22218
+ 22368 1
+ 8053 22326
= 22369 22370
spec 20120 22212 20121
spec 22371 22213 22372
* 2056 22137
* 418 22137
+ 22374 22375
* 2067 22182
* 233 22182
+ 22377 22378
= 22379 1
+ 22366 22375
+ 22368 22378
= 22382 22369
= 22378 1
* 418 2056
+ 22385 11721
* 233 2067
+ 22387 11722
= 22388 1
+ 22212 11721
+ 22218 11722
= 22391 22326
refl 22390
law 22393
subst 22392 11721 11642 11751 22394
= 22388 13247
= 22387 1
* 5 1810
* 128 22398
* 147 8438
= 22400 1
* 2381 1810
spec 4881 1810 4882
* 296 1810
* 207 1822
= 22405 6829
refl 22404
law 22407
subst 22406 296 2381 2453 22408
= 1 22405
spec 4893 1810 4894
subst 22410 22404 22399 22411 22408
subst 22401 22404 22402 22409 22412
subst 22401 22402 22212 22403 22413
* 147 2056
* 128 22415
* 145 2067
* 147 22417
= 22418 184
= 22417 1
* 2049 173
spec 11111 173 11112
* 187 173
* 215 172
= 22424 6824
refl 22423
law 22426
subst 22425 187 2049 2329 22427
= 1 22424
spec 11124 173 11127
subst 22429 22423 22415 22430 22427
subst 22420 22423 22421 22428 22431
subst 22420 22421 22398 22422 22432
refl 22416
law 22434
subst 22419 22415 22398 22433 22435
spec 11609 2056 11610
subst 22397 22416 22399 22436 22437
subst 22397 22399 22212 22414 22438
refl 22386
law 22440
subst 22396 22385 22212 22439 22441
subst 22389 22390 22213 22395 22442
* 233 2201
+ 22387 11607
= 22444 22445
spec 13305 2056 13306
spec 22446 418 22447
subst 22384 22386 22213 22443 22448
refl 22381
law 22450
subst 22383 22375 22213 22449 22451
+ 1 22378
= 22379 22453
= 22377 1
* 2056 418
+ 17407 22456
* 2067 233
+ 8299 22458
= 22459 1
+ 17293 22456
+ 8053 22458
= 22462 17392
= 22458 1
* 173 418
* 5 22465
* 172 233
* 17 22467
= 22468 70
= 22467 1
* 128 375
* 147 466
= 22472 184
spec 16937 147 16938
refl 22471
law 22475
subst 22473 375 1810 22474 22476
* 1807 147
spec 16932 147 16933
* 194 147
* 364 145
= 22481 1961
refl 22480
law 22483
subst 22482 194 1807 16939 22484
= 1 22481
spec 16946 147 16949
subst 22486 22480 22465 22487 22484
subst 22470 22480 22478 22485 22488
subst 22470 22478 22471 22479 22489
subst 22470 22471 22211 22477 22490
refl 22466
law 22492
subst 22469 22465 22211 22491 22493
spec 17261 418 17262
subst 22464 22466 22212 22494 22495
refl 22461
law 22497
subst 22463 22456 22212 22496 22498
+ 1 22458
= 22459 22500
refl 22457
law 22502
subst 22501 17407 17293 17433 22503
subst 22460 22461 22366 22499 22504
spec 20240 418 20247
subst 22455 22457 22366 22505 22506
refl 22376
law 22508
subst 22454 22374 22366 22507 22509
subst 22380 22381 22367 22452 22510
+ 17259 11607
= 22184 22512
spec 20260 418 20261
spec 22513 22137 22514
subst 22365 22376 22367 22511 22515
subst 22365 22367 22215 22373 22516
* 22137 21938
* 22182 21908
= 22519 22184
refl 22518
law 22521
subst 22520 21938 22137 22154 22522
= 21909 22158
refl 21939
law 22525
subst 22524 21938 22137 22154 22526
subst 22362 22518 22363 22523 22527
subst 22362 22363 22215 22517 22528
refl 22359
law 22530
subst 22361 21939 22215 22529 22531
+ 1 21909
= 21910 22533
= 21907 1
* 0 21936
* 0 21906
= 22537 48
refl 22536
law 22539
subst 22538 21936 0 22166 22540
= 21907 22189
refl 21937
law 22543
subst 22542 21936 0 22166 22544
subst 22535 22536 1348 22541 22545
subst 22535 1348 0 1630 22546
refl 21940
law 22548
subst 22534 21937 0 22547 22549
subst 22356 22359 22357 22532 22550
subst 22356 22357 22215 22358 22551
refl 21941
law 22553
subst 22355 21940 22215 22552 22554
subst 22210 22216 21967 22354 22555
refl 21946
law 22557
subst 22209 21941 21967 22556 22558
subst 22123 22127 22124 22207 22559
subst 22123 22124 21967 22126 22560
refl 22120
law 22562
subst 22122 21946 21967 22561 22563
+ 1 21957
= 21958 22565
= 21954 1
+ 0 21934
+ 0 21953
= 22569 2
= 21953 1
+ 11805 1807
* 0 22572
spec 49 22572 349
* 0 21931
* 0 21903
= 22576 48
= 21903 1
+ 1807 11805
spec 18954 11805 18955
+ 1807 10926
+ 1819 10888
= 22582 1891
refl 22581
law 22584
subst 22583 10926 11805 11966 22585
= 21903 11970
refl 21931
law 22588
subst 22587 16612 1807 17579 22589
subst 22578 22581 22579 22586 22590
subst 22578 22579 22572 22580 22591
refl 22575
law 22593
subst 22577 21931 22572 22592 22594
* 1 21903
= 21953 22596
= 21901 1
= 21901 12017
refl 21932
law 22600
subst 22599 16609 0 17598 22601
subst 22598 14924 1597 14929 22602
subst 22598 1597 0 1599 22603
refl 21934
law 22605
subst 22597 21932 0 22604 22606
subst 22571 22575 22573 22595 22607
subst 22571 22573 0 22574 22608
refl 22568
law 22610
subst 22570 21934 0 22609 22611
+ 1 21953
= 21954 22613
= 21952 1
* 22572 0
mul0 22572
law 22617
* 22572 21932
+ 11807 1819
* 22620 21901
* 22620 1
= 22621 22622
refl 22619
law 22624
subst 22623 21932 0 22604 22625
* 1 21901
= 21952 22627
refl 21933
law 22629
subst 22628 21931 22572 22592 22630
subst 22615 22619 22616 22626 22631
subst 22615 22616 0 22618 22632
refl 21935
law 22634
subst 22614 21933 0 22633 22635
subst 22567 22568 1597 22612 22636
subst 22567 1597 0 1599 22637
refl 21947
law 22639
subst 22566 21935 0 22638 22640
subst 22117 22120 22118 22564 22641
subst 22117 22118 21967 22119 22642
refl 21951
law 22644
subst 22116 21947 21967 22643 22645
subst 21964 22059 21969 22114 22646
subst 21964 21969 21930 22058 22647
subst 21963 21951 21930 22648 22645
+ 21925 8627
+ 21925 22650
+ 10910 22651
+ 16707 10916
+ 22652 22653
+ 21972 16768
+ 21972 22655
+ 10982 22656
+ 16760 10975
+ 22657 22658
= 22659 1
+ 22651 22653
+ 10910 22661
+ 22656 22658
+ 10982 22663
= 22664 10988
= 22663 1
+ 16707 21927
+ 21925 22667
+ 21972 16775
+ 16760 21995
= 22669 22670
spec 22005 16707 22006
spec 22671 21927 22672
+ 22650 22653
+ 21925 22674
+ 22655 22658
+ 21972 22676
= 22677 21995
= 22676 1
+ 16707 21926
+ 21925 22680
spec 22671 21926 22672
+ 8627 22653
+ 21925 22683
+ 16768 22658
+ 21972 22685
= 22686 21995
= 22685 1
+ 8627 10916
+ 16707 22689
+ 16768 10975
+ 16760 22691
= 22692 16775
spec 16875 10916 16876
refl 22690
law 22695
subst 22693 22689 21926 22694 22696
spec 17765 10916 17774
subst 22688 22690 22680 22697 22698
refl 22684
law 22700
subst 22687 22683 22680 22699 22701
+ 22655 1
+ 21972 16873
= 22703 22704
spec 22033 8627 22034
spec 22705 22653 22706
subst 22679 22684 22681 22702 22707
subst 22679 22681 22667 22682 22708
refl 22675
law 22710
subst 22678 22674 22667 22709 22711
+ 22656 1
+ 21972 22703
= 22713 22714
spec 22033 22650 22034
spec 22715 22653 22716
subst 22666 22675 22668 22712 22717
subst 22666 22668 21929 22673 22718
refl 22662
law 22720
subst 22665 22661 21929 22719 22721
+ 22657 1
+ 10982 22713
= 22723 22724
spec 12184 22651 12185
spec 22725 22653 22726
subst 22660 22662 21930 22722 22727
* 21782 3454
* 21784 3459
+ 22729 22730
+ 22652 22731
+ 22657 21920
= 22733 22723
= 21920 1
+ 10916 16707
spec 12198 16707 12199
+ 10916 22730
+ 10975 21919
= 22739 11032
= 21919 1
= 21919 3949
refl 22730
law 22743
subst 22742 21784 251 22101 22744
subst 22741 17914 17819 17919 22745
subst 22741 17819 16707 17913 22746
refl 22738
law 22748
subst 22740 22730 16707 22747 22749
+ 1 21919
= 21920 22751
= 21918 1
= 21918 4243
refl 22729
law 22755
subst 22754 21782 10914 22076 22756
subst 22753 12324 12217 12329 22757
subst 22753 12217 10916 12323 22758
refl 22731
law 22760
subst 22752 22729 10916 22759 22761
subst 22735 22738 22736 22750 22762
subst 22735 22736 22653 22737 22763
refl 22732
law 22765
subst 22734 22731 22653 22764 22766
+ 1 21920
= 21921 22768
* 21932 21932
* 21931 21931
+ 22770 22771
* 0 21940
* 168 21944
+ 22773 22774
+ 22772 22775
= 21917 1
+ 22652 0
add0 22652
law 22779
+ 22652 22775
+ 22657 21916
= 22782 22723
= 21916 1
+ 0 22774
+ 0 21915
= 22786 2
= 21915 1
= 21915 861
refl 22774
law 22790
subst 22789 21944 0 22200 22791
subst 22788 4198 0 4200 22792
refl 22785
law 22794
subst 22787 22774 0 22793 22795
+ 1 21915
= 21916 22797
= 21911 1
* 0 22215
spec 49 22215 349
= 21911 48
refl 22773
law 22803
subst 22802 21940 22215 22552 22804
subst 22799 22800 0 22801 22805
refl 22775
law 22807
subst 22798 22773 0 22806 22808
subst 22784 22785 1597 22796 22809
subst 22784 1597 0 1599 22810
refl 22781
law 22812
subst 22783 22775 0 22811 22813
+ 1 21916
= 21917 22815
= 21905 1
+ 0 22652
spec 3 22652 349
+ 0 22771
+ 0 21904
= 22821 2
= 21904 1
* 22572 22572
* 22620 22620
= 22825 1
+ 10910 21925
+ 22827 22650
+ 10982 21972
+ 22829 1
= 22830 21996
spec 12184 21925 12185
spec 22831 22650 22832
* 11805 22572
* 1807 22572
+ 22834 22835
* 11807 22620
* 1819 22620
+ 22837 22838
= 22839 1
+ 22827 22835
+ 22829 22838
= 22842 22830
= 22838 1
* 1807 11805
+ 22845 8713
* 1819 11807
+ 22847 18126
= 22848 1
+ 21925 8713
+ 21972 18126
= 22851 21995
refl 22850
law 22853
subst 22852 8713 8627 18128 22854
= 22848 19334
= 22847 1
* 5 21923
* 128 22858
* 17 21970
* 147 22860
= 22861 1
* 2381 21923
spec 4881 21923 4882
* 296 21923
* 207 21970
* 1 21970
= 22866 22867
refl 22865
law 22869
subst 22868 296 2381 2453 22870
= 1 22866
spec 4893 21923 4894
subst 22872 22865 22859 22873 22870
subst 22862 22865 22863 22871 22874
subst 22862 22863 21925 22864 22875
* 173 11805
* 128 22877
* 172 11807
* 147 22879
= 22880 184
= 22879 1
* 173 10486
* 5 22883
* 172 10972
* 17 22885
= 22886 70
= 22885 1
* 1810 168
* 145 212
= 4933 22890
spec 11125 173 11126
spec 22891 168 22892
* 375 168
* 466 356
= 22895 3770
refl 22894
law 22897
subst 22896 375 1810 22474 22898
= 1 22895
* 466 1
* 172 188
= 22901 22902
spec 16947 147 16948
spec 22903 168 22904
subst 22900 22894 22883 22905 22898
subst 22888 22894 22889 22899 22906
subst 22888 22889 21923 22893 22907
refl 22884
law 22909
subst 22887 22883 21923 22908 22910
* 2056 10486
spec 17261 10486 17262
* 211 10486
* 195 10972
= 22915 11869
refl 22914
law 22917
subst 22916 211 2056 17180 22918
= 1 22915
spec 17423 10486 17424
subst 22920 22914 22877 22921 22918
subst 22882 22914 22912 22919 22922
subst 22882 22912 22884 22913 22923
subst 22882 22884 22858 22911 22924
refl 22878
law 22926
subst 22881 22877 22858 22925 22927
spec 16932 11805 16933
subst 22857 22878 22859 22928 22929
subst 22857 22859 21925 22876 22930
refl 22846
law 22932
subst 22856 22845 21925 22931 22933
subst 22849 22850 22650 22855 22934
* 1819 15334
+ 22847 10021
= 22936 22937
spec 19398 11805 19399
spec 22938 1807 22939
subst 22844 22846 22650 22935 22940
refl 22841
law 22942
subst 22843 22835 22650 22941 22943
+ 1 22838
= 22839 22945
= 22837 1
* 11805 1807
+ 12524 22948
* 11807 1819
+ 12525 22950
= 22951 1
+ 10910 22948
+ 10982 22950
= 22954 10988
= 22950 1
* 10486 1807
* 5 22957
* 10972 1819
* 17 22959
= 22960 70
= 22959 1
* 147 17497
* 145 17499
= 22964 1
* 418 2098
spec 11609 2098 11610
* 214 2098
* 176 16757
= 22969 17506
refl 22968
law 22971
subst 22970 214 418 1964 22972
= 1 22969
spec 11741 2098 11742
subst 22974 22968 22963 22975 22972
subst 22965 22968 22966 22973 22976
subst 22965 22966 21924 22967 22977
* 147 17516
* 145 17518
= 22980 188
refl 22979
law 22982
subst 22981 17516 17497 17541 22983
spec 11203 1807 11204
subst 22962 22979 22963 22984 22985
subst 22962 22963 21924 22978 22986
refl 22958
law 22988
subst 22961 22957 21924 22987 22989
spec 12074 1807 12075
subst 22956 22958 21925 22990 22991
refl 22953
law 22993
subst 22955 22948 21925 22992 22994
+ 1 22950
= 22951 22996
refl 22949
law 22998
subst 22997 12524 10910 12585 22999
subst 22952 22953 22827 22995 23000
spec 15403 1807 15412
subst 22947 22949 22827 23001 23002
refl 22836
law 23004
subst 22946 22834 22827 23003 23005
subst 22840 22841 22828 22944 23006
+ 12072 10021
= 22622 23008
spec 15425 1807 15426
spec 23009 22572 23010
subst 22826 22836 22828 23007 23011
subst 22826 22828 22652 22833 23012
* 22572 21931
* 22620 21903
= 23015 22622
refl 23014
law 23017
subst 23016 21931 22572 22592 23018
= 21904 22596
refl 22771
law 23021
subst 23020 21931 22572 22592 23022
subst 22823 23014 22824 23019 23023
subst 22823 22824 22652 23013 23024
refl 22820
law 23026
subst 22822 22771 22652 23025 23027
+ 1 21904
= 21905 23029
= 21902 1
* 0 21932
* 0 21901
= 23033 48
refl 23032
law 23035
subst 23034 21932 0 22604 23036
= 21902 22627
refl 22770
law 23039
subst 23038 21932 0 22604 23040
subst 23031 23032 1348 23037 23041
subst 23031 1348 0 1630 23042
refl 22772
law 23044
subst 23030 22770 0 23043 23045
subst 22817 22820 22818 23028 23046
subst 22817 22818 22652 22819 23047
refl 22776
law 23049
subst 22816 22772 22652 23048 23050
subst 22777 22781 22778 22814 23051
subst 22777 22778 22652 22780 23052
+ 22776 22731
refl 23054
law 23055
subst 22769 22776 22652 23053 23056
subst 21922 22732 22654 22767 23057
subst 21922 22654 21930 22728 23058
subst 21922 21930 21951 22649 23059
subst 21900 0 1 3356 23060
intro 23061
mp 107 23062 6126
mp 21867 349 23063
intro 23064
+ 16644 12642
* 23066 23066
+ 16647 12647
* 23068 23068
+ 23067 23069
+ 18185 10849
* 23071 23071
+ 18188 10852
* 23073 23073
+ 23072 23074
* 0 23075
* 23073 23071
* 23071 23073
+ 23077 23078
* 356 23079
+ 23076 23080
+ 23070 23081
* 21817 6162
* 21819 6167
+ 23083 23084
+ 23082 23085
* 23068 23066
* 23066 23068
+ 23087 23088
* 356 23075
* 0 23079
+ 23090 23091
+ 23089 23092
* 21819 6162
* 21817 6167
+ 23094 23095
+ 23093 23096
= 23086 23097
+ 16644 12683
* 23099 23099
+ 16647 12688
* 23101 23101
+ 23100 23102
+ 18220 10849
* 23104 23104
+ 18223 10852
* 23106 23106
+ 23105 23107
* 0 23108
* 23106 23104
* 23104 23106
+ 23110 23111
* 356 23112
+ 23109 23113
+ 23103 23114
* 21817 6219
* 21819 6224
+ 23116 23117
+ 23115 23118
= 23119 1
* 1 21924
+ 23121 21926
+ 23121 23122
+ 18240 23123
+ 12710 23124
+ 16612 12720
+ 16609 12724
* 23126 23127
* 23127 23126
+ 23128 23129
+ 18251 10806
* 23131 23131
+ 18254 10809
* 23133 23133
+ 23132 23134
* 168 23135
* 23133 23131
* 23131 23133
+ 23137 23138
* 0 23139
+ 23136 23140
+ 23130 23141
* 21784 6271
* 21782 6276
+ 23143 23144
+ 23142 23145
* 23101 23099
* 23099 23101
+ 23147 23148
* 356 23108
* 0 23112
+ 23150 23151
+ 23149 23152
* 21819 6219
* 21817 6224
+ 23154 23155
+ 23153 23156
= 1 23157
= 23157 1
+ 23121 10916
+ 23121 23160
+ 18240 23161
+ 12710 8627
+ 23162 23163
* 5 21971
+ 23165 10975
+ 23165 23166
+ 18288 23167
+ 12768 16768
+ 23168 23169
= 23170 1
+ 12710 23123
+ 18240 23172
+ 18288 12774
+ 12768 18299
= 23174 23175
spec 18308 12710 18309
spec 23176 23123 23177
+ 23161 23163
+ 18240 23179
+ 23167 23169
+ 18288 23181
= 23182 18299
= 23181 1
+ 12710 23122
+ 23121 23185
+ 23165 12774
+ 23165 1
+ 12768 23188
= 23187 23189
* 17 21999
+ 23191 8
+ 23191 1
+ 5 23193
= 23192 23194
all 23195
spec 34 23121 349
spec 23196 12710 23197
spec 23190 23122 23198
+ 23160 23163
+ 23121 23200
+ 23166 23169
+ 23165 23202
= 23203 23188
= 23202 1
+ 12710 21926
+ 23121 23206
spec 23190 21926 23198
+ 10916 23163
+ 23121 23209
+ 10975 23169
+ 23165 23211
= 23212 23188
spec 12817 8627 12818
refl 23210
law 23215
subst 23213 23209 23206 23214 23216
+ 23166 1
+ 23165 11032
= 23218 23219
+ 23191 5
+ 23221 1
= 23222 23192
all 23223
spec 23 23121 349
spec 23224 10916 23225
spec 23220 23163 23226
subst 23205 23210 23207 23217 23227
subst 23205 23207 23185 23208 23228
refl 23201
law 23230
subst 23204 23200 23185 23229 23231
+ 23167 1
+ 23165 23218
= 23233 23234
spec 23224 23160 23225
spec 23235 23163 23236
subst 23184 23201 23186 23232 23237
subst 23184 23186 23172 23199 23238
refl 23180
law 23240
subst 23183 23179 23172 23239 23241
+ 23168 1
+ 18288 23233
= 23243 23244
spec 18382 23161 18383
spec 23245 23163 23246
subst 23171 23180 23173 23242 23247
subst 23171 23173 23125 23178 23248
+ 23162 23145
+ 23168 23156
= 23251 23243
= 23156 1
+ 8627 12710
spec 16875 12710 16876
+ 8627 23144
+ 16768 23155
= 23257 16873
= 23155 1
= 23155 6691
refl 23144
law 23261
subst 23260 21782 10914 22076 23262
subst 23259 12977 12865 12982 23263
subst 23259 12865 12710 12976 23264
refl 23256
law 23266
subst 23258 23144 12710 23265 23267
+ 1 23155
= 23156 23269
= 23154 1
= 23154 6752
refl 23143
law 23273
subst 23272 21784 251 22101 23274
subst 23271 18410 16918 18415 23275
subst 23271 16918 8627 17005 23276
refl 23145
law 23278
subst 23270 23143 8627 23277 23279
subst 23253 23256 23254 23268 23280
subst 23253 23254 23163 23255 23281
refl 23250
law 23283
subst 23252 23145 23163 23282 23284
+ 1 23156
= 23157 23286
= 23153 1
+ 23121 23121
+ 18240 10916
+ 23289 23290
+ 23165 23165
+ 18288 10975
+ 23292 23293
= 23294 1
+ 18240 23160
+ 23121 23296
+ 23165 18299
+ 18288 23188
= 23298 23299
spec 23196 18240 23197
spec 23300 23160 23301
+ 23121 23290
+ 23121 23303
+ 23165 23293
+ 23165 23305
= 23306 23188
spec 23300 10916 23301
refl 23304
law 23309
subst 23307 23303 23296 23308 23310
+ 23292 1
+ 23165 23188
= 23312 23313
spec 23224 23121 23225
spec 23314 23290 23315
subst 23295 23304 23297 23311 23316
subst 23295 23297 23162 23302 23317
+ 23289 23141
+ 23292 23152
= 23320 23312
= 23152 1
+ 23290 0
add0 23290
law 23324
+ 23290 23140
+ 23293 23151
+ 23293 1
= 23327 23328
= 23151 1
* 1 22211
+ 23331 23331
* 0 23332
spec 49 23332 349
= 23151 48
= 23112 1
+ 23331 23138
* 5 22217
+ 23338 23111
+ 23338 1
= 23339 23340
= 23111 1
* 1952 418
* 4332 233
= 23344 1
* 1 22465
* 5 22467
= 23347 59
refl 23346
law 23349
subst 23348 22465 22211 22491 23350
spec 18845 418 18846
subst 23345 23346 23331 23351 23352
* 1952 23133
* 4332 23106
= 23355 18843
= 23106 1
= 23106 11514
refl 23133
law 23359
subst 23358 18254 0 18469 23360
subst 23357 11492 11490 11513 23361
subst 23357 11490 418 11491 23362
refl 23354
law 23364
subst 23356 23133 418 23363 23365
* 1 23106
= 23111 23367
= 23104 1
+ 1952 10806
+ 4332 10849
= 23371 18483
refl 23370
law 23373
subst 23372 10806 0 11541 23374
= 23104 11545
refl 23131
law 23377
subst 23376 18251 1952 18505 23378
subst 23369 23370 21144 23375 23379
subst 23369 21144 1952 21146 23380
refl 23138
law 23382
subst 23368 23131 1952 23381 23383
subst 23342 23354 23343 23366 23384
subst 23342 23343 23331 23353 23385
refl 23337
law 23387
subst 23341 23138 23331 23386 23388
+ 1 23111
= 23112 23390
= 23110 1
* 418 1952
* 233 4332
= 23394 1
* 1 1810
* 128 23396
* 147 4873
= 23398 1
* 2442 1810
spec 6837 1810 6838
* 293 1810
* 187 1822
= 23403 6829
refl 23402
law 23405
subst 23404 293 2442 2739 23406
= 1 23403
spec 6849 1810 6850
subst 23408 23402 23397 23409 23406
subst 23399 23402 23400 23407 23410
subst 23399 23400 23331 23401 23411
* 147 1952
* 128 23413
* 147 4899
= 23415 184
= 4899 1
* 2046 173
spec 12884 173 12885
* 184 173
= 4907 6824
refl 23420
law 23422
subst 23421 184 2046 2249 23423
= 1 4907
spec 4100 173 12894
subst 23425 23420 23413 23426 23423
subst 23417 23420 23418 23424 23427
subst 23417 23418 23396 23419 23428
refl 23414
law 23430
subst 23416 23413 23396 23429 23431
spec 11609 1952 11610
subst 23395 23414 23397 23432 23433
subst 23395 23397 23331 23412 23434
* 418 23131
* 233 23104
= 23437 11607
refl 23436
law 23439
subst 23438 23131 1952 23381 23440
* 1 23104
= 23110 23442
refl 23137
law 23444
subst 23443 23133 418 23363 23445
subst 23392 23436 23393 23441 23446
subst 23392 23393 23331 23435 23447
refl 23139
law 23449
subst 23391 23137 23331 23448 23450
subst 23336 23337 23332 23389 23451
refl 23140
law 23453
subst 23335 23139 23332 23452 23454
subst 23330 23333 0 23334 23455
refl 23326
law 23457
subst 23329 23140 0 23456 23458
+ 1 23151
= 23152 23460
= 23150 1
+ 18551 11642
* 168 23463
+ 4465 11646
* 356 23465
= 23466 1
+ 18563 11650
+ 18566 11652
= 23469 1
+ 18240 11650
+ 18288 11652
= 23472 18299
refl 23471
law 23474
subst 23473 11650 10916 11703 23475
= 23469 11707
refl 23468
law 23478
subst 23477 18563 18240 18687 23479
subst 23470 23471 23290 23476 23480
spec 18695 11642 18696
subst 23467 23468 23290 23481 23482
= 23150 861
= 23108 1
+ 18551 23134
+ 4465 23107
= 23487 18692
= 23107 1
* 418 23133
* 233 23106
= 23491 11607
refl 23490
law 23493
subst 23492 23133 418 23363 23494
= 23107 23367
refl 23134
law 23497
subst 23496 23133 418 23363 23498
subst 23489 23490 11721 23495 23499
subst 23489 11721 11642 11751 23500
refl 23486
law 23502
subst 23488 23134 11642 23501 23503
+ 1 23107
= 23108 23505
= 23105 1
* 1952 23131
* 4332 23104
= 23509 18843
refl 23508
law 23511
subst 23510 23131 1952 23381 23512
= 23105 23442
refl 23132
law 23515
subst 23514 23131 1952 23381 23516
subst 23507 23508 18827 23513 23517
subst 23507 18827 18551 18876 23518
refl 23135
law 23520
subst 23506 23132 18551 23519 23521
subst 23485 23486 23463 23504 23522
refl 23136
law 23524
subst 23484 23135 23463 23523 23525
subst 23462 23464 23290 23483 23526
refl 23141
law 23528
subst 23461 23136 23290 23527 23529
subst 23322 23326 23323 23459 23530
subst 23322 23323 23290 23325 23531
refl 23319
law 23533
subst 23321 23141 23290 23532 23534
+ 1 23152
= 23153 23536
= 23149 1
+ 23121 23129
+ 23165 23148
= 23540 23188
= 23148 1
* 13408 1807
* 13414 1819
= 23544 1
* 1 22957
* 5 22959
= 23547 59
refl 23546
law 23549
subst 23548 22957 21924 22987 23550
spec 13919 1807 13920
subst 23545 23546 23121 23551 23552
* 13408 23126
* 13414 23101
= 23555 13917
= 23101 1
+ 1807 12720
+ 1819 12688
= 23559 1891
refl 23558
law 23561
subst 23560 12720 0 13472 23562
= 23101 13476
refl 23126
law 23565
subst 23564 16612 1807 17579 23566
subst 23557 23558 17557 23563 23567
subst 23557 17557 1807 17559 23568
refl 23554
law 23570
subst 23556 23126 1807 23569 23571
* 1 23101
= 23148 23573
= 23099 1
= 23099 13550
refl 23127
law 23577
subst 23576 16609 0 17598 23578
subst 23575 15999 15997 16004 23579
subst 23575 15997 13408 15998 23580
refl 23129
law 23582
subst 23574 23127 13408 23581 23583
subst 23542 23554 23543 23572 23584
subst 23542 23543 23121 23553 23585
refl 23539
law 23587
subst 23541 23129 23121 23586 23588
+ 1 23148
= 23149 23590
= 23147 1
* 1807 13408
* 1819 13414
= 23594 1
* 1 21923
* 128 23596
* 5 21970
* 147 23598
= 23599 1
* 2442 21923
spec 6837 21923 6838
* 293 21923
* 187 21970
= 23604 22867
refl 23603
law 23606
subst 23605 293 2442 2739 23607
= 1 23604
spec 6849 21923 6850
subst 23609 23603 23597 23610 23607
subst 23600 23603 23601 23608 23611
subst 23600 23601 23121 23602 23612
* 173 13408
* 128 23614
* 172 13414
* 147 23616
= 23617 184
= 23616 1
* 1 22883
* 5 22885
= 23621 59
refl 23620
law 23623
subst 23622 22883 21923 22908 23624
* 1952 10486
spec 18845 10486 18846
* 204 10486
* 203 10972
= 23629 11869
refl 23628
law 23631
subst 23630 204 1952 18495 23632
= 1 23629
spec 3673 10486 18867
subst 23634 23628 23614 23635 23632
subst 23619 23628 23626 23633 23636
subst 23619 23626 23620 23627 23637
subst 23619 23620 23596 23625 23638
refl 23615
law 23640
subst 23618 23614 23596 23639 23641
spec 16932 13408 16933
subst 23595 23615 23597 23642 23643
subst 23595 23597 23121 23613 23644
* 1807 23127
* 1819 23099
= 23647 10021
refl 23646
law 23649
subst 23648 23127 13408 23581 23650
* 1 23099
= 23147 23652
refl 23128
law 23654
subst 23653 23126 1807 23569 23655
subst 23592 23646 23593 23651 23656
subst 23592 23593 23121 23645 23657
refl 23130
law 23659
subst 23591 23128 23121 23658 23660
subst 23538 23539 23289 23589 23661
refl 23142
law 23663
subst 23537 23130 23289 23662 23664
subst 23288 23319 23291 23535 23665
subst 23288 23291 23162 23318 23666
refl 23146
law 23668
subst 23287 23142 23162 23667 23669
subst 23159 23250 23164 23285 23670
subst 23159 23164 23125 23249 23671
subst 23158 23146 23125 23672 23669
+ 23121 8627
+ 23121 23674
+ 12710 23675
+ 23676 23290
+ 23165 16768
+ 23165 23678
+ 12768 23679
+ 23680 23293
= 23681 1
+ 23675 23290
+ 12710 23683
+ 23679 23293
+ 12768 23685
= 23686 12774
= 23685 1
+ 18240 23122
+ 23121 23689
spec 23300 23122 23301
+ 23674 23290
+ 23121 23692
+ 23678 23293
+ 23165 23694
= 23695 23188
= 23694 1
+ 18240 21926
+ 23121 23698
spec 23300 21926 23301
+ 8627 23290
+ 23121 23701
+ 16768 23293
+ 23165 23703
= 23704 23188
= 23703 1
+ 18240 22689
+ 18288 22691
= 23708 18299
refl 23707
law 23710
subst 23709 22689 21926 22694 23711
spec 19073 10916 19074
subst 23706 23707 23698 23712 23713
refl 23702
law 23715
subst 23705 23701 23698 23714 23716
+ 23678 1
+ 23165 16873
= 23718 23719
spec 23224 8627 23225
spec 23720 23290 23721
subst 23697 23702 23699 23717 23722
subst 23697 23699 23689 23700 23723
refl 23693
law 23725
subst 23696 23692 23689 23724 23726
+ 23679 1
+ 23165 23718
= 23728 23729
spec 23224 23674 23225
spec 23730 23290 23731
subst 23688 23693 23690 23727 23732
subst 23688 23690 23124 23691 23733
refl 23684
law 23735
subst 23687 23683 23124 23734 23736
+ 23680 1
+ 12768 23728
= 23738 23739
spec 13678 23675 13679
spec 23740 23290 23741
subst 23682 23684 23125 23737 23742
* 21782 6271
* 21784 6276
+ 23744 23745
+ 23676 23746
+ 23680 23118
= 23748 23738
= 23118 1
+ 10916 18240
spec 12198 18240 12199
+ 10916 23745
+ 10975 23117
= 23754 11032
= 23117 1
= 23117 6691
refl 23745
law 23758
subst 23757 21784 251 22101 23759
subst 23756 19214 19119 19219 23760
subst 23756 19119 18240 19213 23761
refl 23753
law 23763
subst 23755 23745 18240 23762 23764
+ 1 23117
= 23118 23766
= 23116 1
= 23116 6752
refl 23744
law 23770
subst 23769 21782 10914 22076 23771
subst 23768 13708 12217 13713 23772
subst 23768 12217 10916 12323 23773
refl 23746
law 23775
subst 23767 23744 10916 23774 23776
subst 23750 23753 23751 23765 23777
subst 23750 23751 23290 23752 23778
refl 23747
law 23780
subst 23749 23746 23290 23779 23781
+ 1 23118
= 23119 23783
* 23127 23127
* 23126 23126
+ 23785 23786
* 0 23135
* 168 23139
+ 23788 23789
+ 23787 23790
= 23115 1
+ 23163 23289
+ 23169 23292
= 23794 1
+ 8627 23289
+ 12710 23796
+ 16768 23292
+ 12768 23798
= 23799 12774
= 23798 1
+ 8627 23121
+ 23121 23802
+ 16768 23165
+ 23165 23804
= 23805 23188
spec 16875 23121 16876
refl 23803
law 23808
subst 23806 23802 23674 23807 23809
+ 16768 23188
= 23811 23719
spec 17772 23121 17773
spec 23812 23121 23813
subst 23801 23803 23675 23810 23814
refl 23797
law 23816
subst 23800 23796 23675 23815 23817
+ 23169 1
+ 12768 16873
= 23819 23820
spec 13678 8627 13679
spec 23821 23289 23822
subst 23795 23797 23676 23818 23823
+ 23163 23790
+ 23169 23114
= 23826 23819
= 23114 1
+ 0 23289
spec 3 23289 349
+ 0 23789
+ 0 23113
= 23832 2
= 23113 1
* 168 23332
+ 23338 23338
* 356 23836
= 23837 1
* 168 23331
+ 23839 23839
* 356 23338
+ 23841 23841
= 23842 1
+ 23121 23839
+ 23165 23841
= 23845 23188
= 23841 1
* 1 22255
* 5 22257
= 23849 59
refl 23848
law 23851
subst 23850 22255 21924 22303 23852
* 6416 22211
spec 6541 22211 6542
* 795 22211
* 856 22217
= 23857 22311
refl 23856
law 23859
subst 23858 795 6416 6547 23860
= 1 23857
spec 6554 22211 6555
subst 23862 23856 23839 23863 23860
subst 23847 23856 23854 23861 23864
subst 23847 23854 23848 23855 23865
subst 23847 23848 23121 23853 23866
refl 23844
law 23868
subst 23846 23839 23121 23867 23869
+ 1 23841
= 23842 23871
refl 23840
law 23873
subst 23872 23839 23121 23867 23874
subst 23843 23844 23289 23870 23875
* 356 23340
+ 23841 861
= 23877 23878
spec 4657 23331 4658
spec 23879 23331 23880
subst 23838 23840 23289 23876 23881
= 23113 861
refl 23789
law 23884
subst 23883 23139 23332 23452 23885
subst 23834 23835 23289 23882 23886
refl 23831
law 23888
subst 23833 23789 23289 23887 23889
+ 1 23113
= 23114 23891
= 23109 1
* 0 23463
spec 49 23463 349
= 23109 48
refl 23788
law 23897
subst 23896 23135 23463 23523 23898
subst 23893 23894 0 23895 23899
refl 23790
law 23901
subst 23892 23788 0 23900 23902
subst 23828 23831 23829 23890 23903
subst 23828 23829 23289 23830 23904
refl 23825
law 23906
subst 23827 23790 23289 23905 23907
+ 1 23114
= 23115 23909
= 23103 1
+ 12710 23786
+ 12768 23102
= 23913 12774
= 23102 1
* 1807 23126
* 1819 23101
= 23917 10021
refl 23916
law 23919
subst 23918 23126 1807 23569 23920
= 23102 23573
refl 23786
law 23923
subst 23922 23126 1807 23569 23924
subst 23915 23916 8713 23921 23925
subst 23915 8713 8627 18128 23926
refl 23912
law 23928
subst 23914 23786 8627 23927 23929
+ 1 23102
= 23103 23931
= 23100 1
* 13408 23127
* 13414 23099
= 23935 13917
refl 23934
law 23937
subst 23936 23127 13408 23581 23938
= 23100 23652
refl 23785
law 23941
subst 23940 23127 13408 23581 23942
subst 23933 23934 13900 23939 23943
subst 23933 13900 12710 13971 23944
refl 23787
law 23946
subst 23932 23785 12710 23945 23947
subst 23911 23912 23163 23930 23948
refl 23791
law 23950
subst 23910 23787 23163 23949 23951
subst 23792 23825 23793 23908 23952
subst 23792 23793 23676 23824 23953
+ 23791 23746
refl 23955
law 23956
subst 23784 23791 23676 23954 23957
subst 23120 23747 23677 23782 23958
subst 23120 23677 23125 23743 23959
subst 23120 23125 23146 23673 23960
subst 23098 0 5 6186 23961
mp 21867 349 23962
intro 23963
mp 3254 23065 23964
intro 23965
dne 23966
subst 21834 0 17 3253 23967
intro 23968
mp 3188 23969 7893
mp 21799 349 23970
intro 23971
+ 19505 10752
* 23973 23973
+ 19508 10757
* 23975 23975
+ 23974 23976
+ 16503 14051
* 23978 23978
+ 16506 14054
* 23980 23980
+ 23979 23981
* 0 23982
* 23980 23978
* 23978 23980
+ 23984 23985
* 356 23986
+ 23983 23987
+ 23977 23988
* 21817 7919
* 21819 7922
+ 23990 23991
+ 23989 23992
* 23975 23973
* 23973 23975
+ 23994 23995
* 356 23982
* 0 23986
+ 23997 23998
+ 23996 23999
* 21819 7919
* 21817 7922
+ 24001 24002
+ 24000 24003
= 23993 24004
+ 19540 10699
* 24006 24006
+ 19543 10704
* 24008 24008
+ 24007 24009
+ 16462 14086
* 24011 24011
+ 16465 14089
* 24013 24013
+ 24012 24014
* 0 24015
* 24013 24011
* 24011 24013
+ 24017 24018
* 168 24019
+ 24016 24020
+ 24010 24021
* 21782 7964
* 21784 7967
+ 24023 24024
+ 24022 24025
* 24008 24006
* 24006 24008
+ 24027 24028
* 168 24015
* 0 24019
+ 24030 24031
+ 24029 24032
* 21784 7964
* 21782 7967
+ 24034 24035
+ 24033 24036
= 24026 24037
+ 19575 10840
* 24039 24039
+ 19578 10845
* 24041 24041
+ 24040 24042
+ 16651 14121
* 24044 24044
+ 16654 14124
* 24046 24046
+ 24045 24047
* 0 24048
* 24046 24044
* 24044 24046
+ 24050 24051
* 356 24052
+ 24049 24053
+ 24043 24054
* 21817 8005
* 21819 8008
+ 24056 24057
+ 24055 24058
* 24041 24039
* 24039 24041
+ 24060 24061
* 356 24048
* 0 24052
+ 24063 24064
+ 24062 24065
* 21819 8005
* 21817 8008
+ 24067 24068
+ 24066 24069
= 24059 24070
+ 19575 10883
* 24072 24072
+ 19578 10888
* 24074 24074
+ 24073 24075
+ 16686 14121
* 24077 24077
+ 16689 14124
* 24079 24079
+ 24078 24080
* 0 24081
* 24079 24077
* 24077 24079
+ 24083 24084
* 356 24085
+ 24082 24086
+ 24076 24087
* 21817 8041
* 21819 8043
+ 24089 24090
+ 24088 24091
= 24092 1
* 17 21923
* 5 24094
+ 14176 19635
+ 24095 24096
+ 24095 24097
+ 16707 24098
+ 10910 24099
+ 19543 10926
+ 19540 10930
* 24101 24102
* 24102 24101
+ 24103 24104
+ 16721 14086
* 24106 24106
+ 16724 14089
* 24108 24108
+ 24107 24109
* 168 24110
* 24108 24106
* 24106 24108
+ 24112 24113
* 0 24114
+ 24111 24115
+ 24105 24116
* 21784 8076
* 21782 8078
+ 24118 24119
+ 24117 24120
* 24074 24072
* 24072 24074
+ 24122 24123
* 356 24081
* 0 24085
+ 24125 24126
+ 24124 24127
* 21819 8041
* 21817 8043
+ 24129 24130
+ 24128 24131
= 1 24132
= 24132 1
+ 24095 14176
+ 24095 24135
+ 16707 24136
+ 10910 19635
+ 24137 24138
* 128 21970
* 17 24140
+ 24141 14224
+ 24141 24142
+ 16760 24143
+ 10982 3415
+ 24144 24145
= 24146 1
+ 10910 24098
+ 16707 24148
spec 21983 24098 21984
+ 24136 24138
+ 16707 24151
+ 24143 24145
+ 16760 24153
= 24154 16775
= 24153 1
+ 10910 24097
+ 24095 24157
+ 24141 10988
+ 24141 1
+ 10982 24160
= 24159 24161
* 147 21998
* 128 24163
+ 24164 8
+ 24164 1
+ 5 24166
= 24165 24167
all 24168
spec 34 24095 349
spec 24169 10910 24170
spec 24162 24097 24171
+ 24135 24138
+ 24095 24173
+ 24142 24145
+ 24141 24175
= 24176 24160
= 24175 1
+ 10910 24096
+ 24095 24179
spec 24162 24096 24171
+ 14176 24138
+ 24095 24182
+ 14224 24145
+ 24141 24184
= 24185 24160
spec 14273 19635 14282
refl 24183
law 24188
subst 24186 24182 24179 24187 24189
+ 24142 1
+ 24141 14271
= 24191 24192
+ 24164 5
+ 24194 1
= 24195 24165
all 24196
spec 23 24095 349
spec 24197 14176 24198
spec 24193 24138 24199
subst 24178 24183 24180 24190 24200
subst 24178 24180 24157 24181 24201
refl 24174
law 24203
subst 24177 24173 24157 24202 24204
+ 24143 1
+ 24141 24191
= 24206 24207
spec 24197 24135 24198
spec 24208 24138 24209
subst 24156 24174 24158 24205 24210
subst 24156 24158 24148 24172 24211
refl 24152
law 24213
subst 24155 24151 24148 24212 24214
+ 24144 1
+ 16760 24206
= 24216 24217
spec 16862 24136 16863
spec 24218 24138 24219
subst 24147 24152 24149 24215 24220
subst 24147 24149 24100 24150 24221
+ 24137 24120
+ 24144 24131
= 24224 24216
= 24131 1
+ 19635 10910
spec 19770 10910 19771
+ 19635 24119
+ 3415 24130
= 24230 19768
= 24130 1
= 24130 8244
refl 24119
law 24234
subst 24233 21782 10914 22076 24235
subst 24232 14329 11092 14334 24236
subst 24232 11092 10910 11217 24237
refl 24229
law 24239
subst 24231 24119 10910 24238 24240
+ 1 24130
= 24131 24242
= 24129 1
= 24129 8378
refl 24118
law 24246
subst 24245 21784 251 22101 24247
subst 24244 19864 19789 19869 24248
subst 24244 19789 19635 19863 24249
refl 24120
law 24251
subst 24243 24118 19635 24250 24252
subst 24226 24229 24227 24241 24253
subst 24226 24227 24138 24228 24254
refl 24223
law 24256
subst 24225 24120 24138 24255 24257
+ 1 24131
= 24132 24259
= 24128 1
+ 24095 24095
+ 16707 14176
+ 24262 24263
+ 24141 24141
+ 16760 14224
+ 24265 24266
= 24267 1
+ 16707 24135
+ 24095 24269
+ 24141 16775
+ 16760 24160
= 24271 24272
spec 24169 16707 24170
spec 24273 24135 24274
+ 24095 24263
+ 24095 24276
+ 24141 24266
+ 24141 24278
= 24279 24160
spec 24273 14176 24274
refl 24277
law 24282
subst 24280 24276 24269 24281 24283
+ 24265 1
+ 24141 24160
= 24285 24286
spec 24197 24095 24198
spec 24287 24263 24288
subst 24268 24277 24270 24284 24289
subst 24268 24270 24137 24275 24290
+ 24262 24116
+ 24265 24127
= 24293 24285
= 24127 1
+ 24263 0
add0 24263
law 24297
+ 24263 24115
+ 24266 24126
+ 24266 1
= 24300 24301
= 24126 1
* 17 1810
* 5 24304
+ 24305 24305
* 0 24306
spec 49 24306 349
= 24126 48
= 24085 1
+ 24305 24113
* 17 4466
+ 24312 24084
+ 24312 1
= 24313 24314
= 24084 1
* 1797 2056
* 1796 2067
= 24318 1
* 17 22398
* 128 8438
= 24321 1
* 406 1810
spec 8564 1810 8565
* 69 1810
* 178 1822
= 24326 6829
refl 24325
law 24328
subst 24327 69 406 2771 24329
= 1 24326
spec 8576 1810 8577
subst 24331 24325 24320 24332 24329
subst 24322 24325 24323 24330 24333
subst 24322 24323 24305 24324 24334
* 17 22415
* 128 22417
= 24337 293
refl 24336
law 24339
subst 24338 22415 22398 22433 24340
spec 14725 2056 14726
subst 24319 24336 24320 24341 24342
subst 24319 24320 24305 24335 24343
* 1797 24108
* 1796 24079
= 24346 14723
= 24079 1
+ 2056 14089
+ 2067 14124
= 24350 2201
refl 24349
law 24352
subst 24351 14089 0 14402 24353
= 24079 14406
refl 24108
law 24356
subst 24355 16724 2056 17185 24357
subst 24348 24349 17162 24354 24358
subst 24348 17162 2056 17164 24359
refl 24345
law 24361
subst 24347 24108 2056 24360 24362
* 1 24079
= 24084 24364
= 24077 1
= 24077 14440
refl 24106
law 24368
subst 24367 16721 0 17209 24369
subst 24366 15816 14423 15821 24370
subst 24366 14423 1797 14424 24371
refl 24113
law 24373
subst 24365 24106 1797 24372 24374
subst 24316 24345 24317 24363 24375
subst 24316 24317 24305 24344 24376
refl 24311
law 24378
subst 24315 24113 24305 24377 24379
+ 1 24084
= 24085 24381
= 24083 1
* 2056 1797
* 2067 1796
= 24385 1
* 173 1797
* 5 24387
* 17 4958
= 24389 70
= 4958 1
* 17 375
= 4964 293
refl 24392
law 24394
subst 24393 375 1810 22474 24395
* 879 147
spec 19801 147 19802
* 181 147
= 4973 1961
refl 24399
law 24401
subst 24400 181 879 19806 24402
= 1 4973
spec 19813 147 19814
subst 24404 24399 24387 24405 24402
subst 24391 24399 24397 24403 24406
subst 24391 24397 24392 24398 24407
subst 24391 24392 24304 24396 24408
refl 24388
law 24410
subst 24390 24387 24304 24409 24411
spec 17261 1797 17262
subst 24386 24388 24305 24412 24413
* 2056 24106
* 2067 24077
= 24416 17259
refl 24415
law 24418
subst 24417 24106 1797 24372 24419
* 1 24077
= 24083 24421
refl 24112
law 24423
subst 24422 24108 2056 24360 24424
subst 24383 24415 24384 24420 24425
subst 24383 24384 24305 24414 24426
refl 24114
law 24428
subst 24382 24112 24305 24427 24429
subst 24310 24311 24306 24380 24430
refl 24115
law 24432
subst 24309 24114 24306 24431 24433
subst 24303 24307 0 24308 24434
refl 24299
law 24436
subst 24302 24115 0 24435 24437
+ 1 24126
= 24127 24439
= 24125 1
+ 17293 14490
* 168 24442
+ 8053 4469
* 356 24444
= 24445 1
+ 17299 14522
+ 17301 14524
= 24448 1
+ 16707 14522
+ 16760 14524
= 24451 16775
refl 24450
law 24453
subst 24452 14522 14176 14574 24454
= 24448 14578
refl 24447
law 24457
subst 24456 17299 16707 17387 24458
subst 24449 24450 24263 24455 24459
spec 17395 14490 17396
subst 24446 24447 24263 24460 24461
= 24125 861
= 24081 1
+ 14490 17293
spec 15903 17293 15904
+ 14490 24109
+ 4469 24080
= 24468 15901
= 24080 1
* 2056 24108
* 2067 24079
= 24472 17259
refl 24471
law 24474
subst 24473 24108 2056 24360 24475
= 24080 24364
refl 24109
law 24478
subst 24477 24108 2056 24360 24479
subst 24470 24471 17407 24476 24480
subst 24470 17407 17293 17433 24481
refl 24467
law 24483
subst 24469 24109 17293 24482 24484
+ 1 24080
= 24081 24486
= 24078 1
* 1797 24106
* 1796 24077
= 24490 14723
refl 24489
law 24492
subst 24491 24106 1797 24372 24493
= 24078 24421
refl 24107
law 24496
subst 24495 24106 1797 24372 24497
subst 24488 24489 14709 24494 24498
subst 24488 14709 14490 14746 24499
refl 24110
law 24501
subst 24487 24107 14490 24500 24502
subst 24464 24467 24465 24485 24503
subst 24464 24465 24442 24466 24504
refl 24111
law 24506
subst 24463 24110 24442 24505 24507
subst 24441 24443 24263 24462 24508
refl 24116
law 24510
subst 24440 24111 24263 24509 24511
subst 24295 24299 24296 24438 24512
subst 24295 24296 24263 24298 24513
refl 24292
law 24515
subst 24294 24116 24263 24514 24516
+ 1 24127
= 24128 24518
= 24124 1
+ 24095 24104
+ 24141 24123
= 24522 24160
= 24123 1
* 879 11805
* 2070 11807
= 24526 1
* 17 22858
* 128 22860
= 24529 1
* 406 21923
spec 8564 21923 8565
* 69 21923
* 178 21970
= 24534 22867
refl 24533
law 24536
subst 24535 69 406 2771 24537
= 1 24534
spec 8576 21923 8577
subst 24539 24533 24528 24540 24537
subst 24530 24533 24531 24538 24541
subst 24530 24531 24095 24532 24542
* 17 22877
* 128 22879
= 24545 293
refl 24544
law 24547
subst 24546 22877 22858 22925 24548
spec 19801 11805 19802
subst 24527 24544 24528 24549 24550
subst 24527 24528 24095 24543 24551
* 879 24101
* 2070 24074
= 24554 19799
= 24074 1
= 24074 11970
refl 24101
law 24558
subst 24557 19543 0 20337 24559
subst 24556 11892 11890 11969 24560
subst 24556 11890 11805 11891 24561
refl 24553
law 24563
subst 24555 24101 11805 24562 24564
* 1 24074
= 24123 24566
= 24072 1
+ 879 10930
+ 2070 10883
= 24570 2288
refl 24569
law 24572
subst 24571 10930 0 12013 24573
= 24072 12017
refl 24102
law 24576
subst 24575 19540 879 20376 24577
subst 24568 24569 21349 24574 24578
subst 24568 21349 879 21351 24579
refl 24104
law 24581
subst 24567 24102 879 24580 24582
subst 24524 24553 24525 24565 24583
subst 24524 24525 24095 24552 24584
refl 24521
law 24586
subst 24523 24104 24095 24585 24587
+ 1 24123
= 24124 24589
= 24122 1
* 11805 879
* 11807 2070
= 24593 1
* 10486 879
* 5 24595
* 10972 2070
* 17 24597
= 24598 70
= 24597 1
* 147 20728
* 145 20730
= 24602 1
* 1797 2098
spec 14725 2098 14726
* 207 2098
* 206 16757
= 24607 17506
refl 24606
law 24609
subst 24608 207 1797 2027 24610
= 1 24607
spec 14736 2098 14737
subst 24612 24606 24601 24613 24610
subst 24603 24606 24604 24611 24614
subst 24603 24604 24094 24605 24615
* 147 20746
* 145 20748
= 24618 188
refl 24617
law 24620
subst 24619 20746 20728 20771 24621
spec 11203 879 11204
subst 24600 24617 24601 24622 24623
subst 24600 24601 24094 24616 24624
refl 24596
law 24626
subst 24599 24595 24094 24625 24627
spec 12074 879 12075
subst 24594 24596 24095 24628 24629
* 11805 24102
* 11807 24072
= 24632 12072
refl 24631
law 24634
subst 24633 24102 879 24580 24635
* 1 24072
= 24122 24637
refl 24103
law 24639
subst 24638 24101 11805 24562 24640
subst 24591 24631 24592 24636 24641
subst 24591 24592 24095 24630 24642
refl 24105
law 24644
subst 24590 24103 24095 24643 24645
subst 24520 24521 24262 24588 24646
refl 24117
law 24648
subst 24519 24105 24262 24647 24649
subst 24261 24292 24264 24517 24650
subst 24261 24264 24137 24291 24651
refl 24121
law 24653
subst 24260 24117 24137 24652 24654
subst 24134 24223 24139 24258 24655
subst 24134 24139 24100 24222 24656
subst 24133 24121 24100 24657 24654
+ 24095 19635
+ 24095 24659
+ 10910 24660
+ 24661 24263
+ 24141 3415
+ 24141 24663
+ 10982 24664
+ 24665 24266
= 24666 1
+ 24660 24263
+ 10910 24668
+ 24664 24266
+ 10982 24670
= 24671 10988
= 24670 1
+ 16707 24097
+ 24095 24674
spec 24273 24097 24274
+ 24659 24263
+ 24095 24677
+ 24663 24266
+ 24141 24679
= 24680 24160
= 24679 1
+ 16707 24096
+ 24095 24683
spec 24273 24096 24274
+ 19635 24263
+ 24095 24686
+ 3415 24266
+ 24141 24688
= 24689 24160
= 24688 1
+ 19635 14176
+ 16707 24692
+ 3415 14224
+ 16760 24694
= 24695 16775
spec 19770 14176 19771
refl 24693
law 24698
subst 24696 24692 24096 24697 24699
spec 20474 14176 20480
subst 24691 24693 24683 24700 24701
refl 24687
law 24703
subst 24690 24686 24683 24702 24704
+ 24663 1
+ 24141 19768
= 24706 24707
spec 24197 19635 24198
spec 24708 24263 24709
subst 24682 24687 24684 24705 24710
subst 24682 24684 24674 24685 24711
refl 24678
law 24713
subst 24681 24677 24674 24712 24714
+ 24664 1
+ 24141 24706
= 24716 24717
spec 24197 24659 24198
spec 24718 24263 24719
subst 24673 24678 24675 24715 24720
subst 24673 24675 24099 24676 24721
refl 24669
law 24723
subst 24672 24668 24099 24722 24724
+ 24665 1
+ 10982 24716
= 24726 24727
spec 12184 24660 12185
spec 24728 24263 24729
subst 24667 24669 24100 24725 24730
* 21782 8076
* 21784 8078
+ 24732 24733
+ 24661 24734
+ 24665 24091
= 24736 24726
= 24091 1
+ 14176 16707
spec 15069 16707 15070
+ 14176 24733
+ 14224 24090
= 24742 14271
= 24090 1
= 24090 8244
refl 24733
law 24746
subst 24745 21784 251 22101 24747
subst 24744 20525 17819 20530 24748
subst 24744 17819 16707 17913 24749
refl 24741
law 24751
subst 24743 24733 16707 24750 24752
+ 1 24090
= 24091 24754
= 24089 1
= 24089 8378
refl 24732
law 24758
subst 24757 21782 10914 22076 24759
subst 24756 15195 15088 15200 24760
subst 24756 15088 14176 15194 24761
refl 24734
law 24763
subst 24755 24732 14176 24762 24764
subst 24738 24741 24739 24753 24765
subst 24738 24739 24263 24740 24766
refl 24735
law 24768
subst 24737 24734 24263 24767 24769
+ 1 24091
= 24092 24771
* 24102 24102
* 24101 24101
+ 24773 24774
* 0 24110
* 168 24114
+ 24776 24777
+ 24775 24778
= 24088 1
+ 24138 24262
+ 24145 24265
= 24782 1
+ 19635 24262
+ 10910 24784
+ 3415 24265
+ 10982 24786
= 24787 10988
= 24786 1
+ 19635 24095
+ 24095 24790
+ 3415 24141
+ 24141 24792
= 24793 24160
spec 19770 24095 19771
refl 24791
law 24796
subst 24794 24790 24659 24795 24797
+ 3415 24160
= 24799 24707
spec 20478 24095 20479
spec 24800 24095 24801
subst 24789 24791 24660 24798 24802
refl 24785
law 24804
subst 24788 24784 24660 24803 24805
+ 24145 1
+ 10982 19768
= 24807 24808
spec 12184 19635 12185
spec 24809 24262 24810
subst 24783 24785 24661 24806 24811
+ 24138 24778
+ 24145 24087
= 24814 24807
= 24087 1
+ 0 24262
spec 3 24262 349
+ 0 24777
+ 0 24086
= 24820 2
= 24086 1
* 168 24306
+ 24312 24312
* 356 24824
= 24825 1
* 168 24305
+ 24827 24827
* 356 24312
+ 24829 24829
= 24830 1
+ 24095 24827
+ 24141 24829
= 24833 24160
= 24829 1
* 168 24304
* 5 24836
* 356 4466
* 17 24838
= 24839 70
= 24838 1
* 17 22261
* 128 22263
= 24843 293
refl 24842
law 24845
subst 24844 22261 21923 22286 24846
* 8652 1810
spec 8657 1810 8658
* 470 1810
* 551 1822
= 24851 6829
refl 24850
law 24853
subst 24852 470 8652 8663 24854
= 1 24851
spec 8670 1810 8671
subst 24856 24850 24836 24857 24854
subst 24841 24850 24848 24855 24858
subst 24841 24848 24842 24849 24859
subst 24841 24842 24094 24847 24860
refl 24837
law 24862
subst 24840 24836 24094 24861 24863
* 3629 24304
spec 3765 24304 3766
* 791 24304
* 848 4466
= 24868 6812
refl 24867
law 24870
subst 24869 791 3629 3774 24871
= 1 24868
spec 3781 24304 3787
subst 24873 24867 24827 24874 24871
subst 24835 24867 24865 24872 24875
subst 24835 24865 24837 24866 24876
subst 24835 24837 24095 24864 24877
refl 24832
law 24879
subst 24834 24827 24095 24878 24880
+ 1 24829
= 24830 24882
refl 24828
law 24884
subst 24883 24827 24095 24878 24885
subst 24831 24832 24262 24881 24886
* 356 24314
+ 24829 861
= 24888 24889
spec 4657 24305 4658
spec 24890 24305 24891
subst 24826 24828 24262 24887 24892
= 24086 861
refl 24777
law 24895
subst 24894 24114 24306 24431 24896
subst 24822 24823 24262 24893 24897
refl 24819
law 24899
subst 24821 24777 24262 24898 24900
+ 1 24086
= 24087 24902
= 24082 1
* 0 24442
spec 49 24442 349
= 24082 48
refl 24776
law 24908
subst 24907 24110 24442 24505 24909
subst 24904 24905 0 24906 24910
refl 24778
law 24912
subst 24903 24776 0 24911 24913
subst 24816 24819 24817 24901 24914
subst 24816 24817 24262 24818 24915
refl 24813
law 24917
subst 24815 24778 24262 24916 24918
+ 1 24087
= 24088 24920
= 24076 1
+ 19635 24774
+ 3415 24075
= 24924 19768
= 24075 1
* 11805 24101
* 11807 24074
= 24928 12072
refl 24927
law 24930
subst 24929 24101 11805 24562 24931
= 24075 24566
refl 24774
law 24934
subst 24933 24101 11805 24562 24935
subst 24926 24927 12524 24932 24936
subst 24926 12524 10910 12585 24937
refl 24923
law 24939
subst 24925 24774 10910 24938 24940
+ 1 24075
= 24076 24942
= 24073 1
* 879 24102
* 2070 24072
= 24946 19799
refl 24945
law 24948
subst 24947 24102 879 24580 24949
= 24073 24637
refl 24773
law 24952
subst 24951 24102 879 24580 24953
subst 24944 24945 19822 24950 24954
subst 24944 19822 19635 20659 24955
refl 24775
law 24957
subst 24943 24773 19635 24956 24958
subst 24922 24923 24227 24941 24959
subst 24922 24227 24138 24228 24960
refl 24779
law 24962
subst 24921 24775 24138 24961 24963
subst 24780 24813 24781 24919 24964
subst 24780 24781 24661 24812 24965
+ 24779 24734
refl 24967
law 24968
subst 24772 24779 24661 24966 24969
subst 24093 24735 24662 24770 24970
subst 24093 24662 24100 24731 24971
subst 24093 24100 24121 24658 24972
subst 24071 0 1 3356 24973
intro 24974
mp 107 24975 6126
mp 24038 349 24976
intro 24977
+ 19575 12642
* 24979 24979
+ 19578 12647
* 24981 24981
+ 24980 24982
+ 18185 14121
* 24984 24984
+ 18188 14124
* 24986 24986
+ 24985 24987
* 0 24988
* 24986 24984
* 24984 24986
+ 24990 24991
* 356 24992
+ 24989 24993
+ 24983 24994
* 21817 9490
* 21819 9492
+ 24996 24997
+ 24995 24998
* 24981 24979
* 24979 24981
+ 25000 25001
* 356 24988
* 0 24992
+ 25003 25004
+ 25002 25005
* 21819 9490
* 21817 9492
+ 25007 25008
+ 25006 25009
= 24999 25010
+ 19575 12683
* 25012 25012
+ 19578 12688
* 25014 25014
+ 25013 25015
+ 18220 14121
* 25017 25017
+ 18223 14124
* 25019 25019
+ 25018 25020
* 0 25021
* 25019 25017
* 25017 25019
+ 25023 25024
* 356 25025
+ 25022 25026
+ 25016 25027
* 21817 9525
* 21819 9527
+ 25029 25030
+ 25028 25031
= 25032 1
* 1 24094
+ 25034 24096
+ 25034 25035
+ 18240 25036
+ 12710 25037
+ 19543 12720
+ 19540 12724
* 25039 25040
* 25040 25039
+ 25041 25042
+ 18251 14086
* 25044 25044
+ 18254 14089
* 25046 25046
+ 25045 25047
* 168 25048
* 25046 25044
* 25044 25046
+ 25050 25051
* 0 25052
+ 25049 25053
+ 25043 25054
* 21784 9554
* 21782 9556
+ 25056 25057
+ 25055 25058
* 25014 25012
* 25012 25014
+ 25060 25061
* 356 25021
* 0 25025
+ 25063 25064
+ 25062 25065
* 21819 9525
* 21817 9527
+ 25067 25068
+ 25066 25069
= 1 25070
= 25070 1
+ 25034 14176
+ 25034 25073
+ 18240 25074
+ 12710 19635
+ 25075 25076
* 5 24140
+ 25078 14224
+ 25078 25079
+ 18288 25080
+ 12768 3415
+ 25081 25082
= 25083 1
+ 12710 25036
+ 18240 25085
spec 23176 25036 23177
+ 25074 25076
+ 18240 25088
+ 25080 25082
+ 18288 25090
= 25091 18299
= 25090 1
+ 12710 25035
+ 25034 25094
+ 25078 12774
+ 25078 1
+ 12768 25097
= 25096 25098
* 17 24163
+ 25100 8
+ 25100 1
+ 5 25102
= 25101 25103
all 25104
spec 34 25034 349
spec 25105 12710 25106
spec 25099 25035 25107
+ 25073 25076
+ 25034 25109
+ 25079 25082
+ 25078 25111
= 25112 25097
= 25111 1
+ 12710 24096
+ 25034 25115
spec 25099 24096 25107
+ 14176 25076
+ 25034 25118
+ 14224 25082
+ 25078 25120
= 25121 25097
spec 15629 19635 15630
refl 25119
law 25124
subst 25122 25118 25115 25123 25125
+ 25079 1
+ 25078 14271
= 25127 25128
+ 25100 5
+ 25130 1
= 25131 25101
all 25132
spec 23 25034 349
spec 25133 14176 25134
spec 25129 25076 25135
subst 25114 25119 25116 25126 25136
subst 25114 25116 25094 25117 25137
refl 25110
law 25139
subst 25113 25109 25094 25138 25140
+ 25080 1
+ 25078 25127
= 25142 25143
spec 25133 25073 25134
spec 25144 25076 25145
subst 25093 25110 25095 25141 25146
subst 25093 25095 25085 25108 25147
refl 25089
law 25149
subst 25092 25088 25085 25148 25150
+ 25081 1
+ 18288 25142
= 25152 25153
spec 18382 25074 18383
spec 25154 25076 25155
subst 25084 25089 25086 25151 25156
subst 25084 25086 25038 25087 25157
+ 25075 25058
+ 25081 25069
= 25160 25152
= 25069 1
+ 19635 12710
spec 19770 12710 19771
+ 19635 25057
+ 3415 25068
= 25166 19768
= 25068 1
= 25068 9686
refl 25057
law 25170
subst 25169 21782 10914 22076 25171
subst 25168 15677 12865 15682 25172
subst 25168 12865 12710 12976 25173
refl 25165
law 25175
subst 25167 25057 12710 25174 25176
+ 1 25068
= 25069 25178
= 25067 1
= 25067 9718
refl 25056
law 25182
subst 25181 21784 251 22101 25183
subst 25180 21040 19789 21045 25184
subst 25180 19789 19635 19863 25185
refl 25058
law 25187
subst 25179 25056 19635 25186 25188
subst 25162 25165 25163 25177 25189
subst 25162 25163 25076 25164 25190
refl 25159
law 25192
subst 25161 25058 25076 25191 25193
+ 1 25069
= 25070 25195
= 25066 1
+ 0 25075
spec 3 25075 349
+ 0 25054
+ 0 25065
= 25201 2
= 25065 1
+ 25075 0
add0 25075
law 25205
+ 25075 25053
+ 25081 25064
= 25208 25152
= 25064 1
= 25064 48
= 25025 1
+ 0 25051
+ 0 25024
= 25214 2
= 25024 1
+ 1952 1797
* 25217 0
mul0 25217
law 25219
* 25217 25046
* 4333 25019
* 4333 1
= 25222 25223
= 25019 1
= 25019 14406
refl 25046
law 25227
subst 25226 18254 0 18469 25228
subst 25225 14393 1597 14405 25229
subst 25225 1597 0 1599 25230
refl 25221
law 25232
subst 25224 25046 0 25231 25233
* 1 25019
= 25024 25235
= 25017 1
+ 1952 14086
+ 4332 14121
= 25239 18483
refl 25238
law 25241
subst 25240 14086 1797 14436 25242
= 25017 14440
refl 25044
law 25245
subst 25244 18251 1952 18505 25246
subst 25237 25238 25217 25243 25247
refl 25051
law 25249
subst 25236 25044 25217 25248 25250
subst 25216 25221 25218 25234 25251
subst 25216 25218 0 25220 25252
refl 25213
law 25254
subst 25215 25051 0 25253 25255
+ 1 25024
= 25025 25257
= 25023 1
* 0 25217
spec 49 25217 349
* 0 25044
* 0 25017
= 25263 48
refl 25262
law 25265
subst 25264 25044 25217 25248 25266
* 1 25017
= 25023 25268
refl 25050
law 25270
subst 25269 25046 0 25231 25271
subst 25259 25262 25260 25267 25272
subst 25259 25260 0 25261 25273
refl 25052
law 25275
subst 25258 25050 0 25274 25276
subst 25212 25213 1597 25256 25277
subst 25212 1597 0 1599 25278
refl 25053
law 25280
subst 25211 25052 0 25279 25281
subst 25210 1348 0 1630 25282
refl 25207
law 25284
subst 25209 25053 0 25283 25285
+ 1 25064
= 25065 25287
= 25063 1
* 1 24304
+ 25290 14490
+ 25290 25291
+ 18551 25292
* 168 25293
* 356 4472
= 25295 1
* 168 25292
+ 18563 25297
* 356 4471
+ 18566 25299
= 25300 1
+ 18240 25297
+ 18288 25299
= 25303 18299
= 25299 1
* 168 25290
* 168 25291
+ 25306 25307
* 356 4467
* 356 4470
+ 25309 25310
= 25311 1
+ 25034 25307
+ 25078 25310
= 25314 25097
= 25310 1
+ 25306 14522
+ 25309 14524
= 25318 1
+ 25034 14522
+ 25078 14524
= 25321 25097
refl 25320
law 25323
subst 25322 14522 14176 14574 25324
= 25318 14578
= 25309 1
* 1 24836
* 5 24838
= 25329 59
refl 25328
law 25331
subst 25330 24836 24094 24861 25332
* 6416 24304
spec 6541 24304 6542
* 795 24304
* 856 4466
= 25337 6812
refl 25336
law 25339
subst 25338 795 6416 6547 25340
= 1 25337
spec 6554 24304 6555
subst 25342 25336 25306 25343 25340
subst 25327 25336 25334 25341 25344
subst 25327 25334 25328 25335 25345
subst 25327 25328 25034 25333 25346
refl 25317
law 25348
subst 25326 25306 25034 25347 25349
subst 25319 25320 25073 25325 25350
+ 4467 1
* 356 25352
+ 25309 861
= 25353 25354
spec 4657 25290 4658
spec 25355 14490 25356
subst 25316 25317 25073 25351 25357
refl 25313
law 25359
subst 25315 25307 25073 25358 25360
+ 1 25310
= 25311 25362
refl 25308
law 25364
subst 25363 25306 25034 25347 25365
subst 25312 25313 25074 25361 25366
spec 25355 25291 25356
subst 25305 25308 25074 25367 25368
refl 25302
law 25370
subst 25304 25297 25074 25369 25371
+ 1 25299
= 25300 25373
refl 25298
law 25375
subst 25374 18563 18240 18687 25376
subst 25301 25302 25075 25372 25377
spec 18695 25292 18696
subst 25296 25298 25075 25378 25379
= 25063 861
= 25021 1
+ 25293 0
add0 25293
law 25384
+ 25293 25047
+ 4472 25020
+ 4472 1
= 25387 25388
= 25020 1
* 0 25046
* 0 25019
= 25392 48
refl 25391
law 25394
subst 25393 25046 0 25231 25395
= 25020 25235
refl 25047
law 25398
subst 25397 25046 0 25231 25399
subst 25390 25391 1348 25396 25400
subst 25390 1348 0 1630 25401
refl 25386
law 25403
subst 25389 25047 0 25402 25404
+ 1 25020
= 25021 25406
= 25018 1
* 25217 25217
= 4794 1
+ 18551 25290
+ 25411 25291
+ 4797 1
+ 4465 25352
= 25413 25414
spec 18740 25290 18741
spec 25415 25291 25416
* 1952 25217
* 1797 25217
+ 25418 25419
= 4815 1
+ 25411 25419
= 4820 25413
= 4814 1
* 1797 1952
+ 25425 14709
= 4826 1
+ 25290 14709
= 4831 25352
refl 25428
law 25430
subst 25429 14709 14490 14746 25431
= 4826 14750
= 4824 1
* 17 23396
= 4874 1
* 748 1810
spec 9988 1810 9989
* 70 1810
= 4884 6829
refl 25439
law 25441
subst 25440 70 748 2445 25442
= 1 4884
spec 3655 1810 9998
subst 25444 25439 25435 25445 25442
subst 25436 25439 25437 25443 25446
subst 25436 25437 25290 25438 25447
* 17 23413
= 4900 293
refl 25449
law 25451
subst 25450 23413 23396 23429 25452
spec 14725 1952 14726
subst 25434 25449 25435 25453 25454
subst 25434 25435 25290 25448 25455
refl 25426
law 25457
subst 25433 25425 25290 25456 25458
subst 25427 25428 25291 25432 25459
* 1796 18483
+ 4824 14723
= 25461 25462
spec 14789 1952 14790
spec 25463 1797 25464
subst 25424 25426 25291 25460 25465
refl 25422
law 25467
subst 25423 25419 25291 25466 25468
+ 1 4814
= 4815 25470
= 4813 1
* 1952 1797
+ 18827 25473
= 4949 1
+ 18551 25473
= 4954 18692
= 4948 1
* 1 24387
= 4959 59
refl 25479
law 25481
subst 25480 24387 24304 24409 25482
spec 18845 1797 18846
subst 25478 25479 25290 25483 25484
refl 25476
law 25486
subst 25477 25473 25290 25485 25487
+ 1 4948
= 4949 25489
refl 25474
law 25491
subst 25490 18827 18551 18876 25492
subst 25475 25476 25411 25488 25493
spec 18883 1797 18890
subst 25472 25474 25411 25494 25495
refl 25420
law 25497
subst 25471 25418 25411 25496 25498
subst 25421 25422 25412 25469 25499
+ 18843 14723
= 25223 25501
spec 18903 1797 18904
spec 25502 25217 25503
subst 25410 25420 25412 25500 25504
subst 25410 25412 25293 25417 25505
* 25217 25044
* 4333 25017
= 25508 25223
refl 25507
law 25510
subst 25509 25044 25217 25248 25511
= 25018 25268
refl 25045
law 25514
subst 25513 25044 25217 25248 25515
subst 25408 25507 25409 25512 25516
subst 25408 25409 25293 25506 25517
refl 25048
law 25519
subst 25407 25045 25293 25518 25520
subst 25382 25386 25383 25405 25521
subst 25382 25383 25293 25385 25522
refl 25049
law 25524
subst 25381 25048 25293 25523 25525
subst 25289 25294 25075 25380 25526
refl 25054
law 25528
subst 25288 25049 25075 25527 25529
subst 25203 25207 25204 25286 25530
subst 25203 25204 25075 25206 25531
refl 25200
law 25533
subst 25202 25054 25075 25532 25534
+ 1 25065
= 25066 25536
= 25062 1
+ 0 25042
+ 0 25061
= 25540 2
= 25061 1
+ 13408 879
* 25543 0
mul0 25543
law 25545
* 25543 25039
+ 13414 2070
* 25548 25014
* 25548 1
= 25549 25550
= 25014 1
= 25014 13476
refl 25039
law 25554
subst 25553 19543 0 20337 25555
subst 25552 13420 1597 13475 25556
subst 25552 1597 0 1599 25557
refl 25547
law 25559
subst 25551 25039 0 25558 25560
* 1 25014
= 25061 25562
= 25012 1
+ 879 13408
spec 20351 13408 20352
+ 879 12724
+ 2070 12683
= 25568 2288
refl 25567
law 25570
subst 25569 12724 13408 13546 25571
= 25012 13550
refl 25040
law 25574
subst 25573 19540 879 20376 25575
subst 25564 25567 25565 25572 25576
subst 25564 25565 25543 25566 25577
refl 25042
law 25579
subst 25563 25040 25543 25578 25580
subst 25542 25547 25544 25561 25581
subst 25542 25544 0 25546 25582
refl 25539
law 25584
subst 25541 25042 0 25583 25585
+ 1 25061
= 25062 25587
= 25060 1
* 0 25543
spec 49 25543 349
* 0 25040
* 0 25012
= 25593 48
refl 25592
law 25595
subst 25594 25040 25543 25578 25596
* 1 25012
= 25060 25598
refl 25041
law 25600
subst 25599 25039 0 25558 25601
subst 25589 25592 25590 25597 25602
subst 25589 25590 0 25591 25603
refl 25043
law 25605
subst 25588 25041 0 25604 25606
subst 25538 25539 1597 25586 25607
subst 25538 1597 0 1599 25608
refl 25055
law 25610
subst 25537 25043 0 25609 25611
subst 25197 25200 25198 25535 25612
subst 25197 25198 25075 25199 25613
refl 25059
law 25615
subst 25196 25055 25075 25614 25616
subst 25072 25159 25077 25194 25617
subst 25072 25077 25038 25158 25618
subst 25071 25059 25038 25619 25616
+ 25034 19635
+ 25034 25621
+ 12710 25622
+ 18240 14176
+ 25623 25624
+ 25078 3415
+ 25078 25626
+ 12768 25627
+ 18288 14224
+ 25628 25629
= 25630 1
+ 25622 25624
+ 12710 25632
+ 25627 25629
+ 12768 25634
= 25635 12774
= 25634 1
+ 18240 25035
+ 25034 25638
+ 25078 18299
+ 18288 25097
= 25640 25641
spec 25105 18240 25106
spec 25642 25035 25643
+ 25621 25624
+ 25034 25645
+ 25626 25629
+ 25078 25647
= 25648 25097
= 25647 1
+ 18240 24096
+ 25034 25651
spec 25642 24096 25643
+ 19635 25624
+ 25034 25654
+ 3415 25629
+ 25078 25656
= 25657 25097
= 25656 1
+ 18240 24692
+ 18288 24694
= 25661 18299
refl 25660
law 25663
subst 25662 24692 24096 24697 25664
spec 21455 14176 21456
subst 25659 25660 25651 25665 25666
refl 25655
law 25668
subst 25658 25654 25651 25667 25669
+ 25626 1
+ 25078 19768
= 25671 25672
spec 25133 19635 25134
spec 25673 25624 25674
subst 25650 25655 25652 25670 25675
subst 25650 25652 25638 25653 25676
refl 25646
law 25678
subst 25649 25645 25638 25677 25679
+ 25627 1
+ 25078 25671
= 25681 25682
spec 25133 25621 25134
spec 25683 25624 25684
subst 25637 25646 25639 25680 25685
subst 25637 25639 25037 25644 25686
refl 25633
law 25688
subst 25636 25632 25037 25687 25689
+ 25628 1
+ 12768 25681
= 25691 25692
spec 13678 25622 13679
spec 25693 25624 25694
subst 25631 25633 25038 25690 25695
* 21782 9554
* 21784 9556
+ 25697 25698
+ 25623 25699
+ 25628 25031
= 25701 25691
= 25031 1
+ 14176 18240
spec 15069 18240 15070
+ 14176 25698
+ 14224 25030
= 25707 14271
= 25030 1
= 25030 9686
refl 25698
law 25711
subst 25710 21784 251 22101 25712
subst 25709 21501 19119 21506 25713
subst 25709 19119 18240 19213 25714
refl 25706
law 25716
subst 25708 25698 18240 25715 25717
+ 1 25030
= 25031 25719
= 25029 1
= 25029 9718
refl 25697
law 25723
subst 25722 21782 10914 22076 25724
subst 25721 16173 15088 16178 25725
subst 25721 15088 14176 15194 25726
refl 25699
law 25728
subst 25720 25697 14176 25727 25729
subst 25703 25706 25704 25718 25730
subst 25703 25704 25624 25705 25731
refl 25700
law 25733
subst 25702 25699 25624 25732 25734
+ 1 25031
= 25032 25736
* 25040 25040
* 25039 25039
+ 25738 25739
* 0 25048
* 168 25052
+ 25741 25742
+ 25740 25743
= 25028 1
+ 25623 0
add0 25623
law 25747
+ 25623 25743
+ 25628 25027
= 25750 25691
= 25027 1
+ 0 25742
+ 0 25026
= 25754 2
= 25026 1
= 25026 861
refl 25742
law 25758
subst 25757 25052 0 25279 25759
subst 25756 4198 0 4200 25760
refl 25753
law 25762
subst 25755 25742 0 25761 25763
+ 1 25026
= 25027 25765
= 25022 1
* 0 25293
spec 49 25293 349
= 25022 48
refl 25741
law 25771
subst 25770 25048 25293 25523 25772
subst 25767 25768 0 25769 25773
refl 25743
law 25775
subst 25766 25741 0 25774 25776
subst 25752 25753 1597 25764 25777
subst 25752 1597 0 1599 25778
refl 25749
law 25780
subst 25751 25743 0 25779 25781
+ 1 25027
= 25028 25783
= 25016 1
+ 25623 25739
+ 25628 25015
= 25787 25691
= 25015 1
* 0 25039
* 0 25014
= 25791 48
refl 25790
law 25793
subst 25792 25039 0 25558 25794
= 25015 25562
refl 25739
law 25797
subst 25796 25039 0 25558 25798
subst 25789 25790 1348 25795 25799
subst 25789 1348 0 1630 25800
refl 25786
law 25802
subst 25788 25739 0 25801 25803
+ 1 25015
= 25016 25805
= 25013 1
* 25543 25543
* 25548 25548
= 25809 1
+ 12710 25034
+ 25811 25621
+ 12768 25078
+ 25813 1
= 25814 25098
spec 13678 25034 13679
spec 25815 25621 25816
* 13408 25543
* 879 25543
+ 25818 25819
* 13414 25548
* 2070 25548
+ 25821 25822
= 25823 1
+ 25811 25819
+ 25813 25822
= 25826 25814
= 25822 1
* 879 13408
+ 25829 19822
* 2070 13414
+ 25831 4131
= 25832 1
+ 25034 19822
+ 25078 4131
= 25835 25097
refl 25834
law 25837
subst 25836 19822 19635 20659 25838
= 25832 20663
= 25831 1
* 17 23596
* 128 23598
= 25843 1
* 748 21923
spec 9988 21923 9989
* 70 21923
* 296 21970
= 25848 22867
refl 25847
law 25850
subst 25849 70 748 2445 25851
= 1 25848
spec 3655 21923 9998
subst 25853 25847 25842 25854 25851
subst 25844 25847 25845 25852 25855
subst 25844 25845 25034 25846 25856
* 17 23614
* 128 23616
= 25859 293
refl 25858
law 25861
subst 25860 23614 23596 23639 25862
spec 19801 13408 19802
subst 25841 25858 25842 25863 25864
subst 25841 25842 25034 25857 25865
refl 25830
law 25867
subst 25840 25829 25034 25866 25868
subst 25833 25834 25621 25839 25869
* 2070 13500
+ 25831 19799
= 25871 25872
spec 20702 13408 20703
spec 25873 879 25874
subst 25828 25830 25621 25870 25875
refl 25825
law 25877
subst 25827 25819 25621 25876 25878
+ 1 25822
= 25823 25880
= 25821 1
* 13408 879
+ 13900 25883
* 13414 2070
+ 13903 25885
= 25886 1
+ 12710 25883
+ 12768 25885
= 25889 12774
= 25885 1
* 1 24595
* 5 24597
= 25893 59
refl 25892
law 25895
subst 25894 24595 24094 24625 25896
spec 13919 879 13920
subst 25891 25892 25034 25897 25898
refl 25888
law 25900
subst 25890 25883 25034 25899 25901
+ 1 25885
= 25886 25903
refl 25884
law 25905
subst 25904 13900 12710 13971 25906
subst 25887 25888 25811 25902 25907
spec 13978 879 13987
subst 25882 25884 25811 25908 25909
refl 25820
law 25911
subst 25881 25818 25811 25910 25912
subst 25824 25825 25812 25879 25913
+ 13917 19799
= 25550 25915
spec 14000 879 14001
spec 25916 25543 25917
subst 25810 25820 25812 25914 25918
subst 25810 25812 25623 25817 25919
* 25543 25040
* 25548 25012
= 25922 25550
refl 25921
law 25924
subst 25923 25040 25543 25578 25925
= 25013 25598
refl 25738
law 25928
subst 25927 25040 25543 25578 25929
subst 25807 25921 25808 25926 25930
subst 25807 25808 25623 25920 25931
refl 25740
law 25933
subst 25806 25738 25623 25932 25934
subst 25785 25786 25746 25804 25935
subst 25785 25746 25623 25748 25936
refl 25744
law 25938
subst 25784 25740 25623 25937 25939
subst 25745 25749 25746 25782 25940
subst 25745 25746 25623 25748 25941
+ 25744 25699
refl 25943
law 25944
subst 25737 25744 25623 25942 25945
subst 25033 25700 25625 25735 25946
subst 25033 25625 25038 25696 25947
subst 25033 25038 25059 25620 25948
subst 25011 0 5 6186 25949
mp 24038 349 25950
intro 25951
mp 3254 24978 25952
intro 25953
dne 25954
subst 24005 0 128 7941 25955
mp 21799 349 25956
intro 25957
mp 3132 23972 25958
intro 25959
dne 25960
subst 21764 0 145 10694 25961
mp 16495 349 25962
intro 25963
mp 3018 21729 25964
intro 25965
dne 25966
subst 16450 0 172 16454 25967
mp 2955 349 25968
intro 25969
mp 2916 16409 25970
intro 25971
dne 25972
subst 2910 0 169 2914 25973
intro 25974
= 483 0
= 795 0
imp 108 2869
imp 25977 25978
spec 166 169 349
spec 25979 168 25980
= 583 1
= 1 584
spec 3772 169 3773
refl 170
law 25985
subst 25983 170 483 25984 25986
subst 25982 170 0 349 25987
mp 25976 25981 25988
mp 2870 25989 349
mp 2871 25975 25990
mp 277 349 25991
intro 25992
+ 2876 360
+ 355 25994
* 25995 25995
+ 367 2872
+ 366 25997
* 25998 25998
+ 25996 25999
+ 385 2903
+ 26000 26001
+ 2891 400
+ 394 26003
+ 405 2894
+ 403 26005
* 26004 26006
+ 414 2884
+ 413 26008
+ 2887 421
+ 419 26010
* 26009 26011
+ 26007 26012
+ 26002 26013
* 25998 25995
* 25995 25998
+ 26015 26016
+ 2881 431
+ 26017 26018
* 26009 26006
* 26004 26011
+ 26020 26021
+ 26019 26022
= 26014 26023
= 1 356
refl 168
law 26026
subst 26025 168 0 349 26027
+ 2921 190
+ 182 26029
* 26030 26030
+ 197 2917
+ 196 26032
* 26033 26033
+ 26031 26034
+ 220 2948
+ 26035 26036
+ 2936 235
+ 228 26038
+ 244 2939
+ 240 26040
* 26039 26041
+ 253 2929
+ 252 26043
+ 2932 260
+ 258 26045
* 26044 26046
+ 26042 26047
+ 26037 26048
* 26033 26030
* 26030 26033
+ 26050 26051
+ 2926 270
+ 26052 26053
* 26044 26041
* 26039 26046
+ 26055 26056
+ 26054 26057
= 26049 26058
+ 2963 360
+ 2957 26060
* 26061 26061
+ 367 2958
+ 2962 26063
* 26064 26064
+ 26062 26065
* 168 2974
+ 26067 3005
+ 26066 26068
+ 2992 400
+ 2983 26070
+ 405 2995
+ 403 26072
* 26071 26073
+ 414 2984
+ 2991 26075
+ 2987 421
+ 419 26077
* 26076 26078
+ 26074 26079
+ 26069 26080
* 26064 26061
* 26061 26064
+ 26082 26083
* 168 2978
+ 2975 26085
+ 26084 26086
* 26076 26073
* 26071 26078
+ 26088 26089
+ 26087 26090
= 26081 26091
+ 3020 26029
* 26093 26093
+ 3024 26032
* 26095 26095
+ 26094 26096
* 169 3034
+ 26098 3056
+ 26097 26099
+ 3044 26038
* 26101 26041
+ 3047 26043
* 26103 26046
+ 26102 26104
+ 26100 26105
* 26095 26093
* 26093 26095
+ 26107 26108
* 169 3038
+ 3035 26110
+ 26109 26111
* 26103 26041
* 26101 26046
+ 26113 26114
+ 26112 26115
= 26106 26116
* 168 3068
+ 3075 26118
+ 3065 26119
* 26120 26120
* 168 3066
+ 26122 3069
+ 3074 26123
* 26124 26124
+ 26121 26125
* 168 3089
+ 26127 3119
+ 26126 26128
* 168 3102
+ 3108 26130
+ 3099 26131
* 26132 26073
* 168 3100
+ 26134 3103
+ 3107 26135
* 26136 26078
+ 26133 26137
+ 26129 26138
* 26124 26120
* 26120 26124
+ 26140 26141
* 168 3093
+ 3090 26143
+ 26142 26144
* 26136 26073
* 26132 26078
+ 26146 26147
+ 26145 26148
= 26139 26149
* 169 3135
+ 3140 26151
+ 3020 26152
* 26153 26153
* 169 3133
+ 26155 3136
+ 3024 26156
* 26157 26157
+ 26154 26158
* 169 3152
+ 26160 3180
+ 26159 26161
* 169 3164
+ 3169 26163
+ 3044 26164
* 26165 26041
* 169 3160
+ 26167 3165
+ 3047 26168
* 26169 26046
+ 26166 26170
+ 26162 26171
* 26157 26153
* 26153 26157
+ 26173 26174
* 169 3156
+ 3153 26176
+ 26175 26177
* 26169 26041
* 26165 26046
+ 26179 26180
+ 26178 26181
= 26172 26182
* 168 3192
+ 3198 26184
+ 3189 26185
* 26186 26186
* 168 3190
+ 26188 3193
+ 3197 26189
* 26190 26190
+ 26187 26191
* 168 3210
+ 26193 3242
+ 26192 26194
* 168 3222
+ 3229 26196
+ 3099 26197
+ 3226 26072
* 26198 26199
* 168 3218
+ 26201 3223
+ 3107 26202
+ 3233 26077
* 26203 26204
+ 26200 26205
+ 26195 26206
* 26190 26186
* 26186 26190
+ 26208 26209
* 168 3214
+ 3211 26211
+ 26210 26212
* 26203 26199
* 26198 26204
+ 26214 26215
+ 26213 26216
= 26207 26217
+ 3255 26152
* 26219 26219
+ 3258 26156
* 26221 26221
+ 26220 26222
* 169 3268
+ 26224 3289
+ 26223 26225
+ 3276 26040
* 26165 26227
+ 3280 26045
* 26169 26229
+ 26228 26230
+ 26226 26231
* 26221 26219
* 26219 26221
+ 26233 26234
* 169 3272
+ 3269 26236
+ 26235 26237
* 26169 26227
* 26165 26229
+ 26239 26240
+ 26238 26241
= 26232 26242
* 168 3300
+ 3306 26244
+ 3297 26245
* 26246 26246
* 168 3298
+ 26248 3301
+ 3305 26249
* 26250 26250
+ 26247 26251
* 168 3320
+ 26253 3345
+ 26252 26254
+ 747 3335
+ 3328 26256
* 26198 26257
+ 3329 755
+ 3334 26259
* 26203 26260
+ 26258 26261
+ 26255 26262
* 26250 26246
* 26246 26250
+ 26264 26265
* 168 3324
+ 3321 26267
+ 26266 26268
* 26203 26257
* 26198 26260
+ 26270 26271
+ 26269 26272
= 26263 26273
* 168 3359
+ 3364 26275
+ 3297 26276
* 26277 26277
* 168 3357
+ 26279 3360
+ 3305 26280
* 26281 26281
+ 26278 26282
* 168 3376
+ 26284 3467
+ 26283 26285
* 168 3384
+ 26287 3393
+ 3328 26288
* 26198 26289
* 168 3387
+ 3385 26291
+ 3334 26292
* 26203 26293
+ 26290 26294
+ 26286 26295
= 26296 1
* 5 17767
* 5 26298
* 172 392
* 5 26300
* 5 26301
* 145 392
* 128 26303
* 5 26304
* 145 2081
* 128 26306
* 128 26307
+ 26308 3415
+ 26305 26309
+ 26305 26310
+ 26302 26311
+ 26299 26312
* 169 3421
+ 26314 3428
+ 3258 26315
* 169 3423
+ 3422 26317
+ 3255 26318
* 26316 26319
* 26319 26316
+ 26320 26321
* 169 3444
+ 5704 26323
+ 26322 26324
* 169 3448
+ 26326 3457
+ 3276 26327
* 26169 26328
* 169 3451
+ 3449 26330
+ 3280 26331
* 26165 26332
+ 26329 26333
+ 26325 26334
* 26281 26277
* 26277 26281
+ 26336 26337
* 168 3380
+ 3377 26339
+ 26338 26340
* 26203 26289
* 26198 26293
+ 26342 26343
+ 26341 26344
= 1 26345
= 26345 1
+ 26305 26305
+ 26302 26309
+ 26299 26349
+ 26348 26350
* 173 483
* 147 26352
* 17 26353
+ 26354 26354
* 173 494
* 173 26356
* 17 26357
* 17 26358
* 169 483
* 17 26360
* 17 26361
* 147 16705
* 147 26363
+ 26364 3499
+ 26362 26365
+ 26359 26366
+ 26355 26367
= 26368 1
+ 26302 26310
+ 26299 26370
+ 26305 26371
+ 26354 26365
+ 26362 26373
+ 26359 26374
+ 26354 26375
= 26376 1
+ 26305 26370
+ 26299 26378
+ 26354 26374
+ 26359 26380
+ 26359 1
= 26381 26382
+ 26362 1
+ 26354 26384
+ 26354 1
+ 26362 26386
= 26385 26387
* 172 583
* 145 26389
* 128 26390
+ 26391 8
+ 26391 1
+ 5 26393
= 26392 26394
all 26395
spec 34 26305 349
spec 26396 26302 26397
spec 26388 26310 26398
refl 26379
law 26400
subst 26383 26378 26312 26399 26401
+ 26354 26382
+ 26359 26386
= 26403 26404
spec 26396 26299 26397
spec 26405 26370 26406
subst 26377 26379 26313 26402 26407
+ 26305 26350
+ 26305 26409
+ 26354 26367
+ 26354 26411
= 26412 26386
= 26411 1
+ 26305 26349
+ 26299 26415
+ 26354 26366
+ 26359 26417
= 26418 26382
spec 26388 26309 26398
refl 26416
law 26421
subst 26419 26415 26370 26420 26422
spec 26405 26349 26406
subst 26414 26416 26371 26423 26424
refl 26410
law 26426
subst 26413 26409 26371 26425 26427
+ 26355 1
+ 26354 26386
= 26429 26430
+ 26391 5
+ 26432 1
= 26433 26392
all 26434
spec 23 26305 349
spec 26435 26305 26436
spec 26431 26350 26437
subst 26369 26410 26372 26428 26438
subst 26369 26372 26313 26408 26439
+ 26348 26334
+ 26355 26344
= 26442 26429
= 26344 1
+ 26350 0
add0 26350
law 26446
+ 26350 26333
+ 26367 26343
+ 26367 1
= 26449 26450
= 26343 1
* 0 26332
* 0 26293
= 26454 48
= 26293 1
+ 0 26331
+ 0 26292
= 26458 2
= 26292 1
+ 0 26330
+ 0 26291
= 26462 2
= 26291 1
mul0 169
law 26465
= 26291 795
refl 26330
law 26468
subst 26467 3451 0 3865 26469
subst 26464 3098 0 26466 26470
refl 26461
law 26472
subst 26463 26330 0 26471 26473
+ 1 26291
= 26292 26475
refl 26331
law 26477
subst 26476 3449 0 4218 26478
subst 26460 26461 1597 26474 26479
subst 26460 1597 0 1599 26480
refl 26457
law 26482
subst 26459 26331 0 26481 26483
+ 1 26292
= 26293 26485
refl 26332
law 26487
subst 26486 3280 0 3940 26488
subst 26456 26457 1597 26484 26489
subst 26456 1597 0 1599 26490
refl 26453
law 26492
subst 26455 26332 0 26491 26493
* 1 26293
= 26343 26495
= 26198 1
+ 0 26164
+ 0 26197
= 26499 2
= 26197 1
+ 0 26163
+ 0 26196
= 26503 2
= 26196 1
= 26196 795
refl 26163
law 26507
subst 26506 3164 0 3983 26508
subst 26505 3098 0 26466 26509
refl 26502
law 26511
subst 26504 26163 0 26510 26512
+ 1 26196
= 26197 26514
refl 26164
law 26516
subst 26515 3169 0 4275 26517
subst 26501 26502 1597 26513 26518
subst 26501 1597 0 1599 26519
refl 26498
law 26521
subst 26500 26164 0 26520 26522
+ 1 26197
= 26198 26524
refl 26165
law 26526
subst 26525 3044 0 4063 26527
subst 26497 26498 1597 26523 26528
subst 26497 1597 0 1599 26529
refl 26333
law 26531
subst 26496 26165 0 26530 26532
subst 26452 26453 1348 26494 26533
subst 26452 1348 0 1630 26534
refl 26448
law 26536
subst 26451 26333 0 26535 26537
+ 1 26343
= 26344 26539
= 26342 1
+ 26306 250
* 5 6826
+ 26543 238
* 26542 26544
+ 16705 412
+ 9162 230
* 26546 26547
= 26548 1
+ 26299 26308
+ 26302 3415
+ 26550 26551
+ 26359 26364
+ 26362 3499
+ 26553 26554
= 26555 1
+ 26308 26551
+ 26299 26557
+ 26364 26554
+ 26359 26559
= 26560 26382
+ 26364 26384
+ 26364 1
+ 26362 26563
= 26562 26564
* 145 16758
* 145 26566
+ 26567 8
+ 26567 1
+ 5 26569
= 26568 26570
all 26571
spec 34 26308 349
spec 26572 26302 26573
spec 26565 3415 26574
refl 26558
law 26576
subst 26561 26557 26349 26575 26577
+ 26553 1
+ 26359 26563
= 26579 26580
* 172 572
* 172 26582
* 128 26583
* 128 26584
+ 26585 5
+ 26586 1
+ 26585 8
= 26587 26588
all 26589
spec 23 26299 349
spec 26590 26308 26591
spec 26581 26551 26592
subst 26556 26558 26350 26578 26593
* 26306 26544
* 250 26544
+ 26595 26596
* 16705 26547
* 412 26547
+ 26598 26599
= 26600 1
+ 26550 26596
+ 26553 26599
= 26603 26579
= 26599 1
* 250 26543
+ 26606 4080
* 412 9162
+ 26608 4081
= 26609 1
+ 26302 4080
+ 26362 4081
= 26612 26384
refl 26611
law 26614
subst 26613 4080 3415 4181 26615
+ 1 4081
= 26609 26617
= 26608 1
* 5 392
* 5 26620
* 172 26621
* 17 483
* 17 26623
* 169 26624
= 26625 1
* 172 26620
* 5 26627
* 169 26623
* 17 26629
= 26630 70
= 26629 1
* 4332 392
spec 4990 392 4991
* 203 392
* 373 483
* 1 483
= 26636 26637
refl 26635
law 26639
subst 26638 203 4332 4413 26640
= 1 26636
spec 5017 392 5018
subst 26642 26635 26627 26643 26640
subst 26632 26635 26633 26641 26644
subst 26632 26633 26301 26634 26645
refl 26628
law 26647
subst 26631 26627 26301 26646 26648
* 4332 26620
spec 4990 26620 4991
* 203 26620
* 373 26623
* 1 26623
= 26653 26654
refl 26652
law 26656
subst 26655 203 4332 4413 26657
= 1 26653
spec 5017 26620 5018
subst 26659 26652 26622 26660 26657
subst 26626 26652 26650 26658 26661
subst 26626 26650 26628 26651 26662
subst 26626 26628 26302 26649 26663
* 172 26543
* 172 26665
* 169 9162
* 169 26667
= 26668 734
= 26667 1
* 172 6826
* 5 26671
* 169 8652
* 17 26673
= 26674 70
= 26673 1
* 4332 169
spec 4990 169 4991
* 203 169
* 373 168
= 26680 6416
refl 26679
law 26682
subst 26681 203 4332 4413 26683
= 1 26680
spec 5017 169 5018
subst 26685 26679 26671 26686 26683
subst 26676 26679 26677 26684 26687
subst 26676 26677 26620 26678 26688
refl 26672
law 26690
subst 26675 26671 26620 26689 26691
* 4332 6826
spec 4990 6826 4991
* 203 6826
* 373 8652
* 1 8652
= 26696 26697
refl 26695
law 26699
subst 26698 203 4332 4413 26700
= 1 26696
spec 5017 6826 5018
subst 26702 26695 26665 26703 26700
subst 26670 26695 26693 26701 26704
subst 26670 26693 26672 26694 26705
subst 26670 26672 26621 26692 26706
refl 26666
law 26708
subst 26669 26665 26621 26707 26709
spec 4177 26543 4178
subst 26619 26666 26622 26710 26711
subst 26619 26622 26302 26664 26712
refl 26607
law 26714
subst 26618 26606 26302 26713 26715
subst 26610 26611 26551 26616 26716
+ 9162 1
* 412 26718
+ 26608 4175
= 26719 26720
* 494 8
* 494 5
* 494 1
+ 26723 26724
= 26722 26725
all 26726
spec 74 250 349
spec 26727 26543 26728
spec 26721 238 26729
subst 26605 26607 26551 26717 26730
refl 26602
law 26732
subst 26604 26596 26551 26731 26733
+ 1 26599
= 26600 26735
= 26598 1
* 26306 26543
* 26306 238
+ 26738 26739
* 16705 9162
* 16705 230
+ 26741 26742
= 26743 1
+ 26299 26739
+ 26359 26742
= 26746 26382
= 26742 1
* 128 14495
* 145 26749
* 147 21923
* 173 26751
= 26752 1
* 145 14495
* 128 26754
* 173 21923
* 147 26756
= 26757 184
= 26756 1
* 1796 2081
spec 4844 2081 4845
* 206 2081
* 375 2098
= 26763 19122
refl 26762
law 26765
subst 26764 206 1796 2033 26766
= 1 26763
spec 4856 2081 4857
subst 26768 26762 26754 26769 26766
subst 26759 26762 26760 26767 26770
subst 26759 26760 26307 26761 26771
refl 26755
law 26773
subst 26758 26754 26307 26772 26774
* 1796 14495
spec 4844 14495 4845
* 206 14495
* 375 21923
= 26779 23596
refl 26778
law 26781
subst 26780 206 1796 2033 26782
= 1 26779
spec 4856 14495 4857
subst 26784 26778 26750 26785 26782
subst 26753 26778 26776 26783 26786
subst 26753 26776 26755 26777 26787
subst 26753 26755 26308 26775 26788
* 2081 238
* 145 26790
* 2098 230
* 173 26792
= 26793 204
= 26792 1
* 145 8263
* 173 10914
= 26797 1
* 145 8262
* 128 26799
* 147 22883
= 26801 184
= 22883 1
* 1796 169
spec 4844 169 4845
* 206 169
= 22894 6416
refl 26806
law 26808
subst 26807 206 1796 2033 26809
= 1 22894
spec 4856 169 4857
subst 26811 26806 26799 26812 26809
subst 26803 26806 26804 26810 26813
subst 26803 26804 14495 26805 26814
refl 26800
law 26816
subst 26802 26799 14495 26815 26817
* 1796 8262
spec 4844 8262 4845
* 206 8262
* 375 10486
= 26822 13408
refl 26821
law 26824
subst 26823 206 1796 2033 26825
= 1 26822
spec 4856 8262 4857
subst 26827 26821 26796 26828 26825
subst 26798 26821 26819 26826 26829
subst 26798 26819 26800 26820 26830
subst 26798 26800 26749 26818 26831
* 145 8316
* 173 11268
= 26834 204
= 11268 1
= 11271 184
= 795 6416
spec 66 169 349
spec 26838 128 26839
refl 8321
law 26841
subst 26837 365 8262 26840 26842
* 8262 128
* 147 795
= 10489 26845
spec 4101 169 4102
spec 26846 128 26847
= 11280 2046
refl 8329
law 26850
subst 26849 365 8262 26840 26851
= 1 11280
* 456 1
* 168 184
= 26854 26855
all 6554
spec 86 169 349
spec 26857 128 26858
spec 26856 128 26859
subst 26853 8329 8316 26860 26851
subst 26836 8329 26844 26852 26861
subst 26836 26844 8321 26848 26862
subst 26836 8321 8263 26843 26863
refl 26833
law 26865
subst 26835 8316 8263 26864 26866
* 2098 1
* 173 795
= 26868 26869
spec 3674 169 3675
spec 26870 238 26871
subst 26795 26833 26796 26867 26872
subst 26795 26796 26749 26832 26873
refl 26791
law 26875
subst 26794 26790 26749 26874 26876
* 16705 1
* 173 26868
= 26878 26879
spec 3674 2081 3675
spec 26880 238 26881
subst 26748 26791 26750 26877 26882
subst 26748 26750 26308 26789 26883
refl 26745
law 26885
subst 26747 26739 26308 26884 26886
+ 1 26742
= 26743 26888
= 26741 1
* 5 17766
* 5 26891
* 145 26892
* 17 26356
* 17 26894
* 173 26895
= 26896 1
* 145 26891
* 5 26898
* 173 26894
* 17 26900
= 26901 70
= 26900 1
* 2045 17766
spec 3652 17766 3658
* 183 17766
* 181 26356
* 1 26356
= 26907 26908
refl 26906
law 26910
subst 26909 183 2045 2255 26911
= 1 26907
spec 3670 17766 3676
subst 26913 26906 26898 26914 26911
subst 26903 26906 26904 26912 26915
subst 26903 26904 26298 26905 26916
refl 26899
law 26918
subst 26902 26898 26298 26917 26919
* 2045 26891
spec 3652 26891 3658
* 183 26891
* 181 26894
* 1 26894
= 26924 26925
refl 26923
law 26927
subst 26926 183 2045 2255 26928
= 1 26924
spec 3670 26891 3676
subst 26930 26923 26893 26931 26928
subst 26897 26923 26921 26929 26932
subst 26897 26921 26899 26922 26933
subst 26897 26899 26299 26920 26934
* 2081 26543
* 145 26936
* 2098 9162
* 173 26938
= 26939 204
= 26938 1
* 145 7002
* 173 9948
= 26943 1
* 145 7001
* 5 26945
* 173 9947
* 17 26947
= 26948 70
= 26947 1
* 2045 412
spec 3652 412 3658
* 183 412
* 181 494
= 26954 6482
refl 26953
law 26956
subst 26955 183 2045 2255 26957
= 1 26954
spec 3670 412 3676
subst 26959 26953 26945 26960 26957
subst 26950 26953 26951 26958 26961
subst 26950 26951 26891 26952 26962
refl 26946
law 26964
subst 26949 26945 26891 26963 26965
* 2045 7001
spec 3652 7001 3658
* 183 7001
* 181 9947
* 1 9947
= 26970 26971
refl 26969
law 26973
subst 26972 183 2045 2255 26974
= 1 26970
spec 3670 7001 3676
subst 26976 26969 26942 26977 26974
subst 26944 26969 26967 26975 26978
subst 26944 26967 26946 26968 26979
subst 26944 26946 26892 26966 26980
* 169 26543
* 145 26982
* 168 9162
* 173 26984
= 26985 204
= 26984 1
* 168 8652
* 17 26988
= 26989 70
= 26988 1
* 6826 169
* 17 795
= 10066 26993
spec 3656 169 3657
spec 26994 169 26995
* 470 168
= 26997 6416
spec 26838 5 26839
refl 7098
law 27000
subst 26998 379 6826 26999 27001
= 1 26997
* 470 1
* 168 70
= 27004 27005
spec 26857 5 26858
spec 27006 169 27007
subst 27003 7098 7091 27008 27001
subst 26991 7098 26992 27002 27009
subst 26991 26992 7001 26996 27010
refl 7092
law 27012
subst 26990 7091 7001 27011 27013
spec 26994 6826 26995
* 379 6826
* 470 8652
= 27017 26697
refl 27016
law 27019
subst 27018 379 6826 26999 27020
= 1 27017
spec 27006 6826 27007
subst 27022 27016 26982 27023 27020
subst 26987 27016 7087 27021 27024
subst 26987 7087 7092 27015 27025
subst 26987 7092 7002 27014 27026
refl 26983
law 27028
subst 26986 26982 7002 27027 27029
spec 26870 26543 26871
subst 26941 26983 26942 27030 27031
subst 26941 26942 26892 26981 27032
refl 26937
law 27034
subst 26940 26936 26892 27033 27035
spec 26880 26543 26881
subst 26890 26937 26893 27036 27037
subst 26890 26893 26299 26935 27038
refl 26740
law 27040
subst 26889 26738 26299 27039 27041
subst 26744 26745 26550 26887 27042
* 16705 26718
+ 26741 26878
= 27044 27045
* 16758 8
* 16758 5
* 16758 1
+ 27048 27049
= 27047 27050
all 27051
spec 74 26306 349
spec 27052 26543 27053
spec 27046 238 27054
subst 26737 26740 26550 27043 27055
refl 26597
law 27057
subst 26736 26595 26550 27056 27058
subst 26601 26602 26552 26734 27059
* 26546 1
+ 26878 4175
= 27061 27062
+ 16758 5
* 27064 1
+ 27049 59
= 27065 27066
all 27067
spec 80 26306 349
spec 27068 250 27069
spec 27063 26544 27070
subst 26549 26597 26552 27060 27071
subst 26549 26552 26350 26594 27072
* 26542 26328
* 26546 26289
= 27075 27061
= 26289 1
+ 238 26543
+ 1 230
= 4191 27079
spec 15 238 349
spec 27080 26543 27081
+ 238 26327
+ 230 26288
= 27084 4191
= 26288 1
+ 26543 0
add0 26543
law 27088
+ 26543 3457
+ 9162 3393
= 27091 26718
refl 27090
law 27093
subst 27092 3457 0 3869 27094
= 26288 3873
= 26287 1
* 169 241
= 9204 1
* 5 379
= 9210 70
refl 27100
law 27102
subst 27101 379 6826 26999 27103
* 6826 5
spec 26994 5 26995
* 379 5
= 9218 748
refl 27107
law 27109
subst 27108 379 6826 26999 27110
= 1 9218
spec 27006 5 27007
subst 27112 27107 27098 27113 27110
subst 27099 27107 27105 27111 27114
subst 27099 27105 27100 27106 27115
subst 27099 27100 26543 27104 27116
= 26287 795
refl 26326
law 27119
subst 27118 3448 241 3909 27120
subst 27097 27098 26543 27117 27121
refl 26327
law 27123
subst 27096 26326 26543 27122 27124
subst 27086 27090 27087 27095 27125
subst 27086 27087 26543 27089 27126
refl 27083
law 27128
subst 27085 26327 26543 27127 27129
+ 1 26288
= 26289 27131
refl 26328
law 27133
subst 27132 3276 238 4234 27134
subst 27077 27083 27078 27130 27135
subst 27077 27078 26544 27082 27136
refl 27074
law 27138
subst 27076 26328 26544 27137 27139
* 1 26289
= 26342 27141
= 26203 1
+ 250 26306
+ 1 412
= 4251 27145
spec 15 250 349
spec 27146 26306 27147
+ 250 26168
+ 412 26202
= 27150 4251
= 26202 1
+ 26306 0
add0 26306
law 27154
+ 26306 3165
+ 16705 3223
+ 16705 1
= 27157 27158
refl 27156
law 27160
subst 27159 3165 0 3987 27161
= 26202 3991
= 26201 1
* 169 229
= 17318 1
* 145 455
= 17324 204
spec 26838 145 26839
refl 27167
law 27170
subst 27168 455 2081 27169 27171
* 2081 145
spec 26870 145 26871
* 455 145
= 17337 1952
refl 27175
law 27177
subst 27176 455 2081 27169 27178
= 1 17337
* 536 1
* 168 204
= 27181 27182
spec 26857 145 26858
spec 27183 145 27184
subst 27180 27175 27165 27185 27178
subst 27166 27175 27173 27179 27186
subst 27166 27173 27167 27174 27187
subst 27166 27167 26306 27172 27188
= 26201 795
refl 26167
law 27191
subst 27190 3160 229 4032 27192
subst 27164 27165 26306 27189 27193
refl 26168
law 27195
subst 27163 26167 26306 27194 27196
subst 27152 27156 27153 27162 27197
subst 27152 27153 26306 27155 27198
refl 27149
law 27200
subst 27151 26168 26306 27199 27201
+ 1 26202
= 26203 27203
refl 26169
law 27205
subst 27204 3047 250 4291 27206
subst 27143 27149 27144 27202 27207
subst 27143 27144 26542 27148 27208
refl 26329
law 27210
subst 27142 26169 26542 27209 27211
subst 26541 27074 26545 27140 27212
subst 26541 26545 26350 27073 27213
refl 26334
law 27215
subst 26540 26329 26350 27214 27216
subst 26444 26448 26445 26538 27217
subst 26444 26445 26350 26447 27218
refl 26441
law 27220
subst 26443 26334 26350 27219 27221
+ 1 26344
= 26345 27223
= 26341 1
+ 26348 0
add0 26348
law 27227
+ 26348 26324
+ 26355 26340
= 27230 26429
= 26340 1
+ 0 26323
+ 0 26339
= 27234 2
= 26339 1
= 26339 795
refl 26323
law 27238
subst 27237 3444 0 4453 27239
subst 27236 3098 0 26466 27240
refl 27233
law 27242
subst 27235 26323 0 27241 27243
+ 1 26339
= 26340 27245
refl 26324
law 27247
subst 27246 5704 0 5737 27248
subst 27232 27233 1597 27244 27249
subst 27232 1597 0 1599 27250
refl 27229
law 27252
subst 27231 26324 0 27251 27253
+ 1 26340
= 26341 27255
= 26338 1
+ 26305 26321
+ 26354 26337
= 27259 26386
= 26337 1
* 2070 13252
* 2083 20728
= 27263 1
* 5 26303
* 128 27265
* 17 26352
* 147 27267
= 27268 1
* 2381 26303
spec 4881 26303 4882
* 296 26303
* 207 26352
* 1 26352
= 27273 27274
refl 27272
law 27276
subst 27275 296 2381 2453 27277
= 1 27273
spec 4893 26303 4894
subst 27279 27272 27266 27280 27277
subst 27269 27272 27270 27278 27281
subst 27269 27270 26305 27271 27282
* 172 13252
* 128 27284
* 169 20728
* 147 27286
= 27287 184
= 27286 1
* 172 2081
* 5 27290
* 169 2098
* 17 27292
= 27293 70
= 27292 1
* 1822 169
spec 5843 169 5844
* 466 169
* 547 168
= 27299 6416
refl 27298
law 27301
subst 27300 466 1822 4967 27302
= 1 27299
spec 5855 169 5856
subst 27304 27298 27290 27305 27302
subst 27295 27298 27296 27303 27306
subst 27295 27296 26303 27297 27307
refl 27291
law 27309
subst 27294 27290 26303 27308 27310
* 4332 2081
spec 4990 2081 4991
* 203 2081
* 373 2098
= 27315 19122
refl 27314
law 27317
subst 27316 203 4332 4413 27318
= 1 27315
spec 5017 2081 5018
subst 27320 27314 27284 27321 27318
subst 27289 27314 27312 27319 27322
subst 27289 27312 27291 27313 27323
subst 27289 27291 27265 27311 27324
refl 27285
law 27326
subst 27288 27284 27265 27325 27327
spec 4097 13252 4103
subst 27264 27285 27266 27328 27329
subst 27264 27266 26305 27283 27330
* 2070 26316
* 2083 26281
= 27333 4095
= 26281 1
+ 0 13252
spec 3 13252 349
+ 0 26315
+ 0 26280
= 27339 2
= 26280 1
+ 13252 0
add0 13252
law 27343
+ 13252 3428
+ 20728 3360
+ 20728 1
= 27346 27347
refl 27345
law 27349
subst 27348 3428 0 5208 27350
= 26280 5212
= 26279 1
* 169 2045
= 20746 1
* 5 455
= 20752 70
refl 27356
law 27358
subst 27357 455 2081 27169 27359
* 6826 145
spec 26994 145 26995
* 379 145
= 20760 1952
refl 27363
law 27365
subst 27364 379 6826 26999 27366
= 1 20760
spec 27006 145 27007
subst 27368 27363 27354 27369 27366
subst 27355 27363 27361 27367 27370
subst 27355 27361 27356 27362 27371
subst 27355 27356 13252 27360 27372
= 26279 795
refl 26314
law 27375
subst 27374 3421 2045 5153 27376
subst 27353 27354 13252 27373 27377
refl 26315
law 27379
subst 27352 26314 13252 27378 27380
subst 27341 27345 27342 27351 27381
subst 27341 27342 13252 27344 27382
refl 27338
law 27384
subst 27340 26315 13252 27383 27385
+ 1 26280
= 26281 27387
refl 26316
law 27389
subst 27388 3258 0 5174 27390
subst 27335 27338 27336 27386 27391
subst 27335 27336 13252 27337 27392
refl 27332
law 27394
subst 27334 26316 13252 27393 27395
* 1 26281
= 26337 27397
= 26277 1
+ 2070 26318
+ 2083 26276
= 27401 5187
= 26276 1
+ 0 26317
+ 0 26275
= 27405 2
= 26275 1
= 26275 795
refl 26317
law 27409
subst 27408 3423 0 5124 27410
subst 27407 3098 0 26466 27411
refl 27404
law 27413
subst 27406 26317 0 27412 27414
+ 1 26275
= 26276 27416
refl 26318
law 27418
subst 27417 3422 0 5157 27419
subst 27403 27404 1597 27415 27420
subst 27403 1597 0 1599 27421
refl 27400
law 27423
subst 27402 26318 0 27422 27424
+ 1 26276
= 26277 27426
refl 26319
law 27428
subst 27427 3255 2070 5268 27429
subst 27399 27400 5254 27425 27430
subst 27399 5254 2070 5256 27431
refl 26321
law 27433
subst 27398 26319 2070 27432 27434
subst 27261 27332 27262 27396 27435
subst 27261 27262 26305 27331 27436
refl 27258
law 27438
subst 27260 26321 26305 27437 27439
+ 1 26337
= 26338 27441
= 26336 1
* 13252 2070
* 20728 2083
= 27445 1
* 2081 2070
* 5 27447
* 2098 2083
* 17 27449
= 27450 70
= 27449 1
* 128 392
* 145 27453
* 147 483
* 173 27455
= 27456 1
* 1796 392
spec 4844 392 4845
* 206 392
* 375 483
= 27461 26637
refl 27460
law 27463
subst 27462 206 1796 2033 27464
= 1 27461
spec 4856 392 4857
subst 27466 27460 27454 27467 27464
subst 27457 27460 27458 27465 27468
subst 27457 27458 26304 27459 27469
* 169 2070
* 145 27471
* 168 2083
* 173 27473
= 27474 204
= 27473 1
* 128 393
* 147 170
= 27478 184
spec 26838 172 26839
refl 27477
law 27481
subst 27479 393 392 27480 27482
* 8262 172
spec 26846 172 26847
* 365 172
* 456 169
= 27487 2982
refl 27486
law 27489
subst 27488 365 8262 26840 27490
= 1 27487
spec 26856 172 26859
subst 27492 27486 27471 27493 27490
subst 27476 27486 27484 27491 27494
subst 27476 27484 27477 27485 27495
subst 27476 27477 27453 27483 27496
refl 27472
law 27498
subst 27475 27471 27453 27497 27499
spec 26870 2070 26871
subst 27452 27472 27454 27500 27501
subst 27452 27454 26304 27470 27502
refl 27448
law 27504
subst 27451 27447 26304 27503 27505
* 20728 1
* 17 26868
= 27507 27508
spec 3656 2081 3657
spec 27509 2070 27510
subst 27446 27448 26305 27506 27511
* 13252 26319
* 20728 26277
= 27514 27507
refl 27513
law 27516
subst 27515 26319 2070 27432 27517
* 1 26277
= 26336 27519
refl 26320
law 27521
subst 27520 26316 13252 27393 27522
subst 27443 27513 27444 27518 27523
subst 27443 27444 26305 27512 27524
refl 26322
law 27526
subst 27442 26320 26305 27525 27527
subst 27257 27258 26348 27440 27528
refl 26325
law 27530
subst 27256 26322 26348 27529 27531
subst 27225 27229 27226 27254 27532
subst 27225 27226 26348 27228 27533
refl 26335
law 27535
subst 27224 26325 26348 27534 27536
subst 26347 26441 26351 27222 27537
subst 26347 26351 26313 26440 27538
subst 26346 26335 26313 27539 27536
+ 26313 0
add0 26313
law 27542
* 26165 26328
* 26169 26332
+ 27544 27545
+ 26313 27546
+ 26354 26373
+ 26362 27548
+ 26359 27549
+ 27550 26295
+ 27550 1
= 27551 27552
= 26295 1
+ 0 27545
+ 0 26294
= 27556 2
= 26294 1
* 26542 0
mul0 26542
law 27560
* 26542 26332
* 26546 26293
= 27563 27061
refl 27562
law 27565
subst 27564 26332 0 26491 27566
= 26294 26495
refl 27545
law 27569
subst 27568 26169 26542 27209 27570
subst 27558 27562 27559 27567 27571
subst 27558 27559 0 27561 27572
refl 27555
law 27574
subst 27557 27545 0 27573 27575
+ 1 26294
= 26295 27577
= 26290 1
* 0 26544
spec 49 26544 349
* 0 26328
* 0 26289
= 27583 48
refl 27582
law 27585
subst 27584 26328 26544 27137 27586
= 26290 27141
refl 27544
law 27589
subst 27588 26165 0 26530 27590
subst 27579 27582 27580 27587 27591
subst 27579 27580 0 27581 27592
refl 27546
law 27594
subst 27578 27544 0 27593 27595
subst 27554 27555 1597 27576 27596
subst 27554 1597 0 1599 27597
refl 27547
law 27599
subst 27553 27546 0 27598 27600
+ 1 26295
= 26296 27602
* 26319 26319
* 26316 26316
+ 27604 27605
* 169 3440
+ 27607 3445
+ 27606 27608
= 26286 1
+ 26299 3415
+ 26305 26308
+ 26305 27612
+ 26302 27613
+ 27611 27614
+ 26359 3499
+ 26354 26364
+ 26354 27617
+ 26362 27618
+ 27616 27619
= 27620 1
+ 3415 27614
+ 26299 27622
+ 3499 27619
+ 26359 27624
= 27625 26382
= 27624 1
+ 3415 27613
+ 26302 27628
+ 3499 27618
+ 26362 27630
= 27631 26384
= 27630 1
+ 3415 27612
+ 26305 27634
+ 3499 27617
+ 26354 27636
= 27637 26386
= 27636 1
+ 3415 26308
+ 26305 27640
+ 3499 26364
+ 26354 27642
= 27643 26386
spec 3622 26308 3623
refl 27641
law 27646
subst 27644 27640 26309 27645 27647
+ 3499 26386
+ 26354 3620
= 27649 27650
spec 5371 26305 5372
spec 27651 26308 27652
subst 27639 27641 26310 27648 27653
refl 27635
law 27655
subst 27638 27634 26310 27654 27656
spec 27651 27612 27652
subst 27633 27635 26311 27657 27658
refl 27629
law 27660
subst 27632 27628 26311 27659 27661
+ 3499 26384
+ 26362 3620
= 27663 27664
spec 5371 26302 5372
spec 27665 27613 27666
subst 27627 27629 26312 27662 27667
refl 27623
law 27669
subst 27626 27622 26312 27668 27670
+ 27616 1
+ 26359 3620
= 27672 27673
spec 26590 3415 26591
spec 27674 27614 27675
subst 27621 27623 26313 27671 27676
+ 27611 27608
+ 27616 26285
= 27679 27672
= 26285 1
+ 27614 0
add0 27614
law 27683
+ 27614 3445
+ 27619 3467
+ 27619 1
= 27686 27687
refl 27685
law 27689
subst 27688 3445 0 4457 27690
= 26285 4461
= 26284 1
* 169 4472
* 168 4482
= 27695 1
* 169 4465
* 169 4471
+ 27697 27698
* 168 4475
* 168 4481
+ 27700 27701
= 27702 1
+ 26302 27698
+ 26362 27701
= 27705 26384
= 27701 1
* 169 4467
* 169 4470
+ 27708 27709
* 168 4477
* 168 4480
+ 27711 27712
= 27713 1
+ 26305 27709
+ 26354 27712
= 27716 26386
= 27712 1
* 169 4469
+ 27708 27719
* 168 4479
+ 27711 27721
= 27722 1
+ 26305 27719
+ 26354 27721
= 27725 26386
= 27721 1
* 169 4468
* 128 27728
* 168 4478
* 147 27730
= 27731 184
= 27730 1
* 128 27165
* 147 17318
= 27735 184
refl 27734
law 27737
subst 27736 27165 26306 27189 27738
* 8262 229
spec 26846 229 26847
* 365 229
* 456 251
= 27743 4537
refl 27742
law 27745
subst 27744 365 8262 26840 27746
= 1 27743
spec 26856 229 26859
subst 27748 27742 27728 27749 27746
subst 27733 27742 27740 27747 27750
subst 27733 27740 27734 27741 27751
subst 27733 27734 26307 27739 27752
refl 27729
law 27754
subst 27732 27728 26307 27753 27755
* 8262 4468
spec 26846 4468 26847
* 365 4468
* 456 4478
= 27760 4560
refl 27759
law 27762
subst 27761 365 8262 26840 27763
= 1 27760
spec 26856 4468 26859
subst 27765 27759 27719 27766 27763
subst 27727 27759 27757 27764 27767
subst 27727 27757 27729 27758 27768
subst 27727 27729 26308 27756 27769
refl 27724
law 27771
subst 27726 27719 26308 27770 27772
+ 1 27721
= 27722 27774
= 27711 1
* 169 4466
* 5 27777
* 168 4476
* 17 27779
= 27780 70
= 27779 1
* 169 1822
* 128 27783
* 168 1833
* 147 27785
= 27786 184
= 27785 1
* 145 393
* 173 170
= 27790 204
refl 27789
law 27792
subst 27791 393 392 27480 27793
* 2081 172
spec 26870 172 26871
* 455 172
* 536 169
= 27798 2982
refl 27797
law 27800
subst 27799 455 2081 27169 27801
= 1 27798
spec 27183 172 27184
subst 27803 27797 27783 27804 27801
subst 27788 27797 27795 27802 27805
subst 27788 27795 27789 27796 27806
subst 27788 27789 26303 27794 27807
refl 27784
law 27809
subst 27787 27783 26303 27808 27810
* 8262 1822
spec 26846 1822 26847
* 365 1822
* 456 1833
= 27815 4617
refl 27814
law 27817
subst 27816 365 8262 26840 27818
= 1 27815
spec 26856 1822 26859
subst 27820 27814 27777 27821 27818
subst 27782 27814 27812 27819 27822
subst 27782 27812 27784 27813 27823
subst 27782 27784 26304 27811 27824
refl 27778
law 27826
subst 27781 27777 26304 27825 27827
* 6826 4466
spec 26994 4466 26995
* 379 4466
* 470 4476
= 27832 4635
refl 27831
law 27834
subst 27833 379 6826 26999 27835
= 1 27832
spec 27006 4466 27007
subst 27837 27831 27708 27838 27835
subst 27776 27831 27829 27836 27839
subst 27776 27829 27778 27830 27840
subst 27776 27778 26305 27828 27841
refl 27720
law 27843
subst 27775 27708 26305 27842 27844
subst 27723 27724 27612 27773 27845
* 168 4650
+ 27711 795
= 27847 27848
* 356 8
+ 856 861
= 27850 27851
all 27852
spec 74 169 349
spec 27853 4467 27854
spec 27849 4469 27855
subst 27718 27720 27612 27846 27856
refl 27715
law 27858
subst 27717 27709 27612 27857 27859
+ 1 27712
= 27713 27861
refl 27710
law 27863
subst 27862 27708 26305 27842 27864
subst 27714 27715 27613 27860 27865
spec 27849 4470 27855
subst 27707 27710 27613 27866 27867
refl 27704
law 27869
subst 27706 27698 27613 27868 27870
+ 1 27701
= 27702 27872
= 27700 1
* 169 4464
* 5 27875
* 168 4474
* 17 27877
= 27878 70
= 27877 1
* 169 250
* 5 27881
* 168 412
* 17 27883
= 27884 70
= 27883 1
* 172 393
* 169 170
= 27888 734
refl 27887
law 27890
subst 27889 393 392 27480 27891
* 392 172
* 483 1
* 169 795
= 27894 27895
spec 4121 169 4122
spec 27896 172 27897
* 393 172
* 170 169
= 27900 2982
refl 27899
law 27902
subst 27901 393 392 27480 27903
= 1 27900
* 170 1
* 168 734
= 27906 27907
spec 26857 172 26858
spec 27908 172 27909
subst 27905 27899 27881 27910 27903
subst 27886 27899 27893 27904 27911
subst 27886 27893 27887 27898 27912
subst 27886 27887 26300 27892 27913
refl 27882
law 27915
subst 27885 27881 26300 27914 27916
* 6826 250
spec 26994 250 26995
* 379 250
* 470 412
= 27921 4726
refl 27920
law 27923
subst 27922 379 6826 26999 27924
= 1 27921
spec 27006 250 27007
subst 27926 27920 27875 27927 27924
subst 27880 27920 27918 27925 27928
subst 27880 27918 27882 27919 27929
subst 27880 27882 26301 27917 27930
refl 27876
law 27932
subst 27879 27875 26301 27931 27933
* 6826 4464
spec 26994 4464 26995
* 379 4464
* 470 4474
= 27938 4744
refl 27937
law 27940
subst 27939 379 6826 26999 27941
= 1 27938
spec 27006 4464 27007
subst 27943 27937 27697 27944 27941
subst 27874 27937 27935 27942 27945
subst 27874 27935 27876 27936 27946
subst 27874 27876 26302 27934 27947
refl 27699
law 27949
subst 27873 27697 26302 27948 27950
subst 27703 27704 27614 27871 27951
* 168 4759
+ 27700 795
= 27953 27954
spec 27853 4465 27854
spec 27955 4471 27956
subst 27696 27699 27614 27952 27957
= 26284 795
refl 27607
law 27960
subst 27959 3440 4472 5077 27961
subst 27693 27694 27614 27958 27962
refl 27608
law 27964
subst 27692 27607 27614 27963 27965
subst 27681 27685 27682 27691 27966
subst 27681 27682 27614 27684 27967
refl 27678
law 27969
subst 27680 27608 27614 27968 27970
+ 1 26285
= 26286 27972
= 26283 1
+ 3415 26299
spec 3622 26299 3623
+ 3415 27605
+ 3499 26282
= 27978 3620
= 26282 1
* 13252 13252
* 20728 20728
= 27982 1
* 2081 13252
* 5 27984
* 2098 20728
* 17 27986
= 27987 70
= 27986 1
* 169 13252
* 145 27990
* 168 20728
* 173 27992
= 27993 204
= 27992 1
* 169 2081
* 5 27996
* 168 2098
* 17 27998
= 27999 70
= 27998 1
* 2081 169
spec 26870 169 26871
* 455 169
* 536 168
= 28005 6416
refl 28004
law 28007
subst 28006 455 2081 27169 28008
= 1 28005
spec 27183 169 27184
subst 28010 28004 27996 28011 28008
subst 28001 28004 28002 28009 28012
subst 28001 28002 17766 28003 28013
refl 27997
law 28015
subst 28000 27996 17766 28014 28016
* 6826 2081
spec 26994 2081 26995
* 379 2081
* 470 2098
= 28021 19122
refl 28020
law 28023
subst 28022 379 6826 26999 28024
= 1 28021
spec 27006 2081 27007
subst 28026 28020 27990 28027 28024
subst 27995 28020 28018 28025 28028
subst 27995 28018 27997 28019 28029
subst 27995 27997 26891 28017 28030
refl 27991
law 28032
subst 27994 27990 26891 28031 28033
spec 26870 13252 26871
subst 27989 27991 26898 28034 28035
subst 27989 26898 26298 26917 28036
refl 27985
law 28038
subst 27988 27984 26298 28037 28039
spec 27509 13252 27510
subst 27983 27985 26299 28040 28041
* 13252 26316
* 20728 26281
= 28044 27507
refl 28043
law 28046
subst 28045 26316 13252 27393 28047
= 26282 27397
refl 27605
law 28050
subst 28049 26316 13252 27393 28051
subst 27980 28043 27981 28048 28052
subst 27980 27981 26299 28042 28053
refl 27977
law 28055
subst 27979 27605 26299 28054 28056
+ 1 26282
= 26283 28058
= 26278 1
* 2070 26319
* 2083 26277
= 28062 4095
refl 28061
law 28064
subst 28063 26319 2070 27432 28065
= 26278 27519
refl 27604
law 28068
subst 28067 26319 2070 27432 28069
subst 28060 28061 4131 28066 28070
subst 28060 4131 3415 5802 28071
refl 27606
law 28073
subst 28059 27604 3415 28072 28074
subst 27974 27977 27975 28057 28075
subst 27974 27975 27611 27976 28076
refl 27609
law 28078
subst 27973 27606 27611 28077 28079
subst 27610 27678 27615 27971 28080
subst 27610 27615 26313 27677 28081
+ 27609 27546
refl 28083
law 28084
subst 27603 27609 26313 28082 28085
subst 26297 27547 27541 27601 28086
subst 26297 27541 26313 27543 28087
subst 26297 26313 26335 27540 28088
subst 26274 0 1 3356 28089
intro 28090
mp 107 28091 6126
mp 26243 349 28092
intro 28093
* 168 6132
+ 6137 28095
+ 3297 28096
* 28097 28097
* 168 6130
+ 28099 6133
+ 3305 28100
* 28101 28101
+ 28098 28102
* 168 6149
+ 28104 6175
+ 28103 28105
* 168 6157
+ 28107 6165
+ 3328 28108
* 26198 28109
* 168 6159
+ 6158 28111
+ 3334 28112
* 26203 28113
+ 28110 28114
+ 28106 28115
* 28101 28097
* 28097 28101
+ 28117 28118
* 168 6153
+ 6150 28120
+ 28119 28121
* 26203 28109
* 26198 28113
+ 28123 28124
+ 28122 28125
= 28116 28126
* 168 6189
+ 6194 28128
+ 3297 28129
* 28130 28130
* 168 6187
+ 28132 6190
+ 3305 28133
* 28134 28134
+ 28131 28135
* 168 6206
+ 28137 6284
+ 28136 28138
* 168 6214
+ 28140 6222
+ 3328 28141
* 26198 28142
* 168 6216
+ 6215 28144
+ 3334 28145
* 26203 28146
+ 28143 28147
+ 28139 28148
= 28149 1
* 1 17767
* 1 28151
* 1 26300
* 1 28153
* 1 26304
+ 28155 26309
+ 28155 28156
+ 28154 28157
+ 28152 28158
* 169 6238
+ 28160 6245
+ 3258 28161
* 169 6240
+ 6239 28163
+ 3255 28164
* 28162 28165
* 28165 28162
+ 28166 28167
* 169 6261
+ 7650 28169
+ 28168 28170
* 169 6265
+ 28172 6274
+ 3276 28173
* 26169 28174
* 169 6268
+ 6266 28176
+ 3280 28177
* 26165 28178
+ 28175 28179
+ 28171 28180
* 28134 28130
* 28130 28134
+ 28182 28183
* 168 6210
+ 6207 28185
+ 28184 28186
* 26203 28142
* 26198 28146
+ 28188 28189
+ 28187 28190
= 1 28191
= 28191 1
+ 28155 28155
+ 28154 26309
+ 28152 28195
+ 28194 28196
* 5 26353
+ 28198 28198
* 5 26357
* 5 28200
* 5 26360
* 5 28202
+ 28203 26365
+ 28201 28204
+ 28199 28205
= 28206 1
+ 28154 28156
+ 28152 28208
+ 28155 28209
+ 28198 26365
+ 28203 28211
+ 28201 28212
+ 28198 28213
= 28214 1
+ 28155 28208
+ 28152 28216
+ 28198 28212
+ 28201 28218
+ 28201 1
= 28219 28220
+ 28203 1
+ 28198 28222
+ 28198 1
+ 28203 28224
= 28223 28225
* 17 26390
+ 28227 8
+ 28227 1
+ 5 28229
= 28228 28230
all 28231
spec 34 28155 349
spec 28232 28154 28233
spec 28226 28156 28234
refl 28217
law 28236
subst 28221 28216 28158 28235 28237
+ 28198 28220
+ 28201 28224
= 28239 28240
spec 28232 28152 28233
spec 28241 28208 28242
subst 28215 28217 28159 28238 28243
+ 28155 28196
+ 28155 28245
+ 28198 28205
+ 28198 28247
= 28248 28224
= 28247 1
+ 28155 28195
+ 28152 28251
+ 28198 28204
+ 28201 28253
= 28254 28220
spec 28226 26309 28234
refl 28252
law 28257
subst 28255 28251 28208 28256 28258
spec 28241 28195 28242
subst 28250 28252 28209 28259 28260
refl 28246
law 28262
subst 28249 28245 28209 28261 28263
+ 28199 1
+ 28198 28224
= 28265 28266
+ 28227 5
+ 28268 1
= 28269 28228
all 28270
spec 23 28155 349
spec 28271 28155 28272
spec 28267 28196 28273
subst 28207 28246 28210 28264 28274
subst 28207 28210 28159 28244 28275
+ 28194 28180
+ 28199 28190
= 28278 28265
= 28190 1
+ 28196 0
add0 28196
law 28282
+ 28196 28179
+ 28205 28189
+ 28205 1
= 28285 28286
= 28189 1
* 0 28178
* 0 28146
= 28290 48
= 28146 1
+ 0 28177
+ 0 28145
= 28294 2
= 28145 1
+ 0 28176
+ 0 28144
= 28298 2
= 28144 1
= 28144 795
refl 28176
law 28302
subst 28301 6268 0 6625 28303
subst 28300 3098 0 26466 28304
refl 28297
law 28306
subst 28299 28176 0 28305 28307
+ 1 28144
= 28145 28309
refl 28177
law 28311
subst 28310 6266 0 6733 28312
subst 28296 28297 1597 28308 28313
subst 28296 1597 0 1599 28314
refl 28293
law 28316
subst 28295 28177 0 28315 28317
+ 1 28145
= 28146 28319
refl 28178
law 28321
subst 28320 3280 0 3940 28322
subst 28292 28293 1597 28318 28323
subst 28292 1597 0 1599 28324
refl 28289
law 28326
subst 28291 28178 0 28325 28327
* 1 28146
= 28189 28329
refl 28179
law 28331
subst 28330 26165 0 26530 28332
subst 28288 28289 1348 28328 28333
subst 28288 1348 0 1630 28334
refl 28284
law 28336
subst 28287 28179 0 28335 28337
+ 1 28189
= 28190 28339
= 28188 1
* 1 2982
+ 28342 238
* 26542 28343
+ 3630 230
* 26546 28345
= 28346 1
+ 28152 26308
+ 28154 3415
+ 28348 28349
+ 28201 26364
+ 28203 3499
+ 28351 28352
= 28353 1
+ 26308 28349
+ 28152 28355
+ 26364 28352
+ 28201 28357
= 28358 28220
+ 26364 28222
+ 28203 26563
= 28360 28361
spec 26572 28154 26573
spec 28362 3415 28363
refl 28356
law 28365
subst 28359 28355 28195 28364 28366
+ 28351 1
+ 28201 26563
= 28368 28369
* 17 26583
* 17 28371
+ 28372 5
+ 28373 1
+ 28372 8
= 28374 28375
all 28376
spec 23 28152 349
spec 28377 26308 28378
spec 28370 28349 28379
subst 28354 28356 28196 28367 28380
* 26306 28343
* 250 28343
+ 28382 28383
* 16705 28345
* 412 28345
+ 28385 28386
= 28387 1
+ 28348 28383
+ 28351 28386
= 28390 28368
= 28386 1
* 250 28342
+ 28393 4080
* 412 3630
+ 28395 4081
= 28396 1
+ 28154 4080
+ 28203 4081
= 28399 28222
refl 28398
law 28401
subst 28400 4080 3415 4181 28402
= 28396 26617
= 28395 1
* 1 392
* 1 28406
* 172 28407
* 5 483
* 5 28409
* 169 28410
= 28411 1
* 172 28406
* 1 28413
* 169 28409
* 5 28415
= 28416 59
= 28415 1
* 6824 392
spec 6966 392 6967
* 212 392
* 379 483
= 28422 26637
refl 28421
law 28424
subst 28423 212 6824 6901 28425
= 1 28422
spec 7106 392 7107
subst 28427 28421 28413 28428 28425
subst 28418 28421 28419 28426 28429
subst 28418 28419 28153 28420 28430
refl 28414
law 28432
subst 28417 28413 28153 28431 28433
* 6824 28406
spec 6966 28406 6967
* 212 28406
* 379 28409
* 1 28409
= 28438 28439
refl 28437
law 28441
subst 28440 212 6824 6901 28442
= 1 28438
spec 7106 28406 7107
subst 28444 28437 28408 28445 28442
subst 28412 28437 28435 28443 28446
subst 28412 28435 28414 28436 28447
subst 28412 28414 28154 28434 28448
* 172 28342
* 172 28450
* 169 3630
* 169 28452
= 28453 734
= 28452 1
* 172 2982
* 1 28456
* 169 3629
* 5 28458
= 28459 59
= 28458 1
* 6824 169
spec 6966 169 6967
* 212 169
* 379 168
= 28465 6416
refl 28464
law 28467
subst 28466 212 6824 6901 28468
= 1 28465
spec 7106 169 7107
subst 28470 28464 28456 28471 28468
subst 28461 28464 28462 28469 28472
subst 28461 28462 28406 28463 28473
refl 28457
law 28475
subst 28460 28456 28406 28474 28476
* 6824 2982
spec 6966 2982 6967
* 212 2982
* 379 3629
* 1 3629
= 28481 28482
refl 28480
law 28484
subst 28483 212 6824 6901 28485
= 1 28481
spec 7106 2982 7107
subst 28487 28480 28450 28488 28485
subst 28455 28480 28478 28486 28489
subst 28455 28478 28457 28479 28490
subst 28455 28457 28407 28477 28491
refl 28451
law 28493
subst 28454 28450 28407 28492 28494
spec 4177 28342 4178
subst 28405 28451 28408 28495 28496
subst 28405 28408 28154 28449 28497
refl 28394
law 28499
subst 28404 28393 28154 28498 28500
subst 28397 28398 28349 28403 28501
+ 3630 1
* 412 28503
+ 28395 4175
= 28504 28505
spec 26727 28342 26728
spec 28506 238 28507
subst 28392 28394 28349 28502 28508
refl 28389
law 28510
subst 28391 28383 28349 28509 28511
+ 1 28386
= 28387 28513
= 28385 1
* 26306 28342
+ 28516 26739
* 16705 3630
+ 28518 26742
= 28519 1
+ 28152 26739
+ 28201 26742
= 28522 28220
refl 28521
law 28524
subst 28523 26739 26308 26884 28525
= 28519 26888
= 28518 1
* 1 17766
* 1 28529
* 145 28530
* 5 26356
* 5 28532
* 173 28533
= 28534 1
* 145 28529
* 1 28536
* 173 28532
* 5 28538
= 28539 59
= 28538 1
* 1961 17766
spec 6439 17766 6441
* 188 17766
* 211 26356
= 28545 26908
refl 28544
law 28547
subst 28546 188 1961 2323 28548
= 1 28545
spec 6452 17766 6453
subst 28550 28544 28536 28551 28548
subst 28541 28544 28542 28549 28552
subst 28541 28542 28151 28543 28553
refl 28537
law 28555
subst 28540 28536 28151 28554 28556
* 1961 28529
spec 6439 28529 6441
* 188 28529
* 211 28532
* 1 28532
= 28561 28562
refl 28560
law 28564
subst 28563 188 1961 2323 28565
= 1 28561
spec 6452 28529 6453
subst 28567 28560 28531 28568 28565
subst 28535 28560 28558 28566 28569
subst 28535 28558 28537 28559 28570
subst 28535 28537 28152 28557 28571
* 2081 28342
* 145 28573
* 2098 3630
* 173 28575
= 28576 204
= 28575 1
* 1 4726
* 145 28579
* 173 3706
= 28581 1
* 145 4726
* 1 28583
* 173 3705
* 5 28585
= 28586 59
= 28585 1
* 1961 412
spec 6439 412 6441
* 188 412
* 211 494
= 28592 6482
refl 28591
law 28594
subst 28593 188 1961 2323 28595
= 1 28592
spec 6452 412 6453
subst 28597 28591 28583 28598 28595
subst 28588 28591 28589 28596 28599
subst 28588 28589 28529 28590 28600
refl 28584
law 28602
subst 28587 28583 28529 28601 28603
* 1961 4726
spec 6439 4726 6441
* 188 4726
* 211 3705
* 1 3705
= 28608 28609
refl 28607
law 28611
subst 28610 188 1961 2323 28612
= 1 28608
spec 6452 4726 6453
subst 28614 28607 28580 28615 28612
subst 28582 28607 28605 28613 28616
subst 28582 28605 28584 28606 28617
subst 28582 28584 28530 28604 28618
* 169 28342
* 145 28620
* 173 3750
= 28622 204
= 3750 1
* 169 2982
* 1 28625
= 3757 59
= 3756 1
* 2982 169
* 3629 1
* 5 795
= 28630 28631
spec 85 169 6440
spec 28632 169 28633
* 734 169
= 3768 6416
spec 26838 1 26839
refl 28635
law 28638
subst 28636 734 2982 28637 28639
= 1 3768
spec 26857 1 26858
spec 4120 169 28642
subst 28641 28635 28625 28643 28639
subst 28628 28635 28629 28640 28644
subst 28628 28629 4726 28634 28645
refl 28626
law 28647
subst 28627 28625 4726 28646 28648
* 2982 2982
spec 28632 2982 28633
* 734 2982
= 3797 28482
refl 28652
law 28654
subst 28653 734 2982 28637 28655
= 1 3797
spec 4120 2982 28642
subst 28657 28652 28620 28658 28655
subst 28624 28652 28650 28656 28659
subst 28624 28650 28626 28651 28660
subst 28624 28626 28579 28649 28661
refl 28621
law 28663
subst 28623 28620 28579 28662 28664
spec 26870 28342 26871
subst 28578 28621 28580 28665 28666
subst 28578 28580 28530 28619 28667
refl 28574
law 28669
subst 28577 28573 28530 28668 28670
spec 26880 28342 26881
subst 28528 28574 28531 28671 28672
subst 28528 28531 28152 28572 28673
refl 28517
law 28675
subst 28527 28516 28152 28674 28676
subst 28520 28521 28348 28526 28677
* 16705 28503
+ 28518 26878
= 28679 28680
spec 27052 28342 27053
spec 28681 238 28682
subst 28515 28517 28348 28678 28683
refl 28384
law 28685
subst 28514 28382 28348 28684 28686
subst 28388 28389 28350 28512 28687
spec 27063 28343 27070
subst 28347 28384 28350 28688 28689
subst 28347 28350 28196 28381 28690
* 26542 28174
* 26546 28142
= 28693 27061
= 28142 1
+ 238 28342
spec 27080 28342 27081
+ 238 28173
+ 230 28141
= 28699 4191
= 28141 1
+ 28342 0
add0 28342
law 28703
+ 28342 6274
+ 3630 6222
= 28706 28503
refl 28705
law 28708
subst 28707 6274 0 6629 28709
= 28141 6633
= 28140 1
* 169 242
= 3876 1
* 1 734
= 3879 59
refl 28715
law 28717
subst 28716 734 2982 28637 28718
* 2982 1
spec 28632 1 28633
* 734 1
= 3887 64
refl 28722
law 28724
subst 28723 734 2982 28637 28725
= 1 3887
spec 4120 1 28642
subst 28727 28722 28713 28728 28725
subst 28714 28722 28720 28726 28729
subst 28714 28720 28715 28721 28730
subst 28714 28715 28342 28719 28731
= 28140 795
refl 28172
law 28734
subst 28733 6265 242 6668 28735
subst 28712 28713 28342 28732 28736
refl 28173
law 28738
subst 28711 28172 28342 28737 28739
subst 28701 28705 28702 28710 28740
subst 28701 28702 28342 28704 28741
refl 28698
law 28743
subst 28700 28173 28342 28742 28744
+ 1 28141
= 28142 28746
refl 28174
law 28748
subst 28747 3276 238 4234 28749
subst 28695 28698 28696 28745 28750
subst 28695 28696 28343 28697 28751
refl 28692
law 28753
subst 28694 28174 28343 28752 28754
* 1 28142
= 28188 28756
refl 28175
law 28758
subst 28757 26169 26542 27209 28759
subst 28341 28692 28344 28755 28760
subst 28341 28344 28196 28691 28761
refl 28180
law 28763
subst 28340 28175 28196 28762 28764
subst 28280 28284 28281 28338 28765
subst 28280 28281 28196 28283 28766
refl 28277
law 28768
subst 28279 28180 28196 28767 28769
+ 1 28190
= 28191 28771
= 28187 1
+ 0 28194
spec 3 28194 349
+ 0 28170
+ 0 28186
= 28777 2
= 28186 1
+ 0 28169
+ 0 28185
= 28781 2
= 28185 1
* 169 6813
* 168 7698
= 28785 1
* 169 6812
+ 28787 28787
* 168 6819
+ 28789 28789
= 28790 1
+ 28155 28787
+ 28198 28789
= 28793 28224
= 28789 1
* 1 27777
* 5 27779
= 28797 59
refl 28796
law 28799
subst 28798 27777 26304 27825 28800
* 2982 4466
spec 28632 4466 28633
* 734 4466
* 791 4476
= 28805 4635
refl 28804
law 28807
subst 28806 734 2982 28637 28808
= 1 28805
spec 4120 4466 28642
subst 28810 28804 28787 28811 28808
subst 28795 28804 28802 28809 28812
subst 28795 28802 28796 28803 28813
subst 28795 28796 28155 28801 28814
refl 28792
law 28816
subst 28794 28787 28155 28815 28817
+ 1 28789
= 28790 28819
refl 28788
law 28821
subst 28820 28787 28155 28815 28822
subst 28791 28792 28194 28818 28823
* 168 6821
+ 28789 795
= 28825 28826
spec 27853 6812 27854
spec 28827 6812 28828
subst 28786 28788 28194 28824 28829
= 28185 795
refl 28169
law 28832
subst 28831 6261 6813 6986 28833
subst 28783 28784 28194 28830 28834
refl 28780
law 28836
subst 28782 28169 28194 28835 28837
+ 1 28185
= 28186 28839
refl 28170
law 28841
subst 28840 7650 0 7762 28842
subst 28779 28780 28774 28838 28843
subst 28779 28774 28194 28775 28844
refl 28776
law 28846
subst 28778 28170 28194 28845 28847
+ 1 28186
= 28187 28849
= 28184 1
+ 0 28167
+ 0 28183
= 28853 2
= 28183 1
+ 11575 2070
* 28856 0
mul0 28856
law 28858
* 28856 28162
+ 17822 2083
* 28861 28134
* 28861 1
= 28862 28863
= 28134 1
+ 0 28161
+ 0 28133
= 28867 2
= 28133 1
= 28133 7340
= 28132 1
= 28132 795
refl 28160
law 28873
subst 28872 6238 0 7296 28874
subst 28871 3098 0 26466 28875
refl 28161
law 28877
subst 28870 28160 0 28876 28878
subst 28869 7326 1597 7339 28879
subst 28869 1597 0 1599 28880
refl 28866
law 28882
subst 28868 28161 0 28881 28883
+ 1 28133
= 28134 28885
refl 28162
law 28887
subst 28886 3258 0 5174 28888
subst 28865 28866 1597 28884 28889
subst 28865 1597 0 1599 28890
refl 28860
law 28892
subst 28864 28162 0 28891 28893
* 1 28134
= 28183 28895
= 28130 1
+ 2070 11575
spec 5189 11575 5190
+ 2070 28164
+ 2083 28129
= 28901 5187
= 28129 1
+ 0 11575
spec 3 11575 349
+ 0 28163
+ 0 28128
= 28907 2
= 28128 1
* 169 1961
* 168 2056
= 28911 1
* 1 455
* 5 536
= 28914 59
refl 28913
law 28916
subst 28915 455 2081 27169 28917
* 2982 145
spec 28632 145 28633
* 734 145
* 791 173
= 28922 1952
refl 28921
law 28924
subst 28923 734 2982 28637 28925
= 1 28922
spec 4120 145 28642
subst 28927 28921 28910 28928 28925
subst 28912 28921 28919 28926 28929
subst 28912 28919 28913 28920 28930
subst 28912 28913 11575 28918 28931
= 28128 795
refl 28163
law 28934
subst 28933 6240 1961 7278 28935
subst 28909 28910 11575 28932 28936
refl 28906
law 28938
subst 28908 28163 11575 28937 28939
+ 1 28128
= 28129 28941
refl 28164
law 28943
subst 28942 6239 0 7300 28944
subst 28903 28906 28904 28940 28945
subst 28903 28904 11575 28905 28946
refl 28900
law 28948
subst 28902 28164 11575 28947 28949
+ 1 28129
= 28130 28951
refl 28165
law 28953
subst 28952 3255 2070 5268 28954
subst 28897 28900 28898 28950 28955
subst 28897 28898 28856 28899 28956
refl 28167
law 28958
subst 28896 28165 28856 28957 28959
subst 28855 28860 28857 28894 28960
subst 28855 28857 0 28859 28961
refl 28852
law 28963
subst 28854 28167 0 28962 28964
+ 1 28183
= 28184 28966
= 28182 1
* 0 28856
spec 49 28856 349
* 0 28165
* 0 28130
= 28972 48
refl 28971
law 28974
subst 28973 28165 28856 28957 28975
* 1 28130
= 28182 28977
refl 28166
law 28979
subst 28978 28162 0 28891 28980
subst 28968 28971 28969 28976 28981
subst 28968 28969 0 28970 28982
refl 28168
law 28984
subst 28967 28166 0 28983 28985
subst 28851 28852 1597 28965 28986
subst 28851 1597 0 1599 28987
refl 28171
law 28989
subst 28850 28168 0 28988 28990
subst 28773 28776 28774 28848 28991
subst 28773 28774 28194 28775 28992
refl 28181
law 28994
subst 28772 28171 28194 28993 28995
subst 28193 28277 28197 28770 28996
subst 28193 28197 28159 28276 28997
subst 28192 28181 28159 28998 28995
+ 28159 0
add0 28159
law 29001
* 26165 28174
* 26169 28178
+ 29003 29004
+ 28159 29005
+ 28198 28211
+ 28203 29007
+ 28201 29008
+ 29009 28148
+ 29009 1
= 29010 29011
= 28148 1
+ 0 29004
+ 0 28147
= 29015 2
= 28147 1
* 26542 28178
* 26546 28146
= 29019 27061
refl 29018
law 29021
subst 29020 28178 0 28325 29022
= 28147 28329
refl 29004
law 29025
subst 29024 26169 26542 27209 29026
subst 29017 29018 27559 29023 29027
subst 29017 27559 0 27561 29028
refl 29014
law 29030
subst 29016 29004 0 29029 29031
+ 1 28147
= 28148 29033
= 28143 1
* 0 28343
spec 49 28343 349
* 0 28174
* 0 28142
= 29039 48
refl 29038
law 29041
subst 29040 28174 28343 28752 29042
= 28143 28756
refl 29003
law 29045
subst 29044 26165 0 26530 29046
subst 29035 29038 29036 29043 29047
subst 29035 29036 0 29037 29048
refl 29005
law 29050
subst 29034 29003 0 29049 29051
subst 29013 29014 1597 29032 29052
subst 29013 1597 0 1599 29053
refl 29006
law 29055
subst 29012 29005 0 29054 29056
+ 1 28148
= 28149 29058
* 28165 28165
* 28162 28162
+ 29060 29061
* 169 6257
+ 29063 6262
+ 29062 29064
= 28139 1
+ 28155 3415
+ 28155 29067
+ 28152 29068
+ 28154 26308
+ 29069 29070
+ 28198 3499
+ 28198 29072
+ 28201 29073
+ 28203 26364
+ 29074 29075
= 29076 1
+ 29068 29070
+ 28152 29078
+ 29073 29075
+ 28201 29080
= 29081 28220
= 29080 1
+ 29067 29070
+ 28155 29084
+ 29072 29075
+ 28198 29086
= 29087 28224
= 29086 1
+ 3415 29070
+ 28155 29090
+ 3499 29075
+ 28198 29092
= 29093 28224
= 29092 1
+ 28154 27640
+ 28203 27642
= 29097 28222
refl 29096
law 29099
subst 29098 27640 26309 27645 29100
+ 3499 28222
+ 28203 3620
= 29102 29103
spec 5371 28154 5372
spec 29104 26308 29105
subst 29095 29096 28195 29101 29106
refl 29091
law 29108
subst 29094 29090 28195 29107 29109
+ 29072 1
+ 28198 3620
= 29111 29112
spec 28271 3415 28272
spec 29113 29070 29114
subst 29089 29091 28251 29110 29115
subst 29089 28251 28208 28256 29116
refl 29085
law 29118
subst 29088 29084 28208 29117 29119
+ 29073 1
+ 28198 29111
= 29121 29122
spec 28271 29067 28272
spec 29123 29070 29124
subst 29083 29085 28216 29120 29125
subst 29083 28216 28158 28235 29126
refl 29079
law 29128
subst 29082 29078 28158 29127 29129
+ 29074 1
+ 28201 29121
= 29131 29132
spec 28377 29068 28378
spec 29133 29070 29134
subst 29077 29079 28159 29130 29135
+ 29069 29064
+ 29074 28138
= 29138 29131
= 28138 1
+ 29070 0
add0 29070
law 29142
+ 29070 6262
+ 29075 6284
+ 29075 1
= 29145 29146
refl 29144
law 29148
subst 29147 6262 0 6990 29149
= 28138 6994
= 28137 1
* 169 6999
* 168 7003
= 29154 1
* 169 6998
+ 29156 27719
* 168 7002
+ 29158 27721
= 29159 1
+ 28154 27719
+ 28203 27721
= 29162 28222
refl 29161
law 29164
subst 29163 27719 26308 27770 29165
= 29159 27774
= 29158 1
* 169 6997
* 1 29169
* 168 7001
* 5 29171
= 29172 59
= 29171 1
* 1 27881
* 5 27883
= 29176 59
refl 29175
law 29178
subst 29177 27881 26300 27914 29179
* 2982 250
spec 28632 250 28633
* 734 250
* 791 412
= 29184 4726
refl 29183
law 29186
subst 29185 734 2982 28637 29187
= 1 29184
spec 4120 250 28642
subst 29189 29183 29169 29190 29187
subst 29174 29183 29181 29188 29191
subst 29174 29181 29175 29182 29192
subst 29174 29175 28153 29180 29193
refl 29170
law 29195
subst 29173 29169 28153 29194 29196
* 2982 6997
spec 28632 6997 28633
* 734 6997
* 791 7001
= 29201 7052
refl 29200
law 29203
subst 29202 734 2982 28637 29204
= 1 29201
spec 4120 6997 28642
subst 29206 29200 29156 29207 29204
subst 29168 29200 29198 29205 29208
subst 29168 29198 29170 29199 29209
subst 29168 29170 28154 29197 29210
refl 29157
law 29212
subst 29167 29156 28154 29211 29213
subst 29160 29161 29070 29166 29214
* 168 7067
+ 29158 795
= 29216 29217
spec 27853 6998 27854
spec 29218 4469 29219
subst 29155 29157 29070 29215 29220
= 28137 795
refl 29063
law 29223
subst 29222 6257 6999 7151 29224
subst 29152 29153 29070 29221 29225
refl 29064
law 29227
subst 29151 29063 29070 29226 29228
subst 29140 29144 29141 29150 29229
subst 29140 29141 29070 29143 29230
refl 29137
law 29232
subst 29139 29064 29070 29231 29233
+ 1 28138
= 28139 29235
= 28136 1
+ 29069 0
add0 29069
law 29239
+ 29069 29061
+ 29074 28135
= 29242 29131
= 28135 1
* 0 28162
* 0 28134
= 29246 48
refl 29245
law 29248
subst 29247 28162 0 28891 29249
= 28135 28895
refl 29061
law 29252
subst 29251 28162 0 28891 29253
subst 29244 29245 1348 29250 29254
subst 29244 1348 0 1630 29255
refl 29241
law 29257
subst 29243 29061 0 29256 29258
+ 1 28135
= 28136 29260
= 28131 1
* 28856 28856
* 28861 28861
= 29264 1
+ 28152 28155
+ 29266 29067
+ 28201 28198
+ 29268 1
= 29269 28240
spec 28377 28155 28378
spec 29270 29067 29271
* 11575 28856
* 2070 28856
+ 29273 29274
* 17822 28861
* 2083 28861
+ 29276 29277
= 29278 1
+ 29266 29274
+ 29268 29277
= 29281 29269
= 29277 1
* 2070 11575
+ 29284 4131
* 2083 17822
+ 29286 5795
= 29287 1
+ 28155 4131
+ 28198 5795
= 29290 28224
refl 29289
law 29292
subst 29291 4131 3415 5802 29293
= 29287 5806
= 29286 1
* 1 26303
* 128 29297
* 5 26352
* 147 29299
= 29300 1
* 2442 26303
spec 6837 26303 6838
* 293 26303
* 187 26352
= 29305 27274
refl 29304
law 29307
subst 29306 293 2442 2739 29308
= 1 29305
spec 6849 26303 6850
subst 29310 29304 29298 29311 29308
subst 29301 29304 29302 29309 29312
subst 29301 29302 28155 29303 29313
* 172 11575
* 128 29315
* 169 17822
* 147 29317
= 29318 184
= 29317 1
* 1 27290
* 5 27292
= 29322 59
refl 29321
law 29324
subst 29323 27290 26303 27308 29325
* 6824 2081
spec 6966 2081 6967
* 212 2081
* 379 2098
= 29330 19122
refl 29329
law 29332
subst 29331 212 6824 6901 29333
= 1 29330
spec 7106 2081 7107
subst 29335 29329 29315 29336 29333
subst 29320 29329 29327 29334 29337
subst 29320 29327 29321 29328 29338
subst 29320 29321 29297 29326 29339
refl 29316
law 29341
subst 29319 29315 29297 29340 29342
spec 4097 11575 4103
subst 29296 29316 29298 29343 29344
subst 29296 29298 28155 29314 29345
refl 29285
law 29347
subst 29295 29284 28155 29346 29348
subst 29288 29289 29067 29294 29349
+ 17822 1
* 2083 29351
+ 29286 4095
= 29352 29353
spec 5896 11575 5897
spec 29354 2070 29355
subst 29283 29285 29067 29350 29356
refl 29280
law 29358
subst 29282 29274 29067 29357 29359
+ 1 29277
= 29278 29361
= 29276 1
* 11575 11575
* 11575 2070
+ 29364 29365
* 17822 17822
* 17822 2083
+ 29367 29368
= 29369 1
+ 28152 29365
+ 28201 29368
= 29372 28220
= 29368 1
* 1 27447
* 5 27449
= 29376 59
refl 29375
law 29378
subst 29377 27447 26304 27503 29379
* 17822 1
* 5 26868
= 29381 29382
spec 85 2081 6440
spec 29383 2070 29384
subst 29374 29375 28155 29380 29385
refl 29371
law 29387
subst 29373 29365 28155 29386 29388
+ 1 29368
= 29369 29390
= 29367 1
* 2081 11575
* 1 29393
* 2098 17822
* 5 29395
= 29396 59
= 29395 1
* 169 11575
* 145 29399
* 168 17822
* 173 29401
= 29402 204
= 29401 1
* 1 27996
* 5 27998
= 29406 59
refl 29405
law 29408
subst 29407 27996 17766 28014 29409
* 2982 2081
spec 28632 2081 28633
* 734 2081
* 791 2098
= 29414 19122
refl 29413
law 29416
subst 29415 734 2982 28637 29417
= 1 29414
spec 4120 2081 28642
subst 29419 29413 29399 29420 29417
subst 29404 29413 29411 29418 29421
subst 29404 29411 29405 29412 29422
subst 29404 29405 28529 29410 29423
refl 29400
law 29425
subst 29403 29399 28529 29424 29426
spec 26870 11575 26871
subst 29398 29400 28536 29427 29428
subst 29398 28536 28151 28554 29429
refl 29394
law 29431
subst 29397 29393 28151 29430 29432
spec 29383 11575 29384
subst 29392 29394 28152 29433 29434
refl 29366
law 29436
subst 29391 29364 28152 29435 29437
subst 29370 29371 29266 29389 29438
* 17822 29351
+ 29367 29381
= 29440 29441
* 17825 8
* 17825 5
* 17825 1
+ 29444 29445
= 29443 29446
all 29447
spec 74 11575 349
spec 29448 11575 29449
spec 29442 2070 29450
subst 29363 29366 29266 29439 29451
refl 29275
law 29453
subst 29362 29273 29266 29452 29454
subst 29279 29280 29267 29360 29455
+ 29381 4095
= 28863 29457
+ 17825 5
* 29459 1
+ 29445 59
= 29460 29461
all 29462
spec 80 11575 349
spec 29463 2070 29464
spec 29458 28856 29465
subst 29265 29275 29267 29456 29466
subst 29265 29267 29069 29272 29467
* 28856 28165
* 28861 28130
= 29470 28863
refl 29469
law 29472
subst 29471 28165 28856 28957 29473
= 28131 28977
refl 29060
law 29476
subst 29475 28165 28856 28957 29477
subst 29262 29469 29263 29474 29478
subst 29262 29263 29069 29468 29479
refl 29062
law 29481
subst 29261 29060 29069 29480 29482
subst 29237 29241 29238 29259 29483
subst 29237 29238 29069 29240 29484
refl 29065
law 29486
subst 29236 29062 29069 29485 29487
subst 29066 29137 29071 29234 29488
subst 29066 29071 28159 29136 29489
+ 29065 29005
refl 29491
law 29492
subst 29059 29065 28159 29490 29493
subst 28150 29006 29000 29057 29494
subst 28150 29000 28159 29002 29495
subst 28150 28159 28181 28999 29496
subst 28127 0 5 6186 29497
mp 26243 349 29498
intro 29499
mp 3254 28094 29500
intro 29501
dne 29502
subst 26218 0 17 3253 29503
intro 29504
mp 3188 29505 7893
mp 26183 349 29506
intro 29507
+ 7897 26185
* 29509 29509
+ 7900 26189
* 29511 29511
+ 29510 29512
* 168 7910
+ 29514 7930
+ 29513 29515
+ 7918 26072
* 26198 29517
+ 7921 26077
* 26203 29519
+ 29518 29520
+ 29516 29521
* 29511 29509
* 29509 29511
+ 29523 29524
* 168 7914
+ 7911 29526
+ 29525 29527
* 26203 29517
* 26198 29519
+ 29529 29530
+ 29528 29531
= 29522 29532
+ 7942 26152
* 29534 29534
+ 7945 26156
* 29536 29536
+ 29535 29537
* 169 7955
+ 29539 7975
+ 29538 29540
+ 7963 26040
* 26165 29542
+ 7966 26045
* 26169 29544
+ 29543 29545
+ 29541 29546
* 29536 29534
* 29534 29536
+ 29548 29549
* 169 7959
+ 7956 29551
+ 29550 29552
* 26169 29542
* 26165 29544
+ 29554 29555
+ 29553 29556
= 29547 29557
+ 7983 26245
* 29559 29559
+ 7986 26249
* 29561 29561
+ 29560 29562
* 168 7996
+ 29564 8016
+ 29563 29565
+ 8004 26256
* 26198 29567
+ 8007 26259
* 26203 29569
+ 29568 29570
+ 29566 29571
* 29561 29559
* 29559 29561
+ 29573 29574
* 168 8000
+ 7997 29576
+ 29575 29577
* 26203 29567
* 26198 29569
+ 29579 29580
+ 29578 29581
= 29572 29582
+ 7983 26276
* 29584 29584
+ 7986 26280
* 29586 29586
+ 29585 29587
* 168 8033
+ 29589 8086
+ 29588 29590
+ 8004 26288
* 26198 29592
+ 8007 26292
* 26203 29594
+ 29593 29595
+ 29591 29596
= 29597 1
* 17 26303
* 5 29599
* 17 26306
* 17 29601
+ 29602 8053
+ 29600 29603
+ 29600 29604
+ 26302 29605
+ 26299 29606
+ 7945 26315
+ 7942 26318
* 29608 29609
* 29609 29608
+ 29610 29611
* 169 8072
+ 9267 29613
+ 29612 29614
+ 7963 26327
* 26169 29616
+ 7966 26331
* 26165 29618
+ 29617 29619
+ 29615 29620
* 29586 29584
* 29584 29586
+ 29622 29623
* 168 8037
+ 8034 29625
+ 29624 29626
* 26203 29592
* 26198 29594
+ 29628 29629
+ 29627 29630
= 1 29631
= 29631 1
+ 29600 29600
+ 26302 29603
+ 26299 29635
+ 29634 29636
* 128 26352
* 17 29638
+ 29639 29639
* 128 16705
* 128 29641
+ 29642 8108
+ 26362 29643
+ 26359 29644
+ 29640 29645
= 29646 1
+ 26302 29604
+ 26299 29648
+ 29600 29649
+ 29639 29643
+ 26362 29651
+ 26359 29652
+ 29639 29653
= 29654 1
+ 29600 29648
+ 26299 29656
+ 29639 29652
+ 26359 29658
= 29659 26382
+ 29639 26384
+ 29639 1
+ 26362 29662
= 29661 29663
* 147 26389
* 128 29665
+ 29666 8
+ 29666 1
+ 5 29668
= 29667 29669
all 29670
spec 34 29600 349
spec 29671 26302 29672
spec 29664 29604 29673
refl 29657
law 29675
subst 29660 29656 29606 29674 29676
+ 29639 26382
+ 26359 29662
= 29678 29679
spec 29671 26299 29672
spec 29680 29648 29681
subst 29655 29657 29607 29677 29682
+ 29600 29636
+ 29600 29684
+ 29639 29645
+ 29639 29686
= 29687 29662
= 29686 1
+ 29600 29635
+ 26299 29690
+ 29639 29644
+ 26359 29692
= 29693 26382
spec 29664 29603 29673
refl 29691
law 29696
subst 29694 29690 29648 29695 29697
spec 29680 29635 29681
subst 29689 29691 29649 29698 29699
refl 29685
law 29701
subst 29688 29684 29649 29700 29702
+ 29640 1
+ 29639 29662
= 29704 29705
+ 29666 5
+ 29707 1
= 29708 29667
all 29709
spec 23 29600 349
spec 29710 29600 29711
spec 29706 29636 29712
subst 29647 29685 29650 29703 29713
subst 29647 29650 29607 29683 29714
+ 29634 29620
+ 29640 29630
= 29717 29704
= 29630 1
+ 29636 0
add0 29636
law 29721
+ 29636 29619
+ 29645 29629
+ 29645 1
= 29724 29725
= 29629 1
* 0 29618
* 0 29594
= 29729 48
= 29594 1
= 29594 26485
refl 29618
law 29733
subst 29732 7966 0 8235 29734
subst 29731 26457 1597 26484 29735
subst 29731 1597 0 1599 29736
refl 29728
law 29738
subst 29730 29618 0 29737 29739
* 1 29594
= 29629 29741
refl 29619
law 29743
subst 29742 26165 0 26530 29744
subst 29727 29728 1348 29740 29745
subst 29727 1348 0 1630 29746
refl 29723
law 29748
subst 29726 29619 0 29747 29749
+ 1 29629
= 29630 29751
= 29628 1
+ 26543 239
* 26542 29754
+ 9162 238
* 26546 29756
= 29757 1
+ 26299 29602
+ 26302 8053
+ 29759 29760
+ 26359 29642
+ 26362 8108
+ 29762 29763
= 29764 1
+ 29602 29760
+ 26299 29766
+ 29642 29763
+ 26359 29768
= 29769 26382
+ 29642 26384
+ 29642 1
+ 26362 29772
= 29771 29773
* 147 16758
* 147 29775
+ 29776 8
+ 29776 1
+ 5 29778
= 29777 29779
all 29780
spec 34 29602 349
spec 29781 26302 29782
spec 29774 8053 29783
refl 29767
law 29785
subst 29770 29766 29635 29784 29786
+ 29762 1
+ 26359 29772
= 29788 29789
spec 26590 29602 26591
spec 29790 29760 29791
subst 29765 29767 29636 29787 29792
* 26306 29754
* 250 29754
+ 29794 29795
* 16705 29756
* 412 29756
+ 29797 29798
= 29799 1
+ 29759 29795
+ 29762 29798
= 29802 29788
= 29798 1
+ 26606 8257
+ 26608 8258
= 29806 1
+ 26302 8257
+ 26362 8258
= 29809 26384
refl 29808
law 29811
subst 29810 8257 8053 8345 29812
+ 1 8258
= 29806 29814
refl 29805
law 29816
subst 29815 26606 26302 26713 29817
subst 29807 29808 29760 29813 29818
spec 26721 239 26729
subst 29804 29805 29760 29819 29820
refl 29801
law 29822
subst 29803 29795 29760 29821 29823
+ 1 29798
= 29799 29825
= 29797 1
* 26306 239
+ 26738 29828
* 16705 238
+ 26741 29830
= 29831 1
+ 26299 29828
+ 26359 29830
= 29834 26382
= 29830 1
* 17 11568
* 145 29837
* 128 17497
* 173 29839
= 29840 1
* 145 11568
* 17 29842
* 173 17497
* 128 29844
= 29845 293
= 29844 1
* 1800 2081
spec 8590 2081 8591
* 215 2081
* 194 2098
= 29851 19122
refl 29850
law 29853
subst 29852 215 1800 1955 29854
= 1 29851
spec 8732 2081 8733
subst 29856 29850 29842 29857 29854
subst 29847 29850 29848 29855 29858
subst 29847 29848 29601 29849 29859
refl 29843
law 29861
subst 29846 29842 29601 29860 29862
* 1800 11568
spec 8590 11568 8591
* 215 11568
* 194 17497
* 1 17497
= 29867 29868
refl 29866
law 29870
subst 29869 215 1800 1955 29871
= 1 29867
spec 8732 11568 8733
subst 29873 29866 29838 29874 29871
subst 29841 29866 29864 29872 29875
subst 29841 29864 29843 29865 29876
subst 29841 29843 29602 29863 29877
* 2081 239
* 145 29879
* 2098 238
* 173 29881
= 29882 204
= 29881 1
* 17 4338
* 145 29885
* 173 5599
= 29887 1
* 17 11587
* 173 4528
* 128 29890
= 29891 293
= 29890 1
* 1800 169
spec 8590 169 8591
* 194 168
= 29896 6416
refl 11594
law 29898
subst 29897 215 1800 1955 29899
= 1 29896
spec 8732 169 8733
subst 29901 11594 11587 29902 29899
subst 29893 11594 29894 29900 29903
subst 29893 29894 11568 29895 29904
refl 29889
law 29906
subst 29892 11587 11568 29905 29907
* 1800 4338
spec 8590 4338 8591
* 215 4338
* 194 4528
* 1 4528
= 29912 29913
refl 29911
law 29915
subst 29914 215 1800 1955 29916
= 1 29912
spec 8732 4338 8733
subst 29918 29911 29886 29919 29916
subst 29888 29911 29909 29917 29920
subst 29888 29909 29889 29910 29921
subst 29888 29889 29837 29908 29922
* 169 239
* 145 29924
* 173 5641
= 29926 204
= 5641 1
* 17 373
= 5647 293
spec 26838 17 26839
refl 29929
law 29932
subst 29930 373 4338 29931 29933
* 4338 17
* 128 795
= 5037 29936
spec 8276 169 8277
spec 29937 17 29938
* 373 17
= 5655 2442
refl 29940
law 29942
subst 29941 373 4338 29931 29943
= 1 5655
* 464 1
* 168 293
= 29946 29947
spec 26857 17 26858
spec 29948 17 29949
subst 29945 29940 29924 29950 29943
subst 29928 29940 29935 29944 29951
subst 29928 29935 29929 29939 29952
subst 29928 29929 29885 29934 29953
refl 29925
law 29955
subst 29927 29924 29885 29954 29956
spec 26870 239 26871
subst 29884 29925 29886 29957 29958
subst 29884 29886 29837 29923 29959
refl 29880
law 29961
subst 29883 29879 29837 29960 29962
spec 26880 239 26881
subst 29836 29880 29838 29963 29964
subst 29836 29838 29602 29878 29965
refl 29833
law 29967
subst 29835 29828 29602 29966 29968
+ 1 29830
= 29831 29970
refl 29829
law 29972
subst 29971 26738 26299 27039 29973
subst 29832 29833 29759 29969 29974
spec 27046 239 27054
subst 29827 29829 29759 29975 29976
refl 29796
law 29978
subst 29826 29794 29759 29977 29979
subst 29800 29801 29761 29824 29980
spec 27063 29754 27070
subst 29758 29796 29761 29981 29982
subst 29758 29761 29636 29793 29983
* 26542 29616
* 26546 29592
= 29986 27061
= 29592 1
+ 239 26543
= 8355 8364
spec 15 239 349
spec 29990 26543 29991
+ 239 26327
+ 238 26288
= 29994 8355
refl 29993
law 29996
subst 29995 26327 26543 27127 29997
= 29592 27131
refl 29616
law 30000
subst 29999 7963 239 8369 30001
subst 29988 29993 29989 29998 30002
subst 29988 29989 29754 29992 30003
refl 29985
law 30005
subst 29987 29616 29754 30004 30006
* 1 29592
= 29628 30008
refl 29617
law 30010
subst 30009 26169 26542 27209 30011
subst 29753 29985 29755 30007 30012
subst 29753 29755 29636 29984 30013
refl 29620
law 30015
subst 29752 29617 29636 30014 30016
subst 29719 29723 29720 29750 30017
subst 29719 29720 29636 29722 30018
refl 29716
law 30020
subst 29718 29620 29636 30019 30021
+ 1 29630
= 29631 30023
= 29627 1
+ 0 29634
spec 3 29634 349
+ 0 29614
+ 0 29626
= 30029 2
= 29626 1
+ 0 29613
+ 0 29625
= 30033 2
= 29625 1
* 169 8440
* 168 9315
= 30037 1
* 169 8439
+ 30039 30039
* 168 8447
+ 30041 30041
= 30042 1
+ 29600 30039
+ 29639 30041
= 30045 29662
= 30041 1
* 169 8438
* 5 30048
* 168 8446
* 17 30050
= 30051 70
= 30050 1
* 17 27783
* 128 27785
= 30055 293
refl 30054
law 30057
subst 30056 27783 26303 27808 30058
* 4338 1822
spec 29937 1822 29938
* 373 1822
* 464 1833
= 30063 4617
refl 30062
law 30065
subst 30064 373 4338 29931 30066
= 1 30063
spec 29948 1822 29949
subst 30068 30062 30048 30069 30066
subst 30053 30062 30060 30067 30070
subst 30053 30060 30054 30061 30071
subst 30053 30054 29599 30059 30072
refl 30049
law 30074
subst 30052 30048 29599 30073 30075
* 6826 8438
spec 26994 8438 26995
* 379 8438
* 470 8446
= 30080 9360
refl 30079
law 30082
subst 30081 379 6826 26999 30083
= 1 30080
spec 27006 8438 27007
subst 30085 30079 30039 30086 30083
subst 30047 30079 30077 30084 30087
subst 30047 30077 30049 30078 30088
subst 30047 30049 29600 30076 30089
refl 30044
law 30091
subst 30046 30039 29600 30090 30092
+ 1 30041
= 30042 30094
refl 30040
law 30096
subst 30095 30039 29600 30090 30097
subst 30043 30044 29634 30093 30098
* 168 8449
+ 30041 795
= 30100 30101
spec 27853 8439 27854
spec 30102 8439 30103
subst 30038 30040 29634 30099 30104
= 29625 795
refl 29613
law 30107
subst 30106 8072 8440 8611 30108
subst 30035 30036 29634 30105 30109
refl 30032
law 30111
subst 30034 29613 29634 30110 30112
+ 1 29625
= 29626 30114
refl 29614
law 30116
subst 30115 9267 0 9403 30117
subst 30031 30032 30026 30113 30118
subst 30031 30026 29634 30027 30119
refl 30028
law 30121
subst 30030 29614 29634 30120 30122
+ 1 29626
= 29627 30124
= 29624 1
+ 0 29611
+ 0 29623
= 30128 2
= 29623 1
+ 13252 2067
* 0 30131
spec 49 30131 349
* 0 29608
* 0 29586
= 30135 48
= 29586 1
+ 2067 13252
spec 10153 13252 10154
+ 2067 26315
+ 8262 26280
= 30141 8869
refl 30140
law 30143
subst 30142 26315 13252 27383 30144
= 29586 27387
refl 29608
law 30147
subst 30146 7945 2067 8890 30148
subst 30137 30140 30138 30145 30149
subst 30137 30138 30131 30139 30150
refl 30134
law 30152
subst 30136 29608 30131 30151 30153
* 1 29586
= 29623 30155
= 29584 1
+ 0 26318
+ 0 26276
= 30159 2
refl 30158
law 30161
subst 30160 26318 0 27422 30162
= 29584 27426
refl 29609
law 30165
subst 30164 7942 0 8917 30166
subst 30157 30158 1597 30163 30167
subst 30157 1597 0 1599 30168
refl 29611
law 30170
subst 30156 29609 0 30169 30171
subst 30130 30134 30132 30154 30172
subst 30130 30132 0 30133 30173
refl 30127
law 30175
subst 30129 29611 0 30174 30176
+ 1 29623
= 29624 30178
= 29622 1
* 30131 0
mul0 30131
law 30182
* 30131 29609
+ 20728 8262
* 30185 29584
* 30185 1
= 30186 30187
refl 30184
law 30189
subst 30188 29609 0 30169 30190
* 1 29584
= 29622 30192
refl 29610
law 30194
subst 30193 29608 30131 30151 30195
subst 30180 30184 30181 30191 30196
subst 30180 30181 0 30183 30197
refl 29612
law 30199
subst 30179 29610 0 30198 30200
subst 30126 30127 1597 30177 30201
subst 30126 1597 0 1599 30202
refl 29615
law 30204
subst 30125 29612 0 30203 30205
subst 30025 30028 30026 30123 30206
subst 30025 30026 29634 30027 30207
refl 29621
law 30209
subst 30024 29615 29634 30208 30210
subst 29633 29716 29637 30022 30211
subst 29633 29637 29607 29715 30212
subst 29632 29621 29607 30213 30210
+ 29607 0
add0 29607
law 30216
* 26165 29616
* 26169 29618
+ 30218 30219
+ 29607 30220
+ 29639 29651
+ 26362 30222
+ 26359 30223
+ 30224 29596
+ 30224 1
= 30225 30226
= 29596 1
+ 0 30219
+ 0 29595
= 30230 2
= 29595 1
* 26542 29618
* 26546 29594
= 30234 27061
refl 30233
law 30236
subst 30235 29618 0 29737 30237
= 29595 29741
refl 30219
law 30240
subst 30239 26169 26542 27209 30241
subst 30232 30233 27559 30238 30242
subst 30232 27559 0 27561 30243
refl 30229
law 30245
subst 30231 30219 0 30244 30246
+ 1 29595
= 29596 30248
= 29593 1
* 0 29754
spec 49 29754 349
* 0 29616
* 0 29592
= 30254 48
refl 30253
law 30256
subst 30255 29616 29754 30004 30257
= 29593 30008
refl 30218
law 30260
subst 30259 26165 0 26530 30261
subst 30250 30253 30251 30258 30262
subst 30250 30251 0 30252 30263
refl 30220
law 30265
subst 30249 30218 0 30264 30266
subst 30228 30229 1597 30247 30267
subst 30228 1597 0 1599 30268
refl 30221
law 30270
subst 30227 30220 0 30269 30271
+ 1 29596
= 29597 30273
* 29609 29609
* 29608 29608
+ 30275 30276
* 169 8068
+ 30278 8073
+ 30277 30279
= 29591 1
+ 29600 8053
+ 29600 30282
+ 26299 30283
+ 26302 29602
+ 30284 30285
+ 29639 8108
+ 29639 30287
+ 26359 30288
+ 26362 29642
+ 30289 30290
= 30291 1
+ 30283 30285
+ 26299 30293
+ 30288 30290
+ 26359 30295
= 30296 26382
= 30295 1
+ 30282 30285
+ 29600 30299
+ 30287 30290
+ 29639 30301
= 30302 29662
= 30301 1
+ 8053 30285
+ 29600 30305
+ 8108 30290
+ 29639 30307
= 30308 29662
= 30307 1
+ 8053 29602
+ 26302 30311
+ 8108 29642
+ 26362 30313
= 30314 26384
spec 8207 29602 8208
refl 30312
law 30317
subst 30315 30311 29603 30316 30318
+ 8108 26384
+ 26362 8205
= 30320 30321
spec 9041 26302 9042
spec 30322 29602 30323
subst 30310 30312 29635 30319 30324
refl 30306
law 30326
subst 30309 30305 29635 30325 30327
+ 30287 1
+ 29639 8205
= 30329 30330
spec 29710 8053 29711
spec 30331 30285 30332
subst 30304 30306 29690 30328 30333
subst 30304 29690 29648 29695 30334
refl 30300
law 30336
subst 30303 30299 29648 30335 30337
+ 30288 1
+ 29639 30329
= 30339 30340
spec 29710 30282 29711
spec 30341 30285 30342
subst 30298 30300 29656 30338 30343
subst 30298 29656 29606 29674 30344
refl 30294
law 30346
subst 30297 30293 29606 30345 30347
+ 30289 1
+ 26359 30339
= 30349 30350
spec 26590 30283 26591
spec 30351 30285 30352
subst 30292 30294 29607 30348 30353
+ 30284 30279
+ 30289 29590
= 30356 30349
= 29590 1
+ 30285 0
add0 30285
law 30360
+ 30285 8073
+ 30290 8086
+ 30290 1
= 30363 30364
refl 30362
law 30366
subst 30365 8073 0 8615 30367
= 29590 8619
= 29589 1
* 169 8624
* 168 8628
= 30372 1
* 169 8623
+ 27697 30374
* 168 8627
+ 27700 30376
= 30377 1
+ 26302 30374
+ 26362 30376
= 30380 26384
= 30376 1
* 169 8622
* 17 30383
* 168 8626
* 128 30385
= 30386 293
= 30385 1
* 17 27165
* 128 17318
= 30390 293
refl 30389
law 30392
subst 30391 27165 26306 27189 30393
* 4338 229
spec 29937 229 29938
* 373 229
* 464 251
= 30398 4537
refl 30397
law 30400
subst 30399 373 4338 29931 30401
= 1 30398
spec 29948 229 29949
subst 30403 30397 30383 30404 30401
subst 30388 30397 30395 30402 30405
subst 30388 30395 30389 30396 30406
subst 30388 30389 29601 30394 30407
refl 30384
law 30409
subst 30387 30383 29601 30408 30410
* 4338 8622
spec 29937 8622 29938
* 373 8622
* 464 8626
= 30415 8684
refl 30414
law 30417
subst 30416 373 4338 29931 30418
= 1 30415
spec 29948 8622 29949
subst 30420 30414 30374 30421 30418
subst 30382 30414 30412 30419 30422
subst 30382 30412 30384 30413 30423
subst 30382 30384 29602 30411 30424
refl 30379
law 30426
subst 30381 30374 29602 30425 30427
+ 1 30376
= 30377 30429
refl 30375
law 30431
subst 30430 27697 26302 27948 30432
subst 30378 30379 30285 30428 30433
spec 27955 8623 27956
subst 30373 30375 30285 30434 30435
= 29589 795
refl 30278
law 30438
subst 30437 8068 8624 8776 30439
subst 30370 30371 30285 30436 30440
refl 30279
law 30442
subst 30369 30278 30285 30441 30443
subst 30358 30362 30359 30368 30444
subst 30358 30359 30285 30361 30445
refl 30355
law 30447
subst 30357 30279 30285 30446 30448
+ 1 29590
= 29591 30450
= 29588 1
+ 0 30284
spec 3 30284 349
+ 0 30276
+ 0 29587
= 30456 2
= 29587 1
* 30131 30131
* 30185 30185
= 30460 1
+ 26299 29600
+ 30462 30282
+ 26359 29639
+ 30464 1
= 30465 29679
spec 26590 29600 26591
spec 30466 30282 30467
* 13252 30131
* 2067 30131
+ 30469 30470
* 20728 30185
* 8262 30185
+ 30472 30473
= 30474 1
+ 30462 30470
+ 30464 30473
= 30477 30465
= 30473 1
* 2067 13252
+ 30480 8299
* 8262 20728
+ 30482 9419
= 30483 1
+ 29600 8299
+ 29639 9419
= 30486 29662
refl 30485
law 30488
subst 30487 8299 8053 9421 30489
= 30483 10450
= 30482 1
* 17 27265
* 128 27267
= 30494 1
* 406 26303
spec 8564 26303 8565
* 69 26303
* 178 26352
= 30499 27274
refl 30498
law 30501
subst 30500 69 406 2771 30502
= 1 30499
spec 8576 26303 8577
subst 30504 30498 30493 30505 30502
subst 30495 30498 30496 30503 30506
subst 30495 30496 29600 30497 30507
* 17 27284
* 128 27286
= 30510 293
refl 30509
law 30512
subst 30511 27284 27265 27325 30513
spec 8275 13252 8278
subst 30492 30509 30493 30514 30515
subst 30492 30493 29600 30508 30516
refl 30481
law 30518
subst 30491 30480 29600 30517 30519
subst 30484 30485 30282 30490 30520
* 8262 27347
+ 30482 8273
= 30522 30523
spec 10492 13252 10493
spec 30524 2067 30525
subst 30479 30481 30282 30521 30526
refl 30476
law 30528
subst 30478 30470 30282 30527 30529
+ 1 30473
= 30474 30531
= 30472 1
* 13252 2067
+ 27981 30534
* 20728 8262
+ 27982 30536
= 30537 1
+ 26299 30534
+ 26359 30536
= 30540 26382
= 30536 1
* 2081 2067
* 5 30543
* 2098 8262
* 17 30545
= 30546 70
= 30545 1
* 17 392
* 145 30549
* 128 483
* 173 30551
= 30552 1
* 1800 392
spec 8590 392 8591
* 215 392
* 194 483
= 30557 26637
refl 30556
law 30559
subst 30558 215 1800 1955 30560
= 1 30557
spec 8732 392 8733
subst 30562 30556 30550 30563 30560
subst 30553 30556 30554 30561 30564
subst 30553 30554 29599 30555 30565
* 169 2067
* 145 30567
* 168 8262
* 173 30569
= 30570 204
= 30569 1
* 17 393
* 128 170
= 30574 293
refl 30573
law 30576
subst 30575 393 392 27480 30577
* 4338 172
spec 29937 172 29938
* 373 172
* 464 169
= 30582 2982
refl 30581
law 30584
subst 30583 373 4338 29931 30585
= 1 30582
spec 29948 172 29949
subst 30587 30581 30567 30588 30585
subst 30572 30581 30579 30586 30589
subst 30572 30579 30573 30580 30590
subst 30572 30573 30549 30578 30591
refl 30568
law 30593
subst 30571 30567 30549 30592 30594
spec 26870 2067 26871
subst 30548 30568 30550 30595 30596
subst 30548 30550 29599 30566 30597
refl 30544
law 30599
subst 30547 30543 29599 30598 30600
spec 27509 2067 27510
subst 30542 30544 29600 30601 30602
refl 30539
law 30604
subst 30541 30534 29600 30603 30605
+ 1 30536
= 30537 30607
refl 30535
law 30609
subst 30608 27981 26299 28042 30610
subst 30538 30539 30462 30606 30611
* 20728 27347
+ 27982 27507
= 30613 30614
* 20730 8
* 20730 5
* 20730 1
+ 30617 30618
= 30616 30619
all 30620
spec 74 13252 349
spec 30621 13252 30622
spec 30615 2067 30623
subst 30533 30535 30462 30612 30624
refl 30471
law 30626
subst 30532 30469 30462 30625 30627
subst 30475 30476 30463 30530 30628
+ 27507 8273
= 30187 30630
+ 20730 5
* 30632 1
+ 30618 59
= 30633 30634
all 30635
spec 80 13252 349
spec 30636 2067 30637
spec 30631 30131 30638
subst 30461 30471 30463 30629 30639
subst 30461 30463 30284 30468 30640
* 30131 29608
* 30185 29586
= 30643 30187
refl 30642
law 30645
subst 30644 29608 30131 30151 30646
= 29587 30155
refl 30276
law 30649
subst 30648 29608 30131 30151 30650
subst 30458 30642 30459 30647 30651
subst 30458 30459 30284 30641 30652
refl 30455
law 30654
subst 30457 30276 30284 30653 30655
+ 1 29587
= 29588 30657
= 29585 1
* 0 29609
* 0 29584
= 30661 48
refl 30660
law 30663
subst 30662 29609 0 30169 30664
= 29585 30192
refl 30275
law 30667
subst 30666 29609 0 30169 30668
subst 30659 30660 1348 30665 30669
subst 30659 1348 0 1630 30670
refl 30277
law 30672
subst 30658 30275 0 30671 30673
subst 30452 30455 30453 30656 30674
subst 30452 30453 30284 30454 30675
refl 30280
law 30677
subst 30451 30277 30284 30676 30678
subst 30281 30355 30286 30449 30679
subst 30281 30286 29607 30354 30680
+ 30280 30220
refl 30682
law 30683
subst 30274 30280 29607 30681 30684
subst 29598 30221 30215 30272 30685
subst 29598 30215 29607 30217 30686
subst 29598 29607 29621 30214 30687
subst 29583 0 1 3356 30688
intro 30689
mp 107 30690 6126
mp 29558 349 30691
intro 30692
+ 7983 28096
* 30694 30694
+ 7986 28100
* 30696 30696
+ 30695 30697
* 168 9482
+ 30699 9500
+ 30698 30700
+ 8004 28108
* 26198 30702
+ 8007 28112
* 26203 30704
+ 30703 30705
+ 30701 30706
* 30696 30694
* 30694 30696
+ 30708 30709
* 168 9486
+ 9483 30711
+ 30710 30712
* 26203 30702
* 26198 30704
+ 30714 30715
+ 30713 30716
= 30707 30717
+ 7983 28129
* 30719 30719
+ 7986 28133
* 30721 30721
+ 30720 30722
* 168 9517
+ 30724 9564
+ 30723 30725
+ 8004 28141
* 26198 30727
+ 8007 28145
* 26203 30729
+ 30728 30730
+ 30726 30731
= 30732 1
* 1 29599
+ 30734 29603
+ 30734 30735
+ 28154 30736
+ 28152 30737
+ 7945 28161
+ 7942 28164
* 30739 30740
* 30740 30739
+ 30741 30742
* 169 9550
+ 10367 30744
+ 30743 30745
+ 7963 28173
* 26169 30747
+ 7966 28177
* 26165 30749
+ 30748 30750
+ 30746 30751
* 30721 30719
* 30719 30721
+ 30753 30754
* 168 9521
+ 9518 30756
+ 30755 30757
* 26203 30727
* 26198 30729
+ 30759 30760
+ 30758 30761
= 1 30762
= 30762 1
+ 30734 30734
+ 28154 29603
+ 28152 30766
+ 30765 30767
* 5 29638
+ 30769 30769
+ 28203 29643
+ 28201 30771
+ 30770 30772
= 30773 1
+ 28154 30735
+ 28152 30775
+ 30734 30776
+ 30769 29643
+ 28203 30778
+ 28201 30779
+ 30769 30780
= 30781 1
+ 30734 30775
+ 28152 30783
+ 30769 30779
+ 28201 30785
= 30786 28220
+ 30769 28222
+ 30769 1
+ 28203 30789
= 30788 30790
* 17 29665
+ 30792 8
+ 30792 1
+ 5 30794
= 30793 30795
all 30796
spec 34 30734 349
spec 30797 28154 30798
spec 30791 30735 30799
refl 30784
law 30801
subst 30787 30783 30737 30800 30802
+ 30769 28220
+ 28201 30789
= 30804 30805
spec 30797 28152 30798
spec 30806 30775 30807
subst 30782 30784 30738 30803 30808
+ 30734 30767
+ 30734 30810
+ 30769 30772
+ 30769 30812
= 30813 30789
= 30812 1
+ 30734 30766
+ 28152 30816
+ 30769 30771
+ 28201 30818
= 30819 28220
spec 30791 29603 30799
refl 30817
law 30822
subst 30820 30816 30775 30821 30823
spec 30806 30766 30807
subst 30815 30817 30776 30824 30825
refl 30811
law 30827
subst 30814 30810 30776 30826 30828
+ 30770 1
+ 30769 30789
= 30830 30831
+ 30792 5
+ 30833 1
= 30834 30793
all 30835
spec 23 30734 349
spec 30836 30734 30837
spec 30832 30767 30838
subst 30774 30811 30777 30829 30839
subst 30774 30777 30738 30809 30840
+ 30765 30751
+ 30770 30761
= 30843 30830
= 30761 1
+ 30767 0
add0 30767
law 30847
+ 30767 30750
+ 30772 30760
+ 30772 1
= 30850 30851
= 30760 1
* 0 30749
* 0 30729
= 30855 48
= 30729 1
= 30729 28319
refl 30749
law 30859
subst 30858 7966 0 8235 30860
subst 30857 28293 1597 28318 30861
subst 30857 1597 0 1599 30862
refl 30854
law 30864
subst 30856 30749 0 30863 30865
* 1 30729
= 30760 30867
refl 30750
law 30869
subst 30868 26165 0 26530 30870
subst 30853 30854 1348 30866 30871
subst 30853 1348 0 1630 30872
refl 30849
law 30874
subst 30852 30750 0 30873 30875
+ 1 30760
= 30761 30877
= 30759 1
+ 28342 239
* 26542 30880
+ 3630 238
* 26546 30882
= 30883 1
+ 28152 29602
+ 28154 8053
+ 30885 30886
+ 28201 29642
+ 28203 8108
+ 30888 30889
= 30890 1
+ 29602 30886
+ 28152 30892
+ 29642 30889
+ 28201 30894
= 30895 28220
+ 29642 28222
+ 28203 29772
= 30897 30898
spec 29781 28154 29782
spec 30899 8053 30900
refl 30893
law 30902
subst 30896 30892 30766 30901 30903
+ 30888 1
+ 28201 29772
= 30905 30906
spec 28377 29602 28378
spec 30907 30886 30908
subst 30891 30893 30767 30904 30909
* 26306 30880
* 250 30880
+ 30911 30912
* 16705 30882
* 412 30882
+ 30914 30915
= 30916 1
+ 30885 30912
+ 30888 30915
= 30919 30905
= 30915 1
+ 28393 8257
+ 28395 8258
= 30923 1
+ 28154 8257
+ 28203 8258
= 30926 28222
refl 30925
law 30928
subst 30927 8257 8053 8345 30929
= 30923 29814
refl 30922
law 30932
subst 30931 28393 28154 28498 30933
subst 30924 30925 30886 30930 30934
spec 28506 239 28507
subst 30921 30922 30886 30935 30936
refl 30918
law 30938
subst 30920 30912 30886 30937 30939
+ 1 30915
= 30916 30941
= 30914 1
+ 28516 29828
+ 28518 29830
= 30945 1
+ 28152 29828
+ 28201 29830
= 30948 28220
refl 30947
law 30950
subst 30949 29828 29602 29966 30951
= 30945 29970
refl 30944
law 30954
subst 30953 28516 28152 28674 30955
subst 30946 30947 30885 30952 30956
spec 28681 239 28682
subst 30943 30944 30885 30957 30958
refl 30913
law 30960
subst 30942 30911 30885 30959 30961
subst 30917 30918 30887 30940 30962
spec 27063 30880 27070
subst 30884 30913 30887 30963 30964
subst 30884 30887 30767 30910 30965
* 26542 30747
* 26546 30727
= 30968 27061
= 30727 1
+ 239 28342
spec 29990 28342 29991
+ 239 28173
+ 238 28141
= 30974 8355
refl 30973
law 30976
subst 30975 28173 28342 28742 30977
= 30727 28746
refl 30747
law 30980
subst 30979 7963 239 8369 30981
subst 30970 30973 30971 30978 30982
subst 30970 30971 30880 30972 30983
refl 30967
law 30985
subst 30969 30747 30880 30984 30986
* 1 30727
= 30759 30988
refl 30748
law 30990
subst 30989 26169 26542 27209 30991
subst 30879 30967 30881 30987 30992
subst 30879 30881 30767 30966 30993
refl 30751
law 30995
subst 30878 30748 30767 30994 30996
subst 30845 30849 30846 30876 30997
subst 30845 30846 30767 30848 30998
refl 30842
law 31000
subst 30844 30751 30767 30999 31001
+ 1 30761
= 30762 31003
= 30758 1
+ 30765 0
add0 30765
law 31007
+ 30765 30745
+ 30770 30757
= 31010 30830
= 30757 1
+ 0 30744
+ 0 30756
= 31014 2
= 30756 1
= 30756 795
refl 30744
law 31018
subst 31017 9550 0 9824 31019
subst 31016 3098 0 26466 31020
refl 31013
law 31022
subst 31015 30744 0 31021 31023
+ 1 30756
= 30757 31025
refl 30745
law 31027
subst 31026 10367 0 10400 31028
subst 31012 31013 1597 31024 31029
subst 31012 1597 0 1599 31030
refl 31009
law 31032
subst 31011 30745 0 31031 31033
+ 1 30757
= 30758 31035
= 30755 1
+ 30734 30742
+ 30769 30754
= 31039 30789
= 30754 1
* 11575 2067
* 17822 8262
= 31043 1
* 1 30543
* 5 30545
= 31046 59
refl 31045
law 31048
subst 31047 30543 29599 30598 31049
spec 29383 2067 29384
subst 31044 31045 30734 31050 31051
* 11575 30739
* 17822 30721
= 31054 29381
= 30721 1
+ 2067 28161
+ 8262 28133
= 31058 8869
refl 31057
law 31060
subst 31059 28161 0 28881 31061
= 30721 28885
refl 30739
law 31064
subst 31063 7945 2067 8890 31065
subst 31056 31057 8864 31062 31066
subst 31056 8864 2067 8866 31067
refl 31053
law 31069
subst 31055 30739 2067 31068 31070
* 1 30721
= 30754 31072
= 30719 1
+ 0 28164
+ 0 28129
= 31076 2
refl 31075
law 31078
subst 31077 28164 11575 28947 31079
= 30719 28951
refl 30740
law 31082
subst 31081 7942 0 8917 31083
subst 31074 31075 28904 31080 31084
subst 31074 28904 11575 28905 31085
refl 30742
law 31087
subst 31073 30740 11575 31086 31088
subst 31041 31053 31042 31071 31089
subst 31041 31042 30734 31052 31090
refl 31038
law 31092
subst 31040 30742 30734 31091 31093
+ 1 30754
= 30755 31095
= 30753 1
* 2067 11575
* 8262 17822
= 31099 1
* 17 29297
* 128 29299
= 31102 1
* 748 26303
spec 9988 26303 9989
* 70 26303
* 296 26352
= 31107 27274
refl 31106
law 31109
subst 31108 70 748 2445 31110
= 1 31107
spec 3655 26303 9998
subst 31112 31106 31101 31113 31110
subst 31103 31106 31104 31111 31114
subst 31103 31104 30734 31105 31115
* 17 29315
* 128 29317
= 31118 293
refl 31117
law 31120
subst 31119 29315 29297 29340 31121
spec 8275 11575 8278
subst 31100 31117 31101 31122 31123
subst 31100 31101 30734 31116 31124
* 2067 30740
* 8262 30719
= 31127 8273
refl 31126
law 31129
subst 31128 30740 11575 31086 31130
* 1 30719
= 30753 31132
refl 30741
law 31134
subst 31133 30739 2067 31068 31135
subst 31097 31126 31098 31131 31136
subst 31097 31098 30734 31125 31137
refl 30743
law 31139
subst 31096 30741 30734 31138 31140
subst 31037 31038 30765 31094 31141
refl 30746
law 31143
subst 31036 30743 30765 31142 31144
subst 31005 31009 31006 31034 31145
subst 31005 31006 30765 31008 31146
refl 30752
law 31148
subst 31004 30746 30765 31147 31149
subst 30764 30842 30768 31002 31150
subst 30764 30768 30738 30841 31151
subst 30763 30752 30738 31152 31149
+ 30738 0
add0 30738
law 31155
* 26165 30747
* 26169 30749
+ 31157 31158
+ 30738 31159
+ 30769 30778
+ 28203 31161
+ 28201 31162
+ 31163 30731
+ 31163 1
= 31164 31165
= 30731 1
+ 0 31158
+ 0 30730
= 31169 2
= 30730 1
* 26542 30749
* 26546 30729
= 31173 27061
refl 31172
law 31175
subst 31174 30749 0 30863 31176
= 30730 30867
refl 31158
law 31179
subst 31178 26169 26542 27209 31180
subst 31171 31172 27559 31177 31181
subst 31171 27559 0 27561 31182
refl 31168
law 31184
subst 31170 31158 0 31183 31185
+ 1 30730
= 30731 31187
= 30728 1
* 0 30880
spec 49 30880 349
* 0 30747
* 0 30727
= 31193 48
refl 31192
law 31195
subst 31194 30747 30880 30984 31196
= 30728 30988
refl 31157
law 31199
subst 31198 26165 0 26530 31200
subst 31189 31192 31190 31197 31201
subst 31189 31190 0 31191 31202
refl 31159
law 31204
subst 31188 31157 0 31203 31205
subst 31167 31168 1597 31186 31206
subst 31167 1597 0 1599 31207
refl 31160
law 31209
subst 31166 31159 0 31208 31210
+ 1 30731
= 30732 31212
* 30740 30740
* 30739 30739
+ 31214 31215
* 169 9546
+ 31217 9551
+ 31216 31218
= 30726 1
+ 28152 8053
+ 30734 29602
+ 30734 31222
+ 28154 31223
+ 31221 31224
+ 28201 8108
+ 30769 29642
+ 30769 31227
+ 28203 31228
+ 31226 31229
= 31230 1
+ 8053 31224
+ 28152 31232
+ 8108 31229
+ 28201 31234
= 31235 28220
= 31234 1
+ 8053 31223
+ 28154 31238
+ 8108 31228
+ 28203 31240
= 31241 28222
= 31240 1
+ 8053 31222
+ 30734 31244
+ 8108 31227
+ 30769 31246
= 31247 30789
= 31246 1
+ 30734 30311
+ 30769 30313
= 31251 30789
refl 31250
law 31253
subst 31252 30311 29603 30316 31254
+ 8108 30789
+ 30769 8205
= 31256 31257
spec 9041 30734 9042
spec 31258 29602 31259
subst 31249 31250 30735 31255 31260
refl 31245
law 31262
subst 31248 31244 30735 31261 31263
spec 31258 31222 31259
subst 31243 31245 30736 31264 31265
refl 31239
law 31267
subst 31242 31238 30736 31266 31268
+ 8108 28222
+ 28203 8205
= 31270 31271
spec 9041 28154 9042
spec 31272 31223 31273
subst 31237 31239 30737 31269 31274
refl 31233
law 31276
subst 31236 31232 30737 31275 31277
+ 31226 1
+ 28201 8205
= 31279 31280
spec 28377 8053 28378
spec 31281 31224 31282
subst 31231 31233 30738 31278 31283
+ 31221 31218
+ 31226 30725
= 31286 31279
= 30725 1
+ 31224 0
add0 31224
law 31290
+ 31224 9551
+ 31229 9564
+ 31229 1
= 31293 31294
refl 31292
law 31296
subst 31295 9551 0 9828 31297
= 30725 9832
= 30724 1
* 169 9838
* 168 9843
= 31302 1
* 169 9837
+ 29156 31304
* 168 9842
+ 29158 31306
= 31307 1
+ 28154 31304
+ 28203 31306
= 31310 28222
= 31306 1
* 169 9835
* 169 9836
+ 31313 31314
* 168 9840
* 168 9841
+ 31316 31317
= 31318 1
+ 30734 31314
+ 30769 31317
= 31321 30789
= 31317 1
+ 31313 30374
+ 31316 30376
= 31325 1
+ 30734 30374
+ 30769 30376
= 31328 30789
refl 31327
law 31330
subst 31329 30374 29602 30425 31331
= 31325 30429
= 31316 1
* 1 30048
* 5 30050
= 31336 59
refl 31335
law 31338
subst 31337 30048 29599 30073 31339
* 2982 8438
spec 28632 8438 28633
* 734 8438
* 791 8446
= 31344 9360
refl 31343
law 31346
subst 31345 734 2982 28637 31347
= 1 31344
spec 4120 8438 28642
subst 31349 31343 31313 31350 31347
subst 31334 31343 31341 31348 31351
subst 31334 31341 31335 31342 31352
subst 31334 31335 30734 31340 31353
refl 31324
law 31355
subst 31333 31313 30734 31354 31356
subst 31326 31327 31222 31332 31357
* 168 9901
+ 31316 795
= 31359 31360
spec 27853 9835 27854
spec 31361 8623 31362
subst 31323 31324 31222 31358 31363
refl 31320
law 31365
subst 31322 31314 31222 31364 31366
+ 1 31317
= 31318 31368
refl 31315
law 31370
subst 31369 31313 30734 31354 31371
subst 31319 31320 31223 31367 31372
spec 31361 9836 31362
subst 31312 31315 31223 31373 31374
refl 31309
law 31376
subst 31311 31304 31223 31375 31377
+ 1 31306
= 31307 31379
refl 31305
law 31381
subst 31380 29156 28154 29211 31382
subst 31308 31309 31224 31378 31383
spec 29218 9837 29219
subst 31303 31305 31224 31384 31385
= 30724 795
refl 31217
law 31388
subst 31387 9546 9838 10124 31389
subst 31300 31301 31224 31386 31390
refl 31218
law 31392
subst 31299 31217 31224 31391 31393
subst 31288 31292 31289 31298 31394
subst 31288 31289 31224 31291 31395
refl 31285
law 31397
subst 31287 31218 31224 31396 31398
+ 1 30725
= 30726 31400
= 30723 1
+ 28152 31215
+ 28201 30722
= 31404 28220
= 30722 1
* 2067 30739
* 8262 30721
= 31408 8273
refl 31407
law 31410
subst 31409 30739 2067 31068 31411
= 30722 31072
refl 31215
law 31414
subst 31413 30739 2067 31068 31415
subst 31406 31407 8299 31412 31416
subst 31406 8299 8053 9421 31417
refl 31403
law 31419
subst 31405 31215 8053 31418 31420
+ 1 30722
= 30723 31422
= 30720 1
* 11575 30740
* 17822 30719
= 31426 29381
refl 31425
law 31428
subst 31427 30740 11575 31086 31429
= 30720 31132
refl 31214
law 31432
subst 31431 30740 11575 31086 31433
subst 31424 31425 29364 31430 31434
subst 31424 29364 28152 29435 31435
refl 31216
law 31437
subst 31423 31214 28152 31436 31438
subst 31402 31403 31221 31421 31439
refl 31219
law 31441
subst 31401 31216 31221 31440 31442
subst 31220 31285 31225 31399 31443
subst 31220 31225 30738 31284 31444
+ 31219 31159
refl 31446
law 31447
subst 31213 31219 30738 31445 31448
subst 30733 31160 31154 31211 31449
subst 30733 31154 30738 31156 31450
subst 30733 30738 30752 31153 31451
subst 30718 0 5 6186 31452
mp 29558 349 31453
intro 31454
mp 3254 30693 31455
intro 31456
dne 31457
subst 29533 0 128 7941 31458
mp 26183 349 31459
intro 31460
mp 3132 29508 31461
intro 31462
dne 31463
subst 26150 0 147 3130 31464
intro 31465
mp 3064 31466 10634
mp 26117 349 31467
intro 31468
* 168 10640
+ 10645 31470
+ 3065 31471
* 31472 31472
* 168 10638
+ 31474 10641
+ 3074 31475
* 31476 31476
+ 31473 31477
* 168 10657
+ 31479 10683
+ 31478 31480
* 168 10667
+ 10672 31482
+ 3099 31483
* 31484 26073
* 168 10665
+ 31486 10668
+ 3107 31487
* 31488 26078
+ 31485 31489
+ 31481 31490
* 31476 31472
* 31472 31476
+ 31492 31493
* 168 10661
+ 10658 31495
+ 31494 31496
* 31488 26073
* 31484 26078
+ 31498 31499
+ 31497 31500
= 31491 31501
* 169 10697
+ 10702 31503
+ 3020 31504
* 31505 31505
* 169 10695
+ 31507 10698
+ 3024 31508
* 31509 31509
+ 31506 31510
* 169 10714
+ 31512 10740
+ 31511 31513
* 169 10724
+ 10729 31515
+ 3044 31516
* 31517 26041
* 169 10722
+ 31519 10725
+ 3047 31520
* 31521 26046
+ 31518 31522
+ 31514 31523
* 31509 31505
* 31505 31509
+ 31525 31526
* 169 10718
+ 10715 31528
+ 31527 31529
* 31521 26041
* 31517 26046
+ 31531 31532
+ 31530 31533
= 31524 31534
* 168 10750
+ 10755 31536
+ 3189 31537
* 31538 31538
* 168 10748
+ 31540 10751
+ 3197 31541
* 31542 31542
+ 31539 31543
* 168 10767
+ 31545 10793
+ 31544 31546
* 168 10777
+ 10782 31548
+ 3099 31549
* 31550 26199
* 168 10775
+ 31552 10778
+ 3107 31553
* 31554 26204
+ 31551 31555
+ 31547 31556
* 31542 31538
* 31538 31542
+ 31558 31559
* 168 10771
+ 10768 31561
+ 31560 31562
* 31554 26199
* 31550 26204
+ 31564 31565
+ 31563 31566
= 31557 31567
+ 3255 31504
* 31569 31569
+ 3258 31508
* 31571 31571
+ 31570 31572
* 169 10812
+ 31574 10828
+ 31573 31575
* 31517 26227
* 31521 26229
+ 31577 31578
+ 31576 31579
* 31571 31569
* 31569 31571
+ 31581 31582
* 169 10816
+ 10813 31584
+ 31583 31585
* 31521 26227
* 31517 26229
+ 31587 31588
+ 31586 31589
= 31580 31590
* 168 10838
+ 10843 31592
+ 3297 31593
* 31594 31594
* 168 10836
+ 31596 10839
+ 3305 31597
* 31598 31598
+ 31595 31599
* 168 10855
+ 31601 10871
+ 31600 31602
* 31550 26257
* 31554 26260
+ 31604 31605
+ 31603 31606
* 31598 31594
* 31594 31598
+ 31608 31609
* 168 10859
+ 10856 31611
+ 31610 31612
* 31554 26257
* 31550 26260
+ 31614 31615
+ 31613 31616
= 31607 31617
* 168 10881
+ 10886 31619
+ 3297 31620
* 31621 31621
* 168 10879
+ 31623 10882
+ 3305 31624
* 31625 31625
+ 31622 31626
* 168 10896
+ 31628 10955
+ 31627 31629
* 31550 26289
* 31554 26293
+ 31631 31632
+ 31630 31633
= 31634 1
* 5 3499
* 5 31636
* 147 392
* 128 31638
* 5 31639
* 128 4085
* 128 31641
+ 31642 3415
+ 31640 31643
+ 31640 31644
+ 26302 31645
+ 31637 31646
* 169 10922
+ 31648 10929
+ 3258 31649
* 169 10924
+ 10923 31651
+ 3255 31652
* 31650 31653
* 31653 31650
+ 31654 31655
* 169 10943
+ 12349 31657
+ 31656 31658
* 31521 26328
* 31517 26332
+ 31660 31661
+ 31659 31662
* 31625 31621
* 31621 31625
+ 31664 31665
* 168 10900
+ 10897 31667
+ 31666 31668
* 31554 26289
* 31550 26293
+ 31670 31671
+ 31669 31672
= 1 31673
= 31673 1
+ 31640 31640
+ 26302 31643
+ 31637 31677
+ 31676 31678
* 145 483
* 147 31680
* 17 31681
+ 31682 31682
* 17 3401
* 17 31684
* 147 3411
* 147 31686
+ 31687 3499
+ 26362 31688
+ 31685 31689
+ 31683 31690
= 31691 1
+ 26302 31644
+ 31637 31693
+ 31640 31694
+ 31682 31688
+ 26362 31696
+ 31685 31697
+ 31682 31698
= 31699 1
+ 31640 31693
+ 31637 31701
+ 31682 31697
+ 31685 31703
+ 31685 1
= 31704 31705
+ 31682 26384
+ 31682 1
+ 26362 31708
= 31707 31709
* 173 583
* 145 31711
* 128 31712
+ 31713 8
+ 31713 1
+ 5 31715
= 31714 31716
all 31717
spec 34 31640 349
spec 31718 26302 31719
spec 31710 31644 31720
refl 31702
law 31722
subst 31706 31701 31646 31721 31723
+ 31682 31705
+ 31685 31708
= 31725 31726
spec 31718 31637 31719
spec 31727 31693 31728
subst 31700 31702 31647 31724 31729
+ 31640 31678
+ 31640 31731
+ 31682 31690
+ 31682 31733
= 31734 31708
= 31733 1
+ 31640 31677
+ 31637 31737
+ 31682 31689
+ 31685 31739
= 31740 31705
spec 31710 31643 31720
refl 31738
law 31743
subst 31741 31737 31693 31742 31744
spec 31727 31677 31728
subst 31736 31738 31694 31745 31746
refl 31732
law 31748
subst 31735 31731 31694 31747 31749
+ 31683 1
+ 31682 31708
= 31751 31752
+ 31713 5
+ 31754 1
= 31755 31714
all 31756
spec 23 31640 349
spec 31757 31640 31758
spec 31753 31678 31759
subst 31692 31732 31695 31750 31760
subst 31692 31695 31647 31730 31761
+ 31676 31662
+ 31683 31672
= 31764 31751
= 31672 1
+ 31678 0
add0 31678
law 31768
+ 31678 31661
+ 31690 31671
+ 31690 1
= 31771 31772
= 31671 1
= 31671 26495
= 31550 1
+ 0 31516
+ 0 31549
= 31778 2
= 31549 1
+ 0 31515
+ 0 31548
= 31782 2
= 31548 1
= 31548 795
refl 31515
law 31786
subst 31785 10724 0 11257 31787
subst 31784 3098 0 26466 31788
refl 31781
law 31790
subst 31783 31515 0 31789 31791
+ 1 31548
= 31549 31793
refl 31516
law 31795
subst 31794 10729 0 11363 31796
subst 31780 31781 1597 31792 31797
subst 31780 1597 0 1599 31798
refl 31777
law 31800
subst 31779 31516 0 31799 31801
+ 1 31549
= 31550 31803
refl 31517
law 31805
subst 31804 3044 0 4063 31806
subst 31776 31777 1597 31802 31807
subst 31776 1597 0 1599 31808
refl 31661
law 31810
subst 31775 31517 0 31809 31811
subst 31774 26453 1348 26494 31812
subst 31774 1348 0 1630 31813
refl 31770
law 31815
subst 31773 31661 0 31814 31816
+ 1 31671
= 31672 31818
= 31670 1
+ 4085 250
* 31821 26544
+ 3411 412
* 31823 26547
= 31824 1
+ 31637 31642
+ 31826 26551
+ 31685 31687
+ 31828 26554
= 31829 1
+ 31642 26551
+ 31637 31831
+ 31687 26554
+ 31685 31833
= 31834 31705
+ 31687 26384
+ 31687 1
+ 26362 31837
= 31836 31838
* 145 3488
* 145 31840
+ 31841 8
+ 31841 1
+ 5 31843
= 31842 31844
all 31845
spec 34 31642 349
spec 31846 26302 31847
spec 31839 3415 31848
refl 31832
law 31850
subst 31835 31831 31677 31849 31851
+ 31828 1
+ 31685 31837
= 31853 31854
* 128 3495
* 128 31856
+ 31857 5
+ 31858 1
+ 31857 8
= 31859 31860
all 31861
spec 23 31637 349
spec 31862 31642 31863
spec 31855 26551 31864
subst 31830 31832 31678 31852 31865
* 4085 26544
+ 31867 26596
* 3411 26547
+ 31869 26599
= 31870 1
+ 31826 26596
+ 31828 26599
= 31873 31853
refl 31872
law 31875
subst 31874 26596 26551 26731 31876
= 31870 26735
= 31869 1
* 4085 26543
* 4085 238
+ 31880 31881
* 3411 9162
* 3411 230
+ 31883 31884
= 31885 1
+ 31637 31881
+ 31685 31884
= 31888 31705
= 31884 1
* 128 2083
* 128 31891
* 147 31892
* 147 3410
* 147 31894
* 145 31895
= 31896 1
* 147 31891
* 128 31898
* 145 31894
* 147 31900
= 31901 184
= 31900 1
* 418 2083
spec 11609 2083 11610
* 214 2083
* 176 3410
= 31907 7171
refl 31906
law 31909
subst 31908 214 418 1964 31910
= 1 31907
spec 11741 2083 11742
subst 31912 31906 31898 31913 31910
subst 31903 31906 31904 31911 31914
subst 31903 31904 31641 31905 31915
refl 31899
law 31917
subst 31902 31898 31641 31916 31918
* 418 31891
spec 11609 31891 11610
* 214 31891
* 176 31894
* 1 31894
= 31923 31924
refl 31922
law 31926
subst 31925 214 418 1964 31927
= 1 31923
spec 11741 31891 11742
subst 31929 31922 31893 31930 31927
subst 31897 31922 31920 31928 31931
subst 31897 31920 31899 31921 31932
subst 31897 31899 31642 31919 31933
* 2083 238
* 147 31935
* 3410 230
* 145 31937
= 31938 188
= 31937 1
* 147 8263
* 145 10914
= 31942 1
* 147 8262
* 128 31944
* 145 10486
* 147 31946
= 31947 184
= 31946 1
* 418 169
spec 11609 169 11610
* 214 169
* 176 168
= 31953 6416
refl 31952
law 31955
subst 31954 214 418 1964 31956
= 1 31953
spec 11741 169 11742
subst 31958 31952 31944 31959 31956
subst 31949 31952 31950 31957 31960
subst 31949 31950 31891 31951 31961
refl 31945
law 31963
subst 31948 31944 31891 31962 31964
* 418 8262
spec 11609 8262 11610
* 214 8262
* 176 10486
= 31969 13408
refl 31968
law 31971
subst 31970 214 418 1964 31972
= 1 31969
spec 11741 8262 11742
subst 31974 31968 31941 31975 31972
subst 31943 31968 31966 31973 31976
subst 31943 31966 31945 31967 31977
subst 31943 31945 31892 31965 31978
* 147 8316
* 145 11268
= 31981 188
refl 31980
law 31983
subst 31982 8316 8263 26864 31984
* 145 795
= 5893 31986
spec 11125 169 11126
spec 31987 238 31988
subst 31940 31980 31941 31985 31989
subst 31940 31941 31892 31979 31990
refl 31936
law 31992
subst 31939 31935 31892 31991 31993
* 3411 1
* 145 5893
= 31995 31996
spec 11125 2083 11126
spec 31997 238 31998
subst 31890 31936 31893 31994 31999
subst 31890 31893 31642 31934 32000
refl 31887
law 32002
subst 31889 31881 31642 32001 32003
+ 1 31884
= 31885 32005
= 31883 1
* 5 3498
* 5 32008
* 147 32009
* 17 3400
* 17 32011
* 145 32012
= 32013 1
* 147 32008
* 5 32015
* 145 32011
* 17 32017
= 32018 70
= 32017 1
* 2049 3498
spec 11111 3498 11112
* 187 3498
* 215 3400
= 32024 6423
refl 32023
law 32026
subst 32025 187 2049 2329 32027
= 1 32024
spec 11124 3498 11127
subst 32029 32023 32015 32030 32027
subst 32020 32023 32021 32028 32031
subst 32020 32021 31636 32022 32032
refl 32016
law 32034
subst 32019 32015 31636 32033 32035
* 2049 32008
spec 11111 32008 11112
* 187 32008
* 215 32011
* 1 32011
= 32040 32041
refl 32039
law 32043
subst 32042 187 2049 2329 32044
= 1 32040
spec 11124 32008 11127
subst 32046 32039 32010 32047 32044
subst 32014 32039 32037 32045 32048
subst 32014 32037 32016 32038 32049
subst 32014 32016 31637 32036 32050
* 2083 26543
* 147 32052
* 3410 9162
* 145 32054
= 32055 188
= 32054 1
* 147 7002
* 145 9948
= 32059 1
* 147 7001
* 5 32061
* 145 9947
* 17 32063
= 32064 70
= 32063 1
* 2049 412
spec 11111 412 11112
* 187 412
* 215 494
= 32070 6482
refl 32069
law 32072
subst 32071 187 2049 2329 32073
= 1 32070
spec 11124 412 11127
subst 32075 32069 32061 32076 32073
subst 32066 32069 32067 32074 32077
subst 32066 32067 32008 32068 32078
refl 32062
law 32080
subst 32065 32061 32008 32079 32081
* 2049 7001
spec 11111 7001 11112
* 187 7001
* 215 9947
= 32086 26971
refl 32085
law 32088
subst 32087 187 2049 2329 32089
= 1 32086
spec 11124 7001 11127
subst 32091 32085 32058 32092 32089
subst 32060 32085 32083 32090 32093
subst 32060 32083 32062 32084 32094
subst 32060 32062 32009 32082 32095
* 147 26982
* 145 26984
= 32098 188
refl 32097
law 32100
subst 32099 26982 7002 27027 32101
spec 31987 26543 31988
subst 32057 32097 32058 32102 32103
subst 32057 32058 32009 32096 32104
refl 32053
law 32106
subst 32056 32052 32009 32105 32107
spec 31997 26543 31998
subst 32007 32053 32010 32108 32109
subst 32007 32010 31637 32051 32110
refl 31882
law 32112
subst 32006 31880 31637 32111 32113
subst 31886 31887 31826 32004 32114
* 3411 26718
+ 31883 31995
= 32116 32117
* 3488 8
* 3488 5
+ 32120 3823
= 32119 32121
all 32122
spec 74 4085 349
spec 32123 26543 32124
spec 32118 238 32125
subst 31879 31882 31826 32115 32126
refl 31868
law 32128
subst 31878 31867 31826 32127 32129
subst 31871 31872 31827 31877 32130
* 31823 1
+ 31995 4175
= 32132 32133
+ 3488 5
* 32135 1
+ 3823 59
= 32136 32137
all 32138
spec 80 4085 349
spec 32139 250 32140
spec 32134 26544 32141
subst 31825 31868 31827 32131 32142
subst 31825 31827 31678 31866 32143
* 31821 26328
* 31823 26289
= 32146 32132
refl 32145
law 32148
subst 32147 26328 26544 27137 32149
= 31670 27141
= 31554 1
+ 250 4085
spec 27146 4085 27147
+ 250 31520
+ 412 31553
= 32156 4251
= 31553 1
+ 4085 0
add0 4085
law 32160
+ 4085 10725
+ 3411 10778
+ 3411 1
= 32163 32164
refl 32162
law 32166
subst 32165 10725 0 11261 32167
= 31553 11265
= 31552 1
= 3994 1
= 3997 188
spec 26838 147 26839
refl 4153
law 32174
subst 32172 354 2083 32173 32175
* 2083 147
spec 31987 147 31988
= 4006 1961
refl 4161
law 32180
subst 32179 354 2083 32173 32181
= 1 4006
* 447 1
* 168 188
= 32184 32185
spec 26857 147 26858
spec 32186 147 32187
subst 32183 4161 4148 32188 32181
subst 32171 4161 32177 32182 32189
subst 32171 32177 4153 32178 32190
subst 32171 4153 4085 32176 32191
= 31552 795
refl 31519
law 32194
subst 32193 10722 230 11305 32195
subst 32170 4148 4085 32192 32196
refl 31520
law 32198
subst 32169 31519 4085 32197 32199
subst 32158 32162 32159 32168 32200
subst 32158 32159 4085 32161 32201
refl 32155
law 32203
subst 32157 31520 4085 32202 32204
+ 1 31553
= 31554 32206
refl 31521
law 32208
subst 32207 3047 250 4291 32209
subst 32152 32155 32153 32205 32210
subst 32152 32153 31821 32154 32211
refl 31660
law 32213
subst 32151 31521 31821 32212 32214
subst 31820 32145 31822 32150 32215
subst 31820 31822 31678 32144 32216
refl 31662
law 32218
subst 31819 31660 31678 32217 32219
subst 31766 31770 31767 31817 32220
subst 31766 31767 31678 31769 32221
refl 31763
law 32223
subst 31765 31662 31678 32222 32224
+ 1 31672
= 31673 32226
= 31669 1
+ 0 31676
spec 3 31676 349
+ 0 31658
+ 0 31668
= 32232 2
= 31668 1
+ 0 31657
+ 0 31667
= 32236 2
= 31667 1
* 169 11439
* 168 12397
= 32240 1
* 169 11438
+ 32242 32242
* 168 11446
+ 32244 32244
= 32245 1
+ 31640 32242
+ 31682 32244
= 32248 31708
= 32244 1
* 169 11437
* 5 32251
* 168 11445
* 17 32253
= 32254 70
= 32253 1
* 169 1819
* 128 32257
* 168 2081
* 147 32259
= 32260 184
= 32259 1
* 147 393
* 145 170
= 32264 188
refl 32263
law 32266
subst 32265 393 392 27480 32267
* 2083 172
spec 31987 172 31988
* 354 172
* 447 169
= 32272 2982
refl 32271
law 32274
subst 32273 354 2083 32173 32275
= 1 32272
spec 32186 172 32187
subst 32277 32271 32257 32278 32275
subst 32262 32271 32269 32276 32279
subst 32262 32269 32263 32270 32280
subst 32262 32263 31638 32268 32281
refl 32258
law 32283
subst 32261 32257 31638 32282 32284
* 8262 1819
spec 26846 1819 26847
* 365 1819
* 456 2081
= 32289 11575
refl 32288
law 32291
subst 32290 365 8262 26840 32292
= 1 32289
spec 26856 1819 26859
subst 32294 32288 32251 32295 32292
subst 32256 32288 32286 32293 32296
subst 32256 32286 32258 32287 32297
subst 32256 32258 31639 32285 32298
refl 32252
law 32300
subst 32255 32251 31639 32299 32301
* 6826 11437
spec 26994 11437 26995
* 379 11437
* 470 11445
= 32306 12465
refl 32305
law 32308
subst 32307 379 6826 26999 32309
= 1 32306
spec 27006 11437 27007
subst 32311 32305 32242 32312 32309
subst 32250 32305 32303 32310 32313
subst 32250 32303 32252 32304 32314
subst 32250 32252 31640 32302 32315
refl 32247
law 32317
subst 32249 32242 31640 32316 32318
+ 1 32244
= 32245 32320
refl 32243
law 32322
subst 32321 32242 31640 32316 32323
subst 32246 32247 31676 32319 32324
* 168 11448
+ 32244 795
= 32326 32327
spec 27853 11438 27854
spec 32328 11438 32329
subst 32241 32243 31676 32325 32330
= 31667 795
refl 31657
law 32333
subst 32332 10943 11439 11630 32334
subst 32238 32239 31676 32331 32335
refl 32235
law 32337
subst 32237 31657 31676 32336 32338
+ 1 31667
= 31668 32340
refl 31658
law 32342
subst 32341 12349 0 12508 32343
subst 32234 32235 32229 32339 32344
subst 32234 32229 31676 32230 32345
refl 32231
law 32347
subst 32233 31658 31676 32346 32348
+ 1 31668
= 31669 32350
= 31666 1
+ 0 31655
+ 0 31665
= 32354 2
= 31665 1
* 5 2083
+ 32357 2070
* 32358 0
mul0 32358
law 32360
* 32358 31650
+ 9112 2083
* 32363 31625
* 32363 1
= 32364 32365
= 31625 1
+ 0 31649
+ 0 31624
= 32369 2
= 31624 1
= 31624 12001
= 31623 1
= 31623 795
refl 31648
law 32375
subst 32374 10922 0 11957 32376
subst 32373 3098 0 26466 32377
refl 31649
law 32379
subst 32372 31648 0 32378 32380
subst 32371 11987 1597 12000 32381
subst 32371 1597 0 1599 32382
refl 32368
law 32384
subst 32370 31649 0 32383 32385
+ 1 31624
= 31625 32387
refl 31650
law 32389
subst 32388 3258 0 5174 32390
subst 32367 32368 1597 32386 32391
subst 32367 1597 0 1599 32392
refl 32362
law 32394
subst 32366 31650 0 32393 32395
* 1 31625
= 31665 32397
= 31621 1
+ 2070 32357
spec 5189 32357 5190
+ 2070 31652
+ 2083 31620
= 32403 5187
= 31620 1
+ 0 32357
spec 3 32357 349
+ 0 31651
+ 0 31619
= 32409 2
= 31619 1
* 169 2049
* 168 1800
= 32413 1
* 5 354
* 17 447
= 32416 70
refl 32415
law 32418
subst 32417 354 2083 32173 32419
* 6826 147
spec 26994 147 26995
* 379 147
* 470 145
= 32424 1961
refl 32423
law 32426
subst 32425 379 6826 26999 32427
= 1 32424
spec 27006 147 27007
subst 32429 32423 32412 32430 32427
subst 32414 32423 32421 32428 32431
subst 32414 32421 32415 32422 32432
subst 32414 32415 32357 32420 32433
= 31619 795
refl 31651
law 32436
subst 32435 10924 2049 11939 32437
subst 32411 32412 32357 32434 32438
refl 32408
law 32440
subst 32410 31651 32357 32439 32441
+ 1 31619
= 31620 32443
refl 31652
law 32445
subst 32444 10923 0 11961 32446
subst 32405 32408 32406 32442 32447
subst 32405 32406 32357 32407 32448
refl 32402
law 32450
subst 32404 31652 32357 32449 32451
+ 1 31620
= 31621 32453
refl 31653
law 32455
subst 32454 3255 2070 5268 32456
subst 32399 32402 32400 32452 32457
subst 32399 32400 32358 32401 32458
refl 31655
law 32460
subst 32398 31653 32358 32459 32461
subst 32356 32362 32359 32396 32462
subst 32356 32359 0 32361 32463
refl 32353
law 32465
subst 32355 31655 0 32464 32466
+ 1 31665
= 31666 32468
= 31664 1
* 0 32358
spec 49 32358 349
* 0 31653
* 0 31621
= 32474 48
refl 32473
law 32476
subst 32475 31653 32358 32459 32477
* 1 31621
= 31664 32479
refl 31654
law 32481
subst 32480 31650 0 32393 32482
subst 32470 32473 32471 32478 32483
subst 32470 32471 0 32472 32484
refl 31656
law 32486
subst 32469 31654 0 32485 32487
subst 32352 32353 1597 32467 32488
subst 32352 1597 0 1599 32489
refl 31659
law 32491
subst 32351 31656 0 32490 32492
subst 32228 32231 32229 32349 32493
subst 32228 32229 31676 32230 32494
refl 31663
law 32496
subst 32227 31659 31676 32495 32497
subst 31675 31763 31679 32225 32498
subst 31675 31679 31647 31762 32499
subst 31674 31663 31647 32500 32497
+ 31647 0
add0 31647
law 32503
* 31517 26328
* 31521 26332
+ 32505 32506
+ 31647 32507
+ 31682 31696
+ 26362 32509
+ 31685 32510
+ 32511 31633
+ 32511 1
= 32512 32513
= 31633 1
+ 0 32506
+ 0 31632
= 32517 2
= 31632 1
* 31821 0
mul0 31821
law 32521
* 31821 26332
* 31823 26293
= 32524 32132
refl 32523
law 32526
subst 32525 26332 0 26491 32527
= 31632 26495
refl 32506
law 32530
subst 32529 31521 31821 32212 32531
subst 32519 32523 32520 32528 32532
subst 32519 32520 0 32522 32533
refl 32516
law 32535
subst 32518 32506 0 32534 32536
+ 1 31632
= 31633 32538
= 31631 1
= 31631 27141
refl 32505
law 32542
subst 32541 31517 0 31809 32543
subst 32540 27582 27580 27587 32544
subst 32540 27580 0 27581 32545
refl 32507
law 32547
subst 32539 32505 0 32546 32548
subst 32515 32516 1597 32537 32549
subst 32515 1597 0 1599 32550
refl 32508
law 32552
subst 32514 32507 0 32551 32553
+ 1 31633
= 31634 32555
* 31653 31653
* 31650 31650
+ 32557 32558
* 169 10939
+ 32560 10944
+ 32559 32561
= 31630 1
+ 31640 3415
+ 31640 32564
+ 31637 32565
+ 26302 31642
+ 32566 32567
+ 31682 3499
+ 31682 32569
+ 31685 32570
+ 26362 31687
+ 32571 32572
= 32573 1
+ 32565 32567
+ 31637 32575
+ 32570 32572
+ 31685 32577
= 32578 31705
= 32577 1
+ 32564 32567
+ 31640 32581
+ 32569 32572
+ 31682 32583
= 32584 31708
= 32583 1
+ 3415 32567
+ 31640 32587
+ 3499 32572
+ 31682 32589
= 32590 31708
= 32589 1
+ 3415 31642
+ 26302 32593
+ 3499 31687
+ 26362 32595
= 32596 26384
spec 3622 31642 3623
refl 32594
law 32599
subst 32597 32593 31643 32598 32600
spec 27665 31642 27666
subst 32592 32594 31677 32601 32602
refl 32588
law 32604
subst 32591 32587 31677 32603 32605
+ 32569 1
+ 31682 3620
= 32607 32608
spec 31757 3415 31758
spec 32609 32567 32610
subst 32586 32588 31737 32606 32611
subst 32586 31737 31693 31742 32612
refl 32582
law 32614
subst 32585 32581 31693 32613 32615
+ 32570 1
+ 31682 32607
= 32617 32618
spec 31757 32564 31758
spec 32619 32567 32620
subst 32580 32582 31701 32616 32621
subst 32580 31701 31646 31721 32622
refl 32576
law 32624
subst 32579 32575 31646 32623 32625
+ 32571 1
+ 31685 32617
= 32627 32628
spec 31862 32565 31863
spec 32629 32567 32630
subst 32574 32576 31647 32626 32631
+ 32566 32561
+ 32571 31629
= 32634 32627
= 31629 1
+ 32567 0
add0 32567
law 32638
+ 32567 10944
+ 32572 10955
+ 32572 1
= 32641 32642
refl 32640
law 32644
subst 32643 10944 0 11634 32645
= 31629 11638
= 31628 1
* 169 11643
* 168 11647
= 32650 1
* 169 11642
+ 27697 32652
* 168 11646
+ 27700 32654
= 32655 1
+ 26302 32652
+ 26362 32654
= 32658 26384
= 32654 1
* 169 11641
* 128 32661
* 168 11645
* 147 32663
= 32664 184
= 32663 1
* 128 4148
* 147 3994
= 32668 184
refl 32667
law 32670
subst 32669 4148 4085 32192 32671
* 8262 230
spec 26846 230 26847
* 365 230
* 456 229
= 32676 11675
refl 32675
law 32678
subst 32677 365 8262 26840 32679
= 1 32676
spec 26856 230 26859
subst 32681 32675 32661 32682 32679
subst 32666 32675 32673 32680 32683
subst 32666 32673 32667 32674 32684
subst 32666 32667 31641 32672 32685
refl 32662
law 32687
subst 32665 32661 31641 32686 32688
* 8262 11641
spec 26846 11641 26847
* 365 11641
* 456 11645
= 32693 11693
refl 32692
law 32695
subst 32694 365 8262 26840 32696
= 1 32693
spec 26856 11641 26859
subst 32698 32692 32652 32699 32696
subst 32660 32692 32690 32697 32700
subst 32660 32690 32662 32691 32701
subst 32660 32662 31642 32689 32702
refl 32657
law 32704
subst 32659 32652 31642 32703 32705
+ 1 32654
= 32655 32707
refl 32653
law 32709
subst 32708 27697 26302 27948 32710
subst 32656 32657 32567 32706 32711
spec 27955 11642 27956
subst 32651 32653 32567 32712 32713
= 31628 795
refl 32560
law 32716
subst 32715 10939 11643 11785 32717
subst 32648 32649 32567 32714 32718
refl 32561
law 32720
subst 32647 32560 32567 32719 32721
subst 32636 32640 32637 32646 32722
subst 32636 32637 32567 32639 32723
refl 32633
law 32725
subst 32635 32561 32567 32724 32726
+ 1 31629
= 31630 32728
= 31627 1
+ 32566 0
add0 32566
law 32732
+ 32566 32558
+ 32571 31626
= 32735 32627
= 31626 1
* 0 31650
* 0 31625
= 32739 48
refl 32738
law 32741
subst 32740 31650 0 32393 32742
= 31626 32397
refl 32558
law 32745
subst 32744 31650 0 32393 32746
subst 32737 32738 1348 32743 32747
subst 32737 1348 0 1630 32748
refl 32734
law 32750
subst 32736 32558 0 32749 32751
+ 1 31626
= 31627 32753
= 31622 1
* 32358 32358
* 32363 32363
= 32757 1
+ 31637 31640
+ 32759 32564
+ 31685 31682
+ 32761 1
= 32762 31726
spec 31862 31640 31863
spec 32763 32564 32764
* 32357 32358
* 2070 32358
+ 32766 32767
* 9112 32363
* 2083 32363
+ 32769 32770
= 32771 1
+ 32759 32767
+ 32761 32770
= 32774 32762
= 32770 1
* 2070 32357
+ 32777 4131
* 2083 9112
+ 32779 5795
= 32780 1
+ 31640 4131
+ 31682 5795
= 32783 31708
refl 32782
law 32785
subst 32784 4131 3415 5802 32786
= 32780 5806
= 32779 1
* 5 31638
* 128 32790
* 17 31680
* 147 32792
= 32793 1
* 2381 31638
spec 4881 31638 4882
* 296 31638
* 207 31680
* 1 31680
= 32798 32799
refl 32797
law 32801
subst 32800 296 2381 2453 32802
= 1 32798
spec 4893 31638 4894
subst 32804 32797 32791 32805 32802
subst 32794 32797 32795 32803 32806
subst 32794 32795 31640 32796 32807
* 172 32357
* 128 32809
* 169 9112
* 147 32811
= 32812 184
= 32811 1
* 172 2083
* 5 32815
* 169 3410
* 17 32817
= 32818 70
= 32817 1
* 1819 169
spec 11844 169 11845
* 364 169
* 455 168
= 32824 6416
refl 32823
law 32826
subst 32825 364 1819 11463 32827
= 1 32824
spec 11856 169 11857
subst 32829 32823 32815 32830 32827
subst 32820 32823 32821 32828 32831
subst 32820 32821 31638 32822 32832
refl 32816
law 32834
subst 32819 32815 31638 32833 32835
* 4332 2083
spec 4990 2083 4991
* 203 2083
* 373 3410
= 32840 7171
refl 32839
law 32842
subst 32841 203 4332 4413 32843
= 1 32840
spec 5017 2083 5018
subst 32845 32839 32809 32846 32843
subst 32814 32839 32837 32844 32847
subst 32814 32837 32816 32838 32848
subst 32814 32816 32790 32836 32849
refl 32810
law 32851
subst 32813 32809 32790 32850 32852
spec 4097 32357 4103
subst 32789 32810 32791 32853 32854
subst 32789 32791 31640 32808 32855
refl 32778
law 32857
subst 32788 32777 31640 32856 32858
subst 32781 32782 32564 32787 32859
+ 9112 1
* 2083 32861
+ 32779 4095
= 32862 32863
spec 5896 32357 5897
spec 32864 2070 32865
subst 32776 32778 32564 32860 32866
refl 32773
law 32868
subst 32775 32767 32564 32867 32869
+ 1 32770
= 32771 32871
= 32769 1
* 32357 32357
* 32357 2070
+ 32874 32875
* 9112 9112
* 9112 2083
+ 32877 32878
= 32879 1
+ 31637 32875
+ 31685 32878
= 32882 31705
= 32878 1
* 2083 2070
* 5 32885
* 3410 2083
* 17 32887
= 32888 70
= 32887 1
* 147 27453
* 145 27455
= 32892 1
* 418 392
spec 11609 392 11610
* 214 392
* 176 483
= 32897 26637
refl 32896
law 32899
subst 32898 214 418 1964 32900
= 1 32897
spec 11741 392 11742
subst 32902 32896 32891 32903 32900
subst 32893 32896 32894 32901 32904
subst 32893 32894 31639 32895 32905
* 147 27471
* 145 27473
= 32908 188
refl 32907
law 32910
subst 32909 27471 27453 27497 32911
spec 31987 2070 31988
subst 32890 32907 32891 32912 32913
subst 32890 32891 31639 32906 32914
refl 32886
law 32916
subst 32889 32885 31639 32915 32917
* 9112 1
* 17 5893
= 32919 32920
spec 3656 2083 3657
spec 32921 2070 32922
subst 32884 32886 31640 32918 32923
refl 32881
law 32925
subst 32883 32875 31640 32924 32926
+ 1 32878
= 32879 32928
= 32877 1
* 2083 32357
* 5 32931
* 3410 9112
* 17 32933
= 32934 70
= 32933 1
* 169 32357
* 147 32937
* 168 9112
* 145 32939
= 32940 188
= 32939 1
* 5 4090
* 17 6001
= 32944 70
= 6001 1
* 2083 169
spec 31987 169 31988
= 6009 6416
refl 4106
law 32950
subst 32949 354 2083 32173 32951
= 1 6009
spec 32186 169 32187
subst 32953 4106 4090 32954 32951
subst 32946 4106 32947 32952 32955
subst 32946 32947 3498 32948 32956
refl 32943
law 32958
subst 32945 4090 3498 32957 32959
* 6826 2083
spec 26994 2083 26995
* 379 2083
* 470 3410
= 32964 7171
refl 32963
law 32966
subst 32965 379 6826 26999 32967
= 1 32964
spec 27006 2083 27007
subst 32969 32963 32937 32970 32967
subst 32942 32963 32961 32968 32971
subst 32942 32961 32943 32962 32972
subst 32942 32943 32008 32960 32973
refl 32938
law 32975
subst 32941 32937 32008 32974 32976
spec 31987 32357 31988
subst 32936 32938 32015 32977 32978
subst 32936 32015 31636 32033 32979
refl 32932
law 32981
subst 32935 32931 31636 32980 32982
spec 32921 32357 32922
subst 32930 32932 31637 32983 32984
refl 32876
law 32986
subst 32929 32874 31637 32985 32987
subst 32880 32881 32759 32927 32988
* 9112 32861
+ 32877 32919
= 32990 32991
* 9115 8
* 9115 5
* 9115 1
+ 32994 32995
= 32993 32996
all 32997
spec 74 32357 349
spec 32998 32357 32999
spec 32992 2070 33000
subst 32873 32876 32759 32989 33001
refl 32768
law 33003
subst 32872 32766 32759 33002 33004
subst 32772 32773 32760 32870 33005
+ 32919 4095
= 32365 33007
+ 9115 5
* 33009 1
+ 32995 59
= 33010 33011
all 33012
spec 80 32357 349
spec 33013 2070 33014
spec 33008 32358 33015
subst 32758 32768 32760 33006 33016
subst 32758 32760 32566 32765 33017
* 32358 31653
* 32363 31621
= 33020 32365
refl 33019
law 33022
subst 33021 31653 32358 32459 33023
= 31622 32479
refl 32557
law 33026
subst 33025 31653 32358 32459 33027
subst 32755 33019 32756 33024 33028
subst 32755 32756 32566 33018 33029
refl 32559
law 33031
subst 32754 32557 32566 33030 33032
subst 32730 32734 32731 32752 33033
subst 32730 32731 32566 32733 33034
refl 32562
law 33036
subst 32729 32559 32566 33035 33037
subst 32563 32633 32568 32727 33038
subst 32563 32568 31647 32632 33039
+ 32562 32507
refl 33041
law 33042
subst 32556 32562 31647 33040 33043
subst 31635 32508 32502 32554 33044
subst 31635 32502 31647 32504 33045
subst 31635 31647 31663 32501 33046
subst 31618 0 1 3356 33047
intro 33048
mp 107 33049 6126
mp 31591 349 33050
intro 33051
* 168 12640
+ 12645 33053
+ 3297 33054
* 33055 33055
* 168 12638
+ 33057 12641
+ 3305 33058
* 33059 33059
+ 33056 33060
* 168 12655
+ 33062 12671
+ 33061 33063
* 31550 28109
* 31554 28113
+ 33065 33066
+ 33064 33067
* 33059 33055
* 33055 33059
+ 33069 33070
* 168 12659
+ 12656 33072
+ 33071 33073
* 31554 28109
* 31550 28113
+ 33075 33076
+ 33074 33077
= 33068 33078
* 168 12681
+ 12686 33080
+ 3297 33081
* 33082 33082
* 168 12679
+ 33084 12682
+ 3305 33085
* 33086 33086
+ 33083 33087
* 168 12696
+ 33089 12749
+ 33088 33090
* 31550 28142
* 31554 28146
+ 33092 33093
+ 33091 33094
= 33095 1
* 1 3499
* 1 33097
* 1 31639
+ 33099 31643
+ 33099 33100
+ 28154 33101
+ 33098 33102
* 169 12716
+ 33104 12723
+ 3258 33105
* 169 12718
+ 12717 33107
+ 3255 33108
* 33106 33109
* 33109 33106
+ 33110 33111
* 169 12737
+ 13733 33113
+ 33112 33114
* 31521 28174
* 31517 28178
+ 33116 33117
+ 33115 33118
* 33086 33082
* 33082 33086
+ 33120 33121
* 168 12700
+ 12697 33123
+ 33122 33124
* 31554 28142
* 31550 28146
+ 33126 33127
+ 33125 33128
= 1 33129
= 33129 1
+ 33099 33099
+ 28154 31643
+ 33098 33133
+ 33132 33134
* 5 31681
+ 33136 33136
+ 28203 31688
+ 3403 33138
+ 33137 33139
= 33140 1
+ 28154 33100
+ 33098 33142
+ 33099 33143
+ 33136 31688
+ 28203 33145
+ 3403 33146
+ 33136 33147
= 33148 1
+ 33099 33142
+ 33098 33150
+ 33136 33146
+ 3403 33152
+ 3403 1
= 33153 33154
+ 33136 28222
+ 33136 1
+ 28203 33157
= 33156 33158
* 17 31712
+ 33160 8
+ 33160 1
+ 5 33162
= 33161 33163
all 33164
spec 34 33099 349
spec 33165 28154 33166
spec 33159 33100 33167
refl 33151
law 33169
subst 33155 33150 33102 33168 33170
+ 33136 33154
+ 3403 33157
= 33172 33173
spec 33165 33098 33166
spec 33174 33142 33175
subst 33149 33151 33103 33171 33176
+ 33099 33134
+ 33099 33178
+ 33136 33139
+ 33136 33180
= 33181 33157
= 33180 1
+ 33099 33133
+ 33098 33184
+ 33136 33138
+ 3403 33186
= 33187 33154
spec 33159 31643 33167
refl 33185
law 33190
subst 33188 33184 33142 33189 33191
spec 33174 33133 33175
subst 33183 33185 33143 33192 33193
refl 33179
law 33195
subst 33182 33178 33143 33194 33196
+ 33137 1
+ 33136 33157
= 33198 33199
+ 33160 5
+ 33201 1
= 33202 33161
all 33203
spec 23 33099 349
spec 33204 33099 33205
spec 33200 33134 33206
subst 33141 33179 33144 33197 33207
subst 33141 33144 33103 33177 33208
+ 33132 33118
+ 33137 33128
= 33211 33198
= 33128 1
+ 33134 0
add0 33134
law 33215
+ 33134 33117
+ 33139 33127
+ 33139 1
= 33218 33219
= 33127 1
= 33127 28329
refl 33117
law 33223
subst 33222 31517 0 31809 33224
subst 33221 28289 1348 28328 33225
subst 33221 1348 0 1630 33226
refl 33217
law 33228
subst 33220 33117 0 33227 33229
+ 1 33127
= 33128 33231
= 33126 1
* 31821 28343
* 31823 28345
= 33235 1
+ 33098 31642
+ 33237 28349
+ 3403 31687
+ 33239 28352
= 33240 1
+ 31642 28349
+ 33098 33242
+ 31687 28352
+ 3403 33244
= 33245 33154
+ 31687 28222
+ 28203 31837
= 33247 33248
spec 31846 28154 31847
spec 33249 3415 33250
refl 33243
law 33252
subst 33246 33242 33133 33251 33253
+ 33239 1
+ 3403 31837
= 33255 33256
+ 3497 5
+ 33258 1
+ 3497 8
= 33259 33260
all 33261
spec 23 33098 349
spec 33262 31642 33263
spec 33257 28349 33264
subst 33241 33243 33134 33254 33265
* 4085 28343
+ 33267 28383
* 3411 28345
+ 33269 28386
= 33270 1
+ 33237 28383
+ 33239 28386
= 33273 33255
refl 33272
law 33275
subst 33274 28383 28349 28509 33276
= 33270 28513
= 33269 1
* 4085 28342
+ 33280 31881
+ 3631 31884
= 33282 1
+ 33098 31881
+ 3403 31884
= 33285 33154
refl 33284
law 33287
subst 33286 31881 31642 32001 33288
= 33282 32005
= 3631 1
* 1 3498
* 1 33292
* 147 33293
= 3638 1
* 147 33292
* 1 33296
= 3644 59
= 3643 1
* 2046 3498
spec 12884 3498 12885
* 184 3498
= 3660 6423
refl 33302
law 33304
subst 33303 184 2046 2249 33305
= 1 3660
spec 4100 3498 12894
subst 33307 33302 33296 33308 33305
subst 33299 33302 33300 33306 33309
subst 33299 33300 33097 33301 33310
refl 33297
law 33312
subst 33298 33296 33097 33311 33313
* 2046 33292
spec 12884 33292 12885
* 184 33292
* 1 3636
= 3686 33318
refl 33317
law 33320
subst 33319 184 2046 2249 33321
= 1 3686
spec 4100 33292 12894
subst 33323 33317 33294 33324 33321
subst 33295 33317 33315 33322 33325
subst 33295 33315 33297 33316 33326
subst 33295 33297 33098 33314 33327
* 2083 28342
* 147 33329
= 3700 188
= 3699 1
* 147 28579
= 3707 1
* 147 4726
* 1 33335
= 3713 59
= 3712 1
* 2046 412
spec 12884 412 12885
* 184 412
= 3720 6482
refl 33341
law 33343
subst 33342 184 2046 2249 33344
= 1 3720
spec 4100 412 12894
subst 33346 33341 33335 33347 33344
subst 33338 33341 33339 33345 33348
subst 33338 33339 33292 33340 33349
refl 33336
law 33351
subst 33337 33335 33292 33350 33352
* 2046 4726
spec 12884 4726 12885
* 184 4726
= 3737 28609
refl 33356
law 33358
subst 33357 184 2046 2249 33359
= 1 3737
spec 4100 4726 12894
subst 33361 33356 33333 33362 33359
subst 33334 33356 33354 33360 33363
subst 33334 33354 33336 33355 33364
subst 33334 33336 33293 33353 33365
* 147 28620
= 3751 188
refl 33367
law 33369
subst 33368 28620 28579 28662 33370
spec 31987 28342 31988
subst 33332 33367 33333 33371 33372
subst 33332 33333 33293 33366 33373
refl 33330
law 33375
subst 33331 33329 33293 33374 33376
spec 31997 28342 31998
subst 33291 33330 33294 33377 33378
subst 33291 33294 33098 33328 33379
refl 33281
law 33381
subst 33290 33280 33098 33380 33382
subst 33283 33284 33237 33289 33383
* 3411 28503
+ 3631 31995
= 33385 33386
spec 32123 28342 32124
spec 33387 238 33388
subst 33279 33281 33237 33384 33389
refl 33268
law 33391
subst 33278 33267 33237 33390 33392
subst 33271 33272 33238 33277 33393
spec 32134 28343 32141
subst 33236 33268 33238 33394 33395
subst 33236 33238 33134 33266 33396
* 31821 28174
* 31823 28142
= 33399 32132
refl 33398
law 33401
subst 33400 28174 28343 28752 33402
= 33126 28756
refl 33116
law 33405
subst 33404 31521 31821 32212 33406
subst 33233 33398 33234 33403 33407
subst 33233 33234 33134 33397 33408
refl 33118
law 33410
subst 33232 33116 33134 33409 33411
subst 33213 33217 33214 33230 33412
subst 33213 33214 33134 33216 33413
refl 33210
law 33415
subst 33212 33118 33134 33414 33416
+ 1 33128
= 33129 33418
= 33125 1
+ 33132 0
add0 33132
law 33422
+ 33132 33114
+ 33137 33124
= 33425 33198
= 33124 1
+ 0 33113
+ 0 33123
= 33429 2
= 33123 1
= 33123 795
refl 33113
law 33433
subst 33432 12737 0 13100 33434
subst 33431 3098 0 26466 33435
refl 33428
law 33437
subst 33430 33113 0 33436 33438
+ 1 33123
= 33124 33440
refl 33114
law 33442
subst 33441 13733 0 13766 33443
subst 33427 33428 1597 33439 33444
subst 33427 1597 0 1599 33445
refl 33424
law 33447
subst 33426 33114 0 33446 33448
+ 1 33124
= 33125 33450
= 33122 1
+ 33099 33111
+ 33136 33121
= 33454 33157
= 33121 1
* 2070 4135
* 2083 5097
= 33458 1
* 1 31638
* 128 33460
* 5 31680
* 147 33462
= 33463 1
* 2442 31638
spec 6837 31638 6838
* 293 31638
* 187 31680
= 33468 32799
refl 33467
law 33470
subst 33469 293 2442 2739 33471
= 1 33468
spec 6849 31638 6850
subst 33473 33467 33461 33474 33471
subst 33464 33467 33465 33472 33475
subst 33464 33465 33099 33466 33476
* 172 4135
* 128 33478
* 169 5097
* 147 33480
= 33481 184
= 33480 1
* 1 32815
* 5 32817
= 33485 59
refl 33484
law 33487
subst 33486 32815 31638 32833 33488
* 6824 2083
spec 6966 2083 6967
* 212 2083
* 379 3410
= 33493 7171
refl 33492
law 33495
subst 33494 212 6824 6901 33496
= 1 33493
spec 7106 2083 7107
subst 33498 33492 33478 33499 33496
subst 33483 33492 33490 33497 33500
subst 33483 33490 33484 33491 33501
subst 33483 33484 33460 33489 33502
refl 33479
law 33504
subst 33482 33478 33460 33503 33505
spec 4097 4135 4103
subst 33459 33479 33461 33506 33507
subst 33459 33461 33099 33477 33508
* 2070 33106
* 2083 33086
= 33511 4095
= 33086 1
+ 0 4135
spec 3 4135 349
+ 0 33105
+ 0 33085
= 33517 2
= 33085 1
+ 4135 0
add0 4135
law 33521
+ 4135 12723
+ 5097 12682
+ 5097 1
= 33524 33525
refl 33523
law 33527
subst 33526 12723 0 13507 33528
= 33085 13511
= 33084 1
* 169 2046
= 5215 1
* 1 354
= 5218 59
refl 33534
law 33536
subst 33535 354 2083 32173 33537
* 2982 147
spec 28632 147 28633
* 734 147
= 5226 1961
refl 33541
law 33543
subst 33542 734 2982 28637 33544
= 1 5226
spec 4120 147 28642
subst 33546 33541 33532 33547 33544
subst 33533 33541 33539 33545 33548
subst 33533 33539 33534 33540 33549
subst 33533 33534 4135 33538 33550
= 33084 795
refl 33104
law 33553
subst 33552 12716 2046 13463 33554
subst 33531 33532 4135 33551 33555
refl 33105
law 33557
subst 33530 33104 4135 33556 33558
subst 33519 33523 33520 33529 33559
subst 33519 33520 4135 33522 33560
refl 33516
law 33562
subst 33518 33105 4135 33561 33563
+ 1 33085
= 33086 33565
refl 33106
law 33567
subst 33566 3258 0 5174 33568
subst 33513 33516 33514 33564 33569
subst 33513 33514 4135 33515 33570
refl 33510
law 33572
subst 33512 33106 4135 33571 33573
* 1 33086
= 33121 33575
= 33082 1
+ 2070 33108
+ 2083 33081
= 33579 5187
= 33081 1
+ 0 33107
+ 0 33080
= 33583 2
= 33080 1
= 33080 795
refl 33107
law 33587
subst 33586 12718 0 13435 33588
subst 33585 3098 0 26466 33589
refl 33582
law 33591
subst 33584 33107 0 33590 33592
+ 1 33080
= 33081 33594
refl 33108
law 33596
subst 33595 12717 0 13467 33597
subst 33581 33582 1597 33593 33598
subst 33581 1597 0 1599 33599
refl 33578
law 33601
subst 33580 33108 0 33600 33602
+ 1 33081
= 33082 33604
refl 33109
law 33606
subst 33605 3255 2070 5268 33607
subst 33577 33578 5254 33603 33608
subst 33577 5254 2070 5256 33609
refl 33111
law 33611
subst 33576 33109 2070 33610 33612
subst 33456 33510 33457 33574 33613
subst 33456 33457 33099 33509 33614
refl 33453
law 33616
subst 33455 33111 33099 33615 33617
+ 1 33121
= 33122 33619
= 33120 1
* 4135 2070
* 5097 2083
= 33623 1
* 1 32885
* 5 32887
= 33626 59
refl 33625
law 33628
subst 33627 32885 31639 32915 33629
* 5097 1
* 5 5893
= 33631 33632
spec 85 2083 6440
spec 33633 2070 33634
subst 33624 33625 33099 33630 33635
* 4135 33109
* 5097 33082
= 33638 33631
refl 33637
law 33640
subst 33639 33109 2070 33610 33641
* 1 33082
= 33120 33643
refl 33110
law 33645
subst 33644 33106 4135 33571 33646
subst 33621 33637 33622 33642 33647
subst 33621 33622 33099 33636 33648
refl 33112
law 33650
subst 33620 33110 33099 33649 33651
subst 33452 33453 33132 33618 33652
refl 33115
law 33654
subst 33451 33112 33132 33653 33655
subst 33420 33424 33421 33449 33656
subst 33420 33421 33132 33423 33657
refl 33119
law 33659
subst 33419 33115 33132 33658 33660
subst 33131 33210 33135 33417 33661
subst 33131 33135 33103 33209 33662
subst 33130 33119 33103 33663 33660
+ 33103 0
add0 33103
law 33666
* 31517 28174
* 31521 28178
+ 33668 33669
+ 33103 33670
+ 33136 33145
+ 28203 33672
+ 3403 33673
+ 33674 33094
+ 33674 1
= 33675 33676
= 33094 1
+ 0 33669
+ 0 33093
= 33680 2
= 33093 1
* 31821 28178
* 31823 28146
= 33684 32132
refl 33683
law 33686
subst 33685 28178 0 28325 33687
= 33093 28329
refl 33669
law 33690
subst 33689 31521 31821 32212 33691
subst 33682 33683 32520 33688 33692
subst 33682 32520 0 32522 33693
refl 33679
law 33695
subst 33681 33669 0 33694 33696
+ 1 33093
= 33094 33698
= 33092 1
= 33092 28756
refl 33668
law 33702
subst 33701 31517 0 31809 33703
subst 33700 29038 29036 29043 33704
subst 33700 29036 0 29037 33705
refl 33670
law 33707
subst 33699 33668 0 33706 33708
subst 33678 33679 1597 33697 33709
subst 33678 1597 0 1599 33710
refl 33671
law 33712
subst 33677 33670 0 33711 33713
+ 1 33094
= 33095 33715
* 33109 33109
* 33106 33106
+ 33717 33718
* 169 12733
+ 33720 12738
+ 33719 33721
= 33091 1
+ 33098 3415
+ 33099 31642
+ 33099 33725
+ 28154 33726
+ 33724 33727
+ 3403 3499
+ 33136 31687
+ 33136 33730
+ 28203 33731
+ 33729 33732
= 33733 1
+ 3415 33727
+ 33098 33735
+ 3499 33732
+ 3403 33737
= 33738 33154
= 33737 1
+ 3415 33726
+ 28154 33741
+ 3499 33731
+ 28203 33743
= 33744 28222
= 33743 1
+ 3415 33725
+ 33099 33747
+ 3499 33730
+ 33136 33749
= 33750 33157
= 33749 1
+ 33099 32593
+ 33136 32595
= 33754 33157
refl 33753
law 33756
subst 33755 32593 31643 32598 33757
+ 3499 33157
+ 33136 3620
= 33759 33760
spec 5371 33099 5372
spec 33761 31642 33762
subst 33752 33753 33100 33758 33763
refl 33748
law 33765
subst 33751 33747 33100 33764 33766
spec 33761 33725 33762
subst 33746 33748 33101 33767 33768
refl 33742
law 33770
subst 33745 33741 33101 33769 33771
spec 29104 33726 29105
subst 33740 33742 33102 33772 33773
refl 33736
law 33775
subst 33739 33735 33102 33774 33776
+ 33729 1
+ 3403 3620
= 33778 33779
spec 33262 3415 33263
spec 33780 33727 33781
subst 33734 33736 33103 33777 33782
+ 33724 33721
+ 33729 33090
= 33785 33778
= 33090 1
+ 33727 0
add0 33727
law 33789
+ 33727 12738
+ 33732 12749
+ 33732 1
= 33792 33793
refl 33791
law 33795
subst 33794 12738 0 13104 33796
= 33090 13108
= 33089 1
* 169 13114
* 168 13119
= 33801 1
* 169 13113
+ 29156 33803
* 168 13118
+ 29158 33805
= 33806 1
+ 28154 33803
+ 28203 33805
= 33809 28222
= 33805 1
* 169 13111
* 169 13112
+ 33812 33813
* 168 13116
* 168 13117
+ 33815 33816
= 33817 1
+ 33099 33813
+ 33136 33816
= 33820 33157
= 33816 1
+ 33812 32652
+ 33815 32654
= 33824 1
+ 33099 32652
+ 33136 32654
= 33827 33157
refl 33826
law 33829
subst 33828 32652 31642 32703 33830
= 33824 32707
= 33815 1
* 1 32251
* 5 32253
= 33835 59
refl 33834
law 33837
subst 33836 32251 31639 32299 33838
* 2982 11437
spec 28632 11437 28633
* 734 11437
* 791 11445
= 33843 12465
refl 33842
law 33845
subst 33844 734 2982 28637 33846
= 1 33843
spec 4120 11437 28642
subst 33848 33842 33812 33849 33846
subst 33833 33842 33840 33847 33850
subst 33833 33840 33834 33841 33851
subst 33833 33834 33099 33839 33852
refl 33823
law 33854
subst 33832 33812 33099 33853 33855
subst 33825 33826 33725 33831 33856
* 168 13177
+ 33815 795
= 33858 33859
spec 27853 13111 27854
spec 33860 11642 33861
subst 33822 33823 33725 33857 33862
refl 33819
law 33864
subst 33821 33813 33725 33863 33865
+ 1 33816
= 33817 33867
refl 33814
law 33869
subst 33868 33812 33099 33853 33870
subst 33818 33819 33726 33866 33871
spec 33860 13112 33861
subst 33811 33814 33726 33872 33873
refl 33808
law 33875
subst 33810 33803 33726 33874 33876
+ 1 33805
= 33806 33878
refl 33804
law 33880
subst 33879 29156 28154 29211 33881
subst 33807 33808 33727 33877 33882
spec 29218 13113 29219
subst 33802 33804 33727 33883 33884
= 33089 795
refl 33720
law 33887
subst 33886 12733 13114 13388 33888
subst 33799 33800 33727 33885 33889
refl 33721
law 33891
subst 33798 33720 33727 33890 33892
subst 33787 33791 33788 33797 33893
subst 33787 33788 33727 33790 33894
refl 33784
law 33896
subst 33786 33721 33727 33895 33897
+ 1 33090
= 33091 33899
= 33088 1
+ 3415 33098
spec 3622 33098 3623
+ 3415 33718
+ 3499 33087
= 33905 3620
= 33087 1
* 4135 4135
= 5907 1
* 2083 4135
* 1 33910
= 5990 59
= 5989 1
* 169 4135
* 147 33914
= 5996 188
= 5995 1
* 1 4090
= 6002 59
refl 33918
law 33920
subst 33919 4090 3498 32957 33921
* 2982 2083
spec 28632 2083 28633
* 734 2083
= 6025 7171
refl 33925
law 33927
subst 33926 734 2982 28637 33928
= 1 6025
spec 4120 2083 28642
subst 33930 33925 33914 33931 33928
subst 33917 33925 33923 33929 33932
subst 33917 33923 33918 33924 33933
subst 33917 33918 33292 33922 33934
refl 33915
law 33936
subst 33916 33914 33292 33935 33937
spec 31987 4135 31988
subst 33913 33915 33296 33938 33939
subst 33913 33296 33097 33311 33940
refl 33911
law 33942
subst 33912 33910 33097 33941 33943
spec 33633 4135 33634
subst 33909 33911 33098 33944 33945
* 4135 33106
* 5097 33086
= 33948 33631
refl 33947
law 33950
subst 33949 33106 4135 33571 33951
= 33087 33575
refl 33718
law 33954
subst 33953 33106 4135 33571 33955
subst 33907 33947 33908 33952 33956
subst 33907 33908 33098 33946 33957
refl 33904
law 33959
subst 33906 33718 33098 33958 33960
+ 1 33087
= 33088 33962
= 33083 1
* 2070 33109
* 2083 33082
= 33966 4095
refl 33965
law 33968
subst 33967 33109 2070 33610 33969
= 33083 33643
refl 33717
law 33972
subst 33971 33109 2070 33610 33973
subst 33964 33965 4131 33970 33974
subst 33964 4131 3415 5802 33975
refl 33719
law 33977
subst 33963 33717 3415 33976 33978
subst 33901 33904 33902 33961 33979
subst 33901 33902 33724 33903 33980
refl 33722
law 33982
subst 33900 33719 33724 33981 33983
subst 33723 33784 33728 33898 33984
subst 33723 33728 33103 33783 33985
+ 33722 33670
refl 33987
law 33988
subst 33716 33722 33103 33986 33989
subst 33096 33671 33665 33714 33990
subst 33096 33665 33103 33667 33991
subst 33096 33103 33119 33664 33992
subst 33079 0 5 6186 33993
mp 31591 349 33994
intro 33995
mp 3254 33052 33996
intro 33997
dne 33998
subst 31568 0 17 3253 33999
intro 34000
mp 3188 34001 7893
mp 31535 349 34002
intro 34003
+ 7897 31537
* 34005 34005
+ 7900 31541
* 34007 34007
+ 34006 34008
* 168 14057
+ 34010 14073
+ 34009 34011
* 31550 29517
* 31554 29519
+ 34013 34014
+ 34012 34015
* 34007 34005
* 34005 34007
+ 34017 34018
* 168 14061
+ 14058 34020
+ 34019 34021
* 31554 29517
* 31550 29519
+ 34023 34024
+ 34022 34025
= 34016 34026
+ 7942 31504
* 34028 34028
+ 7945 31508
* 34030 34030
+ 34029 34031
* 169 14092
+ 34033 14108
+ 34032 34034
* 31517 29542
* 31521 29544
+ 34036 34037
+ 34035 34038
* 34030 34028
* 34028 34030
+ 34040 34041
* 169 14096
+ 14093 34043
+ 34042 34044
* 31521 29542
* 31517 29544
+ 34046 34047
+ 34045 34048
= 34039 34049
+ 7983 31593
* 34051 34051
+ 7986 31597
* 34053 34053
+ 34052 34054
* 168 14127
+ 34056 14143
+ 34055 34057
* 31550 29567
* 31554 29569
+ 34059 34060
+ 34058 34061
* 34053 34051
* 34051 34053
+ 34063 34064
* 168 14131
+ 14128 34066
+ 34065 34067
* 31554 29567
* 31550 29569
+ 34069 34070
+ 34068 34071
= 34062 34072
+ 7983 31620
* 34074 34074
+ 7986 31624
* 34076 34076
+ 34075 34077
* 168 14160
+ 34079 14207
+ 34078 34080
* 31550 29592
* 31554 29594
+ 34082 34083
+ 34081 34084
= 34085 1
* 17 31638
* 5 34087
* 17 4085
* 17 34089
+ 34090 8053
+ 34088 34091
+ 34088 34092
+ 26302 34093
+ 31637 34094
+ 7945 31649
+ 7942 31652
* 34096 34097
* 34097 34096
+ 34098 34099
* 169 14195
+ 15220 34101
+ 34100 34102
* 31521 29616
* 31517 29618
+ 34104 34105
+ 34103 34106
* 34076 34074
* 34074 34076
+ 34108 34109
* 168 14164
+ 14161 34111
+ 34110 34112
* 31554 29592
* 31550 29594
+ 34114 34115
+ 34113 34116
= 1 34117
= 34117 1
+ 34088 34088
+ 26302 34091
+ 31637 34121
+ 34120 34122
* 128 31680
* 17 34124
+ 34125 34125
+ 3413 8108
+ 26362 34127
+ 31685 34128
+ 34126 34129
= 34130 1
+ 26302 34092
+ 31637 34132
+ 34088 34133
+ 34125 34127
+ 26362 34135
+ 31685 34136
+ 34125 34137
= 34138 1
+ 34088 34132
+ 31637 34140
+ 34125 34136
+ 31685 34142
= 34143 31705
+ 34125 26384
+ 34125 1
+ 26362 34146
= 34145 34147
* 147 31711
* 128 34149
+ 34150 8
+ 34150 1
+ 5 34152
= 34151 34153
all 34154
spec 34 34088 349
spec 34155 26302 34156
spec 34148 34092 34157
refl 34141
law 34159
subst 34144 34140 34094 34158 34160
+ 34125 31705
+ 31685 34146
= 34162 34163
spec 34155 31637 34156
spec 34164 34132 34165
subst 34139 34141 34095 34161 34166
+ 34088 34122
+ 34088 34168
+ 34125 34129
+ 34125 34170
= 34171 34146
= 34170 1
+ 34088 34121
+ 31637 34174
+ 34125 34128
+ 31685 34176
= 34177 31705
spec 34148 34091 34157
refl 34175
law 34180
subst 34178 34174 34132 34179 34181
spec 34164 34121 34165
subst 34173 34175 34133 34182 34183
refl 34169
law 34185
subst 34172 34168 34133 34184 34186
+ 34126 1
+ 34125 34146
= 34188 34189
+ 34150 5
+ 34191 1
= 34192 34151
all 34193
spec 23 34088 349
spec 34194 34088 34195
spec 34190 34122 34196
subst 34131 34169 34134 34187 34197
subst 34131 34134 34095 34167 34198
+ 34120 34106
+ 34126 34116
= 34201 34188
= 34116 1
+ 34122 0
add0 34122
law 34205
+ 34122 34105
+ 34129 34115
+ 34129 1
= 34208 34209
= 34115 1
= 34115 29741
refl 34105
law 34213
subst 34212 31517 0 31809 34214
subst 34211 29728 1348 29740 34215
subst 34211 1348 0 1630 34216
refl 34207
law 34218
subst 34210 34105 0 34217 34219
+ 1 34115
= 34116 34221
= 34114 1
* 31821 29754
* 31823 29756
= 34225 1
+ 31637 34090
+ 34227 29760
+ 31685 3413
+ 34229 29763
= 34230 1
+ 34090 29760
+ 31637 34232
+ 3413 29763
+ 31685 34234
= 34235 31705
+ 3413 26384
+ 3413 1
+ 26362 34238
= 34237 34239
+ 3490 8
+ 5 3560
= 34241 34242
all 34243
spec 34 34090 349
spec 34244 26302 34245
spec 34240 8053 34246
refl 34233
law 34248
subst 34236 34232 34121 34247 34249
+ 34229 1
+ 31685 34238
= 34251 34252
spec 31862 34090 31863
spec 34253 29760 34254
subst 34231 34233 34122 34250 34255
* 4085 29754
+ 34257 29795
* 3411 29756
+ 34259 29798
= 34260 1
+ 34227 29795
+ 34229 29798
= 34263 34251
refl 34262
law 34265
subst 34264 29795 29760 29821 34266
= 34260 29825
= 34259 1
* 4085 239
+ 31880 34270
+ 31883 5545
= 34272 1
+ 31637 34270
+ 31685 5545
= 34275 31705
= 5545 1
* 17 2083
* 17 34278
* 147 34279
= 5550 1
* 147 34278
* 17 34282
= 5556 293
= 5555 1
* 1797 2083
spec 14725 2083 14726
* 207 2083
= 5563 7171
refl 34288
law 34290
subst 34289 207 1797 2027 34291
= 1 5563
spec 14736 2083 14737
subst 34293 34288 34282 34294 34291
subst 34285 34288 34286 34292 34295
subst 34285 34286 34089 34287 34296
refl 34283
law 34298
subst 34284 34282 34089 34297 34299
* 1797 34278
spec 14725 34278 14726
* 207 34278
* 1 5548
= 5580 34304
refl 34303
law 34306
subst 34305 207 1797 2027 34307
= 1 5580
spec 14736 34278 14737
subst 34309 34303 34280 34310 34307
subst 34281 34303 34301 34308 34311
subst 34281 34301 34283 34302 34312
subst 34281 34283 34090 34300 34313
* 2083 239
* 147 34315
= 5594 188
= 5593 1
* 147 29885
= 5600 1
* 147 4338
* 17 34321
= 5605 293
= 5604 1
* 1797 169
spec 14725 169 14726
* 207 169
= 5612 6416
refl 34327
law 34329
subst 34328 207 1797 2027 34330
= 1 5612
spec 14736 169 14737
subst 34332 34327 34321 34333 34330
subst 34324 34327 34325 34331 34334
subst 34324 34325 34278 34326 34335
refl 34322
law 34337
subst 34323 34321 34278 34336 34338
* 1797 4338
spec 14725 4338 14726
* 207 4338
= 5628 29913
refl 34342
law 34344
subst 34343 207 1797 2027 34345
= 1 5628
spec 14736 4338 14737
subst 34347 34342 34319 34348 34345
subst 34320 34342 34340 34346 34349
subst 34320 34340 34322 34341 34350
subst 34320 34322 34279 34339 34351
* 147 29924
= 5642 188
refl 34353
law 34355
subst 34354 29924 29885 29954 34356
spec 31987 239 31988
subst 34318 34353 34319 34357 34358
subst 34318 34319 34279 34352 34359
refl 34316
law 34361
subst 34317 34315 34279 34360 34362
spec 31997 239 31998
subst 34277 34316 34280 34363 34364
subst 34277 34280 34090 34314 34365
refl 34274
law 34367
subst 34276 34270 34090 34366 34368
+ 1 5545
= 34272 34370
refl 34271
law 34372
subst 34371 31880 31637 32111 34373
subst 34273 34274 34227 34369 34374
spec 32118 239 32125
subst 34269 34271 34227 34375 34376
refl 34258
law 34378
subst 34268 34257 34227 34377 34379
subst 34261 34262 34228 34267 34380
spec 32134 29754 32141
subst 34226 34258 34228 34381 34382
subst 34226 34228 34122 34256 34383
* 31821 29616
* 31823 29592
= 34386 32132
refl 34385
law 34388
subst 34387 29616 29754 30004 34389
= 34114 30008
refl 34104
law 34392
subst 34391 31521 31821 32212 34393
subst 34223 34385 34224 34390 34394
subst 34223 34224 34122 34384 34395
refl 34106
law 34397
subst 34222 34104 34122 34396 34398
subst 34203 34207 34204 34220 34399
subst 34203 34204 34122 34206 34400
refl 34200
law 34402
subst 34202 34106 34122 34401 34403
+ 1 34116
= 34117 34405
= 34113 1
+ 34120 0
add0 34120
law 34409
+ 34120 34102
+ 34126 34112
= 34412 34188
= 34112 1
+ 0 34101
+ 0 34111
= 34416 2
= 34111 1
= 34111 795
refl 34101
law 34420
subst 34419 14195 0 14476 34421
subst 34418 3098 0 26466 34422
refl 34415
law 34424
subst 34417 34101 0 34423 34425
+ 1 34111
= 34112 34427
refl 34102
law 34429
subst 34428 15220 0 15253 34430
subst 34414 34415 1597 34426 34431
subst 34414 1597 0 1599 34432
refl 34411
law 34434
subst 34413 34102 0 34433 34435
+ 1 34112
= 34113 34437
= 34110 1
+ 34088 34099
+ 34125 34109
= 34441 34146
= 34109 1
* 32357 2067
* 9112 8262
= 34445 1
* 2083 2067
* 5 34447
* 3410 8262
* 17 34449
= 34450 70
= 34449 1
* 147 30549
* 145 30551
= 34454 1
* 1797 392
spec 14725 392 14726
* 207 392
* 206 483
= 34459 26637
refl 34458
law 34461
subst 34460 207 1797 2027 34462
= 1 34459
spec 14736 392 14737
subst 34464 34458 34453 34465 34462
subst 34455 34458 34456 34463 34466
subst 34455 34456 34087 34457 34467
* 147 30567
* 145 30569
= 34470 188
refl 34469
law 34472
subst 34471 30567 30549 30592 34473
spec 31987 2067 31988
subst 34452 34469 34453 34474 34475
subst 34452 34453 34087 34468 34476
refl 34448
law 34478
subst 34451 34447 34087 34477 34479
spec 32921 2067 32922
subst 34446 34448 34088 34480 34481
* 32357 34096
* 9112 34076
= 34484 32919
= 34076 1
+ 2067 31649
+ 8262 31624
= 34488 8869
refl 34487
law 34490
subst 34489 31649 0 32383 34491
= 34076 32387
refl 34096
law 34494
subst 34493 7945 2067 8890 34495
subst 34486 34487 8864 34492 34496
subst 34486 8864 2067 8866 34497
refl 34483
law 34499
subst 34485 34096 2067 34498 34500
* 1 34076
= 34109 34502
= 34074 1
+ 0 31652
+ 0 31620
= 34506 2
refl 34505
law 34508
subst 34507 31652 32357 32449 34509
= 34074 32453
refl 34097
law 34512
subst 34511 7942 0 8917 34513
subst 34504 34505 32406 34510 34514
subst 34504 32406 32357 32407 34515
refl 34099
law 34517
subst 34503 34097 32357 34516 34518
subst 34443 34483 34444 34501 34519
subst 34443 34444 34088 34482 34520
refl 34440
law 34522
subst 34442 34099 34088 34521 34523
+ 1 34109
= 34110 34525
= 34108 1
* 2067 32357
* 8262 9112
= 34529 1
* 17 32790
* 128 32792
= 34532 1
* 406 31638
spec 8564 31638 8565
* 69 31638
* 178 31680
= 34537 32799
refl 34536
law 34539
subst 34538 69 406 2771 34540
= 1 34537
spec 8576 31638 8577
subst 34542 34536 34531 34543 34540
subst 34533 34536 34534 34541 34544
subst 34533 34534 34088 34535 34545
* 17 32809
* 128 32811
= 34548 293
refl 34547
law 34550
subst 34549 32809 32790 32850 34551
spec 8275 32357 8278
subst 34530 34547 34531 34552 34553
subst 34530 34531 34088 34546 34554
* 2067 34097
* 8262 34074
= 34557 8273
refl 34556
law 34559
subst 34558 34097 32357 34516 34560
* 1 34074
= 34108 34562
refl 34098
law 34564
subst 34563 34096 2067 34498 34565
subst 34527 34556 34528 34561 34566
subst 34527 34528 34088 34555 34567
refl 34100
law 34569
subst 34526 34098 34088 34568 34570
subst 34439 34440 34120 34524 34571
refl 34103
law 34573
subst 34438 34100 34120 34572 34574
subst 34407 34411 34408 34436 34575
subst 34407 34408 34120 34410 34576
refl 34107
law 34578
subst 34406 34103 34120 34577 34579
subst 34119 34200 34123 34404 34580
subst 34119 34123 34095 34199 34581
subst 34118 34107 34095 34582 34579
+ 34095 0
add0 34095
law 34585
* 31517 29616
* 31521 29618
+ 34587 34588
+ 34095 34589
+ 34125 34135
+ 26362 34591
+ 31685 34592
+ 34593 34084
+ 34593 1
= 34594 34595
= 34084 1
+ 0 34588
+ 0 34083
= 34599 2
= 34083 1
* 31821 29618
* 31823 29594
= 34603 32132
refl 34602
law 34605
subst 34604 29618 0 29737 34606
= 34083 29741
refl 34588
law 34609
subst 34608 31521 31821 32212 34610
subst 34601 34602 32520 34607 34611
subst 34601 32520 0 32522 34612
refl 34598
law 34614
subst 34600 34588 0 34613 34615
+ 1 34083
= 34084 34617
= 34082 1
= 34082 30008
refl 34587
law 34621
subst 34620 31517 0 31809 34622
subst 34619 30253 30251 30258 34623
subst 34619 30251 0 30252 34624
refl 34589
law 34626
subst 34618 34587 0 34625 34627
subst 34597 34598 1597 34616 34628
subst 34597 1597 0 1599 34629
refl 34590
law 34631
subst 34596 34589 0 34630 34632
+ 1 34084
= 34085 34634
* 34097 34097
* 34096 34096
+ 34636 34637
* 169 14191
+ 34639 14196
+ 34638 34640
= 34081 1
+ 31637 8053
+ 34088 34090
+ 34088 34644
+ 26302 34645
+ 34643 34646
+ 31685 8108
+ 34125 3413
+ 34125 34649
+ 26362 34650
+ 34648 34651
= 34652 1
+ 8053 34646
+ 31637 34654
+ 8108 34651
+ 31685 34656
= 34657 31705
= 34656 1
+ 8053 34645
+ 26302 34660
+ 8108 34650
+ 26362 34662
= 34663 26384
= 34662 1
+ 8053 34644
+ 34088 34666
+ 8108 34649
+ 34125 34668
= 34669 34146
= 34668 1
+ 8053 34090
+ 34088 34672
+ 8108 3413
+ 34125 34674
= 34675 34146
spec 8207 34090 8208
refl 34673
law 34678
subst 34676 34672 34091 34677 34679
+ 8108 34146
+ 34125 8205
= 34681 34682
spec 9041 34088 9042
spec 34683 34090 34684
subst 34671 34673 34092 34680 34685
refl 34667
law 34687
subst 34670 34666 34092 34686 34688
spec 34683 34644 34684
subst 34665 34667 34093 34689 34690
refl 34661
law 34692
subst 34664 34660 34093 34691 34693
spec 30322 34645 30323
subst 34659 34661 34094 34694 34695
refl 34655
law 34697
subst 34658 34654 34094 34696 34698
+ 34648 1
+ 31685 8205
= 34700 34701
spec 31862 8053 31863
spec 34702 34646 34703
subst 34653 34655 34095 34699 34704
+ 34643 34640
+ 34648 34080
= 34707 34700
= 34080 1
+ 34646 0
add0 34646
law 34711
+ 34646 14196
+ 34651 14207
+ 34651 1
= 34714 34715
refl 34713
law 34717
subst 34716 14196 0 14480 34718
= 34080 14484
= 34079 1
* 169 14493
* 168 14499
= 34723 1
* 169 14492
+ 27697 34725
* 168 14498
+ 27700 34727
= 34728 1
+ 26302 34725
+ 26362 34727
= 34731 26384
= 34727 1
* 169 14488
* 169 14491
+ 34734 34735
* 168 14496
* 168 14497
+ 34737 34738
= 34739 1
+ 34088 34735
+ 34125 34738
= 34742 34146
= 34738 1
* 169 14490
+ 34734 34745
+ 34737 4507
= 34747 1
+ 34088 34745
+ 34125 4507
= 34750 34146
= 4507 1
* 169 14489
* 17 34753
= 4517 293
= 4516 1
* 17 4148
= 4522 293
refl 34757
law 34759
subst 34758 4148 4085 32192 34760
* 4338 230
spec 29937 230 29938
* 373 230
= 4535 11675
refl 34764
law 34766
subst 34765 373 4338 29931 34767
= 1 4535
spec 29948 230 29949
subst 34769 34764 34753 34770 34767
subst 34756 34764 34762 34768 34771
subst 34756 34762 34757 34763 34772
subst 34756 34757 34089 34761 34773
refl 34754
law 34775
subst 34755 34753 34089 34774 34776
* 4338 14489
spec 29937 14489 29938
* 373 14489
= 4558 14564
refl 34780
law 34782
subst 34781 373 4338 29931 34783
= 1 4558
spec 29948 14489 29949
subst 34785 34780 34745 34786 34783
subst 34752 34780 34778 34784 34787
subst 34752 34778 34754 34779 34788
subst 34752 34754 34090 34777 34789
refl 34749
law 34791
subst 34751 34745 34090 34790 34792
+ 1 4507
= 34747 34794
= 34737 1
* 169 14487
* 5 34797
* 168 14495
* 17 34799
= 34800 70
= 34799 1
* 17 32257
* 128 32259
= 34804 293
refl 34803
law 34806
subst 34805 32257 31638 32282 34807
* 4338 1819
spec 29937 1819 29938
* 373 1819
* 464 2081
= 34812 11575
refl 34811
law 34814
subst 34813 373 4338 29931 34815
= 1 34812
spec 29948 1819 29949
subst 34817 34811 34797 34818 34815
subst 34802 34811 34809 34816 34819
subst 34802 34809 34803 34810 34820
subst 34802 34803 34087 34808 34821
refl 34798
law 34823
subst 34801 34797 34087 34822 34824
* 6826 14487
spec 26994 14487 26995
* 379 14487
* 470 14495
= 34829 14614
refl 34828
law 34831
subst 34830 379 6826 26999 34832
= 1 34829
spec 27006 14487 27007
subst 34834 34828 34734 34835 34832
subst 34796 34828 34826 34833 34836
subst 34796 34826 34798 34827 34837
subst 34796 34798 34088 34825 34838
refl 34746
law 34840
subst 34795 34734 34088 34839 34841
subst 34748 34749 34644 34793 34842
* 168 14629
+ 34737 795
= 34844 34845
spec 27853 14488 27854
spec 34846 14490 34847
subst 34744 34746 34644 34843 34848
refl 34741
law 34850
subst 34743 34735 34644 34849 34851
+ 1 34738
= 34739 34853
refl 34736
law 34855
subst 34854 34734 34088 34839 34856
subst 34740 34741 34645 34852 34857
spec 34846 14491 34847
subst 34733 34736 34645 34858 34859
refl 34730
law 34861
subst 34732 34725 34645 34860 34862
+ 1 34727
= 34728 34864
refl 34726
law 34866
subst 34865 27697 26302 27948 34867
subst 34729 34730 34646 34863 34868
spec 27955 14492 27956
subst 34724 34726 34646 34869 34870
= 34079 795
refl 34639
law 34873
subst 34872 14191 14493 14877 34874
subst 34721 34722 34646 34871 34875
refl 34640
law 34877
subst 34720 34639 34646 34876 34878
subst 34709 34713 34710 34719 34879
subst 34709 34710 34646 34712 34880
refl 34706
law 34882
subst 34708 34640 34646 34881 34883
+ 1 34080
= 34081 34885
= 34078 1
+ 31637 34637
+ 31685 34077
= 34889 31705
= 34077 1
* 2067 34096
* 8262 34076
= 34893 8273
refl 34892
law 34895
subst 34894 34096 2067 34498 34896
= 34077 34502
refl 34637
law 34899
subst 34898 34096 2067 34498 34900
subst 34891 34892 8299 34897 34901
subst 34891 8299 8053 9421 34902
refl 34888
law 34904
subst 34890 34637 8053 34903 34905
+ 1 34077
= 34078 34907
= 34075 1
* 32357 34097
* 9112 34074
= 34911 32919
refl 34910
law 34913
subst 34912 34097 32357 34516 34914
= 34075 34562
refl 34636
law 34917
subst 34916 34097 32357 34516 34918
subst 34909 34910 32874 34915 34919
subst 34909 32874 31637 32985 34920
refl 34638
law 34922
subst 34908 34636 31637 34921 34923
subst 34887 34888 34643 34906 34924
refl 34641
law 34926
subst 34886 34638 34643 34925 34927
subst 34642 34706 34647 34884 34928
subst 34642 34647 34095 34705 34929
+ 34641 34589
refl 34931
law 34932
subst 34635 34641 34095 34930 34933
subst 34086 34590 34584 34633 34934
subst 34086 34584 34095 34586 34935
subst 34086 34095 34107 34583 34936
subst 34073 0 1 3356 34937
intro 34938
mp 107 34939 6126
mp 34050 349 34940
intro 34941
+ 7983 33054
* 34943 34943
+ 7986 33058
* 34945 34945
+ 34944 34946
* 168 15492
+ 34948 15508
+ 34947 34949
* 31550 30702
* 31554 30704
+ 34951 34952
+ 34950 34953
* 34945 34943
* 34943 34945
+ 34955 34956
* 168 15496
+ 15493 34958
+ 34957 34959
* 31554 30702
* 31550 30704
+ 34961 34962
+ 34960 34963
= 34954 34964
+ 7983 33081
* 34966 34966
+ 7986 33085
* 34968 34968
+ 34967 34969
* 168 15525
+ 34971 15568
+ 34970 34972
* 31550 30727
* 31554 30729
+ 34974 34975
+ 34973 34976
= 34977 1
* 1 34087
+ 34979 34091
+ 34979 34980
+ 28154 34981
+ 33098 34982
+ 7945 33105
+ 7942 33108
* 34984 34985
* 34985 34984
+ 34986 34987
* 169 15556
+ 16198 34989
+ 34988 34990
* 31521 30747
* 31517 30749
+ 34992 34993
+ 34991 34994
* 34968 34966
* 34966 34968
+ 34996 34997
* 168 15529
+ 15526 34999
+ 34998 35000
* 31554 30727
* 31550 30729
+ 35002 35003
+ 35001 35004
= 1 35005
= 35005 1
+ 34979 34979
+ 28154 34091
+ 33098 35009
+ 35008 35010
* 5 34124
+ 35012 35012
+ 28203 34127
+ 3403 35014
+ 35013 35015
= 35016 1
+ 28154 34980
+ 33098 35018
+ 34979 35019
+ 35012 34127
+ 28203 35021
+ 3403 35022
+ 35012 35023
= 35024 1
+ 34979 35018
+ 33098 35026
+ 35012 35022
+ 3403 35028
= 35029 33154
+ 35012 28222
+ 35012 1
+ 28203 35032
= 35031 35033
* 17 34149
+ 35035 8
+ 35035 1
+ 5 35037
= 35036 35038
all 35039
spec 34 34979 349
spec 35040 28154 35041
spec 35034 34980 35042
refl 35027
law 35044
subst 35030 35026 34982 35043 35045
+ 35012 33154
+ 3403 35032
= 35047 35048
spec 35040 33098 35041
spec 35049 35018 35050
subst 35025 35027 34983 35046 35051
+ 34979 35010
+ 34979 35053
+ 35012 35015
+ 35012 35055
= 35056 35032
= 35055 1
+ 34979 35009
+ 33098 35059
+ 35012 35014
+ 3403 35061
= 35062 33154
spec 35034 34091 35042
refl 35060
law 35065
subst 35063 35059 35018 35064 35066
spec 35049 35009 35050
subst 35058 35060 35019 35067 35068
refl 35054
law 35070
subst 35057 35053 35019 35069 35071
+ 35013 1
+ 35012 35032
= 35073 35074
+ 35035 5
+ 35076 1
= 35077 35036
all 35078
spec 23 34979 349
spec 35079 34979 35080
spec 35075 35010 35081
subst 35017 35054 35020 35072 35082
subst 35017 35020 34983 35052 35083
+ 35008 34994
+ 35013 35004
= 35086 35073
= 35004 1
+ 35010 0
add0 35010
law 35090
+ 35010 34993
+ 35015 35003
+ 35015 1
= 35093 35094
= 35003 1
= 35003 30867
refl 34993
law 35098
subst 35097 31517 0 31809 35099
subst 35096 30854 1348 30866 35100
subst 35096 1348 0 1630 35101
refl 35092
law 35103
subst 35095 34993 0 35102 35104
+ 1 35003
= 35004 35106
= 35002 1
* 31821 30880
* 31823 30882
= 35110 1
+ 33098 34090
+ 35112 30886
+ 3403 3413
+ 35114 30889
= 35115 1
+ 34090 30886
+ 33098 35117
+ 3413 30889
+ 3403 35119
= 35120 33154
+ 3413 28222
+ 28203 34238
= 35122 35123
spec 34244 28154 34245
spec 35124 8053 35125
refl 35118
law 35127
subst 35121 35117 35009 35126 35128
+ 35114 1
+ 3403 34238
= 35130 35131
spec 33262 34090 33263
spec 35132 30886 35133
subst 35116 35118 35010 35129 35134
* 4085 30880
+ 35136 30912
* 3411 30882
+ 35138 30915
= 35139 1
+ 35112 30912
+ 35114 30915
= 35142 35130
refl 35141
law 35144
subst 35143 30912 30886 30937 35145
= 35139 30941
= 35138 1
+ 33280 34270
+ 3631 5545
= 35150 1
+ 33098 34270
+ 3403 5545
= 35153 33154
refl 35152
law 35155
subst 35154 34270 34090 34366 35156
= 35150 34370
refl 35149
law 35159
subst 35158 33280 33098 33380 35160
subst 35151 35152 35112 35157 35161
spec 33387 239 33388
subst 35148 35149 35112 35162 35163
refl 35137
law 35165
subst 35147 35136 35112 35164 35166
subst 35140 35141 35113 35146 35167
spec 32134 30880 32141
subst 35111 35137 35113 35168 35169
subst 35111 35113 35010 35135 35170
* 31821 30747
* 31823 30727
= 35173 32132
refl 35172
law 35175
subst 35174 30747 30880 30984 35176
= 35002 30988
refl 34992
law 35179
subst 35178 31521 31821 32212 35180
subst 35108 35172 35109 35177 35181
subst 35108 35109 35010 35171 35182
refl 34994
law 35184
subst 35107 34992 35010 35183 35185
subst 35088 35092 35089 35105 35186
subst 35088 35089 35010 35091 35187
refl 35085
law 35189
subst 35087 34994 35010 35188 35190
+ 1 35004
= 35005 35192
= 35001 1
+ 0 35008
spec 3 35008 349
+ 0 34990
+ 0 35000
= 35198 2
= 35000 1
+ 0 34989
+ 0 34999
= 35202 2
= 34999 1
* 169 15755
* 168 16246
= 35206 1
* 169 15754
+ 35208 35208
* 168 15761
+ 35210 35210
= 35211 1
+ 34979 35208
+ 35012 35210
= 35214 35032
= 35210 1
* 1 34797
* 5 34799
= 35218 59
refl 35217
law 35220
subst 35219 34797 34087 34822 35221
* 2982 14487
spec 28632 14487 28633
* 734 14487
* 791 14495
= 35226 14614
refl 35225
law 35228
subst 35227 734 2982 28637 35229
= 1 35226
spec 4120 14487 28642
subst 35231 35225 35208 35232 35229
subst 35216 35225 35223 35230 35233
subst 35216 35223 35217 35224 35234
subst 35216 35217 34979 35222 35235
refl 35213
law 35237
subst 35215 35208 34979 35236 35238
+ 1 35210
= 35211 35240
refl 35209
law 35242
subst 35241 35208 34979 35236 35243
subst 35212 35213 35008 35239 35244
* 168 15763
+ 35210 795
= 35246 35247
spec 27853 15754 27854
spec 35248 15754 35249
subst 35207 35209 35008 35245 35250
= 34999 795
refl 34989
law 35253
subst 35252 15556 15755 15866 35254
subst 35204 35205 35008 35251 35255
refl 35201
law 35257
subst 35203 34989 35008 35256 35258
+ 1 34999
= 35000 35260
refl 34990
law 35262
subst 35261 16198 0 16310 35263
subst 35200 35201 35195 35259 35264
subst 35200 35195 35008 35196 35265
refl 35197
law 35267
subst 35199 34990 35008 35266 35268
+ 1 35000
= 35001 35270
= 34998 1
+ 0 34987
+ 0 34997
= 35274 2
= 34997 1
+ 4135 2067
* 0 35277
spec 49 35277 349
* 0 34984
* 0 34968
= 35281 48
= 34968 1
+ 2067 4135
spec 10153 4135 10154
+ 2067 33105
+ 8262 33085
= 35287 8869
refl 35286
law 35289
subst 35288 33105 4135 33561 35290
= 34968 33565
refl 34984
law 35293
subst 35292 7945 2067 8890 35294
subst 35283 35286 35284 35291 35295
subst 35283 35284 35277 35285 35296
refl 35280
law 35298
subst 35282 34984 35277 35297 35299
* 1 34968
= 34997 35301
= 34966 1
+ 0 33108
+ 0 33081
= 35305 2
refl 35304
law 35307
subst 35306 33108 0 33600 35308
= 34966 33604
refl 34985
law 35311
subst 35310 7942 0 8917 35312
subst 35303 35304 1597 35309 35313
subst 35303 1597 0 1599 35314
refl 34987
law 35316
subst 35302 34985 0 35315 35317
subst 35276 35280 35278 35300 35318
subst 35276 35278 0 35279 35319
refl 35273
law 35321
subst 35275 34987 0 35320 35322
+ 1 34997
= 34998 35324
= 34996 1
* 35277 0
mul0 35277
law 35328
* 35277 34985
+ 5097 8262
* 35331 34966
* 35331 1
= 35332 35333
refl 35330
law 35335
subst 35334 34985 0 35315 35336
* 1 34966
= 34996 35338
refl 34986
law 35340
subst 35339 34984 35277 35297 35341
subst 35326 35330 35327 35337 35342
subst 35326 35327 0 35329 35343
refl 34988
law 35345
subst 35325 34986 0 35344 35346
subst 35272 35273 1597 35323 35347
subst 35272 1597 0 1599 35348
refl 34991
law 35350
subst 35271 34988 0 35349 35351
subst 35194 35197 35195 35269 35352
subst 35194 35195 35008 35196 35353
refl 34995
law 35355
subst 35193 34991 35008 35354 35356
subst 35007 35085 35011 35191 35357
subst 35007 35011 34983 35084 35358
subst 35006 34995 34983 35359 35356
+ 34983 0
add0 34983
law 35362
* 31517 30747
* 31521 30749
+ 35364 35365
+ 34983 35366
+ 35012 35021
+ 28203 35368
+ 3403 35369
+ 35370 34976
+ 35370 1
= 35371 35372
= 34976 1
+ 0 35365
+ 0 34975
= 35376 2
= 34975 1
* 31821 30749
* 31823 30729
= 35380 32132
refl 35379
law 35382
subst 35381 30749 0 30863 35383
= 34975 30867
refl 35365
law 35386
subst 35385 31521 31821 32212 35387
subst 35378 35379 32520 35384 35388
subst 35378 32520 0 32522 35389
refl 35375
law 35391
subst 35377 35365 0 35390 35392
+ 1 34975
= 34976 35394
= 34974 1
= 34974 30988
refl 35364
law 35398
subst 35397 31517 0 31809 35399
subst 35396 31192 31190 31197 35400
subst 35396 31190 0 31191 35401
refl 35366
law 35403
subst 35395 35364 0 35402 35404
subst 35374 35375 1597 35393 35405
subst 35374 1597 0 1599 35406
refl 35367
law 35408
subst 35373 35366 0 35407 35409
+ 1 34976
= 34977 35411
* 34985 34985
* 34984 34984
+ 35413 35414
* 169 15552
+ 35416 15557
+ 35415 35417
= 34973 1
+ 34979 8053
+ 34979 35420
+ 33098 35421
+ 28154 34090
+ 35422 35423
+ 35012 8108
+ 35012 35425
+ 3403 35426
+ 28203 3413
+ 35427 35428
= 35429 1
+ 35421 35423
+ 33098 35431
+ 35426 35428
+ 3403 35433
= 35434 33154
= 35433 1
+ 35420 35423
+ 34979 35437
+ 35425 35428
+ 35012 35439
= 35440 35032
= 35439 1
+ 8053 35423
+ 34979 35443
+ 8108 35428
+ 35012 35445
= 35446 35032
= 35445 1
+ 28154 34672
+ 28203 34674
= 35450 28222
refl 35449
law 35452
subst 35451 34672 34091 34677 35453
spec 31272 34090 31273
subst 35448 35449 35009 35454 35455
refl 35444
law 35457
subst 35447 35443 35009 35456 35458
+ 35425 1
+ 35012 8205
= 35460 35461
spec 35079 8053 35080
spec 35462 35423 35463
subst 35442 35444 35059 35459 35464
subst 35442 35059 35018 35064 35465
refl 35438
law 35467
subst 35441 35437 35018 35466 35468
+ 35426 1
+ 35012 35460
= 35470 35471
spec 35079 35420 35080
spec 35472 35423 35473
subst 35436 35438 35026 35469 35474
subst 35436 35026 34982 35043 35475
refl 35432
law 35477
subst 35435 35431 34982 35476 35478
+ 35427 1
+ 3403 35470
= 35480 35481
spec 33262 35421 33263
spec 35482 35423 35483
subst 35430 35432 34983 35479 35484
+ 35422 35417
+ 35427 34972
= 35487 35480
= 34972 1
+ 35423 0
add0 35423
law 35491
+ 35423 15557
+ 35428 15568
+ 35428 1
= 35494 35495
refl 35493
law 35497
subst 35496 15557 0 15870 35498
= 34972 15874
= 34971 1
* 169 15877
* 168 15879
= 35503 1
+ 29156 34745
+ 29158 4507
= 35506 1
+ 28154 34745
+ 28203 4507
= 35509 28222
refl 35508
law 35511
subst 35510 34745 34090 34790 35512
= 35506 34794
refl 35505
law 35515
subst 35514 29156 28154 29211 35516
subst 35507 35508 35423 35513 35517
spec 29218 14490 29219
subst 35504 35505 35423 35518 35519
= 34971 795
refl 35416
law 35522
subst 35521 15552 15877 15944 35523
subst 35501 35502 35423 35520 35524
refl 35417
law 35526
subst 35500 35416 35423 35525 35527
subst 35489 35493 35490 35499 35528
subst 35489 35490 35423 35492 35529
refl 35486
law 35531
subst 35488 35417 35423 35530 35532
+ 1 34972
= 34973 35534
= 34970 1
+ 0 35422
spec 3 35422 349
+ 0 35414
+ 0 34969
= 35540 2
= 34969 1
* 35277 35277
* 35331 35331
= 35544 1
+ 33098 34979
+ 35546 35420
+ 3403 35012
+ 35548 1
= 35549 35048
spec 33262 34979 33263
spec 35550 35420 35551
* 4135 35277
* 2067 35277
+ 35553 35554
* 5097 35331
* 8262 35331
+ 35556 35557
= 35558 1
+ 35546 35554
+ 35548 35557
= 35561 35549
= 35557 1
* 2067 4135
+ 35564 8299
* 8262 5097
+ 35566 9419
= 35567 1
+ 34979 8299
+ 35012 9419
= 35570 35032
refl 35569
law 35572
subst 35571 8299 8053 9421 35573
= 35567 10450
= 35566 1
* 17 33460
* 128 33462
= 35578 1
* 748 31638
spec 9988 31638 9989
* 70 31638
* 296 31680
= 35583 32799
refl 35582
law 35585
subst 35584 70 748 2445 35586
= 1 35583
spec 3655 31638 9998
subst 35588 35582 35577 35589 35586
subst 35579 35582 35580 35587 35590
subst 35579 35580 34979 35581 35591
* 17 33478
* 128 33480
= 35594 293
refl 35593
law 35596
subst 35595 33478 33460 33503 35597
spec 8275 4135 8278
subst 35576 35593 35577 35598 35599
subst 35576 35577 34979 35592 35600
refl 35565
law 35602
subst 35575 35564 34979 35601 35603
subst 35568 35569 35420 35574 35604
* 8262 33525
+ 35566 8273
= 35606 35607
spec 10492 4135 10493
spec 35608 2067 35609
subst 35563 35565 35420 35605 35610
refl 35560
law 35612
subst 35562 35554 35420 35611 35613
+ 1 35557
= 35558 35615
= 35556 1
* 4135 2067
+ 33908 35618
* 5097 8262
+ 5907 35620
= 35621 1
+ 33098 35618
+ 3403 35620
= 35624 33154
= 35620 1
* 1 34447
* 5 34449
= 35628 59
refl 35627
law 35630
subst 35629 34447 34087 34477 35631
spec 33633 2067 33634
subst 35626 35627 34979 35632 35633
refl 35623
law 35635
subst 35625 35618 34979 35634 35636
+ 1 35620
= 35621 35638
refl 35619
law 35640
subst 35639 33908 33098 33946 35641
subst 35622 35623 35546 35637 35642
* 5097 33525
+ 5907 33631
= 35644 35645
* 5103 8
* 5103 5
+ 35648 5977
= 35647 35649
all 35650
spec 74 4135 349
spec 35651 4135 35652
spec 35646 2067 35653
subst 35617 35619 35546 35643 35654
refl 35555
law 35656
subst 35616 35553 35546 35655 35657
subst 35559 35560 35547 35614 35658
+ 33631 8273
= 35333 35660
+ 5103 5
* 35662 1
+ 5977 59
= 35663 35664
all 35665
spec 80 4135 349
spec 35666 2067 35667
spec 35661 35277 35668
subst 35545 35555 35547 35659 35669
subst 35545 35547 35422 35552 35670
* 35277 34984
* 35331 34968
= 35673 35333
refl 35672
law 35675
subst 35674 34984 35277 35297 35676
= 34969 35301
refl 35414
law 35679
subst 35678 34984 35277 35297 35680
subst 35542 35672 35543 35677 35681
subst 35542 35543 35422 35671 35682
refl 35539
law 35684
subst 35541 35414 35422 35683 35685
+ 1 34969
= 34970 35687
= 34967 1
* 0 34985
* 0 34966
= 35691 48
refl 35690
law 35693
subst 35692 34985 0 35315 35694
= 34967 35338
refl 35413
law 35697
subst 35696 34985 0 35315 35698
subst 35689 35690 1348 35695 35699
subst 35689 1348 0 1630 35700
refl 35415
law 35702
subst 35688 35413 0 35701 35703
subst 35536 35539 35537 35686 35704
subst 35536 35537 35422 35538 35705
refl 35418
law 35707
subst 35535 35415 35422 35706 35708
subst 35419 35486 35424 35533 35709
subst 35419 35424 34983 35485 35710
+ 35418 35366
refl 35712
law 35713
subst 35412 35418 34983 35711 35714
subst 34978 35367 35361 35410 35715
subst 34978 35361 34983 35363 35716
subst 34978 34983 34995 35360 35717
subst 34965 0 5 6186 35718
mp 34050 349 35719
intro 35720
mp 3254 34942 35721
intro 35722
dne 35723
subst 34027 0 128 7941 35724
mp 31535 349 35725
intro 35726
mp 3132 34004 35727
intro 35728
dne 35729
subst 31502 0 145 10694 35730
mp 26117 349 35731
intro 35732
mp 3018 31469 35733
intro 35734
dne 35735
subst 26092 0 173 3016 35736
intro 35737
mp 2956 35738 16406
mp 26059 349 35739
intro 35740
+ 16410 26060
* 35742 35742
+ 16413 26063
* 35744 35744
+ 35743 35745
* 168 16423
+ 35747 16443
+ 35746 35748
+ 16431 26070
* 35750 26073
+ 16434 26075
* 35752 26078
+ 35751 35753
+ 35749 35754
* 35744 35742
* 35742 35744
+ 35756 35757
* 168 16427
+ 16424 35759
+ 35758 35760
* 35752 26073
* 35750 26078
+ 35762 35763
+ 35761 35764
= 35755 35765
+ 16455 26029
* 35767 35767
+ 16458 26032
* 35769 35769
+ 35768 35770
* 169 16468
+ 35772 16488
+ 35771 35773
+ 16476 26038
* 35775 26041
+ 16479 26043
* 35777 26046
+ 35776 35778
+ 35774 35779
* 35769 35767
* 35767 35769
+ 35781 35782
* 169 16472
+ 16469 35784
+ 35783 35785
* 35777 26041
* 35775 26046
+ 35787 35788
+ 35786 35789
= 35780 35790
+ 16496 26119
* 35792 35792
+ 16499 26123
* 35794 35794
+ 35793 35795
* 168 16509
+ 35797 16529
+ 35796 35798
+ 16517 26131
* 35800 26073
+ 16520 26135
* 35802 26078
+ 35801 35803
+ 35799 35804
* 35794 35792
* 35792 35794
+ 35806 35807
* 168 16513
+ 16510 35809
+ 35808 35810
* 35802 26073
* 35800 26078
+ 35812 35813
+ 35811 35814
= 35805 35815
+ 16455 26152
* 35817 35817
+ 16458 26156
* 35819 35819
+ 35818 35820
* 169 16546
+ 35822 16564
+ 35821 35823
+ 16476 26164
* 35825 26041
+ 16479 26168
* 35827 26046
+ 35826 35828
+ 35824 35829
* 35819 35817
* 35817 35819
+ 35831 35832
* 169 16550
+ 16547 35834
+ 35833 35835
* 35827 26041
* 35825 26046
+ 35837 35838
+ 35836 35839
= 35830 35840
+ 16572 26185
* 35842 35842
+ 16575 26189
* 35844 35844
+ 35843 35845
* 168 16583
+ 35847 16601
+ 35846 35848
+ 16517 26197
* 35850 26199
+ 16520 26202
* 35852 26204
+ 35851 35853
+ 35849 35854
* 35844 35842
* 35842 35844
+ 35856 35857
* 168 16587
+ 16584 35859
+ 35858 35860
* 35852 26199
* 35850 26204
+ 35862 35863
+ 35861 35864
= 35855 35865
+ 16609 26152
* 35867 35867
+ 16612 26156
* 35869 35869
+ 35868 35870
* 169 16620
+ 35872 16636
+ 35871 35873
* 35825 26227
* 35827 26229
+ 35875 35876
+ 35874 35877
* 35869 35867
* 35867 35869
+ 35879 35880
* 169 16624
+ 16621 35882
+ 35881 35883
* 35827 26227
* 35825 26229
+ 35885 35886
+ 35884 35887
= 35878 35888
+ 16644 26245
* 35890 35890
+ 16647 26249
* 35892 35892
+ 35891 35893
* 168 16657
+ 35895 16673
+ 35894 35896
* 35850 26257
* 35852 26260
+ 35898 35899
+ 35897 35900
* 35892 35890
* 35890 35892
+ 35902 35903
* 168 16661
+ 16658 35905
+ 35904 35906
* 35852 26257
* 35850 26260
+ 35908 35909
+ 35907 35910
= 35901 35911
+ 16644 26276
* 35913 35913
+ 16647 26280
* 35915 35915
+ 35914 35916
* 168 16692
+ 35918 16743
+ 35917 35919
* 35850 26289
* 35852 26293
+ 35921 35922
+ 35920 35923
= 35924 1
* 173 1833
* 5 35926
* 5 35927
* 145 1833
* 128 35929
* 5 35930
+ 26308 8627
+ 35931 35932
+ 35931 35933
+ 35928 35934
+ 26299 35935
+ 16612 26315
+ 16609 26318
* 35937 35938
* 35938 35937
+ 35939 35940
* 169 16731
+ 17951 35942
+ 35941 35943
* 35827 26328
* 35825 26332
+ 35945 35946
+ 35944 35947
* 35915 35913
* 35913 35915
+ 35949 35950
* 168 16696
+ 16693 35952
+ 35951 35953
* 35852 26289
* 35850 26293
+ 35955 35956
+ 35954 35957
= 1 35958
= 35958 1
+ 35931 35931
+ 35928 35932
+ 26299 35962
+ 35961 35963
* 173 2095
* 147 35965
* 17 35966
+ 35967 35967
* 17 3404
* 17 35969
+ 26364 16768
+ 35970 35971
+ 26359 35972
+ 35968 35973
= 35974 1
+ 35928 35933
+ 26299 35976
+ 35931 35977
+ 35967 35971
+ 35970 35979
+ 26359 35980
+ 35967 35981
= 35982 1
+ 35931 35976
+ 26299 35984
+ 35967 35980
+ 26359 35986
= 35987 26382
+ 35970 1
+ 35967 35989
+ 35967 1
+ 35970 35991
= 35990 35992
* 172 2110
* 145 35994
* 128 35995
+ 35996 8
+ 35996 1
+ 5 35998
= 35997 35999
all 36000
spec 34 35931 349
spec 36001 35928 36002
spec 35993 35933 36003
refl 35985
law 36005
subst 35988 35984 35935 36004 36006
+ 35967 26382
+ 26359 35991
= 36008 36009
spec 36001 26299 36002
spec 36010 35976 36011
subst 35983 35985 35936 36007 36012
+ 35931 35963
+ 35931 36014
+ 35967 35973
+ 35967 36016
= 36017 35991
= 36016 1
+ 35931 35962
+ 26299 36020
+ 35967 35972
+ 26359 36022
= 36023 26382
spec 35993 35932 36003
refl 36021
law 36026
subst 36024 36020 35976 36025 36027
spec 36010 35962 36011
subst 36019 36021 35977 36028 36029
refl 36015
law 36031
subst 36018 36014 35977 36030 36032
+ 35968 1
+ 35967 35991
= 36034 36035
+ 35996 5
+ 36037 1
= 36038 35997
all 36039
spec 23 35931 349
spec 36040 35931 36041
spec 36036 35963 36042
subst 35975 36015 35978 36033 36043
subst 35975 35978 35936 36013 36044
+ 35961 35947
+ 35968 35957
= 36047 36034
= 35957 1
+ 35963 0
add0 35963
law 36051
+ 35963 35946
+ 35973 35956
+ 35973 1
= 36054 36055
= 35956 1
= 35956 26495
= 35850 1
= 35850 26524
refl 35825
law 36061
subst 36060 16476 0 16901 36062
subst 36059 26498 1597 26523 36063
subst 36059 1597 0 1599 36064
refl 35946
law 36066
subst 36058 35825 0 36065 36067
subst 36057 26453 1348 26494 36068
subst 36057 1348 0 1630 36069
refl 36053
law 36071
subst 36056 35946 0 36070 36072
+ 1 35956
= 35957 36074
= 35955 1
+ 26306 251
* 36077 26544
+ 16705 250
* 36079 26547
= 36080 1
+ 35928 8627
+ 26550 36082
+ 35970 16768
+ 26553 36084
= 36085 1
+ 26308 36082
+ 26299 36087
+ 26364 36084
+ 26359 36089
= 36090 26382
+ 26364 35989
+ 35970 26563
= 36092 36093
spec 26572 35928 26573
spec 36094 8627 36095
refl 36088
law 36097
subst 36091 36087 35962 36096 36098
spec 26581 36082 26592
subst 36086 36088 35963 36099 36100
* 251 26544
+ 26595 36102
* 250 26547
+ 26598 36104
= 36105 1
+ 26550 36102
+ 26553 36104
= 36108 26579
= 36104 1
* 251 26543
+ 36111 16918
* 250 9162
+ 36113 16919
= 36114 1
+ 35928 16918
+ 35970 16919
= 36117 35989
refl 36116
law 36119
subst 36118 16918 8627 17005 36120
+ 1 16919
= 36114 36122
= 36113 1
* 5 6831
* 173 36125
* 17 8805
* 172 36127
= 36128 1
* 173 6831
* 5 36130
* 172 8805
* 17 36132
= 36133 70
= 36132 1
* 2056 1833
spec 17261 1833 17262
* 211 1833
* 195 2095
= 36139 7515
refl 36138
law 36141
subst 36140 211 2056 17180 36142
= 1 36139
spec 17423 1833 17424
subst 36144 36138 36130 36145 36142
subst 36135 36138 36136 36143 36146
subst 36135 36136 35927 36137 36147
refl 36131
law 36149
subst 36134 36130 35927 36148 36150
* 2056 6831
spec 17261 6831 17262
* 211 6831
* 195 8805
* 1 8805
= 36155 36156
refl 36154
law 36158
subst 36157 211 2056 17180 36159
= 1 36155
spec 17423 6831 17424
subst 36161 36154 36126 36162 36159
subst 36129 36154 36152 36160 36163
subst 36129 36152 36131 36153 36164
subst 36129 36131 35928 36151 36165
* 173 26543
* 173 36167
* 172 9162
* 172 36169
= 36170 212
= 36169 1
* 5 6857
* 172 8652
* 17 36174
= 36175 70
= 36174 1
* 2056 169
spec 17261 169 17262
* 195 168
= 36180 6416
refl 6864
law 36182
subst 36181 211 2056 17180 36183
= 1 36180
spec 17423 169 17424
subst 36185 6864 6857 36186 36183
subst 36177 6864 36178 36184 36187
subst 36177 36178 6831 36179 36188
refl 36173
law 36190
subst 36176 6857 6831 36189 36191
* 2056 6826
spec 17261 6826 17262
* 211 6826
* 195 8652
= 36196 26697
refl 36195
law 36198
subst 36197 211 2056 17180 36199
= 1 36196
spec 17423 6826 17424
subst 36201 36195 36167 36202 36199
subst 36172 36195 36193 36200 36203
subst 36172 36193 36173 36194 36204
subst 36172 36173 36125 36192 36205
refl 36168
law 36207
subst 36171 36167 36125 36206 36208
spec 17001 26543 17002
subst 36124 36168 36126 36209 36210
subst 36124 36126 35928 36166 36211
refl 36112
law 36213
subst 36123 36111 35928 36212 36214
subst 36115 36116 36082 36121 36215
* 250 26718
+ 36113 16999
= 36217 36218
* 412 8
* 412 5
+ 36221 4175
= 36220 36222
all 36223
spec 74 251 349
spec 36224 26543 36225
spec 36219 238 36226
subst 36110 36112 36082 36216 36227
refl 36107
law 36229
subst 36109 36102 36082 36228 36230
+ 1 36104
= 36105 36232
refl 36103
law 36234
subst 36233 26595 26550 27056 36235
subst 36106 36107 36083 36231 36236
* 36079 1
+ 26878 16999
= 36238 36239
spec 27068 251 27069
spec 36240 26544 36241
subst 36081 36103 36083 36237 36242
subst 36081 36083 35963 36101 36243
* 36077 26328
* 36079 26289
= 36246 36238
refl 36245
law 36248
subst 36247 26328 26544 27137 36249
= 35955 27141
= 35852 1
+ 251 26306
= 17019 17028
spec 15 251 349
spec 36254 26306 36255
+ 251 26168
+ 250 26202
= 36258 17019
refl 36257
law 36260
subst 36259 26168 26306 27199 36261
= 35852 27203
refl 35827
law 36264
subst 36263 16479 251 17033 36265
subst 36252 36257 36253 36262 36266
subst 36252 36253 36077 36256 36267
refl 35945
law 36269
subst 36251 35827 36077 36268 36270
subst 36076 36245 36078 36250 36271
subst 36076 36078 35963 36244 36272
refl 35947
law 36274
subst 36075 35945 35963 36273 36275
subst 36049 36053 36050 36073 36276
subst 36049 36050 35963 36052 36277
refl 36046
law 36279
subst 36048 35947 35963 36278 36280
+ 1 35957
= 35958 36282
= 35954 1
+ 0 35961
spec 3 35961 349
+ 0 35943
+ 0 35953
= 36288 2
= 35953 1
+ 0 35942
+ 0 35952
= 36292 2
= 35952 1
* 169 17099
* 168 17999
= 36296 1
* 169 17098
+ 36298 36298
* 168 17106
+ 36300 36300
= 36301 1
+ 35931 36298
+ 35967 36300
= 36304 35991
= 36300 1
* 169 17097
* 5 36307
* 168 17105
* 17 36309
= 36310 70
= 36309 1
* 169 397
* 128 36313
* 168 227
* 147 36315
= 36316 184
= 36315 1
* 145 547
* 173 626
= 36320 204
spec 26838 173 26839
refl 36319
law 36323
subst 36321 547 1833 36322 36324
* 2081 173
spec 26870 173 26871
* 455 173
* 536 172
= 36329 6824
refl 36328
law 36331
subst 36330 455 2081 27169 36332
= 1 36329
spec 27183 173 27184
subst 36334 36328 36313 36335 36332
subst 36318 36328 36326 36333 36336
subst 36318 36326 36319 36327 36337
subst 36318 36319 35929 36325 36338
refl 36314
law 36340
subst 36317 36313 35929 36339 36341
* 8262 397
spec 26846 397 26847
* 365 397
* 456 227
= 36346 17123
refl 36345
law 36348
subst 36347 365 8262 26840 36349
= 1 36346
spec 26856 397 26859
subst 36351 36345 36307 36352 36349
subst 36312 36345 36343 36350 36353
subst 36312 36343 36314 36344 36354
subst 36312 36314 35930 36342 36355
refl 36308
law 36357
subst 36311 36307 35930 36356 36358
* 6826 17097
spec 26994 17097 26995
* 379 17097
* 470 17105
= 36363 18067
refl 36362
law 36365
subst 36364 379 6826 26999 36366
= 1 36363
spec 27006 17097 27007
subst 36368 36362 36298 36369 36366
subst 36306 36362 36360 36367 36370
subst 36306 36360 36308 36361 36371
subst 36306 36308 35931 36359 36372
refl 36303
law 36374
subst 36305 36298 35931 36373 36375
+ 1 36300
= 36301 36377
refl 36299
law 36379
subst 36378 36298 35931 36373 36380
subst 36302 36303 35961 36376 36381
* 168 17108
+ 36300 795
= 36383 36384
spec 27853 17098 27854
spec 36385 17098 36386
subst 36297 36299 35961 36382 36387
= 35952 795
refl 35942
law 36390
subst 36389 16731 17099 17281 36391
subst 36294 36295 35961 36388 36392
refl 36291
law 36394
subst 36293 35942 35961 36393 36395
+ 1 35952
= 35953 36397
refl 35943
law 36399
subst 36398 17951 0 18110 36400
subst 36290 36291 36285 36396 36401
subst 36290 36285 35961 36286 36402
refl 36287
law 36404
subst 36289 35943 35961 36403 36405
+ 1 35953
= 35954 36407
= 35951 1
+ 0 35940
+ 0 35950
= 36411 2
= 35950 1
+ 13252 1807
* 0 36414
spec 49 36414 349
* 0 35937
* 0 35915
= 36418 48
= 35915 1
+ 1807 13252
spec 18954 13252 18955
+ 1807 26315
+ 1819 26280
= 36424 1891
refl 36423
law 36426
subst 36425 26315 13252 27383 36427
= 35915 27387
refl 35937
law 36430
subst 36429 16612 1807 17579 36431
subst 36420 36423 36421 36428 36432
subst 36420 36421 36414 36422 36433
refl 36417
law 36435
subst 36419 35937 36414 36434 36436
* 1 35915
= 35950 36438
= 35913 1
= 35913 27426
refl 35938
law 36442
subst 36441 16609 0 17598 36443
subst 36440 30158 1597 30163 36444
subst 36440 1597 0 1599 36445
refl 35940
law 36447
subst 36439 35938 0 36446 36448
subst 36413 36417 36415 36437 36449
subst 36413 36415 0 36416 36450
refl 36410
law 36452
subst 36412 35940 0 36451 36453
+ 1 35950
= 35951 36455
= 35949 1
* 36414 0
mul0 36414
law 36459
* 36414 35938
+ 20728 1819
* 36462 35913
* 36462 1
= 36463 36464
refl 36461
law 36466
subst 36465 35938 0 36446 36467
* 1 35913
= 35949 36469
refl 35939
law 36471
subst 36470 35937 36414 36434 36472
subst 36457 36461 36458 36468 36473
subst 36457 36458 0 36460 36474
refl 35941
law 36476
subst 36456 35939 0 36475 36477
subst 36409 36410 1597 36454 36478
subst 36409 1597 0 1599 36479
refl 35944
law 36481
subst 36408 35941 0 36480 36482
subst 36284 36287 36285 36406 36483
subst 36284 36285 35961 36286 36484
refl 35948
law 36486
subst 36283 35944 35961 36485 36487
subst 35960 36046 35964 36281 36488
subst 35960 35964 35936 36045 36489
subst 35959 35948 35936 36490 36487
+ 35936 0
add0 35936
law 36493
* 35825 26328
* 35827 26332
+ 36495 36496
+ 35936 36497
+ 35967 35979
+ 35970 36499
+ 26359 36500
+ 36501 35923
+ 36501 1
= 36502 36503
= 35923 1
+ 0 36496
+ 0 35922
= 36507 2
= 35922 1
* 36077 0
mul0 36077
law 36511
* 36077 26332
* 36079 26293
= 36514 36238
refl 36513
law 36516
subst 36515 26332 0 26491 36517
= 35922 26495
refl 36496
law 36520
subst 36519 35827 36077 36268 36521
subst 36509 36513 36510 36518 36522
subst 36509 36510 0 36512 36523
refl 36506
law 36525
subst 36508 36496 0 36524 36526
+ 1 35922
= 35923 36528
= 35921 1
= 35921 27141
refl 36495
law 36532
subst 36531 35825 0 36065 36533
subst 36530 27582 27580 27587 36534
subst 36530 27580 0 27581 36535
refl 36497
law 36537
subst 36529 36495 0 36536 36538
subst 36505 36506 1597 36527 36539
subst 36505 1597 0 1599 36540
refl 36498
law 36542
subst 36504 36497 0 36541 36543
+ 1 35923
= 35924 36545
* 35938 35938
* 35937 35937
+ 36547 36548
* 169 16727
+ 36550 16732
+ 36549 36551
= 35920 1
+ 35931 8627
+ 35931 36554
+ 26299 36555
+ 35928 26308
+ 36556 36557
+ 35967 16768
+ 35967 36559
+ 26359 36560
+ 35970 26364
+ 36561 36562
= 36563 1
+ 36555 36557
+ 26299 36565
+ 36560 36562
+ 26359 36567
= 36568 26382
= 36567 1
+ 36554 36557
+ 35931 36571
+ 36559 36562
+ 35967 36573
= 36574 35991
= 36573 1
+ 8627 36557
+ 35931 36577
+ 16768 36562
+ 35967 36579
= 36580 35991
= 36579 1
+ 8627 26308
+ 35928 36583
+ 16768 26364
+ 35970 36585
= 36586 35989
spec 16875 26308 16876
refl 36584
law 36589
subst 36587 36583 35932 36588 36590
+ 16768 35989
+ 35970 16873
= 36592 36593
spec 17772 35928 17773
spec 36594 26308 36595
subst 36582 36584 35962 36591 36596
refl 36578
law 36598
subst 36581 36577 35962 36597 36599
+ 36559 1
+ 35967 16873
= 36601 36602
spec 36040 8627 36041
spec 36603 36557 36604
subst 36576 36578 36020 36600 36605
subst 36576 36020 35976 36025 36606
refl 36572
law 36608
subst 36575 36571 35976 36607 36609
+ 36560 1
+ 35967 36601
= 36611 36612
spec 36040 36554 36041
spec 36613 36557 36614
subst 36570 36572 35984 36610 36615
subst 36570 35984 35935 36004 36616
refl 36566
law 36618
subst 36569 36565 35935 36617 36619
+ 36561 1
+ 26359 36611
= 36621 36622
spec 26590 36555 26591
spec 36623 36557 36624
subst 36564 36566 35936 36620 36625
+ 36556 36551
+ 36561 35919
= 36628 36621
= 35919 1
+ 36557 0
add0 36557
law 36632
+ 36557 16732
+ 36562 16743
+ 36562 1
= 36635 36636
refl 36634
law 36638
subst 36637 16732 0 17285 36639
= 35919 17289
= 35918 1
* 169 17294
* 168 17296
= 36644 1
* 169 17293
+ 36646 27719
* 168 8053
+ 36648 27721
= 36649 1
+ 35928 27719
+ 35970 27721
= 36652 35989
refl 36651
law 36654
subst 36653 27719 26308 27770 36655
= 36649 27774
= 36648 1
* 169 17292
* 5 36659
* 168 8052
* 17 36661
= 36662 70
= 36661 1
* 169 251
* 5 36665
* 17 4685
= 36667 70
= 4685 1
* 173 547
= 4691 212
refl 36670
law 36672
subst 36671 547 1833 36322 36673
* 1833 173
* 2095 1
* 172 795
= 36676 36677
spec 16947 169 16948
spec 36678 173 36679
* 547 173
= 4703 6824
refl 36681
law 36683
subst 36682 547 1833 36322 36684
= 1 4703
* 626 1
* 168 212
= 36687 36688
spec 26857 173 26858
spec 36689 173 36690
subst 36686 36681 36665 36691 36684
subst 36669 36681 36675 36685 36692
subst 36669 36675 36670 36680 36693
subst 36669 36670 35926 36674 36694
refl 36666
law 36696
subst 36668 36665 35926 36695 36697
* 6826 251
spec 26994 251 26995
* 379 251
* 470 250
= 36702 6997
refl 36701
law 36704
subst 36703 379 6826 26999 36705
= 1 36702
spec 27006 251 27007
subst 36707 36701 36659 36708 36705
subst 36664 36701 36699 36706 36709
subst 36664 36699 36666 36700 36710
subst 36664 36666 35927 36698 36711
refl 36660
law 36713
subst 36663 36659 35927 36712 36714
* 6826 17292
spec 26994 17292 26995
* 379 17292
* 470 8052
= 36719 17377
refl 36718
law 36721
subst 36720 379 6826 26999 36722
= 1 36719
spec 27006 17292 27007
subst 36724 36718 36646 36725 36722
subst 36658 36718 36716 36723 36726
subst 36658 36716 36660 36717 36727
subst 36658 36660 35928 36715 36728
refl 36647
law 36730
subst 36657 36646 35928 36729 36731
subst 36650 36651 36557 36656 36732
* 168 17392
+ 36648 795
= 36734 36735
spec 27853 17293 27854
spec 36736 4469 36737
subst 36645 36647 36557 36733 36738
= 35918 795
refl 36550
law 36741
subst 36740 16727 17294 17468 36742
subst 36642 36643 36557 36739 36743
refl 36551
law 36745
subst 36641 36550 36557 36744 36746
subst 36630 36634 36631 36640 36747
subst 36630 36631 36557 36633 36748
refl 36627
law 36750
subst 36629 36551 36557 36749 36751
+ 1 35919
= 35920 36753
= 35917 1
+ 0 36556
spec 3 36556 349
+ 0 36548
+ 0 35916
= 36759 2
= 35916 1
* 36414 36414
* 36462 36462
= 36763 1
+ 26299 35931
+ 36765 36554
+ 26359 35967
+ 36767 1
= 36768 36009
spec 26590 35931 26591
spec 36769 36554 36770
* 13252 36414
* 1807 36414
+ 36772 36773
* 20728 36462
* 1819 36462
+ 36775 36776
= 36777 1
+ 36765 36773
+ 36767 36776
= 36780 36768
= 36776 1
* 1807 13252
+ 36783 8713
* 1819 20728
+ 36785 18126
= 36786 1
+ 35931 8713
+ 35967 18126
= 36789 35991
refl 36788
law 36791
subst 36790 8713 8627 18128 36792
= 36786 19334
= 36785 1
* 5 35929
* 128 36796
* 17 35965
* 147 36798
= 36799 1
* 2381 35929
spec 4881 35929 4882
* 296 35929
* 207 35965
* 1 35965
= 36804 36805
refl 36803
law 36807
subst 36806 296 2381 2453 36808
= 1 36804
spec 4893 35929 4894
subst 36810 36803 36797 36811 36808
subst 36800 36803 36801 36809 36812
subst 36800 36801 35931 36802 36813
* 173 13252
* 128 36815
* 172 20728
* 147 36817
= 36818 184
= 36817 1
* 173 2081
* 5 36821
* 172 2098
* 17 36823
= 36824 70
= 36823 1
* 397 169
spec 17652 169 17653
* 398 169
* 174 168
= 36830 6416
refl 36829
law 36832
subst 36831 398 397 17238 36833
= 1 36830
spec 17664 169 17665
subst 36835 36829 36821 36836 36833
subst 36826 36829 36827 36834 36837
subst 36826 36827 35929 36828 36838
refl 36822
law 36840
subst 36825 36821 35929 36839 36841
* 2056 2081
spec 17261 2081 17262
* 211 2081
* 195 2098
= 36846 19122
refl 36845
law 36848
subst 36847 211 2056 17180 36849
= 1 36846
spec 17423 2081 17424
subst 36851 36845 36815 36852 36849
subst 36820 36845 36843 36850 36853
subst 36820 36843 36822 36844 36854
subst 36820 36822 36796 36842 36855
refl 36816
law 36857
subst 36819 36815 36796 36856 36858
spec 16932 13252 16933
subst 36795 36816 36797 36859 36860
subst 36795 36797 35931 36814 36861
refl 36784
law 36863
subst 36794 36783 35931 36862 36864
subst 36787 36788 36554 36793 36865
* 1819 27347
+ 36785 10021
= 36867 36868
spec 19398 13252 19399
spec 36869 1807 36870
subst 36782 36784 36554 36866 36871
refl 36779
law 36873
subst 36781 36773 36554 36872 36874
+ 1 36776
= 36777 36876
= 36775 1
* 13252 1807
+ 27981 36879
* 20728 1819
+ 27982 36881
= 36882 1
+ 26299 36879
+ 26359 36881
= 36885 26382
= 36881 1
* 2081 1807
* 5 36888
* 2098 1819
* 17 36890
= 36891 70
= 36890 1
* 145 8446
* 173 10911
= 36895 1
* 1796 1833
spec 4844 1833 4845
* 206 1833
* 375 2095
= 36900 7515
refl 36899
law 36902
subst 36901 206 1796 2033 36903
= 1 36900
spec 4856 1833 4857
subst 36905 36899 36894 36906 36903
subst 36896 36899 36897 36904 36907
subst 36896 36897 35930 36898 36908
* 145 8457
* 173 12415
= 36911 204
= 12415 1
= 12421 184
refl 8462
law 36915
subst 36914 547 1833 36322 36916
* 8262 173
spec 26846 173 26847
= 12429 6824
refl 8470
law 36921
subst 36920 365 8262 26840 36922
= 1 12429
spec 26856 173 26859
subst 36924 8470 8457 36925 36922
subst 36913 8470 36918 36923 36926
subst 36913 36918 8462 36919 36927
subst 36913 8462 8446 36917 36928
refl 36910
law 36930
subst 36912 8457 8446 36929 36931
spec 26870 1807 26871
subst 36893 36910 36894 36932 36933
subst 36893 36894 35930 36909 36934
refl 36889
law 36936
subst 36892 36888 35930 36935 36937
spec 27509 1807 27510
subst 36887 36889 35931 36938 36939
refl 36884
law 36941
subst 36886 36879 35931 36940 36942
+ 1 36881
= 36882 36944
refl 36880
law 36946
subst 36945 27981 26299 28042 36947
subst 36883 36884 36765 36943 36948
spec 30615 1807 30623
subst 36878 36880 36765 36949 36950
refl 36774
law 36952
subst 36877 36772 36765 36951 36953
subst 36778 36779 36766 36875 36954
+ 27507 10021
= 36464 36956
spec 30636 1807 30637
spec 36957 36414 36958
subst 36764 36774 36766 36955 36959
subst 36764 36766 36556 36771 36960
* 36414 35937
* 36462 35915
= 36963 36464
refl 36962
law 36965
subst 36964 35937 36414 36434 36966
= 35916 36438
refl 36548
law 36969
subst 36968 35937 36414 36434 36970
subst 36761 36962 36762 36967 36971
subst 36761 36762 36556 36961 36972
refl 36758
law 36974
subst 36760 36548 36556 36973 36975
+ 1 35916
= 35917 36977
= 35914 1
* 0 35938
* 0 35913
= 36981 48
refl 36980
law 36983
subst 36982 35938 0 36446 36984
= 35914 36469
refl 36547
law 36987
subst 36986 35938 0 36446 36988
subst 36979 36980 1348 36985 36989
subst 36979 1348 0 1630 36990
refl 36549
law 36992
subst 36978 36547 0 36991 36993
subst 36755 36758 36756 36976 36994
subst 36755 36756 36556 36757 36995
refl 36552
law 36997
subst 36754 36549 36556 36996 36998
subst 36553 36627 36558 36752 36999
subst 36553 36558 35936 36626 37000
+ 36552 36497
refl 37002
law 37003
subst 36546 36552 35936 37001 37004
subst 35925 36498 36492 36544 37005
subst 35925 36492 35936 36494 37006
subst 35925 35936 35948 36491 37007
subst 35912 0 1 3356 37008
intro 37009
mp 107 37010 6126
mp 35889 349 37011
intro 37012
+ 16644 28096
* 37014 37014
+ 16647 28100
* 37016 37016
+ 37015 37017
* 168 18191
+ 37019 18207
+ 37018 37020
* 35850 28109
* 35852 28113
+ 37022 37023
+ 37021 37024
* 37016 37014
* 37014 37016
+ 37026 37027
* 168 18195
+ 18192 37029
+ 37028 37030
* 35852 28109
* 35850 28113
+ 37032 37033
+ 37031 37034
= 37025 37035
+ 16644 28129
* 37037 37037
+ 16647 28133
* 37039 37039
+ 37038 37040
* 168 18226
+ 37042 18273
+ 37041 37043
* 35850 28142
* 35852 28146
+ 37045 37046
+ 37044 37047
= 37048 1
* 1 35926
* 1 37050
* 1 35930
+ 37052 35932
+ 37052 37053
+ 37051 37054
+ 28152 37055
+ 16612 28161
+ 16609 28164
* 37057 37058
* 37058 37057
+ 37059 37060
* 169 18261
+ 19251 37062
+ 37061 37063
* 35827 28174
* 35825 28178
+ 37065 37066
+ 37064 37067
* 37039 37037
* 37037 37039
+ 37069 37070
* 168 18230
+ 18227 37072
+ 37071 37073
* 35852 28142
* 35850 28146
+ 37075 37076
+ 37074 37077
= 1 37078
= 37078 1
+ 37052 37052
+ 37051 35932
+ 28152 37082
+ 37081 37083
* 5 35966
+ 37085 37085
+ 3406 35971
+ 28201 37087
+ 37086 37088
= 37089 1
+ 37051 37053
+ 28152 37091
+ 37052 37092
+ 37085 35971
+ 3406 37094
+ 28201 37095
+ 37085 37096
= 37097 1
+ 37052 37091
+ 28152 37099
+ 37085 37095
+ 28201 37101
= 37102 28220
+ 3406 1
+ 37085 37104
+ 37085 1
+ 3406 37106
= 37105 37107
* 17 35995
+ 37109 8
+ 37109 1
+ 5 37111
= 37110 37112
all 37113
spec 34 37052 349
spec 37114 37051 37115
spec 37108 37053 37116
refl 37100
law 37118
subst 37103 37099 37055 37117 37119
+ 37085 28220
+ 28201 37106
= 37121 37122
spec 37114 28152 37115
spec 37123 37091 37124
subst 37098 37100 37056 37120 37125
+ 37052 37083
+ 37052 37127
+ 37085 37088
+ 37085 37129
= 37130 37106
= 37129 1
+ 37052 37082
+ 28152 37133
+ 37085 37087
+ 28201 37135
= 37136 28220
spec 37108 35932 37116
refl 37134
law 37139
subst 37137 37133 37091 37138 37140
spec 37123 37082 37124
subst 37132 37134 37092 37141 37142
refl 37128
law 37144
subst 37131 37127 37092 37143 37145
+ 37086 1
+ 37085 37106
= 37147 37148
+ 37109 5
+ 37150 1
= 37151 37110
all 37152
spec 23 37052 349
spec 37153 37052 37154
spec 37149 37083 37155
subst 37090 37128 37093 37146 37156
subst 37090 37093 37056 37126 37157
+ 37081 37067
+ 37086 37077
= 37160 37147
= 37077 1
+ 37083 0
add0 37083
law 37164
+ 37083 37066
+ 37088 37076
+ 37088 1
= 37167 37168
= 37076 1
= 37076 28329
refl 37066
law 37172
subst 37171 35825 0 36065 37173
subst 37170 28289 1348 28328 37174
subst 37170 1348 0 1630 37175
refl 37166
law 37177
subst 37169 37066 0 37176 37178
+ 1 37076
= 37077 37180
= 37075 1
* 36077 28343
* 36079 28345
= 37184 1
+ 37051 8627
+ 28348 37186
+ 3406 16768
+ 28351 37188
= 37189 1
+ 26308 37186
+ 28152 37191
+ 26364 37188
+ 28201 37193
= 37194 28220
+ 26364 37104
+ 3406 26563
= 37196 37197
spec 26572 37051 26573
spec 37198 8627 37199
refl 37192
law 37201
subst 37195 37191 37082 37200 37202
spec 28370 37186 28379
subst 37190 37192 37083 37203 37204
* 251 28343
+ 28382 37206
* 250 28345
+ 28385 37208
= 37209 1
+ 28348 37206
+ 28351 37208
= 37212 28368
= 37208 1
* 251 28342
+ 37215 16918
+ 5431 16919
= 37217 1
+ 37051 16918
+ 3406 16919
= 37220 37104
refl 37219
law 37222
subst 37221 16918 8627 17005 37223
= 37217 36122
= 5431 1
* 1 4617
* 173 37227
= 5436 1
* 173 4617
* 1 37230
= 5442 59
= 5441 1
* 1952 1833
spec 18845 1833 18846
* 204 1833
= 5449 7515
refl 37236
law 37238
subst 37237 204 1952 18495 37239
= 1 5449
spec 3673 1833 18867
subst 37241 37236 37230 37242 37239
subst 37233 37236 37234 37240 37243
subst 37233 37234 37050 37235 37244
refl 37231
law 37246
subst 37232 37230 37050 37245 37247
* 1952 4617
spec 18845 4617 18846
* 204 4617
* 1 5434
= 5466 37252
refl 37251
law 37254
subst 37253 204 1952 18495 37255
= 1 5466
spec 3673 4617 18867
subst 37257 37251 37228 37258 37255
subst 37229 37251 37249 37256 37259
subst 37229 37249 37231 37250 37260
subst 37229 37231 37051 37248 37261
* 173 28342
* 173 37263
= 5480 212
= 5479 1
* 173 2982
* 1 37267
= 5486 59
= 5485 1
* 1952 169
spec 18845 169 18846
* 204 169
= 5493 6416
refl 37273
law 37275
subst 37274 204 1952 18495 37276
= 1 5493
spec 3673 169 18867
subst 37278 37273 37267 37279 37276
subst 37270 37273 37271 37277 37280
subst 37270 37271 4617 37272 37281
refl 37268
law 37283
subst 37269 37267 4617 37282 37284
* 1952 2982
spec 18845 2982 18846
* 204 2982
= 5509 28482
refl 37288
law 37290
subst 37289 204 1952 18495 37291
= 1 5509
spec 3673 2982 18867
subst 37293 37288 37263 37294 37291
subst 37266 37288 37286 37292 37295
subst 37266 37286 37268 37287 37296
subst 37266 37268 37227 37285 37297
refl 37264
law 37299
subst 37265 37263 37227 37298 37300
spec 17001 28342 17002
subst 37226 37264 37228 37301 37302
subst 37226 37228 37051 37262 37303
refl 37216
law 37305
subst 37225 37215 37051 37304 37306
subst 37218 37219 37186 37224 37307
* 250 28503
+ 5431 16999
= 37309 37310
spec 36224 28342 36225
spec 37311 238 37312
subst 37214 37216 37186 37308 37313
refl 37211
law 37315
subst 37213 37206 37186 37314 37316
+ 1 37208
= 37209 37318
refl 37207
law 37320
subst 37319 28382 28348 28684 37321
subst 37210 37211 37187 37317 37322
spec 36240 28343 36241
subst 37185 37207 37187 37323 37324
subst 37185 37187 37083 37205 37325
* 36077 28174
* 36079 28142
= 37328 36238
refl 37327
law 37330
subst 37329 28174 28343 28752 37331
= 37075 28756
refl 37065
law 37334
subst 37333 35827 36077 36268 37335
subst 37182 37327 37183 37332 37336
subst 37182 37183 37083 37326 37337
refl 37067
law 37339
subst 37181 37065 37083 37338 37340
subst 37162 37166 37163 37179 37341
subst 37162 37163 37083 37165 37342
refl 37159
law 37344
subst 37161 37067 37083 37343 37345
+ 1 37077
= 37078 37347
= 37074 1
+ 37081 0
add0 37081
law 37351
+ 37081 37063
+ 37086 37073
= 37354 37147
= 37073 1
+ 0 37062
+ 0 37072
= 37358 2
= 37072 1
= 37072 795
refl 37062
law 37362
subst 37361 18261 0 18540 37363
subst 37360 3098 0 26466 37364
refl 37357
law 37366
subst 37359 37062 0 37365 37367
+ 1 37072
= 37073 37369
refl 37063
law 37371
subst 37370 19251 0 19284 37372
subst 37356 37357 1597 37368 37373
subst 37356 1597 0 1599 37374
refl 37353
law 37376
subst 37355 37063 0 37375 37377
+ 1 37073
= 37074 37379
= 37071 1
+ 37052 37060
+ 37085 37070
= 37383 37106
= 37070 1
* 11575 1807
* 17822 1819
= 37387 1
* 1 36888
* 5 36890
= 37390 59
refl 37389
law 37392
subst 37391 36888 35930 36935 37393
spec 29383 1807 29384
subst 37388 37389 37052 37394 37395
* 11575 37057
* 17822 37039
= 37398 29381
= 37039 1
+ 1807 28161
+ 1819 28133
= 37402 1891
refl 37401
law 37404
subst 37403 28161 0 28881 37405
= 37039 28885
refl 37057
law 37408
subst 37407 16612 1807 17579 37409
subst 37400 37401 17557 37406 37410
subst 37400 17557 1807 17559 37411
refl 37397
law 37413
subst 37399 37057 1807 37412 37414
* 1 37039
= 37070 37416
= 37037 1
= 37037 28951
refl 37058
law 37420
subst 37419 16609 0 17598 37421
subst 37418 31075 28904 31080 37422
subst 37418 28904 11575 28905 37423
refl 37060
law 37425
subst 37417 37058 11575 37424 37426
subst 37385 37397 37386 37415 37427
subst 37385 37386 37052 37396 37428
refl 37382
law 37430
subst 37384 37060 37052 37429 37431
+ 1 37070
= 37071 37433
= 37069 1
* 1807 11575
* 1819 17822
= 37437 1
* 1 35929
* 128 37439
* 5 35965
* 147 37441
= 37442 1
* 2442 35929
spec 6837 35929 6838
* 293 35929
* 187 35965
= 37447 36805
refl 37446
law 37449
subst 37448 293 2442 2739 37450
= 1 37447
spec 6849 35929 6850
subst 37452 37446 37440 37453 37450
subst 37443 37446 37444 37451 37454
subst 37443 37444 37052 37445 37455
* 173 11575
* 128 37457
* 172 17822
* 147 37459
= 37460 184
= 37459 1
* 1 36821
* 5 36823
= 37464 59
refl 37463
law 37466
subst 37465 36821 35929 36839 37467
* 1952 2081
spec 18845 2081 18846
* 204 2081
* 203 2098
= 37472 19122
refl 37471
law 37474
subst 37473 204 1952 18495 37475
= 1 37472
spec 3673 2081 18867
subst 37477 37471 37457 37478 37475
subst 37462 37471 37469 37476 37479
subst 37462 37469 37463 37470 37480
subst 37462 37463 37439 37468 37481
refl 37458
law 37483
subst 37461 37457 37439 37482 37484
spec 16932 11575 16933
subst 37438 37458 37440 37485 37486
subst 37438 37440 37052 37456 37487
* 1807 37058
* 1819 37037
= 37490 10021
refl 37489
law 37492
subst 37491 37058 11575 37424 37493
* 1 37037
= 37069 37495
refl 37059
law 37497
subst 37496 37057 1807 37412 37498
subst 37435 37489 37436 37494 37499
subst 37435 37436 37052 37488 37500
refl 37061
law 37502
subst 37434 37059 37052 37501 37503
subst 37381 37382 37081 37432 37504
refl 37064
law 37506
subst 37380 37061 37081 37505 37507
subst 37349 37353 37350 37378 37508
subst 37349 37350 37081 37352 37509
refl 37068
law 37511
subst 37348 37064 37081 37510 37512
subst 37080 37159 37084 37346 37513
subst 37080 37084 37056 37158 37514
subst 37079 37068 37056 37515 37512
+ 37056 0
add0 37056
law 37518
* 35825 28174
* 35827 28178
+ 37520 37521
+ 37056 37522
+ 37085 37094
+ 3406 37524
+ 28201 37525
+ 37526 37047
+ 37526 1
= 37527 37528
= 37047 1
+ 0 37521
+ 0 37046
= 37532 2
= 37046 1
* 36077 28178
* 36079 28146
= 37536 36238
refl 37535
law 37538
subst 37537 28178 0 28325 37539
= 37046 28329
refl 37521
law 37542
subst 37541 35827 36077 36268 37543
subst 37534 37535 36510 37540 37544
subst 37534 36510 0 36512 37545
refl 37531
law 37547
subst 37533 37521 0 37546 37548
+ 1 37046
= 37047 37550
= 37045 1
= 37045 28756
refl 37520
law 37554
subst 37553 35825 0 36065 37555
subst 37552 29038 29036 29043 37556
subst 37552 29036 0 29037 37557
refl 37522
law 37559
subst 37551 37520 0 37558 37560
subst 37530 37531 1597 37549 37561
subst 37530 1597 0 1599 37562
refl 37523
law 37564
subst 37529 37522 0 37563 37565
+ 1 37047
= 37048 37567
* 37058 37058
* 37057 37057
+ 37569 37570
* 169 18257
+ 37572 18262
+ 37571 37573
= 37044 1
+ 28152 8627
+ 37052 26308
+ 37052 37577
+ 37051 37578
+ 37576 37579
+ 28201 16768
+ 37085 26364
+ 37085 37582
+ 3406 37583
+ 37581 37584
= 37585 1
+ 8627 37579
+ 28152 37587
+ 16768 37584
+ 28201 37589
= 37590 28220
= 37589 1
+ 8627 37578
+ 37051 37593
+ 16768 37583
+ 3406 37595
= 37596 37104
= 37595 1
+ 8627 37577
+ 37052 37599
+ 16768 37582
+ 37085 37601
= 37602 37106
= 37601 1
+ 37052 36583
+ 37085 36585
= 37606 37106
refl 37605
law 37608
subst 37607 36583 35932 36588 37609
+ 16768 37106
+ 37085 16873
= 37611 37612
spec 17772 37052 17773
spec 37613 26308 37614
subst 37604 37605 37053 37610 37615
refl 37600
law 37617
subst 37603 37599 37053 37616 37618
spec 37613 37577 37614
subst 37598 37600 37054 37619 37620
refl 37594
law 37622
subst 37597 37593 37054 37621 37623
+ 16768 37104
+ 3406 16873
= 37625 37626
spec 17772 37051 17773
spec 37627 37578 37628
subst 37592 37594 37055 37624 37629
refl 37588
law 37631
subst 37591 37587 37055 37630 37632
+ 37581 1
+ 28201 16873
= 37634 37635
spec 28377 8627 28378
spec 37636 37579 37637
subst 37586 37588 37056 37633 37638
+ 37576 37573
+ 37581 37043
= 37641 37634
= 37043 1
+ 37579 0
add0 37579
law 37645
+ 37579 18262
+ 37584 18273
+ 37584 1
= 37648 37649
refl 37647
law 37651
subst 37650 18262 0 18544 37652
= 37043 18548
= 37042 1
* 169 18555
* 168 18560
= 37657 1
* 169 18551
* 169 18554
+ 37659 37660
* 168 18559
+ 4485 37662
= 37663 1
+ 37051 37660
+ 3406 37662
= 37666 37104
= 37662 1
* 169 18552
* 169 18553
+ 37669 37670
* 168 18557
* 168 18558
+ 37672 37673
= 37674 1
+ 37052 37670
+ 37085 37673
= 37677 37106
= 37673 1
+ 37669 27719
+ 37672 27721
= 37681 1
+ 37052 27719
+ 37085 27721
= 37684 37106
refl 37683
law 37686
subst 37685 27719 26308 27770 37687
= 37681 27774
= 37672 1
* 1 36307
* 5 36309
= 37692 59
refl 37691
law 37694
subst 37693 36307 35930 36356 37695
* 2982 17097
spec 28632 17097 28633
* 734 17097
* 791 17105
= 37700 18067
refl 37699
law 37702
subst 37701 734 2982 28637 37703
= 1 37700
spec 4120 17097 28642
subst 37705 37699 37669 37706 37703
subst 37690 37699 37697 37704 37707
subst 37690 37697 37691 37698 37708
subst 37690 37691 37052 37696 37709
refl 37680
law 37711
subst 37689 37669 37052 37710 37712
subst 37682 37683 37577 37688 37713
* 168 18620
+ 37672 795
= 37715 37716
spec 27853 18552 27854
spec 37717 4469 37718
subst 37679 37680 37577 37714 37719
refl 37676
law 37721
subst 37678 37670 37577 37720 37722
+ 1 37673
= 37674 37724
refl 37671
law 37726
subst 37725 37669 37052 37710 37727
subst 37675 37676 37578 37723 37728
spec 37717 18553 37718
subst 37668 37671 37578 37729 37730
refl 37665
law 37732
subst 37667 37660 37578 37731 37733
+ 1 37662
= 37663 37735
= 4485 1
* 169 4537
* 1 37738
= 4680 59
= 4679 1
* 1 36665
= 4686 59
refl 37742
law 37744
subst 37743 36665 35926 36695 37745
* 2982 251
spec 28632 251 28633
* 734 251
= 4724 6997
refl 37749
law 37751
subst 37750 734 2982 28637 37752
= 1 4724
spec 4120 251 28642
subst 37754 37749 37738 37755 37752
subst 37741 37749 37747 37753 37756
subst 37741 37747 37742 37748 37757
subst 37741 37742 37050 37746 37758
refl 37739
law 37760
subst 37740 37738 37050 37759 37761
* 2982 4537
spec 28632 4537 28633
* 734 4537
= 4742 18677
refl 37765
law 37767
subst 37766 734 2982 28637 37768
= 1 4742
spec 4120 4537 28642
subst 37770 37765 37659 37771 37768
subst 37737 37765 37763 37769 37772
subst 37737 37763 37739 37764 37773
subst 37737 37739 37051 37762 37774
refl 37661
law 37776
subst 37736 37659 37051 37775 37777
subst 37664 37665 37579 37734 37778
* 168 18692
+ 4485 795
= 37780 37781
spec 27853 18551 27854
spec 37782 18554 37783
subst 37658 37661 37579 37779 37784
= 37042 795
refl 37572
law 37787
subst 37786 18257 18555 18925 37788
subst 37655 37656 37579 37785 37789
refl 37573
law 37791
subst 37654 37572 37579 37790 37792
subst 37643 37647 37644 37653 37793
subst 37643 37644 37579 37646 37794
refl 37640
law 37796
subst 37642 37573 37579 37795 37797
+ 1 37043
= 37044 37799
= 37041 1
+ 28152 37570
+ 28201 37040
= 37803 28220
= 37040 1
* 1807 37057
* 1819 37039
= 37807 10021
refl 37806
law 37809
subst 37808 37057 1807 37412 37810
= 37040 37416
refl 37570
law 37813
subst 37812 37057 1807 37412 37814
subst 37805 37806 8713 37811 37815
subst 37805 8713 8627 18128 37816
refl 37802
law 37818
subst 37804 37570 8627 37817 37819
+ 1 37040
= 37041 37821
= 37038 1
* 11575 37058
* 17822 37037
= 37825 29381
refl 37824
law 37827
subst 37826 37058 11575 37424 37828
= 37038 37495
refl 37569
law 37831
subst 37830 37058 11575 37424 37832
subst 37823 37824 29364 37829 37833
subst 37823 29364 28152 29435 37834
refl 37571
law 37836
subst 37822 37569 28152 37835 37837
subst 37801 37802 37576 37820 37838
refl 37574
law 37840
subst 37800 37571 37576 37839 37841
subst 37575 37640 37580 37798 37842
subst 37575 37580 37056 37639 37843
+ 37574 37522
refl 37845
law 37846
subst 37568 37574 37056 37844 37847
subst 37049 37523 37517 37566 37848
subst 37049 37517 37056 37519 37849
subst 37049 37056 37068 37516 37850
subst 37036 0 5 6186 37851
mp 35889 349 37852
intro 37853
mp 3254 37013 37854
intro 37855
dne 37856
subst 35866 0 17 3253 37857
intro 37858
mp 3188 37859 7893
mp 35841 349 37860
intro 37861
+ 19505 26185
* 37863 37863
+ 19508 26189
* 37865 37865
+ 37864 37866
* 168 19516
+ 37868 19532
+ 37867 37869
* 35850 29517
* 35852 29519
+ 37871 37872
+ 37870 37873
* 37865 37863
* 37863 37865
+ 37875 37876
* 168 19520
+ 19517 37878
+ 37877 37879
* 35852 29517
* 35850 29519
+ 37881 37882
+ 37880 37883
= 37874 37884
+ 19540 26152
* 37886 37886
+ 19543 26156
* 37888 37888
+ 37887 37889
* 169 19551
+ 37891 19567
+ 37890 37892
* 35825 29542
* 35827 29544
+ 37894 37895
+ 37893 37896
* 37888 37886
* 37886 37888
+ 37898 37899
* 169 19555
+ 19552 37901
+ 37900 37902
* 35827 29542
* 35825 29544
+ 37904 37905
+ 37903 37906
= 37897 37907
+ 19575 26245
* 37909 37909
+ 19578 26249
* 37911 37911
+ 37910 37912
* 168 19586
+ 37914 19602
+ 37913 37915
* 35850 29567
* 35852 29569
+ 37917 37918
+ 37916 37919
* 37911 37909
* 37909 37911
+ 37921 37922
* 168 19590
+ 19587 37924
+ 37923 37925
* 35852 29567
* 35850 29569
+ 37927 37928
+ 37926 37929
= 37920 37930
+ 19575 26276
* 37932 37932
+ 19578 26280
* 37934 37934
+ 37933 37935
* 168 19619
+ 37937 19666
+ 37936 37938
* 35850 29592
* 35852 29594
+ 37940 37941
+ 37939 37942
= 37943 1
* 17 35929
* 5 37945
+ 29602 19635
+ 37946 37947
+ 37946 37948
+ 35928 37949
+ 26299 37950
+ 19543 26315
+ 19540 26318
* 37952 37953
* 37953 37952
+ 37954 37955
* 169 19654
+ 20562 37957
+ 37956 37958
* 35827 29616
* 35825 29618
+ 37960 37961
+ 37959 37962
* 37934 37932
* 37932 37934
+ 37964 37965
* 168 19623
+ 19620 37967
+ 37966 37968
* 35852 29592
* 35850 29594
+ 37970 37971
+ 37969 37972
= 1 37973
= 37973 1
+ 37946 37946
+ 35928 37947
+ 26299 37977
+ 37976 37978
* 128 35965
* 17 37980
+ 37981 37981
+ 29642 3415
+ 35970 37983
+ 26359 37984
+ 37982 37985
= 37986 1
+ 35928 37948
+ 26299 37988
+ 37946 37989
+ 37981 37983
+ 35970 37991
+ 26359 37992
+ 37981 37993
= 37994 1
+ 37946 37988
+ 26299 37996
+ 37981 37992
+ 26359 37998
= 37999 26382
+ 37981 35989
+ 37981 1
+ 35970 38002
= 38001 38003
* 147 35994
* 128 38005
+ 38006 8
+ 38006 1
+ 5 38008
= 38007 38009
all 38010
spec 34 37946 349
spec 38011 35928 38012
spec 38004 37948 38013
refl 37997
law 38015
subst 38000 37996 37950 38014 38016
+ 37981 26382
+ 26359 38002
= 38018 38019
spec 38011 26299 38012
spec 38020 37988 38021
subst 37995 37997 37951 38017 38022
+ 37946 37978
+ 37946 38024
+ 37981 37985
+ 37981 38026
= 38027 38002
= 38026 1
+ 37946 37977
+ 26299 38030
+ 37981 37984
+ 26359 38032
= 38033 26382
spec 38004 37947 38013
refl 38031
law 38036
subst 38034 38030 37988 38035 38037
spec 38020 37977 38021
subst 38029 38031 37989 38038 38039
refl 38025
law 38041
subst 38028 38024 37989 38040 38042
+ 37982 1
+ 37981 38002
= 38044 38045
+ 38006 5
+ 38047 1
= 38048 38007
all 38049
spec 23 37946 349
spec 38050 37946 38051
spec 38046 37978 38052
subst 37987 38025 37990 38043 38053
subst 37987 37990 37951 38023 38054
+ 37976 37962
+ 37982 37972
= 38057 38044
= 37972 1
+ 37978 0
add0 37978
law 38061
+ 37978 37961
+ 37985 37971
+ 37985 1
= 38064 38065
= 37971 1
= 37971 29741
refl 37961
law 38069
subst 38068 35825 0 36065 38070
subst 38067 29728 1348 29740 38071
subst 38067 1348 0 1630 38072
refl 38063
law 38074
subst 38066 37961 0 38073 38075
+ 1 37971
= 37972 38077
= 37970 1
* 36077 29754
* 36079 29756
= 38081 1
+ 35928 19635
+ 29759 38083
+ 35970 3415
+ 29762 38085
= 38086 1
+ 29602 38083
+ 26299 38088
+ 29642 38085
+ 26359 38090
= 38091 26382
+ 29642 35989
+ 35970 29772
= 38093 38094
spec 29781 35928 29782
spec 38095 19635 38096
refl 38089
law 38098
subst 38092 38088 37977 38097 38099
spec 29790 38083 29791
subst 38087 38089 37978 38100 38101
* 251 29754
+ 29794 38103
* 250 29756
+ 29797 38105
= 38106 1
+ 29759 38103
+ 29762 38105
= 38109 29788
= 38105 1
+ 36111 19789
+ 36113 4080
= 38113 1
+ 35928 19789
+ 35970 4080
= 38116 35989
refl 38115
law 38118
subst 38117 19789 19635 19863 38119
+ 1 4080
= 38113 38121
refl 38112
law 38123
subst 38122 36111 35928 36212 38124
subst 38114 38115 38083 38120 38125
spec 36219 239 36226
subst 38111 38112 38083 38126 38127
refl 38108
law 38129
subst 38110 38103 38083 38128 38130
+ 1 38105
= 38106 38132
refl 38104
law 38134
subst 38133 29794 29759 29977 38135
subst 38107 38108 38084 38131 38136
spec 36240 29754 36241
subst 38082 38104 38084 38137 38138
subst 38082 38084 37978 38102 38139
* 36077 29616
* 36079 29592
= 38142 36238
refl 38141
law 38144
subst 38143 29616 29754 30004 38145
= 37970 30008
refl 37960
law 38148
subst 38147 35827 36077 36268 38149
subst 38079 38141 38080 38146 38150
subst 38079 38080 37978 38140 38151
refl 37962
law 38153
subst 38078 37960 37978 38152 38154
subst 38059 38063 38060 38076 38155
subst 38059 38060 37978 38062 38156
refl 38056
law 38158
subst 38058 37962 37978 38157 38159
+ 1 37972
= 37973 38161
= 37969 1
+ 37976 0
add0 37976
law 38165
+ 37976 37958
+ 37982 37968
= 38168 38044
= 37968 1
+ 0 37957
+ 0 37967
= 38172 2
= 37967 1
= 37967 795
refl 37957
law 38176
subst 38175 19654 0 19967 38177
subst 38174 3098 0 26466 38178
refl 38171
law 38180
subst 38173 37957 0 38179 38181
+ 1 37967
= 37968 38183
refl 37958
law 38185
subst 38184 20562 0 20595 38186
subst 38170 38171 1597 38182 38187
subst 38170 1597 0 1599 38188
refl 38167
law 38190
subst 38169 37958 0 38189 38191
+ 1 37968
= 37969 38193
= 37966 1
+ 37946 37955
+ 37981 37965
= 38197 38002
= 37965 1
* 879 13252
* 2070 20728
= 38201 1
* 17 36796
* 128 36798
= 38204 1
* 406 35929
spec 8564 35929 8565
* 69 35929
* 178 35965
= 38209 36805
refl 38208
law 38211
subst 38210 69 406 2771 38212
= 1 38209
spec 8576 35929 8577
subst 38214 38208 38203 38215 38212
subst 38205 38208 38206 38213 38216
subst 38205 38206 37946 38207 38217
* 17 36815
* 128 36817
= 38220 293
refl 38219
law 38222
subst 38221 36815 36796 36856 38223
spec 19801 13252 19802
subst 38202 38219 38203 38224 38225
subst 38202 38203 37946 38218 38226
* 879 37952
* 2070 37934
= 38229 19799
= 37934 1
= 37934 27387
refl 37952
law 38233
subst 38232 19543 0 20337 38234
subst 38231 27338 27336 27386 38235
subst 38231 27336 13252 27337 38236
refl 38228
law 38238
subst 38230 37952 13252 38237 38239
* 1 37934
= 37965 38241
= 37932 1
+ 879 26318
+ 2070 26276
= 38245 2288
refl 38244
law 38247
subst 38246 26318 0 27422 38248
= 37932 27426
refl 37953
law 38251
subst 38250 19540 879 20376 38252
subst 38243 38244 21349 38249 38253
subst 38243 21349 879 21351 38254
refl 37955
law 38256
subst 38242 37953 879 38255 38257
subst 38199 38228 38200 38240 38258
subst 38199 38200 37946 38227 38259
refl 38196
law 38261
subst 38198 37955 37946 38260 38262
+ 1 37965
= 37966 38264
= 37964 1
* 13252 879
* 20728 2070
= 38268 1
* 2081 879
* 5 38270
* 2098 2070
* 17 38272
= 38273 70
= 38272 1
* 145 4875
* 173 5924
= 38277 1
* 1800 1833
spec 8590 1833 8591
* 215 1833
* 194 2095
= 38282 7515
refl 38281
law 38284
subst 38283 215 1800 1955 38285
= 1 38282
spec 8732 1833 8733
subst 38287 38281 38276 38288 38285
subst 38278 38281 38279 38286 38289
subst 38278 38279 37945 38280 38290
* 169 879
* 145 38292
* 173 5942
= 38294 204
= 5942 1
* 17 547
= 5948 293
refl 38297
law 38299
subst 38298 547 1833 36322 38300
* 4338 173
spec 29937 173 29938
* 373 173
= 5956 6824
refl 38304
law 38306
subst 38305 373 4338 29931 38307
= 1 5956
spec 29948 173 29949
subst 38309 38304 38292 38310 38307
subst 38296 38304 38302 38308 38311
subst 38296 38302 38297 38303 38312
subst 38296 38297 4875 38301 38313
refl 38293
law 38315
subst 38295 38292 4875 38314 38316
spec 26870 879 26871
subst 38275 38293 38276 38317 38318
subst 38275 38276 37945 38291 38319
refl 38271
law 38321
subst 38274 38270 37945 38320 38322
spec 27509 879 27510
subst 38269 38271 37946 38323 38324
* 13252 37953
* 20728 37932
= 38327 27507
refl 38326
law 38329
subst 38328 37953 879 38255 38330
* 1 37932
= 37964 38332
refl 37954
law 38334
subst 38333 37952 13252 38237 38335
subst 38266 38326 38267 38331 38336
subst 38266 38267 37946 38325 38337
refl 37956
law 38339
subst 38265 37954 37946 38338 38340
subst 38195 38196 37976 38263 38341
refl 37959
law 38343
subst 38194 37956 37976 38342 38344
subst 38163 38167 38164 38192 38345
subst 38163 38164 37976 38166 38346
refl 37963
law 38348
subst 38162 37959 37976 38347 38349
subst 37975 38056 37979 38160 38350
subst 37975 37979 37951 38055 38351
subst 37974 37963 37951 38352 38349
+ 37951 0
add0 37951
law 38355
* 35825 29616
* 35827 29618
+ 38357 38358
+ 37951 38359
+ 37981 37991
+ 35970 38361
+ 26359 38362
+ 38363 37942
+ 38363 1
= 38364 38365
= 37942 1
+ 0 38358
+ 0 37941
= 38369 2
= 37941 1
* 36077 29618
* 36079 29594
= 38373 36238
refl 38372
law 38375
subst 38374 29618 0 29737 38376
= 37941 29741
refl 38358
law 38379
subst 38378 35827 36077 36268 38380
subst 38371 38372 36510 38377 38381
subst 38371 36510 0 36512 38382
refl 38368
law 38384
subst 38370 38358 0 38383 38385
+ 1 37941
= 37942 38387
= 37940 1
= 37940 30008
refl 38357
law 38391
subst 38390 35825 0 36065 38392
subst 38389 30253 30251 30258 38393
subst 38389 30251 0 30252 38394
refl 38359
law 38396
subst 38388 38357 0 38395 38397
subst 38367 38368 1597 38386 38398
subst 38367 1597 0 1599 38399
refl 38360
law 38401
subst 38366 38359 0 38400 38402
+ 1 37942
= 37943 38404
* 37953 37953
* 37952 37952
+ 38406 38407
* 169 19650
+ 38409 19655
+ 38408 38410
= 37939 1
+ 26299 19635
+ 37946 29602
+ 37946 38414
+ 35928 38415
+ 38413 38416
+ 26359 3415
+ 37981 29642
+ 37981 38419
+ 35970 38420
+ 38418 38421
= 38422 1
+ 19635 38416
+ 26299 38424
+ 3415 38421
+ 26359 38426
= 38427 26382
= 38426 1
+ 19635 38415
+ 35928 38430
+ 3415 38420
+ 35970 38432
= 38433 35989
= 38432 1
+ 19635 38414
+ 37946 38436
+ 3415 38419
+ 37981 38438
= 38439 38002
= 38438 1
+ 19635 29602
+ 37946 38442
+ 3415 29642
+ 37981 38444
= 38445 38002
spec 19770 29602 19771
refl 38443
law 38448
subst 38446 38442 37947 38447 38449
+ 3415 38002
+ 37981 19768
= 38451 38452
spec 20478 37946 20479
spec 38453 29602 38454
subst 38441 38443 37948 38450 38455
refl 38437
law 38457
subst 38440 38436 37948 38456 38458
spec 38453 38414 38454
subst 38435 38437 37949 38459 38460
refl 38431
law 38462
subst 38434 38430 37949 38461 38463
+ 3415 35989
+ 35970 19768
= 38465 38466
spec 20478 35928 20479
spec 38467 38415 38468
subst 38429 38431 37950 38464 38469
refl 38425
law 38471
subst 38428 38424 37950 38470 38472
+ 38418 1
+ 26359 19768
= 38474 38475
spec 26590 19635 26591
spec 38476 38416 38477
subst 38423 38425 37951 38473 38478
+ 38413 38410
+ 38418 37938
= 38481 38474
= 37938 1
+ 38416 0
add0 38416
law 38485
+ 38416 19655
+ 38421 19666
+ 38421 1
= 38488 38489
refl 38487
law 38491
subst 38490 19655 0 19971 38492
= 37938 19975
= 37937 1
* 169 19982
* 168 19988
= 38497 1
* 169 19981
+ 36646 38499
* 168 19987
+ 36648 38501
= 38502 1
+ 35928 38499
+ 35970 38501
= 38505 35989
= 38501 1
* 169 19979
* 169 19980
+ 38508 38509
* 168 19985
* 168 19986
+ 38511 38512
= 38513 1
+ 37946 38509
+ 37981 38512
= 38516 38002
= 38512 1
+ 38508 30374
+ 38511 30376
= 38520 1
+ 37946 30374
+ 37981 30376
= 38523 38002
refl 38522
law 38525
subst 38524 30374 29602 30425 38526
= 38520 30429
= 38511 1
* 169 19978
* 5 38530
* 168 19984
* 17 38532
= 38533 70
= 38532 1
* 17 36313
* 128 36315
= 38537 293
refl 38536
law 38539
subst 38538 36313 35929 36339 38540
* 4338 397
spec 29937 397 29938
* 373 397
* 464 227
= 38545 17123
refl 38544
law 38547
subst 38546 373 4338 29931 38548
= 1 38545
spec 29948 397 29949
subst 38550 38544 38530 38551 38548
subst 38535 38544 38542 38549 38552
subst 38535 38542 38536 38543 38553
subst 38535 38536 37945 38541 38554
refl 38531
law 38556
subst 38534 38530 37945 38555 38557
* 6826 19978
spec 26994 19978 26995
* 379 19978
* 470 19984
= 38562 20055
refl 38561
law 38564
subst 38563 379 6826 26999 38565
= 1 38562
spec 27006 19978 27007
subst 38567 38561 38508 38568 38565
subst 38529 38561 38559 38566 38569
subst 38529 38559 38531 38560 38570
subst 38529 38531 37946 38558 38571
refl 38519
law 38573
subst 38528 38508 37946 38572 38574
subst 38521 38522 38414 38527 38575
* 168 20070
+ 38511 795
= 38577 38578
spec 27853 19979 27854
spec 38579 8623 38580
subst 38518 38519 38414 38576 38581
refl 38515
law 38583
subst 38517 38509 38414 38582 38584
+ 1 38512
= 38513 38586
refl 38510
law 38588
subst 38587 38508 37946 38572 38589
subst 38514 38515 38415 38585 38590
spec 38579 19980 38580
subst 38507 38510 38415 38591 38592
refl 38504
law 38594
subst 38506 38499 38415 38593 38595
+ 1 38501
= 38502 38597
refl 38500
law 38599
subst 38598 36646 35928 36729 38600
subst 38503 38504 38416 38596 38601
spec 36736 19981 36737
subst 38498 38500 38416 38602 38603
= 37937 795
refl 38409
law 38606
subst 38605 19650 19982 20300 38607
subst 38495 38496 38416 38604 38608
refl 38410
law 38610
subst 38494 38409 38416 38609 38611
subst 38483 38487 38484 38493 38612
subst 38483 38484 38416 38486 38613
refl 38480
law 38615
subst 38482 38410 38416 38614 38616
+ 1 37938
= 37939 38618
= 37936 1
+ 19635 26299
spec 19770 26299 19771
+ 19635 38407
+ 3415 37935
= 38624 19768
= 37935 1
* 13252 37952
* 20728 37934
= 38628 27507
refl 38627
law 38630
subst 38629 37952 13252 38237 38631
= 37935 38241
refl 38407
law 38634
subst 38633 37952 13252 38237 38635
subst 38626 38627 27981 38632 38636
subst 38626 27981 26299 28042 38637
refl 38623
law 38639
subst 38625 38407 26299 38638 38640
+ 1 37935
= 37936 38642
= 37933 1
* 879 37953
* 2070 37932
= 38646 19799
refl 38645
law 38648
subst 38647 37953 879 38255 38649
= 37933 38332
refl 38406
law 38652
subst 38651 37953 879 38255 38653
subst 38644 38645 19822 38650 38654
subst 38644 19822 19635 20659 38655
refl 38408
law 38657
subst 38643 38406 19635 38656 38658
subst 38620 38623 38621 38641 38659
subst 38620 38621 38413 38622 38660
refl 38411
law 38662
subst 38619 38408 38413 38661 38663
subst 38412 38480 38417 38617 38664
subst 38412 38417 37951 38479 38665
+ 38411 38359
refl 38667
law 38668
subst 38405 38411 37951 38666 38669
subst 37944 38360 38354 38403 38670
subst 37944 38354 37951 38356 38671
subst 37944 37951 37963 38353 38672
subst 37931 0 1 3356 38673
intro 38674
mp 107 38675 6126
mp 37908 349 38676
intro 38677
+ 19575 28096
* 38679 38679
+ 19578 28100
* 38681 38681
+ 38680 38682
* 168 20847
+ 38684 20863
+ 38683 38685
* 35850 30702
* 35852 30704
+ 38687 38688
+ 38686 38689
* 38681 38679
* 38679 38681
+ 38691 38692
* 168 20851
+ 20848 38694
+ 38693 38695
* 35852 30702
* 35850 30704
+ 38697 38698
+ 38696 38699
= 38690 38700
+ 19575 28129
* 38702 38702
+ 19578 28133
* 38704 38704
+ 38703 38705
* 168 20880
+ 38707 20923
+ 38706 38708
* 35850 30727
* 35852 30729
+ 38710 38711
+ 38709 38712
= 38713 1
* 1 37945
+ 38715 37947
+ 38715 38716
+ 37051 38717
+ 28152 38718
+ 19543 28161
+ 19540 28164
* 38720 38721
* 38721 38720
+ 38722 38723
* 169 20911
+ 21538 38725
+ 38724 38726
* 35827 30747
* 35825 30749
+ 38728 38729
+ 38727 38730
* 38704 38702
* 38702 38704
+ 38732 38733
* 168 20884
+ 20881 38735
+ 38734 38736
* 35852 30727
* 35850 30729
+ 38738 38739
+ 38737 38740
= 1 38741
= 38741 1
+ 38715 38715
+ 37051 37947
+ 28152 38745
+ 38744 38746
* 5 37980
+ 38748 38748
+ 3406 37983
+ 28201 38750
+ 38749 38751
= 38752 1
+ 37051 38716
+ 28152 38754
+ 38715 38755
+ 38748 37983
+ 3406 38757
+ 28201 38758
+ 38748 38759
= 38760 1
+ 38715 38754
+ 28152 38762
+ 38748 38758
+ 28201 38764
= 38765 28220
+ 38748 37104
+ 38748 1
+ 3406 38768
= 38767 38769
* 17 38005
+ 38771 8
+ 38771 1
+ 5 38773
= 38772 38774
all 38775
spec 34 38715 349
spec 38776 37051 38777
spec 38770 38716 38778
refl 38763
law 38780
subst 38766 38762 38718 38779 38781
+ 38748 28220
+ 28201 38768
= 38783 38784
spec 38776 28152 38777
spec 38785 38754 38786
subst 38761 38763 38719 38782 38787
+ 38715 38746
+ 38715 38789
+ 38748 38751
+ 38748 38791
= 38792 38768
= 38791 1
+ 38715 38745
+ 28152 38795
+ 38748 38750
+ 28201 38797
= 38798 28220
spec 38770 37947 38778
refl 38796
law 38801
subst 38799 38795 38754 38800 38802
spec 38785 38745 38786
subst 38794 38796 38755 38803 38804
refl 38790
law 38806
subst 38793 38789 38755 38805 38807
+ 38749 1
+ 38748 38768
= 38809 38810
+ 38771 5
+ 38812 1
= 38813 38772
all 38814
spec 23 38715 349
spec 38815 38715 38816
spec 38811 38746 38817
subst 38753 38790 38756 38808 38818
subst 38753 38756 38719 38788 38819
+ 38744 38730
+ 38749 38740
= 38822 38809
= 38740 1
+ 38746 0
add0 38746
law 38826
+ 38746 38729
+ 38751 38739
+ 38751 1
= 38829 38830
= 38739 1
= 38739 30867
refl 38729
law 38834
subst 38833 35825 0 36065 38835
subst 38832 30854 1348 30866 38836
subst 38832 1348 0 1630 38837
refl 38828
law 38839
subst 38831 38729 0 38838 38840
+ 1 38739
= 38740 38842
= 38738 1
* 36077 30880
* 36079 30882
= 38846 1
+ 37051 19635
+ 30885 38848
+ 3406 3415
+ 30888 38850
= 38851 1
+ 29602 38848
+ 28152 38853
+ 29642 38850
+ 28201 38855
= 38856 28220
+ 29642 37104
+ 3406 29772
= 38858 38859
spec 29781 37051 29782
spec 38860 19635 38861
refl 38854
law 38863
subst 38857 38853 38745 38862 38864
spec 30907 38848 30908
subst 38852 38854 38746 38865 38866
* 251 30880
+ 30911 38868
* 250 30882
+ 30914 38870
= 38871 1
+ 30885 38868
+ 30888 38870
= 38874 30905
= 38870 1
+ 37215 19789
+ 5431 4080
= 38878 1
+ 37051 19789
+ 3406 4080
= 38881 37104
refl 38880
law 38883
subst 38882 19789 19635 19863 38884
= 38878 38121
refl 38877
law 38887
subst 38886 37215 37051 37304 38888
subst 38879 38880 38848 38885 38889
spec 37311 239 37312
subst 38876 38877 38848 38890 38891
refl 38873
law 38893
subst 38875 38868 38848 38892 38894
+ 1 38870
= 38871 38896
refl 38869
law 38898
subst 38897 30911 30885 30959 38899
subst 38872 38873 38849 38895 38900
spec 36240 30880 36241
subst 38847 38869 38849 38901 38902
subst 38847 38849 38746 38867 38903
* 36077 30747
* 36079 30727
= 38906 36238
refl 38905
law 38908
subst 38907 30747 30880 30984 38909
= 38738 30988
refl 38728
law 38912
subst 38911 35827 36077 36268 38913
subst 38844 38905 38845 38910 38914
subst 38844 38845 38746 38904 38915
refl 38730
law 38917
subst 38843 38728 38746 38916 38918
subst 38824 38828 38825 38841 38919
subst 38824 38825 38746 38827 38920
refl 38821
law 38922
subst 38823 38730 38746 38921 38923
+ 1 38740
= 38741 38925
= 38737 1
+ 0 38744
spec 3 38744 349
+ 0 38726
+ 0 38736
= 38931 2
= 38736 1
+ 0 38725
+ 0 38735
= 38935 2
= 38735 1
* 169 21106
* 168 21586
= 38939 1
* 169 21105
+ 38941 38941
* 168 21112
+ 38943 38943
= 38944 1
+ 38715 38941
+ 38748 38943
= 38947 38768
= 38943 1
* 1 38530
* 5 38532
= 38951 59
refl 38950
law 38953
subst 38952 38530 37945 38555 38954
* 2982 19978
spec 28632 19978 28633
* 734 19978
* 791 19984
= 38959 20055
refl 38958
law 38961
subst 38960 734 2982 28637 38962
= 1 38959
spec 4120 19978 28642
subst 38964 38958 38941 38965 38962
subst 38949 38958 38956 38963 38966
subst 38949 38956 38950 38957 38967
subst 38949 38950 38715 38955 38968
refl 38946
law 38970
subst 38948 38941 38715 38969 38971
+ 1 38943
= 38944 38973
refl 38942
law 38975
subst 38974 38941 38715 38969 38976
subst 38945 38946 38744 38972 38977
* 168 21114
+ 38943 795
= 38979 38980
spec 27853 21105 27854
spec 38981 21105 38982
subst 38940 38942 38744 38978 38983
= 38735 795
refl 38725
law 38986
subst 38985 20911 21106 21214 38987
subst 38937 38938 38744 38984 38988
refl 38934
law 38990
subst 38936 38725 38744 38989 38991
+ 1 38735
= 38736 38993
refl 38726
law 38995
subst 38994 21538 0 21650 38996
subst 38933 38934 38928 38992 38997
subst 38933 38928 38744 38929 38998
refl 38930
law 39000
subst 38932 38726 38744 38999 39001
+ 1 38736
= 38737 39003
= 38734 1
+ 0 38723
+ 0 38733
= 39007 2
= 38733 1
+ 11575 879
* 39010 0
mul0 39010
law 39012
* 39010 38720
+ 17822 2070
* 39015 38704
* 39015 1
= 39016 39017
= 38704 1
= 38704 28885
refl 38720
law 39021
subst 39020 19543 0 20337 39022
subst 39019 28866 1597 28884 39023
subst 39019 1597 0 1599 39024
refl 39014
law 39026
subst 39018 38720 0 39025 39027
* 1 38704
= 38733 39029
= 38702 1
+ 879 11575
spec 20351 11575 20352
+ 879 28164
+ 2070 28129
= 39035 2288
refl 39034
law 39037
subst 39036 28164 11575 28947 39038
= 38702 28951
refl 38721
law 39041
subst 39040 19540 879 20376 39042
subst 39031 39034 39032 39039 39043
subst 39031 39032 39010 39033 39044
refl 38723
law 39046
subst 39030 38721 39010 39045 39047
subst 39009 39014 39011 39028 39048
subst 39009 39011 0 39013 39049
refl 39006
law 39051
subst 39008 38723 0 39050 39052
+ 1 38733
= 38734 39054
= 38732 1
* 0 39010
spec 49 39010 349
* 0 38721
* 0 38702
= 39060 48
refl 39059
law 39062
subst 39061 38721 39010 39045 39063
* 1 38702
= 38732 39065
refl 38722
law 39067
subst 39066 38720 0 39025 39068
subst 39056 39059 39057 39064 39069
subst 39056 39057 0 39058 39070
refl 38724
law 39072
subst 39055 38722 0 39071 39073
subst 39005 39006 1597 39053 39074
subst 39005 1597 0 1599 39075
refl 38727
law 39077
subst 39004 38724 0 39076 39078
subst 38927 38930 38928 39002 39079
subst 38927 38928 38744 38929 39080
refl 38731
law 39082
subst 38926 38727 38744 39081 39083
subst 38743 38821 38747 38924 39084
subst 38743 38747 38719 38820 39085
subst 38742 38731 38719 39086 39083
+ 38719 0
add0 38719
law 39089
* 35825 30747
* 35827 30749
+ 39091 39092
+ 38719 39093
+ 38748 38757
+ 3406 39095
+ 28201 39096
+ 39097 38712
+ 39097 1
= 39098 39099
= 38712 1
+ 0 39092
+ 0 38711
= 39103 2
= 38711 1
* 36077 30749
* 36079 30729
= 39107 36238
refl 39106
law 39109
subst 39108 30749 0 30863 39110
= 38711 30867
refl 39092
law 39113
subst 39112 35827 36077 36268 39114
subst 39105 39106 36510 39111 39115
subst 39105 36510 0 36512 39116
refl 39102
law 39118
subst 39104 39092 0 39117 39119
+ 1 38711
= 38712 39121
= 38710 1
= 38710 30988
refl 39091
law 39125
subst 39124 35825 0 36065 39126
subst 39123 31192 31190 31197 39127
subst 39123 31190 0 31191 39128
refl 39093
law 39130
subst 39122 39091 0 39129 39131
subst 39101 39102 1597 39120 39132
subst 39101 1597 0 1599 39133
refl 39094
law 39135
subst 39100 39093 0 39134 39136
+ 1 38712
= 38713 39138
* 38721 38721
* 38720 38720
+ 39140 39141
* 169 20907
+ 39143 20912
+ 39142 39144
= 38709 1
+ 38715 19635
+ 38715 39147
+ 28152 39148
+ 37051 29602
+ 39149 39150
+ 38748 3415
+ 38748 39152
+ 28201 39153
+ 3406 29642
+ 39154 39155
= 39156 1
+ 39148 39150
+ 28152 39158
+ 39153 39155
+ 28201 39160
= 39161 28220
= 39160 1
+ 39147 39150
+ 38715 39164
+ 39152 39155
+ 38748 39166
= 39167 38768
= 39166 1
+ 19635 39150
+ 38715 39170
+ 3415 39155
+ 38748 39172
= 39173 38768
= 39172 1
+ 37051 38442
+ 3406 38444
= 39177 37104
refl 39176
law 39179
subst 39178 38442 37947 38447 39180
+ 3415 37104
+ 3406 19768
= 39182 39183
spec 20478 37051 20479
spec 39184 29602 39185
subst 39175 39176 38745 39181 39186
refl 39171
law 39188
subst 39174 39170 38745 39187 39189
+ 39152 1
+ 38748 19768
= 39191 39192
spec 38815 19635 38816
spec 39193 39150 39194
subst 39169 39171 38795 39190 39195
subst 39169 38795 38754 38800 39196
refl 39165
law 39198
subst 39168 39164 38754 39197 39199
+ 39153 1
+ 38748 39191
= 39201 39202
spec 38815 39147 38816
spec 39203 39150 39204
subst 39163 39165 38762 39200 39205
subst 39163 38762 38718 38779 39206
refl 39159
law 39208
subst 39162 39158 38718 39207 39209
+ 39154 1
+ 28201 39201
= 39211 39212
spec 28377 39148 28378
spec 39213 39150 39214
subst 39157 39159 38719 39210 39215
+ 39149 39144
+ 39154 38708
= 39218 39211
= 38708 1
+ 39150 0
add0 39150
law 39222
+ 39150 20912
+ 39155 20923
+ 39155 1
= 39225 39226
refl 39224
law 39228
subst 39227 20912 0 21218 39229
= 38708 21222
= 38707 1
* 169 21225
* 168 21227
= 39234 1
+ 37659 30374
+ 4485 30376
= 39237 1
+ 37051 30374
+ 3406 30376
= 39240 37104
refl 39239
law 39242
subst 39241 30374 29602 30425 39243
= 39237 30429
refl 39236
law 39246
subst 39245 37659 37051 37775 39247
subst 39238 39239 39150 39244 39248
spec 37782 8623 37783
subst 39235 39236 39150 39249 39250
= 38707 795
refl 39143
law 39253
subst 39252 20907 21225 21285 39254
subst 39232 39233 39150 39251 39255
refl 39144
law 39257
subst 39231 39143 39150 39256 39258
subst 39220 39224 39221 39230 39259
subst 39220 39221 39150 39223 39260
refl 39217
law 39262
subst 39219 39144 39150 39261 39263
+ 1 38708
= 38709 39265
= 38706 1
+ 39149 0
add0 39149
law 39269
+ 39149 39141
+ 39154 38705
= 39272 39211
= 38705 1
* 0 38720
* 0 38704
= 39276 48
refl 39275
law 39278
subst 39277 38720 0 39025 39279
= 38705 39029
refl 39141
law 39282
subst 39281 38720 0 39025 39283
subst 39274 39275 1348 39280 39284
subst 39274 1348 0 1630 39285
refl 39271
law 39287
subst 39273 39141 0 39286 39288
+ 1 38705
= 38706 39290
= 38703 1
* 39010 39010
* 39015 39015
= 39294 1
+ 28152 38715
+ 39296 39147
+ 28201 38748
+ 39298 1
= 39299 38784
spec 28377 38715 28378
spec 39300 39147 39301
* 11575 39010
* 879 39010
+ 39303 39304
* 17822 39015
* 2070 39015
+ 39306 39307
= 39308 1
+ 39296 39304
+ 39298 39307
= 39311 39299
= 39307 1
* 879 11575
+ 39314 19822
* 2070 17822
+ 39316 4131
= 39317 1
+ 38715 19822
+ 38748 4131
= 39320 38768
refl 39319
law 39322
subst 39321 19822 19635 20659 39323
= 39317 20663
= 39316 1
* 17 37439
* 128 37441
= 39328 1
* 748 35929
spec 9988 35929 9989
* 70 35929
* 296 35965
= 39333 36805
refl 39332
law 39335
subst 39334 70 748 2445 39336
= 1 39333
spec 3655 35929 9998
subst 39338 39332 39327 39339 39336
subst 39329 39332 39330 39337 39340
subst 39329 39330 38715 39331 39341
* 17 37457
* 128 37459
= 39344 293
refl 39343
law 39346
subst 39345 37457 37439 37482 39347
spec 19801 11575 19802
subst 39326 39343 39327 39348 39349
subst 39326 39327 38715 39342 39350
refl 39315
law 39352
subst 39325 39314 38715 39351 39353
subst 39318 39319 39147 39324 39354
* 2070 29351
+ 39316 19799
= 39356 39357
spec 20702 11575 20703
spec 39358 879 39359
subst 39313 39315 39147 39355 39360
refl 39310
law 39362
subst 39312 39304 39147 39361 39363
+ 1 39307
= 39308 39365
= 39306 1
* 11575 879
+ 29364 39368
* 17822 2070
+ 29367 39370
= 39371 1
+ 28152 39368
+ 28201 39370
= 39374 28220
= 39370 1
* 1 38270
* 5 38272
= 39378 59
refl 39377
law 39380
subst 39379 38270 37945 38320 39381
spec 29383 879 29384
subst 39376 39377 38715 39382 39383
refl 39373
law 39385
subst 39375 39368 38715 39384 39386
+ 1 39370
= 39371 39388
refl 39369
law 39390
subst 39389 29364 28152 29435 39391
subst 39372 39373 39296 39387 39392
spec 29442 879 29450
subst 39367 39369 39296 39393 39394
refl 39305
law 39396
subst 39366 39303 39296 39395 39397
subst 39309 39310 39297 39364 39398
+ 29381 19799
= 39017 39400
spec 29463 879 29464
spec 39401 39010 39402
subst 39295 39305 39297 39399 39403
subst 39295 39297 39149 39302 39404
* 39010 38721
* 39015 38702
= 39407 39017
refl 39406
law 39409
subst 39408 38721 39010 39045 39410
= 38703 39065
refl 39140
law 39413
subst 39412 38721 39010 39045 39414
subst 39292 39406 39293 39411 39415
subst 39292 39293 39149 39405 39416
refl 39142
law 39418
subst 39291 39140 39149 39417 39419
subst 39267 39271 39268 39289 39420
subst 39267 39268 39149 39270 39421
refl 39145
law 39423
subst 39266 39142 39149 39422 39424
subst 39146 39217 39151 39264 39425
subst 39146 39151 38719 39216 39426
+ 39145 39093
refl 39428
law 39429
subst 39139 39145 38719 39427 39430
subst 38714 39094 39088 39137 39431
subst 38714 39088 38719 39090 39432
subst 38714 38719 38731 39087 39433
subst 38701 0 5 6186 39434
mp 37908 349 39435
intro 39436
mp 3254 38678 39437
intro 39438
dne 39439
subst 37885 0 128 7941 39440
mp 35841 349 39441
intro 39442
mp 3132 37862 39443
intro 39444
dne 39445
subst 35816 0 147 3130 39446
intro 39447
mp 3064 39448 10634
mp 35791 349 39449
intro 39450
+ 16496 31471
* 39452 39452
+ 16499 31475
* 39454 39454
+ 39453 39455
* 168 21739
+ 39457 21757
+ 39456 39458
+ 16517 31483
* 39460 26073
+ 16520 31487
* 39462 26078
+ 39461 39463
+ 39459 39464
* 39454 39452
* 39452 39454
+ 39466 39467
* 168 21743
+ 21740 39469
+ 39468 39470
* 39462 26073
* 39460 26078
+ 39472 39473
+ 39471 39474
= 39465 39475
+ 16455 31504
* 39477 39477
+ 16458 31508
* 39479 39479
+ 39478 39480
* 169 21774
+ 39482 21792
+ 39481 39483
+ 16476 31516
* 39485 26041
+ 16479 31520
* 39487 26046
+ 39486 39488
+ 39484 39489
* 39479 39477
* 39477 39479
+ 39491 39492
* 169 21778
+ 21775 39494
+ 39493 39495
* 39487 26041
* 39485 26046
+ 39497 39498
+ 39496 39499
= 39490 39500
+ 16572 31537
* 39502 39502
+ 16575 31541
* 39504 39504
+ 39503 39505
* 168 21809
+ 39507 21827
+ 39506 39508
+ 16517 31549
* 39510 26199
+ 16520 31553
* 39512 26204
+ 39511 39513
+ 39509 39514
* 39504 39502
* 39502 39504
+ 39516 39517
* 168 21813
+ 21810 39519
+ 39518 39520
* 39512 26199
* 39510 26204
+ 39522 39523
+ 39521 39524
= 39515 39525
+ 16609 31504
* 39527 39527
+ 16612 31508
* 39529 39529
+ 39528 39530
* 169 21844
+ 39532 21860
+ 39531 39533
* 39485 26227
* 39487 26229
+ 39535 39536
+ 39534 39537
* 39529 39527
* 39527 39529
+ 39539 39540
* 169 21848
+ 21845 39542
+ 39541 39543
* 39487 26227
* 39485 26229
+ 39545 39546
+ 39544 39547
= 39538 39548
+ 16644 31593
* 39550 39550
+ 16647 31597
* 39552 39552
+ 39551 39553
* 168 21877
+ 39555 21893
+ 39554 39556
* 39510 26257
* 39512 26260
+ 39558 39559
+ 39557 39560
* 39552 39550
* 39550 39552
+ 39562 39563
* 168 21881
+ 21878 39565
+ 39564 39566
* 39512 26257
* 39510 26260
+ 39568 39569
+ 39567 39570
= 39561 39571
+ 16644 31620
* 39573 39573
+ 16647 31624
* 39575 39575
+ 39574 39576
* 168 21910
+ 39578 21956
+ 39577 39579
* 39510 26289
* 39512 26293
+ 39581 39582
+ 39580 39583
= 39584 1
* 128 4476
* 5 39586
+ 31642 8627
+ 39587 39588
+ 39587 39589
+ 35928 39590
+ 31637 39591
+ 16612 31649
+ 16609 31652
* 39593 39594
* 39594 39593
+ 39595 39596
* 169 21944
+ 22773 39598
+ 39597 39599
* 39487 26328
* 39485 26332
+ 39601 39602
+ 39600 39603
* 39575 39573
* 39573 39575
+ 39605 39606
* 168 21914
+ 21911 39608
+ 39607 39609
* 39512 26289
* 39510 26293
+ 39611 39612
+ 39610 39613
= 1 39614
= 39614 1
+ 39587 39587
+ 35928 39588
+ 31637 39618
+ 39617 39619
* 147 3407
* 17 39621
+ 39622 39622
+ 31687 16768
+ 35970 39624
+ 31685 39625
+ 39623 39626
= 39627 1
+ 35928 39589
+ 31637 39629
+ 39587 39630
+ 39622 39624
+ 35970 39632
+ 31685 39633
+ 39622 39634
= 39635 1
+ 39587 39629
+ 31637 39637
+ 39622 39633
+ 31685 39639
= 39640 31705
+ 39622 35989
+ 39622 1
+ 35970 39643
= 39642 39644
* 145 3484
* 128 39646
+ 39647 8
+ 39647 1
+ 5 39649
= 39648 39650
all 39651
spec 34 39587 349
spec 39652 35928 39653
spec 39645 39589 39654
refl 39638
law 39656
subst 39641 39637 39591 39655 39657
+ 39622 31705
+ 31685 39643
= 39659 39660
spec 39652 31637 39653
spec 39661 39629 39662
subst 39636 39638 39592 39658 39663
+ 39587 39619
+ 39587 39665
+ 39622 39626
+ 39622 39667
= 39668 39643
= 39667 1
+ 39587 39618
+ 31637 39671
+ 39622 39625
+ 31685 39673
= 39674 31705
spec 39645 39588 39654
refl 39672
law 39677
subst 39675 39671 39629 39676 39678
spec 39661 39618 39662
subst 39670 39672 39630 39679 39680
refl 39666
law 39682
subst 39669 39665 39630 39681 39683
+ 39623 1
+ 39622 39643
= 39685 39686
+ 39647 5
+ 39688 1
= 39689 39648
all 39690
spec 23 39587 349
spec 39691 39587 39692
spec 39687 39619 39693
subst 39628 39666 39631 39684 39694
subst 39628 39631 39592 39664 39695
+ 39617 39603
+ 39623 39613
= 39698 39685
= 39613 1
+ 39619 0
add0 39619
law 39702
+ 39619 39602
+ 39626 39612
+ 39626 1
= 39705 39706
= 39612 1
= 39612 26495
= 39510 1
= 39510 31803
refl 39485
law 39712
subst 39711 16476 0 16901 39713
subst 39710 31777 1597 31802 39714
subst 39710 1597 0 1599 39715
refl 39602
law 39717
subst 39709 39485 0 39716 39718
subst 39708 26453 1348 26494 39719
subst 39708 1348 0 1630 39720
refl 39704
law 39722
subst 39707 39602 0 39721 39723
+ 1 39612
= 39613 39725
= 39611 1
+ 4085 251
* 39728 26544
+ 3411 250
* 39730 26547
= 39731 1
+ 31826 36082
+ 31828 36084
= 39734 1
+ 31642 36082
+ 31637 39736
+ 31687 36084
+ 31685 39738
= 39739 31705
+ 31687 35989
+ 35970 31837
= 39741 39742
spec 31846 35928 31847
spec 39743 8627 39744
refl 39737
law 39746
subst 39740 39736 39618 39745 39747
spec 31855 36082 31864
subst 39735 39737 39619 39748 39749
+ 31867 36102
+ 31869 36104
= 39752 1
+ 31826 36102
+ 31828 36104
= 39755 31853
refl 39754
law 39757
subst 39756 36102 36082 36228 39758
= 39752 36232
refl 39751
law 39761
subst 39760 31867 31826 32127 39762
subst 39753 39754 39733 39759 39763
* 39730 1
+ 31995 16999
= 39765 39766
spec 32139 251 32140
spec 39767 26544 39768
subst 39732 39751 39733 39764 39769
subst 39732 39733 39619 39750 39770
* 39728 26328
* 39730 26289
= 39773 39765
refl 39772
law 39775
subst 39774 26328 26544 27137 39776
= 39611 27141
= 39512 1
+ 251 4085
spec 36254 4085 36255
+ 251 31520
+ 250 31553
= 39783 17019
refl 39782
law 39785
subst 39784 31520 4085 32202 39786
= 39512 32206
refl 39487
law 39789
subst 39788 16479 251 17033 39790
subst 39779 39782 39780 39787 39791
subst 39779 39780 39728 39781 39792
refl 39601
law 39794
subst 39778 39487 39728 39793 39795
subst 39727 39772 39729 39777 39796
subst 39727 39729 39619 39771 39797
refl 39603
law 39799
subst 39726 39601 39619 39798 39800
subst 39700 39704 39701 39724 39801
subst 39700 39701 39619 39703 39802
refl 39697
law 39804
subst 39699 39603 39619 39803 39805
+ 1 39613
= 39614 39807
= 39610 1
+ 39617 0
add0 39617
law 39811
+ 39617 39599
+ 39623 39609
= 39814 39685
= 39609 1
+ 0 39598
+ 0 39608
= 39818 2
= 39608 1
= 39608 795
refl 39598
law 39822
subst 39821 21944 0 22200 39823
subst 39820 3098 0 26466 39824
refl 39817
law 39826
subst 39819 39598 0 39825 39827
+ 1 39608
= 39609 39829
refl 39599
law 39831
subst 39830 22773 0 22806 39832
subst 39816 39817 1597 39828 39833
subst 39816 1597 0 1599 39834
refl 39813
law 39836
subst 39815 39599 0 39835 39837
+ 1 39609
= 39610 39839
= 39607 1
+ 39587 39596
+ 39622 39606
= 39843 39643
= 39606 1
* 32357 1807
* 9112 1819
= 39847 1
* 2083 1807
* 5 39849
* 3410 1819
* 17 39851
= 39852 70
= 39851 1
* 147 8446
* 145 10911
= 39856 1
* 418 1833
spec 11609 1833 11610
* 214 1833
* 176 2095
= 39861 7515
refl 39860
law 39863
subst 39862 214 418 1964 39864
= 1 39861
spec 11741 1833 11742
subst 39866 39860 39855 39867 39864
subst 39857 39860 39858 39865 39868
subst 39857 39858 39586 39859 39869
* 147 8457
* 145 12415
= 39872 188
refl 39871
law 39874
subst 39873 8457 8446 36929 39875
spec 31987 1807 31988
subst 39854 39871 39855 39876 39877
subst 39854 39855 39586 39870 39878
refl 39850
law 39880
subst 39853 39849 39586 39879 39881
spec 32921 1807 32922
subst 39848 39850 39587 39882 39883
* 32357 39593
* 9112 39575
= 39886 32919
= 39575 1
+ 1807 31649
+ 1819 31624
= 39890 1891
refl 39889
law 39892
subst 39891 31649 0 32383 39893
= 39575 32387
refl 39593
law 39896
subst 39895 16612 1807 17579 39897
subst 39888 39889 17557 39894 39898
subst 39888 17557 1807 17559 39899
refl 39885
law 39901
subst 39887 39593 1807 39900 39902
* 1 39575
= 39606 39904
= 39573 1
= 39573 32453
refl 39594
law 39908
subst 39907 16609 0 17598 39909
subst 39906 34505 32406 34510 39910
subst 39906 32406 32357 32407 39911
refl 39596
law 39913
subst 39905 39594 32357 39912 39914
subst 39845 39885 39846 39903 39915
subst 39845 39846 39587 39884 39916
refl 39842
law 39918
subst 39844 39596 39587 39917 39919
+ 1 39606
= 39607 39921
= 39605 1
* 1807 32357
* 1819 9112
= 39925 1
* 128 6819
* 147 8048
= 39928 1
* 2381 4476
spec 4881 4476 4882
* 296 4476
* 207 3407
= 39933 7176
refl 39932
law 39935
subst 39934 296 2381 2453 39936
= 1 39933
spec 4893 4476 4894
subst 39938 39932 39927 39939 39936
subst 39929 39932 39930 39937 39940
subst 39929 39930 39587 39931 39941
* 173 32357
* 128 39943
* 172 9112
* 147 39945
= 39946 184
= 39945 1
* 173 2083
* 5 39949
* 17 5834
= 39951 70
= 5834 1
* 1810 169
spec 22891 169 22892
* 375 169
= 5846 6416
refl 39956
law 39958
subst 39957 375 1810 22474 39959
= 1 5846
spec 22903 169 22904
subst 39961 39956 39949 39962 39959
subst 39953 39956 39954 39960 39963
subst 39953 39954 4476 39955 39964
refl 39950
law 39966
subst 39952 39949 4476 39965 39967
* 2056 2083
spec 17261 2083 17262
* 211 2083
* 195 3410
= 39972 7171
refl 39971
law 39974
subst 39973 211 2056 17180 39975
= 1 39972
spec 17423 2083 17424
subst 39977 39971 39943 39978 39975
subst 39948 39971 39969 39976 39979
subst 39948 39969 39950 39970 39980
subst 39948 39950 6819 39968 39981
refl 39944
law 39983
subst 39947 39943 6819 39982 39984
spec 16932 32357 16933
subst 39926 39944 39927 39985 39986
subst 39926 39927 39587 39942 39987
* 1807 39594
* 1819 39573
= 39990 10021
refl 39989
law 39992
subst 39991 39594 32357 39912 39993
* 1 39573
= 39605 39995
refl 39595
law 39997
subst 39996 39593 1807 39900 39998
subst 39923 39989 39924 39994 39999
subst 39923 39924 39587 39988 40000
refl 39597
law 40002
subst 39922 39595 39587 40001 40003
subst 39841 39842 39617 39920 40004
refl 39600
law 40006
subst 39840 39597 39617 40005 40007
subst 39809 39813 39810 39838 40008
subst 39809 39810 39617 39812 40009
refl 39604
law 40011
subst 39808 39600 39617 40010 40012
subst 39616 39697 39620 39806 40013
subst 39616 39620 39592 39696 40014
subst 39615 39604 39592 40015 40012
+ 39592 0
add0 39592
law 40018
* 39485 26328
* 39487 26332
+ 40020 40021
+ 39592 40022
+ 39622 39632
+ 35970 40024
+ 31685 40025
+ 40026 39583
+ 40026 1
= 40027 40028
= 39583 1
+ 0 40021
+ 0 39582
= 40032 2
= 39582 1
* 39728 0
mul0 39728
law 40036
* 39728 26332
* 39730 26293
= 40039 39765
refl 40038
law 40041
subst 40040 26332 0 26491 40042
= 39582 26495
refl 40021
law 40045
subst 40044 39487 39728 39793 40046
subst 40034 40038 40035 40043 40047
subst 40034 40035 0 40037 40048
refl 40031
law 40050
subst 40033 40021 0 40049 40051
+ 1 39582
= 39583 40053
= 39581 1
= 39581 27141
refl 40020
law 40057
subst 40056 39485 0 39716 40058
subst 40055 27582 27580 27587 40059
subst 40055 27580 0 27581 40060
refl 40022
law 40062
subst 40054 40020 0 40061 40063
subst 40030 40031 1597 40052 40064
subst 40030 1597 0 1599 40065
refl 40023
law 40067
subst 40029 40022 0 40066 40068
+ 1 39583
= 39584 40070
* 39594 39594
* 39593 39593
+ 40072 40073
* 169 21940
+ 40075 21945
+ 40074 40076
= 39580 1
+ 31637 8627
+ 39587 31642
+ 39587 40080
+ 35928 40081
+ 40079 40082
+ 31685 16768
+ 39622 31687
+ 39622 40085
+ 35970 40086
+ 40084 40087
= 40088 1
+ 8627 40082
+ 31637 40090
+ 16768 40087
+ 31685 40092
= 40093 31705
= 40092 1
+ 8627 40081
+ 35928 40096
+ 16768 40086
+ 35970 40098
= 40099 35989
= 40098 1
+ 8627 40080
+ 39587 40102
+ 16768 40085
+ 39622 40104
= 40105 39643
= 40104 1
+ 8627 31642
+ 39587 40108
+ 16768 31687
+ 39622 40110
= 40111 39643
spec 16875 31642 16876
refl 40109
law 40114
subst 40112 40108 39588 40113 40115
+ 16768 39643
+ 39622 16873
= 40117 40118
spec 17772 39587 17773
spec 40119 31642 40120
subst 40107 40109 39589 40116 40121
refl 40103
law 40123
subst 40106 40102 39589 40122 40124
spec 40119 40080 40120
subst 40101 40103 39590 40125 40126
refl 40097
law 40128
subst 40100 40096 39590 40127 40129
spec 36594 40081 36595
subst 40095 40097 39591 40130 40131
refl 40091
law 40133
subst 40094 40090 39591 40132 40134
+ 40084 1
+ 31685 16873
= 40136 40137
spec 31862 8627 31863
spec 40138 40082 40139
subst 40089 40091 39592 40135 40140
+ 40079 40076
+ 40084 39579
= 40143 40136
= 39579 1
+ 40082 0
add0 40082
law 40147
+ 40082 21945
+ 40087 21956
+ 40087 1
= 40150 40151
refl 40149
law 40153
subst 40152 21945 0 22204 40154
= 39579 22208
= 39578 1
* 169 22215
* 168 22221
= 40159 1
* 169 22214
+ 36646 40161
* 168 22220
+ 36648 40163
= 40164 1
+ 35928 40161
+ 35970 40163
= 40167 35989
= 40163 1
* 169 22212
* 169 22213
+ 40170 40171
* 168 22218
* 168 22219
+ 40173 40174
= 40175 1
+ 39587 40171
+ 39622 40174
= 40178 39643
= 40174 1
+ 40170 32652
+ 40173 32654
= 40182 1
+ 39587 32652
+ 39622 32654
= 40185 39643
refl 40184
law 40187
subst 40186 32652 31642 32703 40188
= 40182 32707
= 40173 1
* 169 22211
* 5 40192
* 168 22217
* 17 40194
= 40195 70
= 40194 1
* 128 4960
* 147 4583
= 40199 184
= 4583 1
= 4589 188
refl 4965
law 40203
subst 40202 547 1833 36322 40204
* 2083 173
spec 31987 173 31988
= 4598 6824
refl 4974
law 40209
subst 40208 354 2083 32173 40210
= 1 4598
spec 32186 173 32187
subst 40212 4974 4960 40213 40210
subst 40201 4974 40206 40211 40214
subst 40201 40206 4965 40207 40215
subst 40201 4965 4476 40205 40216
refl 40198
law 40218
subst 40200 4960 4476 40217 40219
* 8262 1810
spec 26846 1810 26847
* 365 1810
* 456 1822
= 40224 6829
refl 40223
law 40226
subst 40225 365 8262 26840 40227
= 1 40224
spec 26856 1810 26859
subst 40229 40223 40192 40230 40227
subst 40197 40223 40221 40228 40231
subst 40197 40221 40198 40222 40232
subst 40197 40198 39586 40220 40233
refl 40193
law 40235
subst 40196 40192 39586 40234 40236
* 6826 22211
spec 26994 22211 26995
* 379 22211
* 470 22217
= 40241 22311
refl 40240
law 40243
subst 40242 379 6826 26999 40244
= 1 40241
spec 27006 22211 27007
subst 40246 40240 40170 40247 40244
subst 40191 40240 40238 40245 40248
subst 40191 40238 40193 40239 40249
subst 40191 40193 39587 40237 40250
refl 40181
law 40252
subst 40190 40170 39587 40251 40253
subst 40183 40184 40080 40189 40254
* 168 22326
+ 40173 795
= 40256 40257
spec 27853 22212 27854
spec 40258 11642 40259
subst 40180 40181 40080 40255 40260
refl 40177
law 40262
subst 40179 40171 40080 40261 40263
+ 1 40174
= 40175 40265
refl 40172
law 40267
subst 40266 40170 39587 40251 40268
subst 40176 40177 40081 40264 40269
spec 40258 22213 40259
subst 40169 40172 40081 40270 40271
refl 40166
law 40273
subst 40168 40161 40081 40272 40274
+ 1 40163
= 40164 40276
refl 40162
law 40278
subst 40277 36646 35928 36729 40279
subst 40165 40166 40082 40275 40280
spec 36736 22214 36737
subst 40160 40162 40082 40281 40282
= 39578 795
refl 40075
law 40285
subst 40284 21940 22215 22552 40286
subst 40157 40158 40082 40283 40287
refl 40076
law 40289
subst 40156 40075 40082 40288 40290
subst 40145 40149 40146 40155 40291
subst 40145 40146 40082 40148 40292
refl 40142
law 40294
subst 40144 40076 40082 40293 40295
+ 1 39579
= 39580 40297
= 39577 1
+ 31637 40073
+ 31685 39576
= 40301 31705
= 39576 1
* 1807 39593
* 1819 39575
= 40305 10021
refl 40304
law 40307
subst 40306 39593 1807 39900 40308
= 39576 39904
refl 40073
law 40311
subst 40310 39593 1807 39900 40312
subst 40303 40304 8713 40309 40313
subst 40303 8713 8627 18128 40314
refl 40300
law 40316
subst 40302 40073 8627 40315 40317
+ 1 39576
= 39577 40319
= 39574 1
* 32357 39594
* 9112 39573
= 40323 32919
refl 40322
law 40325
subst 40324 39594 32357 39912 40326
= 39574 39995
refl 40072
law 40329
subst 40328 39594 32357 39912 40330
subst 40321 40322 32874 40327 40331
subst 40321 32874 31637 32985 40332
refl 40074
law 40334
subst 40320 40072 31637 40333 40335
subst 40299 40300 40079 40318 40336
refl 40077
law 40338
subst 40298 40074 40079 40337 40339
subst 40078 40142 40083 40296 40340
subst 40078 40083 39592 40141 40341
+ 40077 40022
refl 40343
law 40344
subst 40071 40077 39592 40342 40345
subst 39585 40023 40017 40069 40346
subst 39585 40017 39592 40019 40347
subst 39585 39592 39604 40016 40348
subst 39572 0 1 3356 40349
intro 40350
mp 107 40351 6126
mp 39549 349 40352
intro 40353
+ 16644 33054
* 40355 40355
+ 16647 33058
* 40357 40357
+ 40356 40358
* 168 23075
+ 40360 23091
+ 40359 40361
* 39510 28109
* 39512 28113
+ 40363 40364
+ 40362 40365
* 40357 40355
* 40355 40357
+ 40367 40368
* 168 23079
+ 23076 40370
+ 40369 40371
* 39512 28109
* 39510 28113
+ 40373 40374
+ 40372 40375
= 40366 40376
+ 16644 33081
* 40378 40378
+ 16647 33085
* 40380 40380
+ 40379 40381
* 168 23108
+ 40383 23151
+ 40382 40384
* 39510 28142
* 39512 28146
+ 40386 40387
+ 40385 40388
= 40389 1
* 1 39586
+ 40391 39588
+ 40391 40392
+ 37051 40393
+ 33098 40394
+ 16612 33105
+ 16609 33108
* 40396 40397
* 40397 40396
+ 40398 40399
* 169 23139
+ 23788 40401
+ 40400 40402
* 39487 28174
* 39485 28178
+ 40404 40405
+ 40403 40406
* 40380 40378
* 40378 40380
+ 40408 40409
* 168 23112
+ 23109 40411
+ 40410 40412
* 39512 28142
* 39510 28146
+ 40414 40415
+ 40413 40416
= 1 40417
= 40417 1
+ 40391 40391
+ 37051 39588
+ 33098 40421
+ 40420 40422
* 5 39621
+ 40424 40424
+ 3406 39624
+ 3403 40426
+ 40425 40427
= 40428 1
+ 37051 40392
+ 33098 40430
+ 40391 40431
+ 40424 39624
+ 3406 40433
+ 3403 40434
+ 40424 40435
= 40436 1
+ 40391 40430
+ 33098 40438
+ 40424 40434
+ 3403 40440
= 40441 33154
+ 40424 37104
+ 40424 1
+ 3406 40444
= 40443 40445
* 17 39646
+ 40447 8
+ 40447 1
+ 5 40449
= 40448 40450
all 40451
spec 34 40391 349
spec 40452 37051 40453
spec 40446 40392 40454
refl 40439
law 40456
subst 40442 40438 40394 40455 40457
+ 40424 33154
+ 3403 40444
= 40459 40460
spec 40452 33098 40453
spec 40461 40430 40462
subst 40437 40439 40395 40458 40463
+ 40391 40422
+ 40391 40465
+ 40424 40427
+ 40424 40467
= 40468 40444
= 40467 1
+ 40391 40421
+ 33098 40471
+ 40424 40426
+ 3403 40473
= 40474 33154
spec 40446 39588 40454
refl 40472
law 40477
subst 40475 40471 40430 40476 40478
spec 40461 40421 40462
subst 40470 40472 40431 40479 40480
refl 40466
law 40482
subst 40469 40465 40431 40481 40483
+ 40425 1
+ 40424 40444
= 40485 40486
+ 40447 5
+ 40488 1
= 40489 40448
all 40490
spec 23 40391 349
spec 40491 40391 40492
spec 40487 40422 40493
subst 40429 40466 40432 40484 40494
subst 40429 40432 40395 40464 40495
+ 40420 40406
+ 40425 40416
= 40498 40485
= 40416 1
+ 40422 0
add0 40422
law 40502
+ 40422 40405
+ 40427 40415
+ 40427 1
= 40505 40506
= 40415 1
= 40415 28329
refl 40405
law 40510
subst 40509 39485 0 39716 40511
subst 40508 28289 1348 28328 40512
subst 40508 1348 0 1630 40513
refl 40504
law 40515
subst 40507 40405 0 40514 40516
+ 1 40415
= 40416 40518
= 40414 1
* 39728 28343
* 39730 28345
= 40522 1
+ 33237 37186
+ 33239 37188
= 40525 1
+ 31642 37186
+ 33098 40527
+ 31687 37188
+ 3403 40529
= 40530 33154
+ 31687 37104
+ 3406 31837
= 40532 40533
spec 31846 37051 31847
spec 40534 8627 40535
refl 40528
law 40537
subst 40531 40527 40421 40536 40538
spec 33257 37186 33264
subst 40526 40528 40422 40539 40540
+ 33267 37206
+ 33269 37208
= 40543 1
+ 33237 37206
+ 33239 37208
= 40546 33255
refl 40545
law 40548
subst 40547 37206 37186 37314 40549
= 40543 37318
refl 40542
law 40552
subst 40551 33267 33237 33390 40553
subst 40544 40545 40524 40550 40554
spec 39767 28343 39768
subst 40523 40542 40524 40555 40556
subst 40523 40524 40422 40541 40557
* 39728 28174
* 39730 28142
= 40560 39765
refl 40559
law 40562
subst 40561 28174 28343 28752 40563
= 40414 28756
refl 40404
law 40566
subst 40565 39487 39728 39793 40567
subst 40520 40559 40521 40564 40568
subst 40520 40521 40422 40558 40569
refl 40406
law 40571
subst 40519 40404 40422 40570 40572
subst 40500 40504 40501 40517 40573
subst 40500 40501 40422 40503 40574
refl 40497
law 40576
subst 40499 40406 40422 40575 40577
+ 1 40416
= 40417 40579
= 40413 1
+ 0 40420
spec 3 40420 349
+ 0 40402
+ 0 40412
= 40585 2
= 40412 1
+ 0 40401
+ 0 40411
= 40589 2
= 40411 1
* 169 23332
* 168 23836
= 40593 1
* 169 23331
+ 40595 40595
* 168 23338
+ 40597 40597
= 40598 1
+ 40391 40595
+ 40424 40597
= 40601 40444
= 40597 1
* 1 40192
* 5 40194
= 40605 59
refl 40604
law 40607
subst 40606 40192 39586 40234 40608
* 2982 22211
spec 28632 22211 28633
* 734 22211
* 791 22217
= 40613 22311
refl 40612
law 40615
subst 40614 734 2982 28637 40616
= 1 40613
spec 4120 22211 28642
subst 40618 40612 40595 40619 40616
subst 40603 40612 40610 40617 40620
subst 40603 40610 40604 40611 40621
subst 40603 40604 40391 40609 40622
refl 40600
law 40624
subst 40602 40595 40391 40623 40625
+ 1 40597
= 40598 40627
refl 40596
law 40629
subst 40628 40595 40391 40623 40630
subst 40599 40600 40420 40626 40631
* 168 23340
+ 40597 795
= 40633 40634
spec 27853 23331 27854
spec 40635 23331 40636
subst 40594 40596 40420 40632 40637
= 40411 795
refl 40401
law 40640
subst 40639 23139 23332 23452 40641
subst 40591 40592 40420 40638 40642
refl 40588
law 40644
subst 40590 40401 40420 40643 40645
+ 1 40411
= 40412 40647
refl 40402
law 40649
subst 40648 23788 0 23900 40650
subst 40587 40588 40582 40646 40651
subst 40587 40582 40420 40583 40652
refl 40584
law 40654
subst 40586 40402 40420 40653 40655
+ 1 40412
= 40413 40657
= 40410 1
+ 0 40399
+ 0 40409
= 40661 2
= 40409 1
+ 4135 1807
* 0 40664
spec 49 40664 349
* 0 40396
* 0 40380
= 40668 48
= 40380 1
+ 1807 4135
spec 18954 4135 18955
+ 1807 33105
+ 1819 33085
= 40674 1891
refl 40673
law 40676
subst 40675 33105 4135 33561 40677
= 40380 33565
refl 40396
law 40680
subst 40679 16612 1807 17579 40681
subst 40670 40673 40671 40678 40682
subst 40670 40671 40664 40672 40683
refl 40667
law 40685
subst 40669 40396 40664 40684 40686
* 1 40380
= 40409 40688
= 40378 1
= 40378 33604
refl 40397
law 40692
subst 40691 16609 0 17598 40693
subst 40690 35304 1597 35309 40694
subst 40690 1597 0 1599 40695
refl 40399
law 40697
subst 40689 40397 0 40696 40698
subst 40663 40667 40665 40687 40699
subst 40663 40665 0 40666 40700
refl 40660
law 40702
subst 40662 40399 0 40701 40703
+ 1 40409
= 40410 40705
= 40408 1
* 40664 0
mul0 40664
law 40709
* 40664 40397
+ 5097 1819
* 40712 40378
* 40712 1
= 40713 40714
refl 40711
law 40716
subst 40715 40397 0 40696 40717
* 1 40378
= 40408 40719
refl 40398
law 40721
subst 40720 40396 40664 40684 40722
subst 40707 40711 40708 40718 40723
subst 40707 40708 0 40710 40724
refl 40400
law 40726
subst 40706 40398 0 40725 40727
subst 40659 40660 1597 40704 40728
subst 40659 1597 0 1599 40729
refl 40403
law 40731
subst 40658 40400 0 40730 40732
subst 40581 40584 40582 40656 40733
subst 40581 40582 40420 40583 40734
refl 40407
law 40736
subst 40580 40403 40420 40735 40737
subst 40419 40497 40423 40578 40738
subst 40419 40423 40395 40496 40739
subst 40418 40407 40395 40740 40737
+ 40395 0
add0 40395
law 40743
* 39485 28174
* 39487 28178
+ 40745 40746
+ 40395 40747
+ 40424 40433
+ 3406 40749
+ 3403 40750
+ 40751 40388
+ 40751 1
= 40752 40753
= 40388 1
+ 0 40746
+ 0 40387
= 40757 2
= 40387 1
* 39728 28178
* 39730 28146
= 40761 39765
refl 40760
law 40763
subst 40762 28178 0 28325 40764
= 40387 28329
refl 40746
law 40767
subst 40766 39487 39728 39793 40768
subst 40759 40760 40035 40765 40769
subst 40759 40035 0 40037 40770
refl 40756
law 40772
subst 40758 40746 0 40771 40773
+ 1 40387
= 40388 40775
= 40386 1
= 40386 28756
refl 40745
law 40779
subst 40778 39485 0 39716 40780
subst 40777 29038 29036 29043 40781
subst 40777 29036 0 29037 40782
refl 40747
law 40784
subst 40776 40745 0 40783 40785
subst 40755 40756 1597 40774 40786
subst 40755 1597 0 1599 40787
refl 40748
law 40789
subst 40754 40747 0 40788 40790
+ 1 40388
= 40389 40792
* 40397 40397
* 40396 40396
+ 40794 40795
* 169 23135
+ 40797 23140
+ 40796 40798
= 40385 1
+ 40391 8627
+ 40391 40801
+ 33098 40802
+ 37051 31642
+ 40803 40804
+ 40424 16768
+ 40424 40806
+ 3403 40807
+ 3406 31687
+ 40808 40809
= 40810 1
+ 40802 40804
+ 33098 40812
+ 40807 40809
+ 3403 40814
= 40815 33154
= 40814 1
+ 40801 40804
+ 40391 40818
+ 40806 40809
+ 40424 40820
= 40821 40444
= 40820 1
+ 8627 40804
+ 40391 40824
+ 16768 40809
+ 40424 40826
= 40827 40444
= 40826 1
+ 37051 40108
+ 3406 40110
= 40831 37104
refl 40830
law 40833
subst 40832 40108 39588 40113 40834
spec 37627 31642 37628
subst 40829 40830 40421 40835 40836
refl 40825
law 40838
subst 40828 40824 40421 40837 40839
+ 40806 1
+ 40424 16873
= 40841 40842
spec 40491 8627 40492
spec 40843 40804 40844
subst 40823 40825 40471 40840 40845
subst 40823 40471 40430 40476 40846
refl 40819
law 40848
subst 40822 40818 40430 40847 40849
+ 40807 1
+ 40424 40841
= 40851 40852
spec 40491 40801 40492
spec 40853 40804 40854
subst 40817 40819 40438 40850 40855
subst 40817 40438 40394 40455 40856
refl 40813
law 40858
subst 40816 40812 40394 40857 40859
+ 40808 1
+ 3403 40851
= 40861 40862
spec 33262 40802 33263
spec 40863 40804 40864
subst 40811 40813 40395 40860 40865
+ 40803 40798
+ 40808 40384
= 40868 40861
= 40384 1
+ 40804 0
add0 40804
law 40872
+ 40804 23140
+ 40809 23151
+ 40809 1
= 40875 40876
refl 40874
law 40878
subst 40877 23140 0 23456 40879
= 40384 23460
= 40383 1
* 169 23463
* 168 23465
= 40884 1
+ 37659 32652
+ 4485 32654
= 40887 1
+ 37051 32652
+ 3406 32654
= 40890 37104
refl 40889
law 40892
subst 40891 32652 31642 32703 40893
= 40887 32707
refl 40886
law 40896
subst 40895 37659 37051 37775 40897
subst 40888 40889 40804 40894 40898
spec 37782 11642 37783
subst 40885 40886 40804 40899 40900
= 40383 795
refl 40797
law 40903
subst 40902 23135 23463 23523 40904
subst 40882 40883 40804 40901 40905
refl 40798
law 40907
subst 40881 40797 40804 40906 40908
subst 40870 40874 40871 40880 40909
subst 40870 40871 40804 40873 40910
refl 40867
law 40912
subst 40869 40798 40804 40911 40913
+ 1 40384
= 40385 40915
= 40382 1
+ 0 40803
spec 3 40803 349
+ 0 40795
+ 0 40381
= 40921 2
= 40381 1
* 40664 40664
* 40712 40712
= 40925 1
+ 33098 40391
+ 40927 40801
+ 3403 40424
+ 40929 1
= 40930 40460
spec 33262 40391 33263
spec 40931 40801 40932
* 4135 40664
* 1807 40664
+ 40934 40935
* 5097 40712
* 1819 40712
+ 40937 40938
= 40939 1
+ 40927 40935
+ 40929 40938
= 40942 40930
= 40938 1
* 1807 4135
+ 40945 8713
* 1819 5097
+ 40947 18126
= 40948 1
+ 40391 8713
+ 40424 18126
= 40951 40444
refl 40950
law 40953
subst 40952 8713 8627 18128 40954
= 40948 19334
= 40947 1
* 128 4635
* 147 5809
= 40959 1
* 2442 4476
spec 6837 4476 6838
* 293 4476
* 187 3407
= 40964 7176
refl 40963
law 40966
subst 40965 293 2442 2739 40967
= 1 40964
spec 6849 4476 6850
subst 40969 40963 40958 40970 40967
subst 40960 40963 40961 40968 40971
subst 40960 40961 40391 40962 40972
* 173 4135
* 128 40974
* 147 5828
= 40976 184
= 5828 1
* 1 39949
= 5835 59
refl 40979
law 40981
subst 40980 39949 4476 39965 40982
* 1952 2083
spec 18845 2083 18846
* 204 2083
= 5866 7171
refl 40986
law 40988
subst 40987 204 1952 18495 40989
= 1 5866
spec 3673 2083 18867
subst 40991 40986 40974 40992 40989
subst 40978 40986 40984 40990 40993
subst 40978 40984 40979 40985 40994
subst 40978 40979 4635 40983 40995
refl 40975
law 40997
subst 40977 40974 4635 40996 40998
spec 16932 4135 16933
subst 40957 40975 40958 40999 41000
subst 40957 40958 40391 40973 41001
refl 40946
law 41003
subst 40956 40945 40391 41002 41004
subst 40949 40950 40801 40955 41005
* 1819 33525
+ 40947 10021
= 41007 41008
spec 19398 4135 19399
spec 41009 1807 41010
subst 40944 40946 40801 41006 41011
refl 40941
law 41013
subst 40943 40935 40801 41012 41014
+ 1 40938
= 40939 41016
= 40937 1
* 4135 1807
+ 33908 41019
* 5097 1819
+ 5907 41021
= 41022 1
+ 33098 41019
+ 3403 41021
= 41025 33154
= 41021 1
* 1 39849
* 5 39851
= 41029 59
refl 41028
law 41031
subst 41030 39849 39586 39879 41032
spec 33633 1807 33634
subst 41027 41028 40391 41033 41034
refl 41024
law 41036
subst 41026 41019 40391 41035 41037
+ 1 41021
= 41022 41039
refl 41020
law 41041
subst 41040 33908 33098 33946 41042
subst 41023 41024 40927 41038 41043
spec 35646 1807 35653
subst 41018 41020 40927 41044 41045
refl 40936
law 41047
subst 41017 40934 40927 41046 41048
subst 40940 40941 40928 41015 41049
+ 33631 10021
= 40714 41051
spec 35666 1807 35667
spec 41052 40664 41053
subst 40926 40936 40928 41050 41054
subst 40926 40928 40803 40933 41055
* 40664 40396
* 40712 40380
= 41058 40714
refl 41057
law 41060
subst 41059 40396 40664 40684 41061
= 40381 40688
refl 40795
law 41064
subst 41063 40396 40664 40684 41065
subst 40923 41057 40924 41062 41066
subst 40923 40924 40803 41056 41067
refl 40920
law 41069
subst 40922 40795 40803 41068 41070
+ 1 40381
= 40382 41072
= 40379 1
* 0 40397
* 0 40378
= 41076 48
refl 41075
law 41078
subst 41077 40397 0 40696 41079
= 40379 40719
refl 40794
law 41082
subst 41081 40397 0 40696 41083
subst 41074 41075 1348 41080 41084
subst 41074 1348 0 1630 41085
refl 40796
law 41087
subst 41073 40794 0 41086 41088
subst 40917 40920 40918 41071 41089
subst 40917 40918 40803 40919 41090
refl 40799
law 41092
subst 40916 40796 40803 41091 41093
subst 40800 40867 40805 40914 41094
subst 40800 40805 40395 40866 41095
+ 40799 40747
refl 41097
law 41098
subst 40793 40799 40395 41096 41099
subst 40390 40748 40742 40791 41100
subst 40390 40742 40395 40744 41101
subst 40390 40395 40407 40741 41102
subst 40377 0 5 6186 41103
mp 39549 349 41104
intro 41105
mp 3254 40354 41106
intro 41107
dne 41108
subst 39526 0 17 3253 41109
intro 41110
mp 3188 41111 7893
mp 39501 349 41112
intro 41113
+ 19505 31537
* 41115 41115
+ 19508 31541
* 41117 41117
+ 41116 41118
* 168 23982
+ 41120 23998
+ 41119 41121
* 39510 29517
* 39512 29519
+ 41123 41124
+ 41122 41125
* 41117 41115
* 41115 41117
+ 41127 41128
* 168 23986
+ 23983 41130
+ 41129 41131
* 39512 29517
* 39510 29519
+ 41133 41134
+ 41132 41135
= 41126 41136
+ 19540 31504
* 41138 41138
+ 19543 31508
* 41140 41140
+ 41139 41141
* 169 24015
+ 41143 24031
+ 41142 41144
* 39485 29542
* 39487 29544
+ 41146 41147
+ 41145 41148
* 41140 41138
* 41138 41140
+ 41150 41151
* 169 24019
+ 24016 41153
+ 41152 41154
* 39487 29542
* 39485 29544
+ 41156 41157
+ 41155 41158
= 41149 41159
+ 19575 31593
* 41161 41161
+ 19578 31597
* 41163 41163
+ 41162 41164
* 168 24048
+ 41166 24064
+ 41165 41167
* 39510 29567
* 39512 29569
+ 41169 41170
+ 41168 41171
* 41163 41161
* 41161 41163
+ 41173 41174
* 168 24052
+ 24049 41176
+ 41175 41177
* 39512 29567
* 39510 29569
+ 41179 41180
+ 41178 41181
= 41172 41182
+ 19575 31620
* 41184 41184
+ 19578 31624
* 41186 41186
+ 41185 41187
* 168 24081
+ 41189 24126
+ 41188 41190
* 39510 29592
* 39512 29594
+ 41192 41193
+ 41191 41194
= 41195 1
* 5 4477
+ 34090 19635
+ 41197 41198
+ 41197 41199
+ 35928 41200
+ 31637 41201
+ 19543 31649
+ 19540 31652
* 41203 41204
* 41204 41203
+ 41205 41206
* 169 24114
+ 24776 41208
+ 41207 41209
* 39487 29616
* 39485 29618
+ 41211 41212
+ 41210 41213
* 41186 41184
* 41184 41186
+ 41215 41216
* 168 24085
+ 24082 41218
+ 41217 41219
* 39512 29592
* 39510 29594
+ 41221 41222
+ 41220 41223
= 1 41224
= 41224 1
+ 41197 41197
+ 35928 41198
+ 31637 41228
+ 41227 41229
* 17 3408
+ 41231 41231
+ 35970 3416
+ 31685 41233
+ 41232 41234
= 41235 1
+ 35928 41199
+ 31637 41237
+ 41197 41238
+ 41231 3416
+ 35970 41240
+ 31685 41241
+ 41231 41242
= 41243 1
+ 41197 41237
+ 31637 41245
+ 41231 41241
+ 31685 41247
= 41248 31705
+ 41231 35989
+ 41231 1
+ 35970 41251
= 41250 41252
* 128 3485
+ 41254 8
+ 41254 1
+ 5 41256
= 41255 41257
all 41258
spec 34 41197 349
spec 41259 35928 41260
spec 41253 41199 41261
refl 41246
law 41263
subst 41249 41245 41201 41262 41264
+ 41231 31705
+ 31685 41251
= 41266 41267
spec 41259 31637 41260
spec 41268 41237 41269
subst 41244 41246 41202 41265 41270
+ 41197 41229
+ 41197 41272
+ 41231 41234
+ 41231 41274
= 41275 41251
= 41274 1
+ 41197 41228
+ 31637 41278
+ 41231 41233
+ 31685 41280
= 41281 31705
spec 41253 41198 41261
refl 41279
law 41284
subst 41282 41278 41237 41283 41285
spec 41268 41228 41269
subst 41277 41279 41238 41286 41287
refl 41273
law 41289
subst 41276 41272 41238 41288 41290
+ 41232 1
+ 41231 41251
= 41292 41293
+ 41254 5
+ 41295 1
= 41296 41255
all 41297
spec 23 41197 349
spec 41298 41197 41299
spec 41294 41229 41300
subst 41236 41273 41239 41291 41301
subst 41236 41239 41202 41271 41302
+ 41227 41213
+ 41232 41223
= 41305 41292
= 41223 1
+ 41229 0
add0 41229
law 41309
+ 41229 41212
+ 41234 41222
+ 41234 1
= 41312 41313
= 41222 1
= 41222 29741
refl 41212
law 41317
subst 41316 39485 0 39716 41318
subst 41315 29728 1348 29740 41319
subst 41315 1348 0 1630 41320
refl 41311
law 41322
subst 41314 41212 0 41321 41323
+ 1 41222
= 41223 41325
= 41221 1
* 39728 29754
* 39730 29756
= 41329 1
+ 34227 38083
+ 34229 38085
= 41332 1
+ 34090 38083
+ 31637 41334
+ 3413 38085
+ 31685 41336
= 41337 31705
+ 3413 35989
+ 35970 34238
= 41339 41340
spec 34244 35928 34245
spec 41341 19635 41342
refl 41335
law 41344
subst 41338 41334 41228 41343 41345
spec 34253 38083 34254
subst 41333 41335 41229 41346 41347
+ 34257 38103
+ 34259 38105
= 41350 1
+ 34227 38103
+ 34229 38105
= 41353 34251
refl 41352
law 41355
subst 41354 38103 38083 38128 41356
= 41350 38132
refl 41349
law 41359
subst 41358 34257 34227 34377 41360
subst 41351 41352 41331 41357 41361
spec 39767 29754 39768
subst 41330 41349 41331 41362 41363
subst 41330 41331 41229 41348 41364
* 39728 29616
* 39730 29592
= 41367 39765
refl 41366
law 41369
subst 41368 29616 29754 30004 41370
= 41221 30008
refl 41211
law 41373
subst 41372 39487 39728 39793 41374
subst 41327 41366 41328 41371 41375
subst 41327 41328 41229 41365 41376
refl 41213
law 41378
subst 41326 41211 41229 41377 41379
subst 41307 41311 41308 41324 41380
subst 41307 41308 41229 41310 41381
refl 41304
law 41383
subst 41306 41213 41229 41382 41384
+ 1 41223
= 41224 41386
= 41220 1
+ 0 41227
spec 3 41227 349
+ 0 41209
+ 0 41219
= 41392 2
= 41219 1
+ 0 41208
+ 0 41218
= 41396 2
= 41218 1
* 169 24306
* 168 24824
= 41400 1
* 169 24305
+ 41402 41402
* 168 24312
+ 41404 41404
= 41405 1
+ 41197 41402
+ 41231 41404
= 41408 41251
= 41404 1
* 169 24304
* 5 41411
* 17 4577
= 41413 70
= 4577 1
= 4584 293
refl 4961
law 41417
subst 41416 4960 4476 40217 41418
spec 29937 1810 29938
* 373 1810
= 4615 6829
refl 41421
law 41423
subst 41422 373 4338 29931 41424
= 1 4615
spec 29948 1810 29949
subst 41426 41421 41411 41427 41424
subst 41415 41421 4951 41425 41428
subst 41415 4951 4961 41420 41429
subst 41415 4961 4477 41419 41430
refl 41412
law 41432
subst 41414 41411 4477 41431 41433
* 6826 24304
spec 26994 24304 26995
* 379 24304
* 470 4466
= 41438 6812
refl 41437
law 41440
subst 41439 379 6826 26999 41441
= 1 41438
spec 27006 24304 27007
subst 41443 41437 41402 41444 41441
subst 41410 41437 41435 41442 41445
subst 41410 41435 41412 41436 41446
subst 41410 41412 41197 41434 41447
refl 41407
law 41449
subst 41409 41402 41197 41448 41450
+ 1 41404
= 41405 41452
refl 41403
law 41454
subst 41453 41402 41197 41448 41455
subst 41406 41407 41227 41451 41456
* 168 24314
+ 41404 795
= 41458 41459
spec 27853 24305 27854
spec 41460 24305 41461
subst 41401 41403 41227 41457 41462
= 41218 795
refl 41208
law 41465
subst 41464 24114 24306 24431 41466
subst 41398 41399 41227 41463 41467
refl 41395
law 41469
subst 41397 41208 41227 41468 41470
+ 1 41218
= 41219 41472
refl 41209
law 41474
subst 41473 24776 0 24911 41475
subst 41394 41395 41389 41471 41476
subst 41394 41389 41227 41390 41477
refl 41391
law 41479
subst 41393 41209 41227 41478 41480
+ 1 41219
= 41220 41482
= 41217 1
+ 0 41206
+ 0 41216
= 41486 2
= 41216 1
+ 32357 879
* 41489 0
mul0 41489
law 41491
* 41489 41203
+ 9112 2070
* 41494 41186
* 41494 1
= 41495 41496
= 41186 1
= 41186 32387
refl 41203
law 41500
subst 41499 19543 0 20337 41501
subst 41498 32368 1597 32386 41502
subst 41498 1597 0 1599 41503
refl 41493
law 41505
subst 41497 41203 0 41504 41506
* 1 41186
= 41216 41508
= 41184 1
+ 879 32357
spec 20351 32357 20352
+ 879 31652
+ 2070 31620
= 41514 2288
refl 41513
law 41516
subst 41515 31652 32357 32449 41517
= 41184 32453
refl 41204
law 41520
subst 41519 19540 879 20376 41521
subst 41510 41513 41511 41518 41522
subst 41510 41511 41489 41512 41523
refl 41206
law 41525
subst 41509 41204 41489 41524 41526
subst 41488 41493 41490 41507 41527
subst 41488 41490 0 41492 41528
refl 41485
law 41530
subst 41487 41206 0 41529 41531
+ 1 41216
= 41217 41533
= 41215 1
* 0 41489
spec 49 41489 349
* 0 41204
* 0 41184
= 41539 48
refl 41538
law 41541
subst 41540 41204 41489 41524 41542
* 1 41184
= 41215 41544
refl 41205
law 41546
subst 41545 41203 0 41504 41547
subst 41535 41538 41536 41543 41548
subst 41535 41536 0 41537 41549
refl 41207
law 41551
subst 41534 41205 0 41550 41552
subst 41484 41485 1597 41532 41553
subst 41484 1597 0 1599 41554
refl 41210
law 41556
subst 41483 41207 0 41555 41557
subst 41388 41391 41389 41481 41558
subst 41388 41389 41227 41390 41559
refl 41214
law 41561
subst 41387 41210 41227 41560 41562
subst 41226 41304 41230 41385 41563
subst 41226 41230 41202 41303 41564
subst 41225 41214 41202 41565 41562
+ 41202 0
add0 41202
law 41568
* 39485 29616
* 39487 29618
+ 41570 41571
+ 41202 41572
+ 41231 41240
+ 35970 41574
+ 31685 41575
+ 41576 41194
+ 41576 1
= 41577 41578
= 41194 1
+ 0 41571
+ 0 41193
= 41582 2
= 41193 1
* 39728 29618
* 39730 29594
= 41586 39765
refl 41585
law 41588
subst 41587 29618 0 29737 41589
= 41193 29741
refl 41571
law 41592
subst 41591 39487 39728 39793 41593
subst 41584 41585 40035 41590 41594
subst 41584 40035 0 40037 41595
refl 41581
law 41597
subst 41583 41571 0 41596 41598
+ 1 41193
= 41194 41600
= 41192 1
= 41192 30008
refl 41570
law 41604
subst 41603 39485 0 39716 41605
subst 41602 30253 30251 30258 41606
subst 41602 30251 0 30252 41607
refl 41572
law 41609
subst 41601 41570 0 41608 41610
subst 41580 41581 1597 41599 41611
subst 41580 1597 0 1599 41612
refl 41573
law 41614
subst 41579 41572 0 41613 41615
+ 1 41194
= 41195 41617
* 41204 41204
* 41203 41203
+ 41619 41620
* 169 24110
+ 41622 24115
+ 41621 41623
= 41191 1
+ 41197 19635
+ 41197 41626
+ 31637 41627
+ 35928 34090
+ 41628 41629
+ 41231 3415
+ 41231 41631
+ 31685 41632
+ 35970 3413
+ 41633 41634
= 41635 1
+ 41627 41629
+ 31637 41637
+ 41632 41634
+ 31685 41639
= 41640 31705
= 41639 1
+ 41626 41629
+ 41197 41643
+ 41631 41634
+ 41231 41645
= 41646 41251
= 41645 1
+ 19635 41629
+ 41197 41649
+ 3415 41634
+ 41231 41651
= 41652 41251
= 41651 1
+ 19635 34090
+ 35928 41655
+ 35970 5355
= 41657 35989
spec 19770 34090 19771
refl 41656
law 41660
subst 41658 41655 41198 41659 41661
spec 38467 34090 38468
subst 41654 41656 41228 41662 41663
refl 41650
law 41665
subst 41653 41649 41228 41664 41666
+ 41631 1
+ 41231 19768
= 41668 41669
spec 41298 19635 41299
spec 41670 41629 41671
subst 41648 41650 41278 41667 41672
subst 41648 41278 41237 41283 41673
refl 41644
law 41675
subst 41647 41643 41237 41674 41676
+ 41632 1
+ 41231 41668
= 41678 41679
spec 41298 41626 41299
spec 41680 41629 41681
subst 41642 41644 41245 41677 41682
subst 41642 41245 41201 41262 41683
refl 41638
law 41685
subst 41641 41637 41201 41684 41686
+ 41633 1
+ 31685 41678
= 41688 41689
spec 31862 41627 31863
spec 41690 41629 41691
subst 41636 41638 41202 41687 41692
+ 41628 41623
+ 41633 41190
= 41695 41688
= 41190 1
+ 41629 0
add0 41629
law 41699
+ 41629 24115
+ 41634 24126
+ 41634 1
= 41702 41703
refl 41701
law 41705
subst 41704 24115 0 24435 41706
= 41190 24439
= 41189 1
* 169 24442
* 168 24444
= 41711 1
+ 36646 34745
+ 36648 4507
= 41714 1
+ 35928 34745
+ 35970 4507
= 41717 35989
refl 41716
law 41719
subst 41718 34745 34090 34790 41720
= 41714 34794
refl 41713
law 41723
subst 41722 36646 35928 36729 41724
subst 41715 41716 41629 41721 41725
spec 36736 14490 36737
subst 41712 41713 41629 41726 41727
= 41189 795
refl 41622
law 41730
subst 41729 24110 24442 24505 41731
subst 41709 41710 41629 41728 41732
refl 41623
law 41734
subst 41708 41622 41629 41733 41735
subst 41697 41701 41698 41707 41736
subst 41697 41698 41629 41700 41737
refl 41694
law 41739
subst 41696 41623 41629 41738 41740
+ 1 41190
= 41191 41742
= 41188 1
+ 41628 0
add0 41628
law 41746
+ 41628 41620
+ 41633 41187
= 41749 41688
= 41187 1
* 0 41203
* 0 41186
= 41753 48
refl 41752
law 41755
subst 41754 41203 0 41504 41756
= 41187 41508
refl 41620
law 41759
subst 41758 41203 0 41504 41760
subst 41751 41752 1348 41757 41761
subst 41751 1348 0 1630 41762
refl 41748
law 41764
subst 41750 41620 0 41763 41765
+ 1 41187
= 41188 41767
= 41185 1
* 41489 41489
* 41494 41494
= 41771 1
+ 31637 41197
+ 41773 41626
+ 31685 41231
+ 41775 1
= 41776 41267
spec 31862 41197 31863
spec 41777 41626 41778
* 32357 41489
* 879 41489
+ 41780 41781
* 9112 41494
* 2070 41494
+ 41783 41784
= 41785 1
+ 41773 41781
+ 41775 41784
= 41788 41776
= 41784 1
* 879 32357
+ 41791 19822
* 2070 9112
+ 41793 4131
= 41794 1
+ 41197 19822
+ 41231 4131
= 41797 41251
refl 41796
law 41799
subst 41798 19822 19635 20659 41800
= 41794 20663
= 41793 1
* 17 6819
* 128 8048
= 41805 1
* 406 4476
spec 8564 4476 8565
* 69 4476
* 178 3407
= 41810 7176
refl 41809
law 41812
subst 41811 69 406 2771 41813
= 1 41810
spec 8576 4476 8577
subst 41815 41809 41804 41816 41813
subst 41806 41809 41807 41814 41817
subst 41806 41807 41197 41808 41818
* 17 39943
* 128 39945
= 41821 293
refl 41820
law 41823
subst 41822 39943 6819 39982 41824
spec 19801 32357 19802
subst 41803 41820 41804 41825 41826
subst 41803 41804 41197 41819 41827
refl 41792
law 41829
subst 41802 41791 41197 41828 41830
subst 41795 41796 41626 41801 41831
* 2070 32861
+ 41793 19799
= 41833 41834
spec 20702 32357 20703
spec 41835 879 41836
subst 41790 41792 41626 41832 41837
refl 41787
law 41839
subst 41789 41781 41626 41838 41840
+ 1 41784
= 41785 41842
= 41783 1
* 32357 879
+ 32874 41845
* 9112 2070
+ 32877 41847
= 41848 1
+ 31637 41845
+ 31685 41847
= 41851 31705
= 41847 1
* 2083 879
* 5 41854
* 17 5918
= 41856 70
= 5918 1
= 5925 1
* 1797 1833
spec 14725 1833 14726
= 5931 7515
refl 4885
law 41863
subst 41862 207 1797 2027 41864
= 1 5931
spec 14736 1833 14737
subst 41866 4885 4876 41867 41864
subst 41859 4885 41860 41865 41868
subst 41859 41860 4477 41861 41869
* 147 38292
= 5943 188
refl 41871
law 41873
subst 41872 38292 4875 38314 41874
spec 31987 879 31988
subst 41858 41871 4876 41875 41876
subst 41858 4876 4477 41870 41877
refl 41855
law 41879
subst 41857 41854 4477 41878 41880
spec 32921 879 32922
subst 41853 41855 41197 41881 41882
refl 41850
law 41884
subst 41852 41845 41197 41883 41885
+ 1 41847
= 41848 41887
refl 41846
law 41889
subst 41888 32874 31637 32985 41890
subst 41849 41850 41773 41886 41891
spec 32992 879 33000
subst 41844 41846 41773 41892 41893
refl 41782
law 41895
subst 41843 41780 41773 41894 41896
subst 41786 41787 41774 41841 41897
+ 32919 19799
= 41496 41899
spec 33013 879 33014
spec 41900 41489 41901
subst 41772 41782 41774 41898 41902
subst 41772 41774 41628 41779 41903
* 41489 41204
* 41494 41184
= 41906 41496
refl 41905
law 41908
subst 41907 41204 41489 41524 41909
= 41185 41544
refl 41619
law 41912
subst 41911 41204 41489 41524 41913
subst 41769 41905 41770 41910 41914
subst 41769 41770 41628 41904 41915
refl 41621
law 41917
subst 41768 41619 41628 41916 41918
subst 41744 41748 41745 41766 41919
subst 41744 41745 41628 41747 41920
refl 41624
law 41922
subst 41743 41621 41628 41921 41923
subst 41625 41694 41630 41741 41924
subst 41625 41630 41202 41693 41925
+ 41624 41572
refl 41927
law 41928
subst 41618 41624 41202 41926 41929
subst 41196 41573 41567 41616 41930
subst 41196 41567 41202 41569 41931
subst 41196 41202 41214 41566 41932
subst 41183 0 1 3356 41933
intro 41934
mp 107 41935 6126
mp 41160 349 41936
intro 41937
+ 19575 33054
* 41939 41939
+ 19578 33058
* 41941 41941
+ 41940 41942
* 168 24988
+ 41944 25004
+ 41943 41945
* 39510 30702
* 39512 30704
+ 41947 41948
+ 41946 41949
* 41941 41939
* 41939 41941
+ 41951 41952
* 168 24992
+ 24989 41954
+ 41953 41955
* 39512 30702
* 39510 30704
+ 41957 41958
+ 41956 41959
= 41950 41960
+ 19575 33081
* 41962 41962
+ 19578 33085
* 41964 41964
+ 41963 41965
* 168 25021
+ 41967 25064
+ 41966 41968
* 39510 30727
* 39512 30729
+ 41970 41971
+ 41969 41972
= 41973 1
* 1 4477
+ 41975 41198
+ 41975 41976
+ 37051 41977
+ 33098 41978
+ 19543 33105
+ 19540 33108
* 41980 41981
* 41981 41980
+ 41982 41983
* 169 25052
+ 25741 41985
+ 41984 41986
* 39487 30747
* 39485 30749
+ 41988 41989
+ 41987 41990
* 41964 41962
* 41962 41964
+ 41992 41993
* 168 25025
+ 25022 41995
+ 41994 41996
* 39512 30727
* 39510 30729
+ 41998 41999
+ 41997 42000
= 1 42001
= 42001 1
+ 41975 41975
+ 37051 41198
+ 33098 42005
+ 42004 42006
+ 3409 3409
+ 3403 5346
+ 42008 42009
= 42010 1
+ 37051 41976
+ 33098 42012
+ 41975 42013
+ 3403 5333
+ 3409 42015
= 42016 1
+ 41975 42012
+ 33098 42018
+ 3403 5334
= 42020 33154
+ 3409 37104
+ 3409 1
+ 3406 42023
= 42022 42024
+ 3486 8
+ 5 3531
= 42026 42027
all 42028
spec 34 41975 349
spec 42029 37051 42030
spec 42025 41976 42031
refl 42019
law 42033
subst 42021 42018 41978 42032 42034
+ 3409 33154
+ 3403 42023
= 42036 42037
spec 42029 33098 42030
spec 42038 42012 42039
subst 42017 42019 41979 42035 42040
+ 41975 42006
+ 41975 42042
+ 3409 42009
+ 3409 42044
= 42045 42023
= 42044 1
+ 41975 42005
+ 33098 42048
+ 3403 5347
= 42050 33154
spec 42025 41198 42031
refl 42049
law 42053
subst 42051 42048 42012 42052 42054
spec 42038 42005 42039
subst 42047 42049 42013 42055 42056
refl 42043
law 42058
subst 42046 42042 42013 42057 42059
+ 42008 1
+ 3409 42023
= 42061 42062
+ 3486 5
+ 42064 1
= 42065 42026
all 42066
spec 23 41975 349
spec 42067 41975 42068
spec 42063 42006 42069
subst 42011 42043 42014 42060 42070
subst 42011 42014 41979 42041 42071
+ 42004 41990
+ 42008 42000
= 42074 42061
= 42000 1
+ 42006 0
add0 42006
law 42078
+ 42006 41989
+ 42009 41999
+ 42009 1
= 42081 42082
= 41999 1
= 41999 30867
refl 41989
law 42086
subst 42085 39485 0 39716 42087
subst 42084 30854 1348 30866 42088
subst 42084 1348 0 1630 42089
refl 42080
law 42091
subst 42083 41989 0 42090 42092
+ 1 41999
= 42000 42094
= 41998 1
* 39728 30880
* 39730 30882
= 42098 1
+ 35112 38848
+ 35114 38850
= 42101 1
+ 34090 38848
+ 33098 42103
+ 3413 38850
+ 3403 42105
= 42106 33154
+ 3413 37104
+ 3406 34238
= 42108 42109
spec 34244 37051 34245
spec 42110 19635 42111
refl 42104
law 42113
subst 42107 42103 42005 42112 42114
spec 35132 38848 35133
subst 42102 42104 42006 42115 42116
+ 35136 38868
+ 35138 38870
= 42119 1
+ 35112 38868
+ 35114 38870
= 42122 35130
refl 42121
law 42124
subst 42123 38868 38848 38892 42125
= 42119 38896
refl 42118
law 42128
subst 42127 35136 35112 35164 42129
subst 42120 42121 42100 42126 42130
spec 39767 30880 39768
subst 42099 42118 42100 42131 42132
subst 42099 42100 42006 42117 42133
* 39728 30747
* 39730 30727
= 42136 39765
refl 42135
law 42138
subst 42137 30747 30880 30984 42139
= 41998 30988
refl 41988
law 42142
subst 42141 39487 39728 39793 42143
subst 42096 42135 42097 42140 42144
subst 42096 42097 42006 42134 42145
refl 41990
law 42147
subst 42095 41988 42006 42146 42148
subst 42076 42080 42077 42093 42149
subst 42076 42077 42006 42079 42150
refl 42073
law 42152
subst 42075 41990 42006 42151 42153
+ 1 42000
= 42001 42155
= 41997 1
+ 42004 0
add0 42004
law 42159
+ 42004 41986
+ 42008 41996
= 42162 42061
= 41996 1
+ 0 41985
+ 0 41995
= 42166 2
= 41995 1
= 41995 795
refl 41985
law 42170
subst 42169 25052 0 25279 42171
subst 42168 3098 0 26466 42172
refl 42165
law 42174
subst 42167 41985 0 42173 42175
+ 1 41995
= 41996 42177
refl 41986
law 42179
subst 42178 25741 0 25774 42180
subst 42164 42165 1597 42176 42181
subst 42164 1597 0 1599 42182
refl 42161
law 42184
subst 42163 41986 0 42183 42185
+ 1 41996
= 41997 42187
= 41994 1
+ 41975 41983
+ 3409 41993
= 42191 42023
= 41993 1
* 879 4135
= 5792 1
* 17 4635
= 5810 1
* 748 4476
spec 9988 4476 9989
* 70 4476
= 5816 7176
refl 42200
law 42202
subst 42201 70 748 2445 42203
= 1 5816
spec 3655 4476 9998
subst 42205 42200 42196 42206 42203
subst 42197 42200 42198 42204 42207
subst 42197 42198 41975 42199 42208
* 17 40974
= 5829 293
refl 42210
law 42212
subst 42211 40974 4635 40996 42213
spec 19801 4135 19802
subst 42195 42210 42196 42214 42215
subst 42195 42196 41975 42209 42216
* 879 41980
* 2070 41964
= 42219 19799
= 41964 1
= 41964 33565
refl 41980
law 42223
subst 42222 19543 0 20337 42224
subst 42221 33516 33514 33564 42225
subst 42221 33514 4135 33515 42226
refl 42218
law 42228
subst 42220 41980 4135 42227 42229
* 1 41964
= 41993 42231
= 41962 1
+ 879 33108
+ 2070 33081
= 42235 2288
refl 42234
law 42237
subst 42236 33108 0 33600 42238
= 41962 33604
refl 41981
law 42241
subst 42240 19540 879 20376 42242
subst 42233 42234 21349 42239 42243
subst 42233 21349 879 21351 42244
refl 41983
law 42246
subst 42232 41981 879 42245 42247
subst 42193 42218 42194 42230 42248
subst 42193 42194 41975 42217 42249
refl 42190
law 42251
subst 42192 41983 41975 42250 42252
+ 1 41993
= 41994 42254
= 41992 1
* 4135 879
= 5908 1
* 1 41854
= 5919 59
refl 42259
law 42261
subst 42260 41854 4477 41878 42262
spec 33633 879 33634
subst 42258 42259 41975 42263 42264
* 4135 41981
* 5097 41962
= 42267 33631
refl 42266
law 42269
subst 42268 41981 879 42245 42270
* 1 41962
= 41992 42272
refl 41982
law 42274
subst 42273 41980 4135 42227 42275
subst 42256 42266 42257 42271 42276
subst 42256 42257 41975 42265 42277
refl 41984
law 42279
subst 42255 41982 41975 42278 42280
subst 42189 42190 42004 42253 42281
refl 41987
law 42283
subst 42188 41984 42004 42282 42284
subst 42157 42161 42158 42186 42285
subst 42157 42158 42004 42160 42286
refl 41991
law 42288
subst 42156 41987 42004 42287 42289
subst 42003 42073 42007 42154 42290
subst 42003 42007 41979 42072 42291
subst 42002 41991 41979 42292 42289
+ 41979 0
add0 41979
law 42295
* 39485 30747
* 39487 30749
+ 42297 42298
+ 41979 42299
+ 3420 41972
+ 3420 1
= 42301 42302
= 41972 1
+ 0 42298
+ 0 41971
= 42306 2
= 41971 1
* 39728 30749
* 39730 30729
= 42310 39765
refl 42309
law 42312
subst 42311 30749 0 30863 42313
= 41971 30867
refl 42298
law 42316
subst 42315 39487 39728 39793 42317
subst 42308 42309 40035 42314 42318
subst 42308 40035 0 40037 42319
refl 42305
law 42321
subst 42307 42298 0 42320 42322
+ 1 41971
= 41972 42324
= 41970 1
= 41970 30988
refl 42297
law 42328
subst 42327 39485 0 39716 42329
subst 42326 31192 31190 31197 42330
subst 42326 31190 0 31191 42331
refl 42299
law 42333
subst 42325 42297 0 42332 42334
subst 42304 42305 1597 42323 42335
subst 42304 1597 0 1599 42336
refl 42300
law 42338
subst 42303 42299 0 42337 42339
+ 1 41972
= 41973 42341
* 41981 41981
* 41980 41980
+ 42343 42344
* 169 25048
+ 42346 25053
+ 42345 42347
= 41969 1
+ 33098 19635
+ 41975 34090
+ 41975 42351
+ 37051 42352
+ 42350 42353
+ 3479 3478
= 42355 1
+ 19635 42353
+ 33098 42357
+ 3415 3478
+ 3403 42359
= 42360 33154
= 42359 1
+ 19635 42352
+ 37051 42363
+ 3415 3477
+ 3406 42365
= 42366 37104
= 42365 1
+ 19635 42351
+ 41975 42369
+ 3415 3476
+ 3409 42371
= 42372 42023
= 42371 1
+ 41975 41655
+ 3409 5355
= 42376 42023
refl 42375
law 42378
subst 42377 41655 41198 41659 42379
+ 3415 42023
+ 3409 19768
= 42381 42382
spec 20478 41975 20479
spec 42383 34090 42384
subst 42374 42375 41976 42380 42385
refl 42370
law 42387
subst 42373 42369 41976 42386 42388
spec 42383 42351 42384
subst 42368 42370 41977 42389 42390
refl 42364
law 42392
subst 42367 42363 41977 42391 42393
spec 39184 42352 39185
subst 42362 42364 41978 42394 42395
refl 42358
law 42397
subst 42361 42357 41978 42396 42398
+ 3479 1
+ 3403 19768
= 42400 42401
spec 33262 19635 33263
spec 42402 42353 42403
subst 42356 42358 41979 42399 42404
+ 42350 42347
+ 3479 41968
= 42407 42400
= 41968 1
+ 42353 0
add0 42353
law 42411
+ 42353 25053
+ 3478 25064
+ 3478 1
= 42414 42415
refl 42413
law 42417
subst 42416 25053 0 25283 42418
= 41968 25287
= 41967 1
* 169 25293
= 4473 1
* 169 25292
+ 37659 42424
= 4487 1
+ 37051 42424
= 4492 37104
= 4486 1
* 169 25290
* 169 25291
+ 42430 42431
= 4498 1
+ 41975 42431
= 4503 42023
= 4497 1
+ 42430 34745
= 4508 1
+ 41975 34745
= 4512 42023
refl 42439
law 42441
subst 42440 34745 34090 34790 42442
= 4508 34794
= 4496 1
* 1 41411
= 4578 59
refl 42446
law 42448
subst 42447 41411 4477 41431 42449
* 2982 24304
spec 28632 24304 28633
* 734 24304
= 4633 6812
refl 42453
law 42455
subst 42454 734 2982 28637 42456
= 1 4633
spec 4120 24304 28642
subst 42458 42453 42430 42459 42456
subst 42445 42453 42451 42457 42460
subst 42445 42451 42446 42452 42461
subst 42445 42446 41975 42450 42462
refl 42437
law 42464
subst 42444 42430 41975 42463 42465
subst 42438 42439 42351 42443 42466
* 168 25352
+ 4496 795
= 42468 42469
spec 27853 25290 27854
spec 42470 14490 42471
subst 42436 42437 42351 42467 42472
refl 42434
law 42474
subst 42435 42431 42351 42473 42475
+ 1 4497
= 4498 42477
refl 42432
law 42479
subst 42478 42430 41975 42463 42480
subst 42433 42434 42352 42476 42481
spec 42470 25291 42471
subst 42429 42432 42352 42482 42483
refl 42427
law 42485
subst 42428 42424 42352 42484 42486
+ 1 4486
= 4487 42488
refl 42425
law 42490
subst 42489 37659 37051 37775 42491
subst 42426 42427 42353 42487 42492
spec 37782 25292 37783
subst 42423 42425 42353 42493 42494
= 41967 795
refl 42346
law 42497
subst 42496 25048 25293 25523 42498
subst 42421 42422 42353 42495 42499
refl 42347
law 42501
subst 42420 42346 42353 42500 42502
subst 42409 42413 42410 42419 42503
subst 42409 42410 42353 42412 42504
refl 42406
law 42506
subst 42408 42347 42353 42505 42507
+ 1 41968
= 41969 42509
= 41966 1
+ 19635 33098
spec 19770 33098 19771
+ 19635 42344
+ 3415 41965
= 42515 19768
= 41965 1
* 4135 41980
* 5097 41964
= 42519 33631
refl 42518
law 42521
subst 42520 41980 4135 42227 42522
= 41965 42231
refl 42344
law 42525
subst 42524 41980 4135 42227 42526
subst 42517 42518 33908 42523 42527
subst 42517 33908 33098 33946 42528
refl 42514
law 42530
subst 42516 42344 33098 42529 42531
+ 1 41965
= 41966 42533
= 41963 1
* 879 41981
* 2070 41962
= 42537 19799
refl 42536
law 42539
subst 42538 41981 879 42245 42540
= 41963 42272
refl 42343
law 42543
subst 42542 41981 879 42245 42544
subst 42535 42536 19822 42541 42545
subst 42535 19822 19635 20659 42546
refl 42345
law 42548
subst 42534 42343 19635 42547 42549
subst 42511 42514 42512 42532 42550
subst 42511 42512 42350 42513 42551
refl 42348
law 42553
subst 42510 42345 42350 42552 42554
subst 42349 42406 42354 42508 42555
subst 42349 42354 41979 42405 42556
+ 42348 42299
refl 42558
law 42559
subst 42342 42348 41979 42557 42560
subst 41974 42300 42294 42340 42561
subst 41974 42294 41979 42296 42562
subst 41974 41979 41991 42293 42563
subst 41961 0 5 6186 42564
mp 41160 349 42565
intro 42566
mp 3254 41938 42567
intro 42568
dne 42569
subst 41137 0 128 7941 42570
mp 39501 349 42571
intro 42572
mp 3132 41114 42573
intro 42574
dne 42575
subst 39476 0 145 10694 42576
mp 35791 349 42577
intro 42578
mp 3018 39451 42579
intro 42580
dne 42581
subst 35766 0 172 16454 42582
mp 26059 349 42583
intro 42584
mp 2916 35741 42585
intro 42586
dne 42587
subst 26024 0 168 26028 42588
mp 277 349 42589
intro 42590
mp 2870 25993 42591
intro 42592
dne 42593
intro 42594
intro 42595
intro 42596
intro 42597
intro 42598
gen 42599
gen 42600
gen 42601
gen 42602
gen 42603
gen 42604
gen 42605
gen 42606
gen 42607
gen 42608
mp 292 2868 42609
intro 42610
spec 114 1 349
mp 108 42612 349
* 0 109
= 134 42614
* 128 109
= 42616 42614
imp 42617 3131
* 147 109
= 42619 135
= 147 5
imp 42620 42621
all 42622
spec 143 17 349
spec 42623 0 42624
spec 42618 1 42625
mp 42615 42626 349
intro 42627
* 128 6
= 42629 1
= 178 1
* 0 6
= 1 42632
spec 49 109 349
refl 42614
law 42635
subst 42633 42614 0 42634 42636
subst 42631 0 42614 42637 349
= 42629 293
subst 6183 5 109 349 6185
refl 134
law 42641
subst 42639 109 5 42640 42642
subst 42630 69 42614 42638 42643
mp 42615 42628 42644
mp 3188 349 42645
intro 42646
gen 42647
mp 112 42613 42648
intro 42649
dne 42650
intro 42651
intro 42652
gen 42653
gen 42654
mp 167 42611 42655
intro 42656
+ 151 2128
+ 152 2128
= 42658 42659
+ 173 5
+ 42661 1
+ 146 1
= 42662 42663
= 42661 146
imp 42664 42665
+ 2151 1
= 42667 8
= 2151 5
imp 42668 42669
all 42670
spec 40 151 349
spec 42671 152 42672
spec 42666 2128 42673
mp 42660 42674 349
intro 42675
+ 42661 148
= 42677 1
+ 146 129
+ 2152 152
= 42680 1
+ 148 18
+ 2139 2128
= 42683 1
+ 17 2585
+ 5 42685
+ 146 148
= 1 42687
= 42687 1
+ 5 147
+ 17 128
+ 42690 42691
+ 2539 2585
= 42693 1
+ 147 42691
+ 5 42695
+ 145 2585
+ 17 42697
= 42698 25
= 42697 1
+ 17 148
+ 128 2139
= 42702 129
refl 42701
law 42704
subst 42703 148 2585 2621 42705
+ 145 129
+ 128 151
= 42707 42708
+ 173 8
+ 5 2570
= 42710 42711
all 42712
spec 34 147 349
spec 42713 17 42714
spec 42709 128 42715
subst 42700 42701 42685 42706 42716
refl 42696
law 42718
subst 42699 42695 42685 42717 42719
+ 2539 1
+ 17 151
= 42721 42722
+ 128 5
+ 42724 1
+ 128 8
= 42725 42726
all 42727
spec 23 5 349
spec 42728 147 42729
spec 42723 42691 42730
subst 42694 42696 42686 42720 42731
+ 42690 2128
+ 2539 148
= 42734 42721
+ 147 1
+ 1 147
= 42736 42737
spec 15 128 349
spec 42738 17 42739
refl 42733
law 42741
subst 42735 2128 42691 42740 42742
+ 1 148
= 42687 42744
spec 2619 5 2620
refl 42659
law 42747
subst 42745 152 42690 42746 42748
subst 42689 42733 42692 42743 42749
subst 42689 42692 42686 42732 42750
subst 42688 42659 42686 42751 42748
+ 5 17
+ 2585 42753
+ 2587 42691
= 42755 1
+ 17 147
+ 5 42757
+ 128 42758
+ 128 145
+ 17 42760
+ 147 42761
= 42762 1
+ 128 42757
+ 5 42764
+ 147 42760
+ 17 42766
= 42767 25
+ 147 129
+ 128 42736
= 42769 42770
+ 145 8
+ 5 151
= 42772 42773
all 42774
spec 34 128 349
spec 42775 17 42776
spec 42771 147 42777
refl 42765
law 42779
subst 42768 42764 42685 42778 42780
+ 147 25
+ 17 42736
= 42782 42783
spec 42775 5 42776
spec 42784 42757 42785
subst 42763 42765 42686 42781 42786
+ 147 42753
+ 128 42788
+ 145 42691
+ 147 42790
= 42791 42736
= 42790 1
+ 147 17
+ 5 42794
+ 145 128
+ 17 42796
= 42797 25
spec 2619 17 2620
refl 42795
law 42800
subst 42798 42794 42757 42799 42801
+ 145 25
= 42803 42722
spec 42713 5 42714
spec 42804 17 42805
subst 42793 42795 42758 42802 42806
refl 42789
law 42808
subst 42792 42788 42758 42807 42809
+ 2587 1
+ 147 151
= 42811 42812
+ 2608 1
= 42814 42772
all 42815
spec 23 128 349
spec 42816 147 42817
spec 42813 42753 42818
subst 42756 42789 42759 42810 42819
subst 42756 42759 42686 42787 42820
+ 2585 18
+ 2587 2128
= 42823 42811
+ 1 128
= 129 42825
spec 15 17 349
spec 42826 5 42827
refl 42822
law 42829
subst 42824 18 42753 42828 42830
+ 1 2128
= 42683 42832
refl 42682
law 42834
subst 42833 148 2585 2621 42835
subst 42684 42822 42754 42831 42836
subst 42684 42754 42686 42821 42837
subst 42684 42686 42659 42752 42838
+ 1 152
= 42840 42683
+ 2139 1
= 42842 42683
= 1 152
refl 129
law 42845
subst 42844 129 18 349 42846
subst 42843 18 129 42847 42835
subst 42841 148 146 2637 42848
subst 42681 42682 42659 42839 42849
+ 1 42761
= 1 42680
+ 2539 42825
+ 2541 42690
= 42854 1
+ 1 42760
+ 17 42856
+ 5 129
= 42726 42858
+ 147 8
+ 5 42736
= 42860 42861
all 42862
spec 34 17 349
spec 42863 1 42864
spec 42859 42760 42865
+ 145 42825
+ 17 42867
+ 173 42690
+ 128 42869
= 42870 129
= 42869 1
+ 1 42796
+ 173 147
+ 5 42874
= 42875 8
spec 2572 128 2573
refl 42873
law 42878
subst 42876 42796 42760 42877 42879
+ 172 8
+ 172 1
+ 5 42882
= 42881 42883
all 42884
spec 34 145 349
spec 42885 1 42886
spec 42712 128 42887
subst 42872 42873 42856 42880 42888
refl 42868
law 42890
subst 42871 42867 42856 42889 42891
+ 2541 1
+ 128 2570
= 42893 42894
+ 152 1
= 42896 42860
all 42897
spec 23 17 349
spec 42898 145 42899
spec 42895 42825 42900
subst 42855 42868 42857 42892 42901
subst 42855 42857 42851 42866 42902
+ 2539 129
+ 2541 152
= 42905 42893
spec 42738 1 42739
refl 42904
law 42908
subst 42906 129 42825 42907 42909
= 42680 42840
refl 42679
law 42912
subst 42911 146 2539 2574 42913
subst 42681 42904 42853 42910 42914
subst 42681 42853 42851 42903 42915
subst 42852 42679 42851 42916 42913
+ 2618 42691
+ 5 173
+ 42919 2585
= 42920 1
+ 1 42790
+ 173 2585
+ 5 42923
= 42924 8
= 42923 1
+ 128 42874
= 42927 129
refl 42797
law 42929
subst 42928 42796 42760 42877 42930
+ 173 129
= 42932 42894
spec 42885 17 42886
spec 42933 128 42934
subst 42926 42797 42761 42931 42935
refl 42922
law 42937
subst 42925 42790 42761 42936 42938
+ 42919 1
= 42940 42711
spec 23 1 349
spec 22 145 42942
spec 42941 42691 42943
subst 42921 42922 42851 42939 42944
+ 2618 2128
+ 42919 148
= 42947 42940
refl 42946
law 42949
subst 42948 2128 42691 42740 42950
= 42677 42744
spec 2572 1 2573
refl 42658
law 42954
subst 42952 151 2618 42953 42955
subst 42678 42946 42918 42951 42956
subst 42678 42918 42851 42945 42957
subst 42678 42851 42679 42917 42958
subst 42678 42679 42659 42850 42959
mp 42660 42676 42960
intro 42961
intro 42962
gen 42963
gen 42964
gen 42965
gen 42966
gen 42967
gen 42968
mp 161 42657 42969
intro 42970
imp 133 89
= 135 134
= 25 128
imp 42974 89
all 42975
imp 42976 89
= 129 147
imp 42978 89
all 42979
imp 42980 89
= 134 42616
= 17 128
imp 42982 42983
imp 42981 42984
= 42736 17
imp 42986 89
all 42987
imp 42988 89
= 42616 135
= 128 5
imp 42990 42991
imp 42989 42992
all 42993
spec 140 5 349
spec 42994 17 42995
spec 42985 1 42996
= 42736 5
imp 42998 89
all 42999
imp 43000 89
imp 43001 89
= 8 147
imp 43003 89
all 43004
imp 43005 89
imp 43002 43006
spec 122 17 349
spec 43007 5 43008
mp 42972 43009 349
mp 42977 42997 43010
= 1 42629
subst 43012 134 135 349 42642
mp 42973 43011 43013
subst 6183 5 17 43014 6185
mp 37 349 43015
intro 43016
= 42736 128
imp 43018 89
all 43019
imp 43020 89
= 42616 134
= 128 17
imp 43022 43023
imp 43021 43024
= 151 17
imp 43026 89
all 43027
imp 43028 89
imp 43029 42622
all 43030
spec 140 17 349
spec 43031 5 43032
spec 43025 1 43033
mp 133 43034 349
mp 136 43035 349
mp 37 349 43036
intro 43037
mp 42972 43017 43038
intro 43039
dne 43040
intro 43041
gen 43042
gen 43043
gen 43044
mp 144 42971 43045
intro 43046
* 1 6
= 43048 0
= 147 1
= 147 42736
+ 147 0
= 1 43052
+ 128 0
add0 128
law 43055
refl 43054
law 43057
subst 43053 43054 128 43056 43058
subst 43051 0 1 3356 43059
subst 43050 129 17 349 43060
intro 43061
+ 64 1
= 43063 0
+ 406 1
= 43065 0
imp 43066 107
spec 126 64 349
spec 43067 1 43068
+ 406 5
= 43070 1
* 5 98
= 1 43072
mulS 1 5
law 43074
refl 43048
law 43076
subst 43073 43048 43063 43075 43077
subst 43071 43048 0 349 43078
mp 43064 43069 43079
mp 107 43062 43080
intro 43081
+ 42629 43048
+ 42629 0
= 43083 43084
+ 1 43072
= 43086 1623
= 43072 0
imp 43087 43088
s 128
* 17 43090
+ 1 43091
= 43092 13
= 43091 5
imp 43093 43094
all 43095
spec 46 43048 349
spec 43096 0 43097
spec 43089 42629 43098
* 147 98
+ 43100 43072
= 43101 1
* 129 6
* 152 98
= 43104 1
* 17 6
* 128 98
= 43107 1
+ 43100 0
= 1 43109
add0 42629
law 43111
refl 43084
law 43113
subst 43110 43084 42629 43112 43114
= 1 43100
refl 42629
law 43117
subst 43116 42629 43106 349 43118
subst 43108 42629 43084 43115 43119
* 1 98
= 43104 43121
refl 43103
law 43123
subst 43122 129 17 349 43124
subst 43105 43106 43084 43120 43125
+ 2381 128
+ 64 43127
+ 1 43128
= 1 43104
+ 51 5
* 42825 43131
+ 51 17
* 42690 43133
= 43134 1
+ 1 64
+ 43136 43127
+ 5 406
+ 43138 1
+ 5 43065
= 43139 43140
spec 22 64 42942
spec 43141 43127 43142
* 1 43131
* 128 43131
+ 43144 43145
* 5 43133
* 147 43133
+ 43147 43148
= 43149 1
+ 43136 43145
+ 43138 43148
= 43152 43139
= 43148 1
+ 128 2381
spec 42738 2381 42739
* 128 51
+ 43157 296
* 147 51
+ 43159 207
= 43160 1
+ 128 296
+ 147 207
= 43163 42736
refl 43162
law 43165
subst 43164 296 2381 2453 43166
+ 1 207
= 43160 43168
spec 53 128 349
refl 43158
law 43171
subst 43169 43157 128 43170 43172
subst 43161 43162 43155 43167 43173
* 147 1627
+ 43159 184
= 43175 43176
* 145 8
+ 183 188
= 43178 43179
all 43180
spec 74 128 349
spec 43181 51 43182
spec 43177 5 43183
subst 43154 43158 43155 43174 43184
subst 43154 43155 43127 43156 43185
refl 43151
law 43187
subst 43153 43145 43127 43186 43188
+ 1 43148
= 43149 43190
= 43147 1
+ 52 64
* 5 51
+ 43194 406
+ 1 406
= 43195 43196
spec 53 1 349
refl 43193
law 43199
subst 43197 52 1 43198 43200
* 5 1627
+ 43194 59
= 43202 43203
spec 74 1 349
spec 73 51 43205
spec 43204 5 43206
subst 43192 43193 43136 43201 43207
refl 43146
law 43209
subst 43191 43144 43136 43208 43210
subst 43150 43151 43137 43189 43211
* 42690 1
+ 59 184
= 43213 43214
spec 80 1 349
spec 79 128 43216
spec 43215 43131 43217
subst 43135 43146 43137 43212 43218
subst 43135 43137 43129 43143 43219
* 42825 6
* 42690 98
= 43222 43213
= 98 1
+ 5 51
= 25 42
spec 15 5 349
spec 43226 51 43227
+ 17 51
= 1 43229
= 43229 1
+ 5 0
s 43232
+ 17 0
s 43234
= 43235 109
add0 5
law 43237
refl 43233
law 43239
subst 43236 43232 5 43238 43240
addS 5 0
law 43242
subst 43231 43233 6 43241 43243
refl 43225
law 43245
subst 43230 43225 6 43244 43246
subst 43224 43225 43131 43228 43247
refl 43221
law 43249
subst 43223 6 43131 43248 43250
subst 43122 129 42825 42907 43124
subst 43105 43221 43132 43251 43252
subst 43105 43132 43129 43220 43253
subst 43130 43103 43129 43254 43124
+ 43127 43136
+ 1797 147
+ 43257 43138
= 43258 1
+ 64 128
+ 1 43260
+ 2381 43261
+ 406 147
+ 5 43263
+ 1797 43264
= 43265 1
+ 2381 43260
+ 1 43267
+ 1797 43263
+ 5 43269
= 43270 8
+ 1797 43065
+ 406 2434
= 43272 43273
spec 2492 64 2493
spec 43274 128 43275
refl 43268
law 43277
subst 43271 43267 43128 43276 43278
+ 1797 8
+ 5 2434
= 43280 43281
spec 2492 1 2493
spec 43282 43260 43283
subst 43266 43268 43129 43279 43284
+ 128 43136
+ 2381 43286
+ 147 43138
+ 1797 43288
= 43289 2434
= 43288 1
+ 128 64
+ 1 43292
+ 147 406
+ 5 43294
= 43295 8
spec 42738 64 42739
refl 43293
law 43298
subst 43296 43292 43260 43297 43299
spec 42775 1 42776
spec 42862 64 43301
subst 43291 43293 43261 43300 43302
refl 43287
law 43304
subst 43290 43286 43261 43303 43305
+ 43257 1
+ 1797 42736
= 43307 43308
spec 2529 128 2530
spec 43309 43136 43310
subst 43259 43287 43262 43306 43311
subst 43259 43262 43129 43285 43312
+ 43127 43048
+ 43257 43072
= 43315 43307
= 43072 1
= 43072 59
subst 43318 6 43131 43248 43077
subst 43317 43144 43136 43208 43319
refl 43314
law 43321
subst 43316 43048 43136 43320 43322
= 43101 43086
= 43100 1
= 43100 184
subst 43326 6 43131 43248 43118
subst 43325 43145 43127 43186 43327
refl 43083
law 43329
subst 43324 42629 43127 43328 43330
subst 43102 43314 43256 43323 43331
subst 43102 43256 43129 43313 43332
subst 43102 43129 43103 43255 43333
subst 43102 43103 43084 43126 43334
mp 43085 43099 43335
mp 43049 43082 43336
mp 43023 349 43337
intro 43338
gen 43339
mp 132 349 43340
intro 43341
dne 43342
intro 43343
intro 43344
gen 43345
gen 43346
gen 43347
mp 141 43047 43348
intro 43349
+ 5 109
= 43351 0
= 109 0
imp 43352 43353
imp 125 43354
all 43355
= 1623 0
= 0 0
imp 43357 43358
ind 125
refl 0
law 43361
intro 43362
mp 43359 43360 43363
= 9 0
nz 8
law 43366
s 18
= 43368 1
+ 17 6
= 1 43370
addS 5 1
law 43372
refl 43351
law 43374
subst 43371 43351 9 43373 43375
subst 43369 43351 0 349 43376
mp 43365 43367 43377
intro 43378
dne 43379
intro 43380
intro 43381
gen 43382
mp 43356 43364 43383
gen 43384
mp 127 43350 43385
intro 43386
= 99 5
imp 43388 89
all 43389
imp 43390 89
imp 43391 89
= 8 98
imp 43393 89
all 43394
imp 43395 89
imp 43392 43396
all 43397
imp 122 43398
all 43399
imp 92 89
imp 124 89
all 43402
imp 43403 89
imp 43401 43404
all 43405
ind 122
spec 92 1 349
mp 92 349 43408
intro 43409
dne 43410
intro 43411
gen 43412
mp 43406 43407 43413
= 25 43090
imp 43415 89
all 43416
imp 43417 89
s 147
= 8 43419
imp 43420 89
all 43421
imp 43422 89
= 8 128
imp 43424 89
all 43425
imp 43426 89
spec 105 1 349
spec 104 17 43428
= 129 5
imp 43430 89
all 43431
imp 43432 89
imp 43433 89
spec 43007 1 349
+ 43090 1
= 43436 17
imp 43437 89
all 43438
imp 43439 89
+ 43419 1
= 43441 5
imp 43442 89
all 43443
imp 43444 89
= 43441 6
imp 43446 89
all 43447
imp 43448 89
imp 43001 43449
spec 105 17 349
spec 43450 1 43451
mp 43433 43452 349
subst 43445 109 5 42640 43453
mp 43440 349 43454
intro 43455
mp 43434 43435 43456
mp 43427 43429 43457
subst 43423 109 5 42640 43458
mp 43418 349 43459
intro 43460
gen 43461
mp 112 42613 43462
intro 43463
dne 43464
mp 43396 349 43465
intro 43466
= 8 43090
imp 43468 89
all 43469
imp 43470 89
spec 92 6 349
subst 43471 0 1 3356 43472
mp 43396 349 43473
intro 43474
mp 108 43467 43475
intro 43476
dne 43477
intro 43478
gen 43479
intro 43480
gen 43481
mp 43400 43414 43482
mp 123 43387 43483
intro 43484
imp 43353 89
= 6 109
imp 43487 89
all 43488
imp 43489 89
imp 43486 43490
imp 114 43491
all 43492
imp 43358 89
= 0 109
imp 43495 89
all 43496
imp 43497 89
imp 43494 43498
ind 114
mp 43358 349 43362
intro 43501
dne 43502
intro 43503
mp 43499 43500 43504
= 109 109
spec 43488 1 349
refl 109
law 43508
mp 43506 43507 43509
intro 43510
intro 43511
intro 43512
gen 43513
mp 43493 43505 43514
mp 115 43485 43515
intro 43516
= 43436 98
imp 43518 89
all 43519
imp 43520 89
spec 43519 1 349
+ 43090 5
= 43523 109
= 1 42724
refl 25
law 43526
subst 43525 25 5 349 43527
subst 6183 5 25 43528 6185
= 43523 1
+ 51 42
s 25
s 42724
= 1 43533
= 43533 1
+ 42 51
+ 5 128
+ 43537 51
= 43538 1
+ 1 43133
+ 5 1627
+ 51 8
= 43541 43542
spec 34 1 349
spec 33 51 43544
spec 43543 17 43545
+ 1 43229
+ 128 51
+ 5 43548
= 43549 8
spec 42826 51 42827
refl 43547
law 43552
subst 43550 43229 43133 43551 43553
+ 43537 1
= 43555 42858
spec 22 17 42942
spec 43556 51 43557
subst 43539 43547 43540 43554 43558
subst 43539 43540 43531 43546 43559
s 42
= 1 43538
+ 42 0
s 43563
+ 43537 0
s 43565
= 43566 109
add0 42
law 43568
refl 43564
law 43570
subst 43567 43563 42 43569 43571
addS 42 0
law 43573
subst 43539 43564 43561 43572 43574
refl 43536
law 43576
subst 43562 43536 43561 43575 43577
= 43533 109
spec 42826 1 42827
refl 43532
law 43581
subst 43579 25 42 43580 43582
subst 43535 43561 43536 43578 43583
subst 43535 43536 43531 43560 43584
subst 43534 43532 43531 43585 43582
+ 43133 1
+ 51 128
+ 43588 5
= 43589 1
+ 51 25
+ 51 42724
= 43592 1627
refl 43591
law 43594
subst 43593 25 42 43580 43595
+ 43588 1
+ 51 129
= 43597 43598
+ 43131 1
= 43600 43542
all 43601
spec 23 51 349
spec 43602 17 43603
spec 43599 1 43604
subst 43590 43591 43531 43596 43605
= 43523 13
= 43090 1
= 1 43548
= 43548 1
s 43054
= 43611 109
add0 17
law 43613
refl 43235
law 43615
subst 43612 43234 17 43614 43616
addS 17 0
law 43618
subst 43610 43235 98 43617 43619
refl 43229
law 43621
subst 43609 43229 98 43620 43622
subst 43608 43229 43133 43551 43623
refl 99
law 43625
subst 43607 98 43133 43624 43626
subst 43530 43587 43531 43606 43627
subst 43530 43531 43532 43586 43628
subst 43524 25 5 43529 43629
mp 100 43522 43630
intro 43631
mp 43521 349 43632
intro 43633
gen 43634
mp 96 349 43635
intro 43636
dne 43637
intro 43638
gen 43639
gen 43640
mp 106 43517 43641
intro 43642
spec 90 1 349
spec 3 1 349
mp 3 43644 43645
intro 43646
gen 43647
mp 93 43643 43648
intro 43649
* 69 109
* 17 135
= 43651 43652
imp 84 43653
all 43654
* 59 0
* 5 6267
= 43656 43657
ind 84
* 69 0
= 43660 1
= 0 1
= 3386 70
= 1 3450
refl 6267
law 43665
subst 43664 6267 0 6620 43666
refl 3450
law 43668
subst 43663 0 6267 43667 43669
= 1 3386
subst 43671 3450 0 3854 43669
subst 43662 3450 43657 43670 43672
mul0 59
law 43674
subst 43661 0 43657 43673 43675
mp 43658 43659 43676
* 178 6
= 43678 1
+ 82 69
* 178 5
+ 43681 178
= 43682 1
+ 83 69
* 128 69
+ 43685 178
= 43686 1
+ 59 5
* 17 43688
+ 69 17
* 128 43690
= 43691 293
= 1 43106
mulS 5 1
law 43694
refl 135
law 43696
subst 43693 135 43688 43695 43697
refl 43689
law 43699
subst 43692 43688 135 43698 43700
= 1 43691
+ 69 1
* 128 43703
+ 43685 293
= 43704 43705
* 147 8
+ 187 184
= 43707 43708
all 43709
spec 74 17 349
spec 43710 59 43711
spec 43706 5 43712
subst 43702 43689 43684 43713 43700
subst 43687 43689 43652 43701 43714
+ 1 178
= 43682 43716
refl 43680
law 43718
subst 43717 82 83 349 43719
subst 43683 43684 43652 43715 43720
mulS 69 1
law 43722
subst 43679 43680 43652 43721 43723
intro 43724
gen 43725
mp 43655 43677 43726
gen 43727
gen 43728
mp 87 43650 43729
intro 43730
* 2128 5
= 43732 1
* 1 18
* 5 2128
= 43735 1
+ 748 64
+ 2381 406
= 43738 1
+ 70 64
+ 296 406
+ 296 1
= 43741 43742
spec 66 1 349
spec 65 5 43744
refl 43740
law 43746
subst 43743 64 59 43745 43747
= 43738 43196
spec 65 17 43744
refl 43737
law 43751
subst 43749 748 70 43750 43752
subst 43739 43740 77 43748 43753
* 5 129
+ 2381 59
= 43755 43756
spec 73 17 43205
spec 43757 5 43758
subst 43736 43737 77 43754 43759
* 2128 1
* 1 2128
= 43761 43762
spec 66 18 349
spec 43763 1 43764
subst 43733 43734 77 43760 43765
gen 43766
gen 43767
gen 43768
mp 81 43731 43769
intro 43770
* 17 43351
+ 69 134
= 43772 43773
imp 72 43774
all 43775
* 5 1623
+ 59 3450
= 43777 43778
ind 72
* 17 43232
= 43781 1
= 69 1
+ 59 0
+ 69 0
= 43785 43703
refl 43784
law 43787
subst 43786 0 3450 43672 43788
= 1 43785
add0 59
law 43791
subst 43790 43784 59 43792 43788
subst 43783 43784 43778 43789 43793
= 43781 70
add0 1
law 43796
refl 43777
law 43798
subst 43795 1623 1 43797 43799
subst 43782 59 43778 43794 43800
mp 43779 43780 43801
* 128 43370
= 43803 1
* 17 9
* 128 43368
= 43806 1
+ 68 17
* 128 18
+ 43809 128
= 43810 1
+ 71 17
+ 178 296
+ 43813 128
= 43814 1
+ 70 17
+ 69 43816
+ 296 128
+ 178 43818
+ 178 1
= 43819 43820
mulS 17 1
law 43822
subst 43012 134 43816 43823 42642
refl 43817
law 43825
subst 43821 43816 134 43824 43826
+ 43813 1
+ 178 43742
= 43828 43829
+ 214 5
+ 43831 1
+ 214 8
= 43832 43833
all 43834
spec 23 69 349
spec 43835 70 43836
spec 43830 17 43837
subst 43815 43817 43773 43827 43838
= 43810 42825
refl 43808
law 43841
subst 43840 68 71 349 43842
subst 43811 43812 43773 43839 43843
mulS 17 8
law 43845
subst 43807 43808 43773 43844 43846
= 43803 293
refl 43772
law 43849
subst 43848 43351 9 43373 43850
subst 43804 43805 43773 43847 43851
intro 43852
gen 43853
mp 43776 43802 43854
gen 43855
gen 43856
mp 75 43771 43857
intro 43858
* 109 5
= 135 43860
imp 65 43861
all 43862
= 6267 48
ind 65
= 3450 1
= 1 1466
refl 48
law 43868
subst 43867 48 0 6613 43869
subst 43866 0 48 43870 6620
mp 43864 43865 43871
= 43106 1
= 43690 1
+ 64 5
* 6 17
= 1 43876
spec 62 1 349
spec 61 5 43878
refl 43860
law 43880
subst 43877 43860 43875 43879 43881
= 43690 42
refl 43688
law 43884
subst 43883 59 64 349 43885
subst 43874 43875 43860 43882 43886
subst 43873 43688 43860 43887 43695
intro 43888
gen 43889
mp 43863 43872 43890
gen 43891
mp 67 43859 43892
intro 43893
* 6 109
+ 135 109
= 43895 43896
imp 61 43897
all 43898
* 109 0
+ 6267 0
= 43900 43901
ind 61
* 6 0
= 43904 1
+ 3450 0
= 1 43906
add0 6267
law 43908
refl 43901
law 43910
subst 43907 43901 6267 43909 43911
subst 43662 6267 43901 43912 43667
mul0 109
law 43914
subst 43905 0 43901 43913 43915
mp 43902 43903 43916
* 98 6
= 43918 1
+ 58 6
* 98 5
+ 43921 98
= 43922 1
+ 60 6
+ 69 5
+ 43925 98
= 43926 1
+ 60 5
s 43928
+ 43925 17
s 43930
= 43931 1
+ 43688 1
s 43933
+ 43690 5
s 43935
= 43936 1
+ 43688 109
+ 43690 6
+ 1 6
= 43939 43940
refl 43938
law 43942
subst 43941 43688 135 43698 43943
= 1 43939
addS 43688 1
law 43946
subst 43945 43938 43934 43947 43943
subst 43937 43938 43896 43944 43948
= 43931 109
+ 43925 1
+ 43703 5
= 43951 43952
+ 178 5
+ 43954 1
+ 43820 5
= 43955 43956
all 43957
spec 29 59 349
spec 43958 1 43959
spec 43953 5 43960
refl 43929
law 43962
subst 43950 43928 43933 43961 43963
subst 43932 43934 43896 43949 43964
addS 60 5
law 43966
subst 43927 43929 43896 43965 43967
+ 1 98
= 43922 43969
refl 43920
law 43971
subst 43970 58 60 349 43972
subst 43923 43924 43896 43968 43973
mulS 6 1
law 43975
subst 43919 43920 43896 43974 43976
intro 43977
gen 43978
mp 43899 43917 43979
gen 43980
mp 63 43894 43981
intro 43982
* 51 109
= 43984 109
imp 56 43985
all 43986
= 1352 0
ind 56
mp 43988 43989 1603
* 51 6
= 43991 1
+ 55 51
+ 1469 51
= 43994 1
+ 55 0
s 43996
+ 1469 0
s 43998
= 43999 1
s 55
s 1469
= 44002 109
refl 44001
law 44004
subst 44003 55 1 349 44005
= 43999 109
add0 55
law 44008
refl 43997
law 44010
subst 44007 43996 55 44009 44011
subst 44000 44001 109 44006 44012
addS 55 0
law 44014
subst 43995 43997 109 44013 44015
mulS 51 1
law 44017
subst 43992 43993 109 44016 44018
intro 44019
gen 44020
mp 43987 43990 44021
mp 57 43983 44022
intro 44023
= 43194 1
+ 6267 1
+ 3450 5
= 44027 1
= 44027 13
refl 44026
law 44030
subst 44029 6267 0 6620 44031
subst 44028 2 1 43645 44032
mulS 1 0
law 44034
subst 44025 44026 1 44033 44035
gen 44036
mp 54 44024 44037
intro 44038
= 42614 0
imp 49 44040
all 44041
= 1348 0
ind 49
mp 44043 44044 1630
= 42632 1
+ 48 0
+ 1466 0
= 44048 1
add0 48
law 44050
subst 44049 48 0 349 44051
mulS 0 1
law 44053
subst 44046 44047 0 44052 44054
intro 44055
gen 44056
mp 44042 44045 44057
mp 50 44039 44058
intro 44059
= 129 25
imp 44061 43023
= 42736 8
imp 44063 42621
all 44064
spec 40 17 349
spec 44065 5 44066
spec 44062 1 44067
= 42724 1
= 43537 1
spec 15 1 349
spec 14 5 44071
subst 44070 13 8 44072 349
subst 44069 42 8 44073 43580
mp 36 44068 44074
intro 44075
gen 44076
gen 44077
gen 44078
mp 47 44060 44079
intro 44080
+ 17 109
= 44082 43351
imp 44083 37
imp 38 44084
all 44085
= 43232 1623
= 5 1
imp 44087 44088
ind 38
= 17 1
= 43234 1
subst 44092 1623 1 43797 349
= 1 43234
refl 43232
law 44095
subst 44094 43232 5 43238 44096
subst 44091 43232 1 44093 44097
intro 44098
mp 44089 44090 44099
= 43532 9
inj 25 8
law 44102
+ 128 6
= 44104 1
subst 44105 43351 9 43373 349
= 1 44104
addS 17 1
law 44108
refl 44082
law 44110
subst 44107 44082 43532 44109 44111
subst 43535 44082 9 44106 44112
mp 44101 44103 44113
mp 36 349 44114
intro 44115
intro 44116
gen 44117
mp 44086 44100 44118
gen 44119
gen 44120
mp 41 44081 44121
intro 44122
+ 128 18
= 44124 1
+ 2128 5
= 44126 1
+ 42753 1
+ 42691 1
+ 17 129
= 44129 44130
spec 42728 17 42729
spec 44131 1 44132
= 44126 13
refl 19
law 44135
subst 44134 18 42753 42828 44136
subst 44127 44128 31 44133 44137
= 1 44126
+ 2128 1
+ 128 25
= 44140 44141
spec 42898 5 42899
spec 44142 1 44143
subst 44139 19 20 44144 44136
subst 44125 19 31 44138 44145
gen 44146
gen 44147
gen 44148
mp 35 44123 44149
intro 44150
+ 17 13
+ 42724 17
= 1 44153
spec 42898 1 42899
spec 42727 5 44155
refl 26
law 44157
subst 44154 26 44152 44156 44158
= 44124 129
spec 43226 1 43227
refl 20
law 44162
subst 44160 8 13 44161 44163
subst 44125 44152 26 44159 44164
subst 44127 20 26 44165 44144
gen 44166
gen 44167
gen 44168
mp 30 44151 44169
intro 44170
+ 18 109
+ 17 43351
= 44172 44173
imp 21 44174
all 44175
+ 8 0
+ 5 1623
= 44177 44178
ind 21
+ 18 0
= 44181 1
= 18 25
= 1 43232
refl 1623
law 44185
subst 44184 1623 1 43797 44186
refl 8
law 44188
subst 44183 1 1623 44187 44189
add0 8
law 44191
subst 44182 8 44178 44190 44192
mp 44179 44180 44193
+ 2128 6
= 44195 1
s 19
s 44126
= 44198 1
s 20
s 44124
= 44201 1
+ 17 9
+ 128 43368
= 44204 129
refl 44203
law 44206
subst 44205 9 43351 43376 44207
= 1 44204
addS 17 8
law 44210
subst 44209 44203 44200 44211 44207
subst 44202 44203 44173 44208 44212
= 44198 109
refl 44197
law 44215
subst 44214 19 20 349 44216
subst 44199 44200 44173 44213 44217
addS 18 1
law 44219
subst 44196 44197 44173 44218 44220
intro 44221
gen 44222
mp 44176 44194 44223
gen 44224
gen 44225
mp 24 44171 44226
intro 44227
+ 109 5
= 43351 44229
imp 14 44230
all 44231
= 1623 2
ind 14
= 43232 1
+ 0 5
= 1 44236
refl 2
law 44238
subst 44237 2 1 43645 44239
subst 44235 1 2 44240 43797
mp 44233 44234 44241
= 43370 1
s 13
+ 6 17
= 1 44245
spec 11 1 349
spec 10 5 44247
refl 44229
law 44249
subst 44246 44229 44244 44248 44250
= 43368 109
refl 9
law 44253
subst 44252 8 13 349 44254
subst 43369 44244 44229 44251 44255
subst 44243 9 44229 44256 43373
intro 44257
gen 44258
mp 44232 44242 44259
gen 44260
mp 16 44228 44261
intro 44262
+ 6 109
s 43351
= 44264 44265
imp 10 44266
all 44267
+ 109 0
s 1623
= 44269 44270
ind 10
+ 6 0
= 44273 1
subst 43487 1 1623 44187 43509
add0 109
law 44276
subst 44274 109 44270 44275 44277
mp 44271 44272 44278
+ 98 6
= 44280 1
s 7
+ 98 5
s 44283
= 44284 1
s 9
s 43368
= 44287 109
refl 44286
law 44289
subst 44288 9 43351 43376 44290
= 44284 109
refl 44282
law 44293
subst 44292 7 9 349 44294
subst 44285 44286 44265 44291 44295
addS 6 1
law 44297
subst 44281 44282 44265 44296 44298
intro 44299
gen 44300
mp 44268 44279 44301
gen 44302
mp 12 44263 44303
intro 44304
+ 0 109
= 44306 109
imp 3 44307
all 44308
= 1597 0
ind 3
mp 44310 44311 1599
+ 0 6
= 44313 1
s 2
s 44236
= 44316 109
refl 44315
law 44318
subst 44317 2 1 349 44319
addS 0 1
law 44321
subst 44314 44315 109 44320 44322
intro 44323
gen 44324
mp 44309 44312 44325
mp 4 44305 44326"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) :=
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
