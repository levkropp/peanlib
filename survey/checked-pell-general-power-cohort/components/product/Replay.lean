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
+ 5 6
* 21 21
+ 9 10
* 23 23
* 1 24
+ 22 25
s 3
* 0 24
+ 27 28
= 26 29
+ 13 14
* 31 31
+ 17 18
* 33 33
* 1 34
+ 32 35
* 0 34
+ 27 37
= 36 38
s 5
+ 40 18
= 41 1
bot
imp 42 43
all 44
imp 45 43
s 13
+ 47 18
= 48 10
imp 49 43
all 50
imp 51 43
v n10
+ 53 0
+ 6 9
+ 14 17
* 55 56
* 54 57
s 58
+ 59 18
+ 1 5
+ 10 13
* 61 62
= 60 63
imp 64 43
all 65
imp 66 43
imp 52 67
imp 46 68
imp 39 69
imp 30 70
imp 20 71
imp 16 72
imp 12 73
imp 8 74
imp 4 75
all 76
all 77
all 78
all 79
all 80
all 81
all 82
all 83
all 84
all 85
* 5 10
* 1 13
+ 87 88
* 6 14
* 9 17
+ 90 91
* 0 92
* 9 14
* 6 17
+ 94 95
* 53 96
+ 93 97
+ 89 98
s 99
+ 100 18
* 1 10
* 5 13
+ 102 103
* 53 92
* 0 96
+ 105 106
+ 104 107
= 101 108
imp 109 43
all 110
imp 111 43
imp 52 112
imp 46 113
imp 39 114
imp 30 115
imp 20 116
imp 16 117
imp 12 118
imp 8 119
imp 4 120
all 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
all 130
s 9
+ 132 18
= 133 6
imp 134 43
all 135
imp 136 43
s 17
+ 138 18
= 139 14
imp 140 43
all 141
imp 142 43
* 5 14
* 1 17
+ 144 145
* 6 13
+ 11 147
+ 146 148
s 149
+ 150 18
* 1 14
* 5 17
+ 152 153
* 6 10
* 9 13
+ 155 156
+ 154 157
= 151 158
imp 159 43
all 160
imp 161 43
imp 143 162
imp 52 163
imp 137 164
imp 46 165
imp 20 166
imp 16 167
imp 12 168
imp 8 169
all 170
all 171
all 172
all 173
all 174
all 175
all 176
all 177
imp 178 43
imp 131 179
imp 180 43
imp 181 43
imp 86 182
imp 183 43"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
= 8 0
imp 198 177
all 199
all 200
* 17 179
* 5 179
= 202 203
imp 204 37
imp 112 205
all 206
all 207
all 208
all 205
all 210
all 211
= 59 0
= 5 0
imp 178 214
imp 213 215
all 216
all 217
imp 172 214
imp 213 219
all 220
all 221
+ 51 1
= 223 17
imp 224 89
all 225
imp 226 89
= 223 5
imp 228 89
all 229
imp 230 89
= 223 69
imp 232 89
all 233
imp 234 89
imp 231 235
imp 227 236
all 237
all 238
* 5 5
= 223 240
imp 241 89
all 242
imp 243 89
imp 178 244
all 245
v n5
* 247 122
= 248 0
* 107 17
= 250 0
+ 107 17
* 252 252
* 8 8
* 122 254
+ 253 255
* 247 254
+ 51 257
= 256 258
v n6
s 260
+ 261 1
= 262 247
imp 263 89
all 264
imp 265 89
= 252 0
imp 267 89
imp 268 198
imp 266 269
imp 259 270
imp 213 271
imp 251 272
imp 249 273
all 274
all 275
all 276
all 277
all 278
all 279
= 7 17
imp 281 89
all 282
imp 283 89
= 223 18
imp 285 89
all 286
imp 287 89
imp 284 288
all 289
all 290
imp 186 284
all 292
all 293
* 17 17
s 295
+ 296 1
= 297 240
imp 298 89
all 299
imp 300 89
imp 301 172
all 302
all 303
v n9
v n8
* 305 306
= 307 0
v n7
* 309 260
= 310 0
+ 309 260
* 312 312
+ 247 122
* 314 314
* 306 315
+ 313 316
* 305 315
+ 51 318
= 317 319
* 306 254
+ 253 321
* 305 254
+ 51 323
= 322 324
s 309
+ 326 1
= 327 306
imp 328 89
all 329
imp 330 89
s 107
+ 332 1
= 333 122
imp 334 89
all 335
imp 336 89
v n10
+ 338 305
+ 260 247
* 340 18
* 339 341
s 342
+ 343 1
+ 306 309
+ 122 107
* 345 346
= 344 347
imp 348 89
all 349
imp 350 89
imp 337 351
imp 331 352
imp 325 353
imp 320 354
imp 213 355
imp 251 356
imp 249 357
imp 311 358
imp 308 359
all 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
imp 284 177
imp 213 371
all 372
all 373
* 309 122
* 306 107
+ 375 376
* 260 17
* 247 5
+ 378 379
* 305 380
* 247 17
* 260 5
+ 382 383
* 338 384
+ 381 385
+ 377 386
s 387
+ 388 1
* 306 122
* 309 107
+ 390 391
* 338 380
* 305 384
+ 393 394
+ 392 395
= 389 396
imp 397 89
all 398
imp 399 89
imp 337 400
imp 331 401
imp 325 402
imp 320 403
imp 213 404
imp 251 405
imp 249 406
imp 311 407
imp 308 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
all 417
all 418
s 247
+ 420 1
= 421 260
imp 422 89
all 423
imp 424 89
* 309 17
* 306 5
+ 426 427
* 260 107
+ 248 429
+ 428 430
s 431
+ 432 1
* 306 17
* 309 5
+ 434 435
* 260 122
* 247 107
+ 437 438
+ 436 439
= 433 440
imp 441 89
all 442
imp 443 89
imp 284 444
imp 337 445
imp 425 446
imp 331 447
imp 213 448
imp 251 449
imp 249 450
imp 311 451
all 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
imp 460 89
imp 419 461
imp 462 89
hyp
mp 370 464 464
mp 419 464 464
mp 460 466 464
intro 467
mp 463 465 468
intro 469
intro 470
= 260 0
= 122 0
= 17 0
= 223 440
imp 475 89
all 476
imp 477 89
= 433 51
imp 479 89
all 480
imp 481 89
* 305 17
+ 376 483
* 260 247
+ 485 375
+ 484 486
s 487
+ 488 1
= 489 51
imp 490 89
all 491
imp 492 89
= 489 5
imp 494 89
all 495
imp 496 89
imp 231 497
imp 493 498
* 260 1
+ 435 500
+ 438 141
+ 501 502
* 305 122
* 338 107
+ 504 505
* 306 247
+ 310 507
+ 506 508
s 509
+ 510 1
= 511 17
imp 512 89
all 513
imp 514 89
= 511 5
imp 516 89
all 517
imp 518 89
imp 103 519
imp 515 520
all 521
* 309 1
+ 383 523
* 122 107
+ 525 382
+ 524 526
s 527
spec 120 528 464
spec 522 51 529
spec 499 503 530
= 528 51
= 432 1
imp 533 497
spec 105 528 464
spec 534 51 535
* 1 17
+ 537 427
+ 538 430
s 539
= 540 51
= 1 309
refl 260
law 543
subst 542 260 0 464 544
* 0 17
+ 546 427
* 1 122
+ 548 429
+ 547 549
s 550
= 551 51
= 1 247
refl 122
law 554
subst 553 122 0 464 555
* 0 122
+ 557 500
+ 547 558
s 559
= 560 51
= 1 107
refl 17
law 563
subst 562 17 0 464 564
* 306 1
+ 546 566
* 260 0
+ 557 568
+ 567 569
s 570
= 571 51
= 1 5
refl 1
law 574
subst 573 1 0 464 575
* 306 0
+ 546 577
+ 578 569
s 579
= 580 179
* 0 5
* 309 0
+ 582 583
* 0 107
* 247 0
+ 585 586
+ 584 587
= 579 1
+ 0 0
add0 0
law 591
+ 0 587
+ 0 569
= 594 2
= 569 1
+ 0 586
+ 0 568
= 598 2
mul0 247
law 600
refl 597
law 602
subst 599 586 0 601 603
+ 1 568
= 569 605
spec 49 107 464
refl 587
law 608
subst 606 585 0 607 609
subst 596 597 590 604 610
subst 596 590 0 592 611
refl 593
law 613
subst 595 587 0 612 614
+ 1 569
= 579 616
= 578 1
+ 0 583
+ 0 577
= 620 2
mul0 309
law 622
refl 619
law 624
subst 621 583 0 623 625
+ 1 577
= 578 627
spec 49 5 464
refl 584
law 630
subst 628 582 0 629 631
subst 618 619 590 626 632
subst 618 590 0 592 633
refl 588
law 635
subst 617 584 0 634 636
subst 589 593 590 615 637
subst 589 590 0 592 638
s 588
refl 640
law 641
subst 581 588 0 639 642
subst 572 0 1 576 643
subst 561 0 17 565 644
subst 552 0 122 556 645
subst 541 0 260 545 646
mp 532 536 647
mp 482 531 648
+ 434 437
+ 650 1
= 651 440
imp 652 89
all 653
imp 654 89
= 223 650
imp 656 89
all 657
imp 658 89
* 305 107
* 309 247
+ 660 661
= 223 662
imp 663 89
all 664
imp 665 89
+ 662 1
= 667 5
imp 668 89
all 669
imp 670 89
imp 671 231
imp 666 672
imp 103 231
imp 227 674
all 675
+ 435 438
spec 120 51 464
spec 676 677 678
spec 673 503 679
+ 434 1
= 681 650
imp 682 89
all 683
imp 684 89
= 223 434
imp 686 89
all 687
imp 688 89
= 223 660
imp 690 89
all 691
imp 692 89
+ 660 1
= 694 5
imp 695 89
all 696
imp 697 89
imp 698 231
imp 693 699
spec 676 435 678
spec 700 677 701
= 223 306
imp 703 89
all 704
imp 705 89
= 223 305
imp 707 89
all 708
imp 709 89
* 305 5
= 223 711
imp 712 89
all 713
imp 714 89
imp 231 715
imp 710 716
spec 238 309 464
spec 717 5 718
= 223 326
imp 720 89
all 721
imp 722 89
s 306
= 223 724
imp 725 89
all 726
imp 727 89
+ 724 1
= 729 5
imp 730 89
all 731
imp 732 89
imp 733 231
imp 728 734
spec 676 261 678
spec 735 309 736
= 2 309
imp 738 89
all 739
imp 740 89
= 223 6
imp 742 89
all 743
imp 744 89
imp 97 745
spec 161 0 464
spec 746 260 747
spec 97 260 464
mp 741 748 749
mp 723 737 750
mp 331 751 464
mp 706 719 752
= 223 154
imp 754 89
all 755
imp 756 89
imp 172 231
imp 757 758
spec 676 179 678
spec 759 5 760
spec 746 1 747
spec 97 1 464
mp 97 762 763
mp 745 761 764
mp 284 765 464
mp 227 753 766
mp 689 702 767
= 677 677
spec 683 438 464
refl 677
law 771
mp 769 770 772
intro 773
mp 685 768 774
mp 659 680 775
= 677 503
= 650 1
imp 778 671
spec 105 677 464
spec 779 503 780
+ 434 64
+ 782 439
= 650 783
+ 434 582
* 1 107
+ 437 786
+ 785 787
= 650 788
+ 437 48
+ 785 790
= 650 791
+ 434 48
* 0 0
+ 437 794
+ 793 795
= 650 796
* 5 309
* 107 247
+ 798 799
+ 435 794
+ 438 794
+ 801 802
+ 434 794
+ 804 795
= 1 805
= 805 1
+ 798 802
* 17 306
+ 809 795
+ 809 1
= 810 811
= 795 1
+ 799 0
add0 799
law 815
+ 799 794
* 122 260
+ 818 794
+ 818 1
= 819 820
mul0 0
law 822
refl 817
law 824
subst 821 794 0 823 825
+ 1 794
= 795 827
* 1 260
= 500 829
spec 66 247 464
spec 830 107 831
refl 802
law 833
subst 828 438 799 832 834
subst 813 817 814 826 835
subst 813 814 799 816 836
refl 808
law 838
subst 812 802 799 837 839
+ 1 795
= 805 841
= 804 1
+ 798 0
add0 798
law 845
+ 798 794
+ 809 794
= 848 811
refl 847
law 850
subst 849 794 0 823 851
= 804 827
* 1 306
= 566 854
spec 66 309 464
spec 855 5 856
refl 801
law 858
subst 853 435 798 857 859
subst 843 847 844 852 860
subst 843 844 798 846 861
refl 803
law 863
subst 842 801 798 862 864
subst 807 808 800 840 865
subst 806 803 800 866 864
+ 798 438
+ 809 437
= 869 811
refl 868
law 871
subst 870 438 799 832 872
+ 1 437
= 650 874
subst 875 435 798 857 772
subst 778 868 800 873 876
subst 778 800 803 867 877
subst 797 0 1 576 878
subst 792 0 17 565 879
subst 789 0 122 556 880
subst 784 0 260 545 881
mp 777 781 882
mp 655 776 883
mp 478 649 884
intro 885
= 70 0
= 7 107
imp 888 89
all 889
imp 890 89
imp 891 177
imp 887 892
spec 373 5 464
spec 893 1 894
mp 213 895 464
mp 284 896 464
mp 177 886 897
intro 898
* 122 1
= 900 0
= 7 247
imp 902 89
all 903
imp 904 89
imp 905 177
imp 901 906
spec 373 107 464
spec 907 17 908
mp 251 909 464
mp 337 910 464
mp 474 899 911
intro 912
= 500 0
= 7 309
imp 915 89
all 916
imp 917 89
imp 918 177
imp 914 919
spec 373 247 464
spec 920 122 921
mp 249 922 464
mp 425 923 464
mp 473 913 924
intro 925
= 566 0
= 7 305
imp 928 89
all 929
imp 930 89
imp 931 177
imp 927 932
spec 373 309 464
spec 933 260 934
mp 311 935 464
mp 331 936 464
mp 472 926 937
intro 938
intro 939
intro 940
intro 941
intro 942
intro 943
intro 944
intro 945
gen 946
gen 947
gen 948
gen 949
gen 950
gen 951
gen 952
gen 953
mp 460 471 954
intro 955
+ 347 1
= 957 396
imp 958 89
all 959
imp 960 89
= 389 347
imp 962 89
all 963
imp 964 89
+ 507 504
+ 391 378
* 338 967
v n11
+ 429 426
* 969 970
+ 968 971
+ 966 972
s 973
+ 974 1
+ 305 306
* 976 314
= 975 977
imp 978 89
all 979
imp 980 89
+ 977 1
= 982 5
imp 983 89
all 984
imp 985 89
= 975 5
imp 987 89
all 988
imp 989 89
imp 986 990
imp 981 991
+ 379 900
* 305 993
* 122 5
* 247 1
+ 995 996
* 306 997
+ 994 998
+ 967 999
* 305 260
* 338 247
+ 1001 1002
* 969 392
v n12
* 1005 377
+ 1004 1006
+ 1003 1007
s 1008
+ 1009 1
= 1010 17
imp 1011 89
all 1012
imp 1013 89
= 1010 5
imp 1015 89
all 1016
imp 1017 89
imp 103 1018
imp 1014 1019
all 1020
* 312 252
* 306 993
* 305 997
+ 1023 1024
+ 970 1025
s 1026
spec 120 1027 464
spec 1021 1022 1028
spec 992 1000 1029
= 389 343
imp 1031 89
all 1032
imp 1033 89
+ 969 338
* 1035 1022
s 1036
= 975 1037
imp 1038 89
all 1039
imp 1040 89
+ 1037 1
= 1042 5
imp 1043 89
all 1044
imp 1045 89
imp 1046 990
imp 1041 1047
* 314 8
* 976 1049
s 1050
spec 1021 1051 1028
spec 1048 1022 1052
+ 387 1
= 1054 342
imp 1055 89
all 1056
imp 1057 89
+ 973 1
= 1059 5
imp 1060 89
all 1061
imp 1062 89
= 975 6
imp 1064 89
all 1065
imp 1066 89
imp 1063 1067
spec 161 1026 464
spec 1068 1050 1069
+ 1026 999
= 1071 1050
spec 1056 999 464
+ 548 376
+ 1074 386
+ 1075 395
= 1076 342
+ 557 566
+ 1078 386
+ 1079 395
= 1080 342
+ 557 577
+ 1082 386
+ 1083 395
= 1084 1
* 122 306
* 1 1086
* 122 305
* 1 1088
* 247 306
* 1 1090
* 247 305
* 1 1092
* 5 1086
* 5 1088
* 5 1090
* 5 1092
+ 1096 1097
+ 1095 1098
+ 1094 1099
+ 1093 1100
+ 1091 1101
+ 1089 1102
+ 1087 1103
= 1 342
= 342 1
+ 306 305
* 1 247
* 5 122
* 5 247
+ 1109 1110
+ 1108 1111
+ 548 1112
* 1107 1113
+ 305 338
* 5 260
* 17 247
* 17 260
+ 1117 1118
+ 1116 1119
+ 1110 1120
* 1115 1121
= 1122 1
+ 1094 1096
+ 1091 1124
+ 1087 1125
+ 1095 1097
+ 1093 1127
+ 1089 1128
+ 1126 1129
* 260 305
* 5 1131
* 17 1092
* 17 1131
+ 1133 1134
+ 1132 1135
+ 1097 1136
* 247 338
* 5 1138
* 260 338
* 5 1140
* 17 1138
* 17 1140
+ 1142 1143
+ 1141 1144
+ 1139 1145
+ 1137 1146
= 1147 1
+ 1125 1129
+ 1087 1149
+ 1136 1146
+ 1097 1151
+ 1097 1
= 1152 1153
= 1151 1
+ 1089 1101
+ 1091 1156
+ 1139 1
+ 1132 1158
+ 1132 1
+ 1139 1160
= 1159 1161
* 309 338
* 17 1163
+ 1164 8
+ 1164 1
+ 5 1166
= 1165 1167
all 1168
spec 34 1091 464
spec 1169 1089 1170
spec 1162 1101 1171
+ 1124 1129
+ 1091 1173
+ 1135 1146
+ 1132 1175
= 1176 1160
= 1175 1
+ 1093 1099
+ 1089 1179
+ 1094 1180
+ 1134 1143
+ 1142 1182
+ 1141 1183
+ 1139 1184
+ 1133 1185
= 1186 1
+ 1094 1179
+ 1089 1188
+ 1133 1184
+ 1139 1190
= 1191 1158
+ 1141 1
+ 1133 1193
+ 1133 1
+ 1141 1195
= 1194 1196
* 107 1140
+ 1198 8
+ 1198 1
+ 5 1200
= 1199 1201
all 1202
spec 34 1094 464
spec 1203 1093 1204
spec 1197 1099 1205
refl 1189
law 1207
subst 1192 1188 1101 1206 1208
+ 1133 1158
+ 1139 1195
= 1210 1211
spec 1203 1089 1204
spec 1212 1179 1213
subst 1187 1189 1156 1209 1214
+ 1096 1129
+ 1094 1216
+ 1134 1146
+ 1133 1218
= 1219 1195
= 1218 1
+ 1096 1128
+ 1089 1222
+ 1134 1145
+ 1139 1224
= 1225 1158
= 1224 1
+ 1096 1127
+ 1093 1228
+ 1134 1144
+ 1141 1230
= 1231 1193
+ 1142 1
+ 1134 1233
+ 1134 1
+ 1142 1235
= 1234 1236
* 107 1163
+ 1238 8
+ 1238 1
+ 5 1240
= 1239 1241
all 1242
spec 34 1096 464
spec 1243 1095 1244
spec 1237 1097 1245
refl 1229
law 1247
subst 1232 1228 1099 1246 1248
+ 1134 1193
+ 1141 1235
= 1250 1251
spec 1243 1093 1244
spec 1252 1127 1253
subst 1227 1229 1179 1249 1254
refl 1223
law 1256
subst 1226 1222 1179 1255 1257
+ 1134 1158
+ 1139 1235
= 1259 1260
spec 1243 1089 1244
spec 1261 1128 1262
subst 1221 1223 1180 1258 1263
refl 1217
law 1265
subst 1220 1216 1180 1264 1266
+ 1135 1
+ 1133 1235
= 1268 1269
+ 1198 5
+ 1271 1
= 1272 1199
all 1273
spec 23 1094 464
spec 1274 1096 1275
spec 1270 1129 1276
subst 1178 1217 1181 1267 1277
subst 1178 1181 1156 1215 1278
refl 1174
law 1280
subst 1177 1173 1156 1279 1281
+ 1136 1
+ 1132 1268
= 1283 1284
+ 1164 5
+ 1286 1
= 1287 1165
all 1288
spec 23 1091 464
spec 1289 1124 1290
spec 1285 1129 1291
subst 1155 1174 1157 1282 1292
subst 1155 1157 1103 1172 1293
refl 1150
law 1295
subst 1154 1149 1103 1294 1296
+ 1137 1
+ 1097 1283
= 1298 1299
+ 1143 5
+ 1301 1
+ 1143 8
= 1302 1303
all 1304
spec 23 1087 464
spec 1305 1125 1306
spec 1300 1129 1307
subst 1148 1150 1104 1297 1308
* 306 1113
* 305 1113
+ 1310 1311
* 305 1121
* 338 1121
+ 1313 1314
= 1315 1
+ 1126 1311
+ 1137 1314
= 1318 1298
= 1314 1
* 305 548
* 305 1112
+ 1321 1322
* 338 1110
* 338 1120
+ 1324 1325
= 1326 1
+ 1089 1322
+ 1139 1325
= 1329 1158
= 1325 1
* 305 1108
* 305 1111
+ 1332 1333
* 338 1116
* 338 1119
+ 1335 1336
= 1337 1
+ 1093 1333
+ 1141 1336
= 1340 1193
= 1336 1
* 305 1109
* 305 1110
+ 1343 1344
* 338 1117
* 338 1118
+ 1346 1347
= 1348 1
+ 1095 1344
+ 1142 1347
= 1351 1233
= 1347 1
* 305 247
* 5 1354
* 338 260
* 17 1356
= 1357 70
* 338 1
* 1 338
= 1359 1360
spec 66 305 464
spec 1361 247 1362
refl 1355
law 1364
subst 1358 1354 1092 1363 1365
* 5 305
* 1367 247
* 17 338
* 1369 1
* 17 1359
= 1370 1371
* 143 1
* 107 59
= 1373 1374
all 1375
spec 86 5 464
spec 1376 305 1377
spec 1372 247 1378
* 711 247
* 338 17
* 1381 260
= 1382 829
spec 1361 5 1362
refl 1380
law 1385
subst 1383 711 1367 1384 1386
= 1 1382
* 1381 1
* 338 70
= 1389 1390
* 969 5
* 1392 1
* 969 59
= 1393 1394
all 1395
spec 86 305 464
spec 1396 5 1397
spec 1391 247 1398
subst 1388 1380 1344 1399 1386
subst 1353 1380 1368 1387 1400
subst 1353 1368 1355 1379 1401
subst 1353 1355 1097 1366 1402
refl 1350
law 1404
subst 1352 1344 1097 1403 1405
+ 1 1347
= 1348 1407
= 1346 1
* 5 504
* 17 1002
= 1411 70
spec 1361 122 1362
refl 1410
law 1414
subst 1412 504 1088 1413 1415
* 1367 122
spec 1372 122 1378
* 711 122
* 1381 247
= 1420 1108
refl 1419
law 1422
subst 1421 711 1367 1384 1423
= 1 1420
spec 1391 122 1398
subst 1425 1419 1343 1426 1423
subst 1409 1419 1417 1424 1427
subst 1409 1417 1410 1418 1428
subst 1409 1410 1095 1416 1429
refl 1345
law 1431
subst 1408 1343 1095 1430 1432
subst 1349 1350 1127 1406 1433
+ 1117 1
* 338 1435
+ 1346 1359
= 1436 1437
* 969 8
* 969 1
+ 1392 1440
= 1439 1441
all 1442
spec 74 305 464
spec 1443 1109 1444
spec 1438 1110 1445
subst 1342 1345 1127 1434 1446
refl 1339
law 1448
subst 1341 1333 1127 1447 1449
+ 1 1336
= 1337 1451
= 1335 1
* 1 1354
* 5 1356
= 1455 59
refl 1454
law 1457
subst 1456 1354 1092 1363 1458
* 1 305
* 1460 247
* 5 338
* 1462 1
* 5 1359
= 1463 1464
spec 86 1 464
spec 85 305 1466
spec 1465 247 1467
* 305 1
* 1469 247
* 338 5
* 1471 260
= 1472 829
spec 1361 1 1362
refl 1470
law 1475
subst 1473 1469 1460 1474 1476
= 1 1472
* 1471 1
* 338 59
= 1479 1480
spec 1396 1 1397
spec 1481 247 1482
subst 1478 1470 1332 1483 1476
subst 1453 1470 1461 1477 1484
subst 1453 1461 1454 1468 1485
subst 1453 1454 1093 1459 1486
refl 1334
law 1488
subst 1452 1332 1093 1487 1489
subst 1338 1339 1128 1450 1490
+ 1116 1
* 338 1492
+ 1335 1359
= 1493 1494
spec 1443 1108 1444
spec 1495 1111 1496
subst 1331 1334 1128 1491 1497
refl 1328
law 1499
subst 1330 1322 1128 1498 1500
+ 1 1325
= 1326 1502
= 1324 1
* 1 504
* 5 1002
= 1506 59
refl 1505
law 1508
subst 1507 504 1088 1413 1509
* 1460 122
spec 1465 122 1467
* 1469 122
* 1471 247
= 1514 1108
refl 1513
law 1516
subst 1515 1469 1460 1474 1517
= 1 1514
spec 1481 122 1482
subst 1519 1513 1321 1520 1517
subst 1504 1513 1511 1518 1521
subst 1504 1511 1505 1512 1522
subst 1504 1505 1089 1510 1523
refl 1323
law 1525
subst 1503 1321 1089 1524 1526
subst 1327 1328 1129 1501 1527
+ 1110 1
* 338 1529
+ 1324 1359
= 1530 1531
spec 1443 548 1444
spec 1532 1112 1533
subst 1320 1323 1129 1528 1534
refl 1317
law 1536
subst 1319 1311 1129 1535 1537
+ 1 1314
= 1315 1539
= 1313 1
* 306 548
* 306 1112
+ 1542 1543
* 305 1120
+ 1344 1545
= 1546 1
+ 1087 1543
+ 1097 1545
= 1549 1153
= 1545 1
* 306 1108
* 306 1111
+ 1552 1553
* 305 1116
* 305 1119
+ 1555 1556
= 1557 1
+ 1091 1553
+ 1132 1556
= 1560 1160
= 1556 1
* 306 1109
* 306 1110
+ 1563 1564
* 305 1117
* 305 1118
+ 1566 1567
= 1568 1
+ 1094 1564
+ 1133 1567
= 1571 1195
= 1567 1
* 5 507
* 17 1001
= 1575 70
= 1469 1460
spec 66 306 464
spec 1577 247 1578
refl 1574
law 1580
subst 1576 507 1090 1579 1581
* 5 306
* 1583 247
* 17 305
* 1585 1
* 17 1469
= 1586 1587
spec 1376 306 1377
spec 1588 247 1589
* 427 247
* 483 260
= 1592 829
spec 1577 5 1578
refl 1591
law 1595
subst 1593 427 1583 1594 1596
= 1 1592
* 483 1
* 305 70
= 1599 1600
all 1481
spec 86 306 464
spec 1602 5 1603
spec 1601 247 1604
subst 1598 1591 1564 1605 1596
subst 1573 1591 1584 1597 1606
subst 1573 1584 1574 1590 1607
subst 1573 1574 1096 1582 1608
refl 1570
law 1610
subst 1572 1564 1096 1609 1611
+ 1 1567
= 1568 1613
= 1566 1
* 5 390
* 17 1354
= 1617 70
spec 1577 122 1578
refl 1616
law 1620
subst 1618 390 1086 1619 1621
* 1583 122
spec 1588 122 1589
* 427 122
* 483 247
= 1626 1108
refl 1625
law 1628
subst 1627 427 1583 1594 1629
= 1 1626
spec 1601 122 1604
subst 1631 1625 1563 1632 1629
subst 1615 1625 1623 1630 1633
subst 1615 1623 1616 1624 1634
subst 1615 1616 1094 1622 1635
refl 1565
law 1637
subst 1614 1563 1094 1636 1638
subst 1569 1570 1124 1612 1639
* 305 1435
+ 1566 1469
= 1641 1642
* 338 8
+ 1471 1359
= 1644 1645
all 1646
spec 74 306 464
spec 1647 1109 1648
spec 1643 1110 1649
subst 1562 1565 1124 1640 1650
refl 1559
law 1652
subst 1561 1553 1124 1651 1653
+ 1 1556
= 1557 1655
= 1555 1
* 1 507
* 5 1001
= 1659 59
refl 1658
law 1661
subst 1660 507 1090 1579 1662
* 854 247
* 1367 1
* 5 1469
= 1665 1666
spec 85 306 1466
spec 1667 247 1668
* 566 247
* 711 260
= 1671 829
spec 1577 1 1578
refl 1670
law 1674
subst 1672 566 854 1673 1675
= 1 1671
* 711 1
* 305 59
= 1678 1679
spec 1602 1 1603
spec 1680 247 1681
subst 1677 1670 1552 1682 1675
subst 1657 1670 1664 1676 1683
subst 1657 1664 1658 1669 1684
subst 1657 1658 1091 1663 1685
refl 1554
law 1687
subst 1656 1552 1091 1686 1688
subst 1558 1559 1125 1654 1689
* 305 1492
+ 1555 1469
= 1691 1692
spec 1647 1108 1648
spec 1693 1111 1694
subst 1551 1554 1125 1690 1695
refl 1548
law 1697
subst 1550 1543 1125 1696 1698
+ 1 1545
= 1546 1700
= 1344 1
* 1 390
= 1355 59
refl 1703
law 1705
subst 1704 390 1086 1619 1706
* 854 122
spec 1667 122 1668
* 566 122
= 1380 1108
refl 1710
law 1712
subst 1711 566 854 1673 1713
= 1 1380
spec 1680 122 1681
subst 1715 1710 1542 1716 1713
subst 1702 1710 1708 1714 1717
subst 1702 1708 1703 1709 1718
subst 1702 1703 1087 1707 1719
refl 1544
law 1721
subst 1701 1542 1087 1720 1722
subst 1547 1548 1126 1699 1723
* 305 1529
+ 1344 1469
= 1725 1726
spec 1647 548 1648
spec 1727 1112 1728
subst 1541 1544 1126 1724 1729
refl 1312
law 1731
subst 1540 1310 1126 1730 1732
subst 1316 1317 1130 1538 1733
* 1115 1
+ 1469 1359
= 1735 1736
+ 338 5
* 1738 1
+ 1359 59
= 1739 1740
all 1741
spec 80 306 464
spec 1742 305 1743
spec 1737 1113 1744
subst 1123 1312 1130 1734 1745
subst 1123 1130 1104 1309 1746
* 1107 1049
* 1115 341
= 1749 1735
= 341 1
+ 122 247
* 1752 13
+ 247 260
+ 5 17
* 1754 1755
= 1756 1
+ 548 1109
+ 1108 1110
+ 1758 1759
+ 1110 1117
+ 1116 1118
+ 1761 1762
= 1763 1
+ 1109 1759
+ 548 1765
+ 1117 1762
+ 1110 1767
= 1768 1529
+ 1117 1492
+ 1116 1435
= 1770 1771
* 107 260
+ 1773 8
+ 1773 1
+ 5 1775
= 1774 1776
all 1777
spec 34 1109 464
spec 1778 1108 1779
spec 1772 1110 1780
refl 1766
law 1782
subst 1769 1765 1112 1781 1783
+ 1761 1
+ 1110 1435
= 1785 1786
+ 1118 5
+ 1788 1
+ 1118 8
= 1789 1790
all 1791
spec 23 548 464
spec 1792 1109 1793
spec 1787 1759 1794
subst 1764 1766 1113 1784 1795
* 122 13
* 247 13
+ 1797 1798
* 247 1755
* 260 1755
+ 1800 1801
= 1802 1
+ 1758 1798
+ 1761 1801
= 1805 1785
= 1801 1
+ 996 379
+ 383 378
= 1809 1
+ 1108 379
+ 1116 378
= 1812 1492
spec 830 5 831
refl 1811
law 1815
subst 1813 379 1110 1814 1816
+ 1 378
= 1809 1818
spec 830 1 831
refl 1808
law 1821
subst 1819 996 1108 1820 1822
subst 1810 1811 1759 1817 1823
* 260 8
+ 383 500
= 1825 1826
* 309 8
+ 435 523
= 1828 1829
all 1830
spec 74 247 464
spec 1831 1 1832
spec 1827 5 1833
subst 1807 1808 1759 1824 1834
refl 1804
law 1836
subst 1806 1798 1759 1835 1837
+ 1 1801
= 1802 1839
= 1800 1
+ 900 995
+ 379 382
= 1843 1
+ 548 995
+ 1110 382
= 1846 1529
= 996 1108
spec 66 122 464
spec 1848 5 1849
refl 1845
law 1851
subst 1847 995 1109 1850 1852
+ 1 382
= 1843 1854
spec 1848 1 1849
refl 1842
law 1857
subst 1855 900 548 1856 1858
subst 1844 1845 1758 1853 1859
* 247 8
+ 379 996
= 1861 1862
all 1827
spec 74 122 464
spec 1864 1 1865
spec 1863 5 1866
subst 1841 1842 1758 1860 1867
refl 1799
law 1869
subst 1840 1797 1758 1868 1870
subst 1803 1804 1760 1838 1871
* 1754 1
+ 996 500
= 1873 1874
+ 260 5
* 1876 1
+ 500 59
= 1877 1878
all 1879
spec 80 122 464
spec 1880 247 1881
spec 1875 13 1882
subst 1757 1799 1760 1872 1883
subst 1757 1760 1113 1796 1884
* 1752 8
* 1754 18
= 1887 1873
= 25 42
spec 15 5 464
spec 1889 1 1890
refl 1886
law 1892
subst 1888 8 13 1891 1893
* 1 18
= 341 1895
+ 260 1
+ 1 260
= 1897 1898
spec 15 247 464
spec 1899 122 1900
refl 1049
law 1902
subst 1896 314 1752 1901 1903
subst 1751 1886 1753 1894 1904
subst 1751 1753 1113 1885 1905
refl 1748
law 1907
subst 1750 1049 1113 1906 1908
* 1 341
= 342 1910
+ 338 1
+ 1 338
= 1912 1913
spec 15 305 464
spec 1914 306 1915
refl 1050
law 1917
subst 1911 976 1107 1916 1918
subst 1106 1748 1114 1909 1919
subst 1106 1114 1104 1747 1920
subst 1105 1050 1104 1921 1918
+ 1095 1096
+ 1093 1923
+ 1087 1924
+ 1094 1097
+ 1091 1926
+ 1089 1927
+ 1925 1928
+ 1142 1134
+ 1141 1930
+ 1097 1931
+ 1133 1143
+ 1132 1933
+ 1139 1934
+ 1932 1935
= 1936 1
+ 1924 1928
+ 1087 1938
+ 1931 1935
+ 1097 1940
= 1941 1153
= 1940 1
+ 1091 1100
+ 1089 1944
+ 1093 1945
+ 1133 1183
+ 1132 1947
+ 1139 1948
+ 1141 1949
= 1950 1
+ 1093 1944
+ 1089 1952
+ 1141 1948
+ 1139 1954
= 1955 1158
+ 1141 1160
+ 1132 1193
= 1957 1958
* 309 969
* 17 1960
+ 1961 8
+ 1961 1
+ 5 1963
= 1962 1964
all 1965
spec 34 1093 464
spec 1966 1091 1967
spec 1959 1100 1968
refl 1953
law 1970
subst 1956 1952 1102 1969 1971
+ 1141 1158
+ 1139 1193
= 1973 1974
spec 1966 1089 1967
spec 1975 1944 1976
subst 1951 1953 1103 1972 1977
+ 1923 1928
+ 1093 1979
+ 1930 1935
+ 1141 1981
= 1982 1193
= 1981 1
+ 1094 1098
+ 1091 1985
+ 1089 1986
+ 1095 1987
+ 1133 1182
+ 1132 1989
+ 1139 1990
+ 1142 1991
= 1992 1
+ 1095 1986
+ 1089 1994
+ 1142 1990
+ 1139 1996
= 1997 1158
= 1996 1
+ 1095 1985
+ 1091 2000
+ 1142 1989
+ 1132 2002
= 2003 1160
+ 1142 1195
+ 1133 1233
= 2005 2006
* 260 969
* 107 2008
+ 2009 8
+ 2009 1
+ 5 2011
= 2010 2012
all 2013
spec 34 1095 464
spec 2014 1094 2015
spec 2007 1098 2016
refl 2001
law 2018
subst 2004 2000 1100 2017 2019
+ 1142 1160
+ 1132 1233
= 2021 2022
spec 2014 1091 2015
spec 2023 1985 2024
subst 1999 2001 1944 2020 2025
refl 1995
law 2027
subst 1998 1994 1944 2026 2028
+ 1142 1158
+ 1139 1233
= 2030 2031
spec 2014 1089 2015
spec 2032 1986 2033
subst 1993 1995 1945 2029 2034
+ 1096 1928
+ 1095 2036
+ 1134 1935
+ 1142 2038
= 2039 1233
= 2038 1
+ 1096 1927
+ 1089 2042
+ 1134 1934
+ 1139 2044
= 2045 1158
= 2044 1
+ 1096 1926
+ 1091 2048
+ 1134 1933
+ 1132 2050
= 2051 1160
+ 1134 1195
= 2053 1269
spec 1243 1094 1244
spec 2054 1097 2055
refl 2049
law 2057
subst 2052 2048 1985 2056 2058
+ 1134 1160
+ 1132 1235
= 2060 2061
spec 1243 1091 1244
spec 2062 1926 2063
subst 2047 2049 1986 2059 2064
refl 2043
law 2066
subst 2046 2042 1986 2065 2067
spec 1261 1927 1262
subst 2041 2043 1987 2068 2069
refl 2037
law 2071
subst 2040 2036 1987 2070 2072
+ 1930 1
= 2074 1236
+ 2009 5
+ 2076 1
= 2077 2010
all 2078
spec 23 1095 464
spec 2079 1096 2080
spec 2075 1928 2081
subst 1984 2037 1988 2073 2082
subst 1984 1988 1945 2035 2083
refl 1980
law 2085
subst 1983 1979 1945 2084 2086
+ 1931 1
+ 1141 2074
= 2088 2089
+ 1961 5
+ 2091 1
= 2092 1962
all 2093
spec 23 1093 464
spec 2094 1923 2095
spec 2090 1928 2096
subst 1943 1980 1946 2087 2097
subst 1943 1946 1103 1978 2098
refl 1939
law 2100
subst 1942 1938 1103 2099 2101
+ 1932 1
+ 1097 2088
= 2103 2104
spec 1305 1924 1306
spec 2105 1928 2106
subst 1937 1939 1104 2102 2107
+ 1925 999
+ 1932 395
= 2110 2103
= 395 1
+ 1089 1097
+ 1091 1094
+ 2113 2114
+ 1139 1143
+ 1132 1133
+ 2116 2117
= 2118 1
+ 1097 2114
+ 1089 2120
+ 1143 2117
+ 1139 2122
= 2123 1158
= 2122 1
+ 1097 1094
+ 1091 2126
+ 1143 1133
+ 1132 2128
= 2129 1160
+ 1143 1
+ 1 1143
= 2131 2132
spec 15 1097 464
spec 2133 1094 2134
refl 2127
law 2136
subst 2130 2126 1926 2135 2137
+ 1143 1160
+ 1132 2131
= 2139 2140
* 107 1960
+ 2142 8
+ 2142 1
+ 5 2144
= 2143 2145
all 2146
spec 34 1097 464
spec 2147 1091 2148
spec 2141 1094 2149
subst 2125 2127 1927 2138 2150
refl 2121
law 2152
subst 2124 2120 1927 2151 2153
+ 2116 1
+ 1139 2131
= 2155 2156
* 17 2008
+ 2158 5
+ 2159 1
+ 2158 8
= 2160 2161
all 2162
spec 23 1089 464
spec 2163 1097 2164
spec 2157 2114 2165
subst 2119 2121 1928 2154 2166
+ 2113 998
+ 2116 394
= 2169 2155
= 394 1
+ 1108 1109
* 306 2172
+ 1116 1117
* 305 2174
= 2175 1
+ 1552 1563
+ 1555 1566
= 2178 1
+ 1091 1563
+ 1132 1566
= 2181 1160
refl 2180
law 2183
subst 2182 1563 1094 1636 2184
+ 1 1566
= 2178 2186
refl 2177
law 2188
subst 2187 1552 1091 1686 2189
subst 2179 2180 2114 2185 2190
spec 1693 1109 1694
subst 2176 2177 2114 2191 2192
= 394 1469
= 384 1
+ 1109 1108
+ 1 1117
= 1435 2197
spec 15 1109 464
spec 2198 1108 2199
+ 1109 996
+ 1117 383
= 2202 1435
refl 2201
law 2204
subst 2203 996 1108 1820 2205
+ 1 383
= 384 2207
refl 997
law 2209
subst 2208 995 1109 1850 2210
subst 2195 2201 2196 2206 2211
subst 2195 2196 2172 2200 2212
refl 998
law 2214
subst 2194 997 2172 2213 2215
subst 2171 2173 2114 2193 2216
refl 2168
law 2218
subst 2170 998 2114 2217 2219
+ 1 394
= 395 2221
= 393 1
+ 548 1110
* 305 2224
+ 1110 1118
* 338 2226
= 2227 1
+ 1321 1344
+ 1324 1347
= 2230 1
+ 1089 1344
+ 1139 1347
= 2233 1158
refl 2232
law 2235
subst 2234 1344 1097 1403 2236
= 2230 1407
refl 2229
law 2239
subst 2238 1321 1089 1524 2240
subst 2231 2232 2113 2237 2241
spec 1532 1110 1533
subst 2228 2229 2113 2242 2243
= 393 1359
= 380 1
+ 1110 548
+ 1118 1
+ 1 1118
= 2248 2249
spec 15 1110 464
spec 2250 548 2251
+ 1110 900
+ 1118 379
= 2254 2248
refl 2253
law 2256
subst 2255 900 548 1856 2257
+ 1 379
= 380 2259
refl 993
law 2261
subst 2260 379 1110 1814 2262
subst 2246 2253 2247 2258 2263
subst 2246 2247 2224 2252 2264
refl 994
law 2266
subst 2245 993 2224 2265 2267
subst 2223 2225 2113 2244 2268
refl 999
law 2270
subst 2222 994 2113 2269 2271
subst 2112 2168 2115 2220 2272
subst 2112 2115 1928 2167 2273
refl 2109
law 2275
subst 2111 999 1928 2274 2276
+ 1 395
= 1084 2278
+ 585 583
+ 2280 1025
= 1083 1
+ 0 1925
spec 3 1925 464
+ 0 1025
+ 0 386
= 2286 2
= 386 1
+ 1087 1096
+ 1093 1095
+ 2289 2290
+ 1097 1134
+ 1141 1142
+ 2292 2293
= 2294 1
+ 1096 2290
+ 1087 2296
+ 1134 2293
+ 1097 2298
= 2299 1153
= 2298 1
+ 1096 1095
+ 1093 2302
+ 1134 1142
+ 1141 2304
= 2305 1193
+ 1 1134
= 1235 2307
spec 15 1096 464
spec 2308 1095 2309
refl 2303
law 2311
subst 2306 2302 1923 2310 2312
spec 1252 1095 1253
subst 2301 2303 1924 2313 2314
refl 2297
law 2316
subst 2300 2296 1924 2315 2317
+ 2292 1
+ 1097 1235
= 2319 2320
spec 1305 1096 1306
spec 2321 2290 2322
subst 2295 2297 1925 2318 2323
+ 2289 1024
+ 2292 385
= 2326 2319
= 385 1
* 305 2172
* 338 2174
= 2330 1
+ 1332 1343
+ 1335 1346
= 2333 1
+ 1093 1343
+ 1141 1346
= 2336 1193
refl 2335
law 2338
subst 2337 1343 1095 1430 2339
+ 1 1346
= 2333 2341
refl 2332
law 2343
subst 2342 1332 1093 1487 2344
subst 2334 2335 2290 2340 2345
spec 1495 1109 1496
subst 2331 2332 2290 2346 2347
= 385 1359
refl 1024
law 2350
subst 2349 997 2172 2213 2351
subst 2328 2329 2290 2348 2352
refl 2325
law 2354
subst 2327 1024 2290 2353 2355
+ 1 385
= 386 2357
= 381 1
* 306 2224
* 305 2226
= 2361 1
+ 1542 1564
+ 1344 1567
= 2364 1
+ 1087 1564
+ 1097 1567
= 2367 1153
refl 2366
law 2369
subst 2368 1564 1096 1609 2370
= 2364 1613
refl 2363
law 2373
subst 2372 1542 1087 1720 2374
subst 2365 2366 2289 2371 2375
spec 1727 1110 1728
subst 2362 2363 2289 2376 2377
= 381 1469
refl 1023
law 2380
subst 2379 993 2224 2265 2381
subst 2359 2360 2289 2378 2382
refl 1025
law 2384
subst 2358 1023 2289 2383 2385
subst 2288 2325 2291 2356 2386
subst 2288 2291 1925 2324 2387
refl 2285
law 2389
subst 2287 1025 1925 2388 2390
+ 1 386
= 1083 2392
= 1082 1
= 1082 627
refl 2280
law 2396
subst 2395 585 0 607 2397
subst 2394 619 590 626 2398
subst 2394 590 0 592 2399
refl 2281
law 2401
subst 2393 2280 0 2400 2402
subst 2282 2285 2283 2391 2403
subst 2282 2283 1925 2284 2404
+ 2281 999
refl 2406
law 2407
subst 2279 2281 1925 2405 2408
subst 1085 2109 1929 2277 2409
subst 1085 1929 1104 2108 2410
subst 1085 1104 1050 1922 2411
subst 1081 0 17 565 2412
subst 1077 0 260 545 2413
mp 1072 1073 2414
intro 2415
mp 1058 1070 2416
mp 1034 1053 2417
* 338 305
= 2419 0
* 306 309
= 2421 0
= 485 0
= 525 0
* 345 345
* 340 340
* 305 2426
+ 2425 2427
* 338 2426
+ 51 2429
= 2428 2430
* 346 346
* 25 25
* 305 2433
+ 2432 2434
* 338 2433
+ 51 2436
= 2435 2437
= 729 305
imp 2439 89
all 2440
imp 2441 89
s 122
+ 2443 1
= 2444 247
imp 2445 89
all 2446
imp 2447 89
* 312 130
* 1035 2449
s 2450
+ 2451 1
= 2452 977
imp 2453 89
all 2454
imp 2455 89
imp 2448 2456
imp 2442 2457
imp 2438 2458
imp 2431 2459
imp 887 2460
imp 2424 2461
imp 2423 2462
imp 2422 2463
imp 2420 2464
* 969 338
= 2466 0
* 976 976
* 338 313
+ 2468 2469
* 969 313
+ 51 2471
= 2470 2472
* 338 254
+ 315 2474
* 969 254
+ 51 2476
= 2475 2477
s 305
+ 2479 1
= 2480 338
imp 2481 89
all 2482
imp 2483 89
+ 1005 969
* 345 18
* 2485 2486
s 2487
+ 2488 1
* 339 340
= 2489 2490
imp 2491 89
all 2492
imp 2493 89
imp 425 2494
imp 2484 2495
imp 2478 2496
imp 2473 2497
imp 213 2498
imp 249 2499
imp 311 2500
imp 308 2501
imp 2467 2502
all 2503
* 1005 969
= 2505 0
= 378 0
* 339 339
* 969 2425
+ 2508 2509
* 1005 2425
+ 51 2511
= 2510 2512
+ 260 17
* 2514 2514
+ 2515 2476
* 1005 254
+ 51 2517
= 2516 2518
s 338
+ 2520 1
= 2521 969
imp 2522 89
all 2523
imp 2524 89
= 333 309
imp 2526 89
all 2527
imp 2528 89
v n13
+ 2530 1005
* 976 18
* 2531 2532
s 2533
+ 2534 1
+ 309 107
* 1035 2536
= 2535 2537
imp 2538 89
all 2539
imp 2540 89
imp 2529 2541
imp 2525 2542
imp 2519 2543
imp 2513 2544
imp 213 2545
imp 2507 2546
imp 2422 2547
imp 2420 2548
imp 2506 2549
all 2550
all 2551
* 2530 1005
= 2553 0
* 1035 1035
* 1005 2468
+ 2555 2556
* 2530 2468
+ 51 2558
= 2557 2559
+ 253 2517
* 2530 254
+ 51 2562
= 2561 2563
s 969
+ 2565 1
= 2566 1005
imp 2567 89
all 2568
imp 2569 89
v n14
+ 2571 2530
* 339 18
* 2572 2573
s 2574
+ 2575 1
* 2485 346
= 2576 2577
imp 2578 89
all 2579
imp 2580 89
imp 337 2581
imp 2570 2582
imp 2564 2583
imp 2560 2584
imp 213 2585
imp 251 2586
imp 308 2587
imp 2467 2588
imp 2554 2589
all 2590
all 2591
all 2592
* 2571 2530
= 2594 0
* 338 122
= 2596 0
* 2485 2485
+ 338 122
* 2599 2599
* 2530 2600
+ 2598 2601
* 2571 2600
+ 51 2603
= 2602 2604
+ 253 2562
* 2571 254
+ 51 2607
= 2606 2608
s 1005
+ 2610 1
= 2611 2530
imp 2612 89
all 2613
imp 2614 89
v n15
+ 2616 2571
+ 969 247
* 2618 18
* 2617 2619
s 2620
+ 2621 1
* 2531 346
= 2622 2623
imp 2624 89
all 2625
imp 2626 89
imp 337 2627
imp 2615 2628
imp 2609 2629
imp 2605 2630
imp 213 2631
imp 251 2632
imp 2597 2633
imp 2506 2634
imp 2595 2635
all 2636
all 2637
all 2638
all 2639
* 2616 2571
= 2641 0
* 2531 2531
* 2571 315
+ 2643 2644
* 2616 315
+ 51 2646
= 2645 2647
+ 253 2607
* 2616 254
+ 51 2650
= 2649 2651
s 2530
+ 2653 1
= 2654 2571
imp 2655 89
all 2656
imp 2657 89
v n16
+ 2659 2616
* 2660 341
s 2661
+ 2662 1
* 2572 346
= 2663 2664
imp 2665 89
all 2666
imp 2667 89
imp 337 2668
imp 2658 2669
imp 2652 2670
imp 2648 2671
imp 213 2672
imp 251 2673
imp 249 2674
imp 2554 2675
imp 2642 2676
all 2677
all 2678
all 2679
all 2680
all 2681
* 2659 2616
= 2683 0
* 2571 260
= 2685 0
+ 2571 260
* 2687 2687
+ 2688 2646
* 2659 315
+ 51 2690
= 2689 2691
+ 253 2650
* 2659 254
+ 51 2694
= 2693 2695
= 327 2616
imp 2697 89
all 2698
imp 2699 89
v n17
+ 2701 2659
* 2702 341
s 2703
+ 2704 1
+ 2616 309
* 2706 346
= 2705 2707
imp 2708 89
all 2709
imp 2710 89
imp 337 2711
imp 2700 2712
imp 2696 2713
imp 2692 2714
imp 213 2715
imp 251 2716
imp 249 2717
imp 2686 2718
imp 2684 2719
all 2720
all 2721
all 2722
all 2723
all 2724
all 2725
* 2701 2659
= 2727 0
+ 313 2690
* 2701 315
+ 51 2730
= 2729 2731
+ 253 2694
* 2701 254
+ 51 2734
= 2733 2735
v n18
+ 2737 2701
* 2738 341
s 2739
+ 2740 1
= 2741 347
imp 2742 89
all 2743
imp 2744 89
imp 337 2745
imp 331 2746
imp 2736 2747
imp 2732 2748
imp 213 2749
imp 251 2750
imp 249 2751
imp 311 2752
imp 2728 2753
all 2754
all 2755
all 2756
all 2757
all 2758
all 2759
all 2760
* 2737 306
= 2762 0
* 2737 315
+ 51 2764
= 317 2765
* 2737 254
+ 51 2767
= 322 2768
v n19
+ 2770 305
* 2771 341
s 2772
+ 2773 1
= 2774 347
imp 2775 89
all 2776
imp 2777 89
imp 337 2778
imp 331 2779
imp 2769 2780
imp 2766 2781
imp 213 2782
imp 251 2783
imp 249 2784
imp 311 2785
imp 2763 2786
all 2787
all 2788
all 2789
all 2790
all 2791
all 2792
all 2793
all 2794
spec 369 305 464
spec 2795 306 2796
spec 2761 309 2797
spec 2726 260 2798
spec 2682 247 2799
spec 2640 122 2800
spec 2593 107 2801
spec 2552 17 2802
spec 2504 5 2803
spec 2465 1 2804
mp 308 2805 464
mp 311 2806 464
mp 249 2807 464
mp 251 2808 464
mp 213 2809 464
mp 320 2810 464
mp 325 2811 464
mp 331 2812 464
mp 337 2813 464
mp 351 2418 2814
mp 965 1030 2815
+ 1022 999
= 2817 1000
spec 959 999 464
+ 306 1
* 2820 346
+ 2821 395
+ 390 786
+ 2823 395
= 2822 2824
+ 306 0
* 2826 123
+ 2827 395
+ 390 48
+ 2829 395
= 2828 2830
+ 122 0
* 2826 2832
+ 2833 395
= 2834 1
* 107 309
+ 1097 2836
+ 1094 2837
+ 1091 2838
+ 1089 2839
+ 391 794
+ 2841 999
+ 390 794
+ 2843 395
= 1 2844
= 2844 1
+ 2836 1928
+ 1086 1935
= 2848 1
+ 2836 1927
+ 1089 2850
+ 1086 1934
+ 1139 2852
= 2853 1158
= 2852 1
+ 2836 1926
+ 1091 2856
+ 1086 1933
+ 1132 2858
= 2859 1160
= 2858 1
+ 2836 1097
+ 1094 2862
+ 1086 1143
+ 1133 2864
= 2865 1195
+ 1086 1
+ 1 1086
= 2867 2868
spec 15 2836 464
spec 2869 1097 2870
refl 2863
law 2872
subst 2866 2862 2837 2871 2873
+ 1086 1195
+ 1133 2867
= 2875 2876
+ 1092 8
+ 1092 1
+ 5 2879
= 2878 2880
all 2881
spec 34 2836 464
spec 2882 1094 2883
spec 2877 1097 2884
subst 2861 2863 2838 2874 2885
refl 2857
law 2887
subst 2860 2856 2838 2886 2888
+ 1086 1160
+ 1132 2867
= 2890 2891
spec 2882 1091 2883
spec 2892 1926 2893
subst 2855 2857 2839 2889 2894
refl 2851
law 2896
subst 2854 2850 2839 2895 2897
+ 1086 1158
+ 1139 2867
= 2899 2900
spec 2882 1089 2883
spec 2901 1927 2902
subst 2849 2851 2840 2898 2903
+ 2836 999
+ 1086 395
= 2906 2867
refl 2905
law 2908
subst 2907 999 1928 2274 2909
= 2844 2278
= 2843 1
+ 2836 0
add0 2836
law 2914
+ 2836 794
+ 1086 794
= 2917 2867
refl 2916
law 2919
subst 2918 794 0 823 2920
= 2843 827
spec 855 107 856
refl 2841
law 2924
subst 2922 391 2836 2923 2925
subst 2912 2916 2913 2921 2926
subst 2912 2913 2836 2915 2927
refl 2842
law 2929
subst 2911 2841 2836 2928 2930
subst 2846 2905 2847 2910 2931
subst 2846 2847 2840 2904 2932
subst 2845 2842 2840 2933 2930
= 2834 2278
+ 309 0
+ 107 0
* 2936 2937
= 2833 1
* 309 2937
* 306 2832
= 2941 566
add0 107
law 2943
refl 2940
law 2945
subst 2942 2937 107 2944 2946
* 1 2832
= 2833 2948
add0 309
law 2950
refl 2938
law 2952
subst 2949 2936 309 2951 2953
subst 2939 2940 391 2947 2954
subst 2939 391 2836 2923 2955
+ 2938 999
refl 2957
law 2958
subst 2935 2938 2836 2956 2959
subst 2835 2905 2847 2910 2960
subst 2835 2847 2840 2904 2961
subst 2835 2840 2842 2934 2962
subst 2831 0 17 565 2963
subst 2825 0 260 545 2964
mp 2818 2819 2965
intro 2966
mp 961 2816 2967
intro 2968
mp 474 2969 911
intro 2970
mp 472 2971 937
intro 2972
intro 2973
intro 2974
intro 2975
intro 2976
intro 2977
intro 2978
intro 2979
intro 2980
gen 2981
gen 2982
gen 2983
gen 2984
gen 2985
gen 2986
gen 2987
gen 2988
gen 2989
gen 2990
mp 419 956 2991
intro 2992
imp 214 89
= 64 0
spec 217 1 464
spec 216 5 2996
* 5 17
= 2998 1
= 1 69
= 70 537
spec 66 5 464
spec 3001 1 3002
refl 59
law 3004
subst 3000 59 64 3003 3005
subst 2999 59 0 464 3006
mp 2995 2997 3007
= 0 5
= 0 1
imp 3010 89
imp 231 3011
spec 175 0 464
spec 3012 5 3013
mp 227 3014 766
= 1 17
refl 5
law 3017
subst 3016 5 0 464 3018
mp 3009 3015 3019
intro 3020
mp 2994 3008 3021
intro 3022
intro 3023
gen 3024
gen 3025
mp 374 2993 3026
intro 3027
= 306 0
imp 3029 89
= 305 0
= 2521 305
imp 3032 89
all 3033
imp 3034 89
= 314 0
= 223 347
imp 3037 89
all 3038
imp 3039 89
= 344 51
imp 3041 89
all 3042
imp 3043 89
= 1042 51
imp 3045 89
all 3046
imp 3047 89
imp 231 1046
imp 3048 3049
* 2485 347
s 3051
+ 3052 1
= 3053 17
imp 3054 89
all 3055
imp 3056 89
= 3053 5
imp 3058 89
all 3059
imp 3060 89
imp 103 3061
imp 3057 3062
all 3063
spec 120 1051 464
spec 3064 51 3065
spec 3050 1022 3066
= 1051 51
= 343 1
imp 3069 1046
spec 105 1051 464
spec 3070 51 3071
* 339 1895
s 3073
= 3074 51
= 1 340
refl 314
law 3077
subst 3076 314 0 464 3078
* 0 18
* 339 3080
s 3081
= 3082 179
* 0 8
* 976 3084
= 3081 1
* 1107 0
mul0 1107
law 3088
* 1107 3084
* 1115 3080
= 3091 1735
= 3080 1
* 0 13
spec 49 13 464
= 3080 48
refl 3084
law 3097
subst 3096 8 13 1891 3098
subst 3093 3094 0 3095 3099
refl 3090
law 3101
subst 3092 3084 0 3100 3102
* 1 3080
= 3081 3104
refl 3085
law 3106
subst 3105 976 1107 1916 3107
subst 3086 3090 3087 3103 3108
subst 3086 3087 0 3089 3109
s 3085
refl 3111
law 3112
subst 3083 3085 0 3110 3113
subst 3075 0 314 3079 3114
mp 3068 3072 3115
mp 3044 3067 3116
= 957 347
imp 3118 89
all 3119
imp 3120 89
= 223 977
imp 3122 89
all 3123
imp 3124 89
imp 986 231
imp 3125 3126
spec 676 1022 678
spec 3127 1022 3128
= 223 346
imp 3130 89
all 3131
imp 3132 89
= 223 345
imp 3134 89
all 3135
imp 3136 89
= 223 976
imp 3138 89
all 3139
imp 3140 89
* 976 5
= 223 3142
imp 3143 89
all 3144
imp 3145 89
imp 231 3146
imp 3141 3147
spec 238 312 464
spec 3148 252 3149
+ 305 5
= 223 3151
imp 3152 89
all 3153
imp 3154 89
imp 931 3155
spec 290 309 464
spec 3156 260 3157
mp 331 3158 464
mp 3137 3150 3159
+ 247 5
= 223 3161
imp 3162 89
all 3163
imp 3164 89
imp 905 3165
spec 290 107 464
spec 3166 17 3167
mp 337 3168 464
mp 3133 3160 3169
mp 3040 3129 3170
= 1022 1022
= 347 1
imp 3173 986
spec 105 1022 464
spec 3174 1022 3175
refl 1022
law 3177
mp 3172 3176 3178
mp 3121 3171 3179
mp 3040 3117 3180
intro 3181
= 2566 338
imp 3183 89
all 3184
imp 3185 89
= 346 0
imp 3187 89
= 25 0
imp 3188 3189
imp 3186 3190
imp 2438 3191
imp 887 3192
imp 2424 3193
imp 2420 3194
= 2611 969
imp 3196 89
all 3197
imp 3198 89
imp 3036 89
imp 3200 198
imp 3199 3201
imp 2478 3202
imp 213 3203
imp 249 3204
imp 2467 3205
all 3206
= 2654 1005
imp 3208 89
all 3209
imp 3210 89
= 2514 0
imp 3212 89
imp 3213 198
imp 3211 3214
imp 2519 3215
imp 213 3216
imp 2507 3217
imp 2506 3218
all 3219
all 3220
s 2571
+ 3222 1
= 3223 2530
imp 3224 89
all 3225
imp 3226 89
imp 3227 269
imp 2564 3228
imp 213 3229
imp 251 3230
imp 2554 3231
all 3232
all 3233
all 3234
* 2571 122
= 3236 0
= 256 2608
s 2616
+ 3239 1
= 3240 247
imp 3241 89
all 3242
imp 3243 89
imp 3244 269
imp 3238 3245
imp 213 3246
imp 251 3247
imp 3237 3248
all 3249
all 3250
all 3251
all 3252
spec 279 305 464
spec 3253 306 3254
spec 3235 107 3255
spec 3221 17 3256
spec 3207 5 3257
spec 3195 1 3258
mp 308 3259 464
mp 251 3260 464
mp 213 3261 464
mp 325 3262 464
mp 3035 3263 464
= 0 252
spec 3012 252 3013
mp 3133 3266 3169
= 1 346
refl 252
law 3269
subst 3268 252 0 464 3270
mp 3265 3267 3271
intro 3272
mp 268 3264 3273
mp 198 3182 3274
intro 3275
= 312 0
imp 3277 89
* 1897 1897
* 305 3279
+ 2425 3280
* 338 3279
+ 51 3282
= 3281 3283
= 345 0
imp 3285 89
= 1897 0
imp 3286 3287
imp 3186 3288
imp 3284 3289
imp 914 3290
imp 2422 3291
imp 2420 3292
+ 2468 2474
= 3294 2477
= 976 0
imp 3296 89
imp 3297 198
imp 3199 3298
imp 3295 3299
imp 213 3300
imp 308 3301
imp 2467 3302
all 3303
= 1381 0
+ 338 17
* 3306 3306
+ 3307 2476
= 3308 2518
= 3306 0
imp 3310 89
imp 3311 198
imp 3211 3312
imp 3309 3313
imp 213 3314
imp 3305 3315
imp 2506 3316
all 3317
all 3318
spec 3235 309 3255
spec 3319 260 3320
spec 3304 247 3321
spec 3293 122 3322
mp 308 3323 464
mp 311 3324 464
mp 249 3325 464
mp 320 3326 464
mp 3035 3327 464
= 0 312
spec 3012 312 3013
mp 3137 3330 3159
= 1 345
refl 312
law 3333
subst 3332 312 0 464 3334
mp 3329 3331 3335
intro 3336
mp 3278 3328 3337
mp 3036 3276 3338
intro 3339
= 7 338
imp 3341 89
all 3342
imp 3343 89
= 1 338
refl 305
law 3346
subst 3345 305 0 464 3347
= 0 306
imp 3349 89
= 2 305
imp 3351 89
all 3352
imp 3353 89
imp 3011 231
imp 97 3355
spec 196 0 464
spec 3356 306 3357
spec 97 306 464
mp 3354 3358 3359
refl 0
law 3361
subst 177 0 306 464 3362
mp 3029 464 3363
intro 3364
mp 3350 3360 3365
subst 3344 0 305 3348 3366
mp 3035 3340 3367
intro 3368
= 1359 0
= 338 0
imp 178 3371
imp 3370 3372
spec 217 305 464
spec 3373 306 3374
mp 308 3375 464
mp 3030 3376 464
mp 3031 3369 3377
mp 351 464 3378
intro 3379
* 342 342
s 3381
+ 3382 1
* 347 347
= 3383 3384
imp 3385 89
all 3386
imp 3387 89
* 1036 1036
s 3389
+ 3390 1
= 3391 240
imp 3392 89
all 3393
imp 3394 89
imp 3395 1046
spec 303 1050 464
spec 3396 1022 3397
mp 3388 3398 464
intro 3399
= 313 319
= 253 324
* 1022 1022
* 1050 1050
+ 318 323
+ 51 3405
+ 3404 3406
= 3403 3407
s 3404
+ 3409 3405
= 3410 3403
spec 3386 3405 464
* 18 18
* 338 3413
+ 2429 3414
+ 3382 3415
= 3416 1
= 1 3384
refl 3403
law 3419
subst 3418 3403 3407 464 3420
* 306 306
* 122 3422
* 122 3423
* 1 3424
* 1 3425
* 306 305
* 122 3427
* 122 3428
* 1 3429
* 1 3430
* 305 305
* 122 3432
* 122 3433
* 1 3434
* 1 3435
* 247 3422
* 122 3437
* 1 3438
* 1 3439
* 247 3427
* 122 3441
* 1 3442
* 1 3443
* 247 3432
* 122 3445
* 1 3446
* 1 3447
* 247 3437
* 1 3449
* 1 3450
* 247 3441
* 1 3452
* 1 3453
* 247 3445
* 1 3455
* 1 3456
* 1 1460
* 5 3424
* 1 3459
* 5 3429
* 1 3461
* 5 3434
* 1 3463
* 5 3438
* 1 3465
* 5 3442
* 1 3467
* 5 3446
* 1 3469
* 5 3449
* 1 3471
* 5 3452
* 1 3473
* 5 3455
* 1 3475
* 1 1367
* 5 3459
* 5 3461
* 5 3463
* 5 3465
* 5 3467
* 5 3469
* 5 3471
* 5 3473
* 5 3475
* 5 1367
* 122 1088
* 122 1092
* 247 1092
+ 3489 3490
+ 3489 3491
+ 3488 3492
+ 3487 3493
+ 3486 3494
+ 3485 3495
+ 3485 3496
+ 3484 3497
+ 3483 3498
+ 3483 3499
+ 3482 3500
+ 3482 3501
+ 3482 3502
+ 3482 3503
+ 3481 3504
+ 3481 3505
+ 3480 3506
+ 3479 3507
+ 3479 3508
+ 3478 3509
+ 3477 3510
+ 3477 3511
+ 3476 3512
+ 3476 3513
+ 3474 3514
+ 3474 3515
+ 3474 3516
+ 3474 3517
+ 3472 3518
+ 3472 3519
+ 3470 3520
+ 3470 3521
+ 3470 3522
+ 3470 3523
+ 3468 3524
+ 3468 3525
+ 3468 3526
+ 3468 3527
+ 3468 3528
+ 3468 3529
+ 3468 3530
+ 3468 3531
+ 3466 3532
+ 3466 3533
+ 3466 3534
+ 3466 3535
+ 3464 3536
+ 3464 3537
+ 3462 3538
+ 3462 3539
+ 3462 3540
+ 3462 3541
+ 3460 3542
+ 3460 3543
+ 3458 3544
+ 3457 3545
+ 3454 3546
+ 3454 3547
+ 3451 3548
+ 3448 3549
+ 3448 3550
+ 3444 3551
+ 3444 3552
+ 3444 3553
+ 3444 3554
+ 3440 3555
+ 3440 3556
+ 3436 3557
+ 3431 3558
+ 3431 3559
+ 3426 3560
+ 51 3561
+ 51 3415
+ 3381 3563
= 1 3564
= 3564 1
+ 3485 3486
+ 3485 3567
+ 3484 3568
+ 3483 3569
+ 3483 3570
+ 3482 3571
+ 3482 3572
+ 3482 3573
+ 3482 3574
+ 3481 3575
+ 3481 3576
+ 3480 3577
+ 3479 3578
+ 3479 3579
+ 3478 3580
+ 3476 3581
+ 3476 3582
+ 3474 3583
+ 3474 3584
+ 3474 3585
+ 3474 3586
+ 3472 3587
+ 3472 3588
+ 3470 3589
+ 3470 3590
+ 3470 3591
+ 3470 3592
+ 3468 3593
+ 3468 3594
+ 3468 3595
+ 3468 3596
+ 3468 3597
+ 3468 3598
+ 3468 3599
+ 3468 3600
+ 3466 3601
+ 3466 3602
+ 3466 3603
+ 3466 3604
+ 3464 3605
+ 3464 3606
+ 3462 3607
+ 3462 3608
+ 3462 3609
+ 3462 3610
+ 3460 3611
+ 3460 3612
+ 3457 3613
+ 3454 3614
+ 3454 3615
+ 3451 3616
+ 3448 3617
+ 3448 3618
+ 3444 3619
+ 3444 3620
+ 3444 3621
+ 3444 3622
+ 3440 3623
+ 3440 3624
+ 3436 3625
+ 3431 3626
+ 3431 3627
+ 3426 3628
+ 3477 3494
+ 3477 3630
+ 3458 3631
+ 51 3632
+ 3629 3633
* 305 338
* 247 3635
* 247 3636
* 5 3637
* 5 3638
* 338 338
* 247 3640
* 247 3641
* 5 3642
* 5 3643
* 260 3432
* 247 3645
* 5 3646
* 5 3647
* 260 3635
* 247 3649
* 5 3650
* 5 3651
* 260 3640
* 247 3653
* 5 3654
* 5 3655
* 260 3645
* 5 3657
* 5 3658
* 260 3649
* 5 3660
* 5 3661
* 260 3653
* 5 3663
* 5 3664
* 17 3455
* 5 3666
* 17 3637
* 5 3668
* 17 3642
* 5 3670
* 17 3646
* 5 3672
* 17 3650
* 5 3674
* 17 3654
* 5 3676
* 17 3657
* 5 3678
* 17 3660
* 5 3680
* 17 3663
* 5 3682
* 17 3666
* 17 3668
* 17 3670
* 17 3672
* 17 3674
* 17 3676
* 17 3678
* 17 3680
* 17 3682
+ 3691 3692
+ 3691 3693
+ 3690 3694
+ 3689 3695
+ 3689 3696
+ 3688 3697
+ 3688 3698
+ 3688 3699
+ 3688 3700
+ 3687 3701
+ 3687 3702
+ 3686 3703
+ 3685 3704
+ 3685 3705
+ 3684 3706
+ 3683 3707
+ 3683 3708
+ 3681 3709
+ 3681 3710
+ 3681 3711
+ 3681 3712
+ 3679 3713
+ 3679 3714
+ 3677 3715
+ 3677 3716
+ 3677 3717
+ 3677 3718
+ 3675 3719
+ 3675 3720
+ 3675 3721
+ 3675 3722
+ 3675 3723
+ 3675 3724
+ 3675 3725
+ 3675 3726
+ 3673 3727
+ 3673 3728
+ 3673 3729
+ 3673 3730
+ 3671 3731
+ 3671 3732
+ 3669 3733
+ 3669 3734
+ 3669 3735
+ 3669 3736
+ 3667 3737
+ 3667 3738
+ 3665 3739
+ 3662 3740
+ 3662 3741
+ 3659 3742
+ 3656 3743
+ 3656 3744
+ 3652 3745
+ 3652 3746
+ 3652 3747
+ 3652 3748
+ 3648 3749
+ 3648 3750
+ 3644 3751
+ 3639 3752
+ 3639 3753
+ 3486 3754
* 5 1462
* 5 1369
* 17 1369
* 247 1138
* 247 1140
* 260 1140
+ 3760 3761
+ 3760 3762
+ 3759 3763
+ 3758 3764
+ 3757 3765
+ 3757 3766
+ 3756 3767
+ 51 3768
+ 3755 3769
= 3770 1
+ 51 3560
+ 3426 3772
+ 3486 223
+ 3486 1
+ 51 3775
= 3774 3776
+ 3692 8
+ 3692 1
+ 5 3779
= 3778 3780
all 3781
spec 34 3426 464
spec 3782 51 3783
spec 3777 3560 3784
+ 3628 3633
+ 3426 3786
+ 3754 3769
+ 3486 3788
= 3789 3775
= 3788 1
+ 51 3559
+ 3431 3792
+ 3639 223
+ 3639 1
+ 51 3795
= 3794 3796
* 338 969
* 260 3798
* 260 3799
* 17 3800
* 17 3801
+ 3802 8
+ 3802 1
+ 5 3804
= 3803 3805
all 3806
spec 34 3431 464
spec 3807 51 3808
spec 3797 3559 3809
+ 3627 3633
+ 3431 3811
+ 3753 3769
+ 3639 3813
= 3814 3795
= 3813 1
+ 51 3558
+ 3431 3817
spec 3797 3558 3809
+ 3626 3633
+ 3431 3820
+ 3752 3769
+ 3639 3822
= 3823 3795
= 3822 1
+ 51 3557
+ 3436 3826
+ 3644 223
+ 3644 1
+ 51 3829
= 3828 3830
* 969 969
* 260 3832
* 260 3833
* 17 3834
* 17 3835
+ 3836 8
+ 3836 1
+ 5 3838
= 3837 3839
all 3840
spec 34 3436 464
spec 3841 51 3842
spec 3831 3557 3843
+ 3625 3633
+ 3436 3845
+ 3751 3769
+ 3644 3847
= 3848 3829
= 3847 1
+ 51 3556
+ 3440 3851
+ 3648 223
+ 3648 1
+ 51 3854
= 3853 3855
* 309 3640
* 260 3857
* 17 3858
* 17 3859
+ 3860 8
+ 3860 1
+ 5 3862
= 3861 3863
all 3864
spec 34 3440 464
spec 3865 51 3866
spec 3856 3556 3867
+ 3624 3633
+ 3440 3869
+ 3750 3769
+ 3648 3871
= 3872 3854
= 3871 1
+ 51 3555
+ 3440 3875
spec 3856 3555 3867
+ 3623 3633
+ 3440 3878
+ 3749 3769
+ 3648 3880
= 3881 3854
= 3880 1
+ 51 3554
+ 3444 3884
+ 3652 223
+ 3652 1
+ 51 3887
= 3886 3888
* 309 3798
* 260 3890
* 17 3891
* 17 3892
+ 3893 8
+ 3893 1
+ 5 3895
= 3894 3896
all 3897
spec 34 3444 464
spec 3898 51 3899
spec 3889 3554 3900
+ 3622 3633
+ 3444 3902
+ 3748 3769
+ 3652 3904
= 3905 3887
= 3904 1
+ 51 3553
+ 3444 3908
spec 3889 3553 3900
+ 3621 3633
+ 3444 3911
+ 3747 3769
+ 3652 3913
= 3914 3887
= 3913 1
+ 51 3552
+ 3444 3917
spec 3889 3552 3900
+ 3620 3633
+ 3444 3920
+ 3746 3769
+ 3652 3922
= 3923 3887
= 3922 1
+ 51 3551
+ 3444 3926
spec 3889 3551 3900
+ 3619 3633
+ 3444 3929
+ 3745 3769
+ 3652 3931
= 3932 3887
= 3931 1
+ 51 3550
+ 3448 3935
+ 3656 223
+ 3656 1
+ 51 3938
= 3937 3939
* 309 3832
* 260 3941
* 17 3942
* 17 3943
+ 3944 8
+ 3944 1
+ 5 3946
= 3945 3947
all 3948
spec 34 3448 464
spec 3949 51 3950
spec 3940 3550 3951
+ 3618 3633
+ 3448 3953
+ 3744 3769
+ 3656 3955
= 3956 3938
= 3955 1
+ 51 3549
+ 3448 3959
spec 3940 3549 3951
+ 3617 3633
+ 3448 3962
+ 3743 3769
+ 3656 3964
= 3965 3938
= 3964 1
+ 51 3548
+ 3451 3968
+ 3659 223
+ 3659 1
+ 51 3971
= 3970 3972
* 309 3857
* 17 3974
* 17 3975
+ 3976 8
+ 3976 1
+ 5 3978
= 3977 3979
all 3980
spec 34 3451 464
spec 3981 51 3982
spec 3973 3548 3983
+ 3616 3633
+ 3451 3985
+ 3742 3769
+ 3659 3987
= 3988 3971
= 3987 1
+ 51 3547
+ 3454 3991
+ 3662 223
+ 3662 1
+ 51 3994
= 3993 3995
* 309 3890
* 17 3997
* 17 3998
+ 3999 8
+ 3999 1
+ 5 4001
= 4000 4002
all 4003
spec 34 3454 464
spec 4004 51 4005
spec 3996 3547 4006
+ 3615 3633
+ 3454 4008
+ 3741 3769
+ 3662 4010
= 4011 3994
= 4010 1
+ 51 3546
+ 3454 4014
spec 3996 3546 4006
+ 3614 3633
+ 3454 4017
+ 3740 3769
+ 3662 4019
= 4020 3994
= 4019 1
+ 51 3545
+ 3457 4023
+ 3665 223
+ 3665 1
+ 51 4026
= 4025 4027
* 309 3941
* 17 4029
* 17 4030
+ 4031 8
+ 4031 1
+ 5 4033
= 4032 4034
all 4035
spec 34 3457 464
spec 4036 51 4037
spec 4028 3545 4038
+ 3613 3633
+ 3457 4040
+ 3739 3769
+ 3665 4042
= 4043 4026
= 4042 1
+ 3458 3543
+ 51 4046
+ 3460 4047
+ 3692 3765
+ 3691 4049
+ 3691 4050
+ 3690 4051
+ 3689 4052
+ 3689 4053
+ 3688 4054
+ 3688 4055
+ 3688 4056
+ 3688 4057
+ 3687 4058
+ 3687 4059
+ 3686 4060
+ 3685 4061
+ 3685 4062
+ 3684 4063
+ 3757 4064
+ 3757 4065
+ 3683 4066
+ 3683 4067
+ 3681 4068
+ 3681 4069
+ 3681 4070
+ 3681 4071
+ 3679 4072
+ 3679 4073
+ 3677 4074
+ 3677 4075
+ 3677 4076
+ 3677 4077
+ 3675 4078
+ 3675 4079
+ 3675 4080
+ 3675 4081
+ 3675 4082
+ 3675 4083
+ 3675 4084
+ 3675 4085
+ 3673 4086
+ 3673 4087
+ 3673 4088
+ 3673 4089
+ 3671 4090
+ 3671 4091
+ 3669 4092
+ 3669 4093
+ 3669 4094
+ 3669 4095
+ 3667 4096
+ 3756 4097
+ 51 4098
+ 3667 4099
= 4100 1
+ 3460 4046
+ 51 4102
+ 3667 4098
+ 51 4104
= 4105 223
+ 3756 1
+ 3667 4107
+ 3667 1
+ 3756 4109
= 4108 4110
* 107 3663
* 17 4112
+ 4113 8
+ 4113 1
+ 5 4115
= 4114 4116
all 4117
spec 34 3460 464
spec 4118 3458 4119
spec 4111 3543 4120
refl 4103
law 4122
subst 4106 4102 3545 4121 4123
+ 3667 223
+ 51 4109
= 4125 4126
spec 4118 51 4119
spec 4127 4046 4128
subst 4101 4103 4023 4124 4129
+ 3612 3633
+ 3460 4131
+ 3738 3769
+ 3667 4133
= 4134 4109
= 4133 1
+ 3458 3542
+ 51 4137
+ 3460 4138
+ 3756 4096
+ 51 4140
+ 3667 4141
= 4142 1
+ 3460 4137
+ 51 4144
+ 3667 4140
+ 51 4146
= 4147 223
spec 4111 3542 4120
refl 4145
law 4150
subst 4148 4144 4046 4149 4151
spec 4127 4137 4128
subst 4143 4145 4047 4152 4153
+ 3611 3633
+ 3460 4155
+ 3737 3769
+ 3667 4157
= 4158 4109
= 4157 1
+ 3458 3541
+ 51 4161
+ 3462 4162
+ 3756 4095
+ 51 4164
+ 3669 4165
= 4166 1
+ 3462 4161
+ 51 4168
+ 3669 4164
+ 51 4170
= 4171 223
+ 3669 4107
+ 3669 1
+ 3756 4174
= 4173 4175
* 107 3800
* 17 4177
+ 4178 8
+ 4178 1
+ 5 4180
= 4179 4181
all 4182
spec 34 3462 464
spec 4183 3458 4184
spec 4176 3541 4185
refl 4169
law 4187
subst 4172 4168 4137 4186 4188
+ 3669 223
+ 51 4174
= 4190 4191
spec 4183 51 4184
spec 4192 4161 4193
subst 4167 4169 4138 4189 4194
+ 3610 3633
+ 3462 4196
+ 3736 3769
+ 3669 4198
= 4199 4174
= 4198 1
+ 3458 3540
+ 51 4202
+ 3462 4203
+ 3756 4094
+ 51 4205
+ 3669 4206
= 4207 1
+ 3462 4202
+ 51 4209
+ 3669 4205
+ 51 4211
= 4212 223
spec 4176 3540 4185
refl 4210
law 4215
subst 4213 4209 4161 4214 4216
spec 4192 4202 4193
subst 4208 4210 4162 4217 4218
+ 3609 3633
+ 3462 4220
+ 3735 3769
+ 3669 4222
= 4223 4174
= 4222 1
+ 3458 3539
+ 51 4226
+ 3462 4227
+ 3756 4093
+ 51 4229
+ 3669 4230
= 4231 1
+ 3462 4226
+ 51 4233
+ 3669 4229
+ 51 4235
= 4236 223
spec 4176 3539 4185
refl 4234
law 4239
subst 4237 4233 4202 4238 4240
spec 4192 4226 4193
subst 4232 4234 4203 4241 4242
+ 3608 3633
+ 3462 4244
+ 3734 3769
+ 3669 4246
= 4247 4174
= 4246 1
+ 3458 3538
+ 51 4250
+ 3462 4251
+ 3756 4092
+ 51 4253
+ 3669 4254
= 4255 1
+ 3462 4250
+ 51 4257
+ 3669 4253
+ 51 4259
= 4260 223
spec 4176 3538 4185
refl 4258
law 4263
subst 4261 4257 4226 4262 4264
spec 4192 4250 4193
subst 4256 4258 4227 4265 4266
+ 3607 3633
+ 3462 4268
+ 3733 3769
+ 3669 4270
= 4271 4174
= 4270 1
+ 3458 3537
+ 51 4274
+ 3464 4275
+ 3756 4091
+ 51 4277
+ 3671 4278
= 4279 1
+ 3464 4274
+ 51 4281
+ 3671 4277
+ 51 4283
= 4284 223
+ 3671 4107
+ 3671 1
+ 3756 4287
= 4286 4288
* 107 3834
* 17 4290
+ 4291 8
+ 4291 1
+ 5 4293
= 4292 4294
all 4295
spec 34 3464 464
spec 4296 3458 4297
spec 4289 3537 4298
refl 4282
law 4300
subst 4285 4281 4250 4299 4301
+ 3671 223
+ 51 4287
= 4303 4304
spec 4296 51 4297
spec 4305 4274 4306
subst 4280 4282 4251 4302 4307
+ 3606 3633
+ 3464 4309
+ 3732 3769
+ 3671 4311
= 4312 4287
= 4311 1
+ 3458 3536
+ 51 4315
+ 3464 4316
+ 3756 4090
+ 51 4318
+ 3671 4319
= 4320 1
+ 3464 4315
+ 51 4322
+ 3671 4318
+ 51 4324
= 4325 223
spec 4289 3536 4298
refl 4323
law 4328
subst 4326 4322 4274 4327 4329
spec 4305 4315 4306
subst 4321 4323 4275 4330 4331
+ 3605 3633
+ 3464 4333
+ 3731 3769
+ 3671 4335
= 4336 4287
= 4335 1
+ 3458 3535
+ 51 4339
+ 3466 4340
+ 3756 4089
+ 51 4342
+ 3673 4343
= 4344 1
+ 3466 4339
+ 51 4346
+ 3673 4342
+ 51 4348
= 4349 223
+ 3673 4107
+ 3673 1
+ 3756 4352
= 4351 4353
* 107 3858
* 17 4355
+ 4356 8
+ 4356 1
+ 5 4358
= 4357 4359
all 4360
spec 34 3466 464
spec 4361 3458 4362
spec 4354 3535 4363
refl 4347
law 4365
subst 4350 4346 4315 4364 4366
+ 3673 223
+ 51 4352
= 4368 4369
spec 4361 51 4362
spec 4370 4339 4371
subst 4345 4347 4316 4367 4372
+ 3604 3633
+ 3466 4374
+ 3730 3769
+ 3673 4376
= 4377 4352
= 4376 1
+ 3458 3534
+ 51 4380
+ 3466 4381
+ 3756 4088
+ 51 4383
+ 3673 4384
= 4385 1
+ 3466 4380
+ 51 4387
+ 3673 4383
+ 51 4389
= 4390 223
spec 4354 3534 4363
refl 4388
law 4393
subst 4391 4387 4339 4392 4394
spec 4370 4380 4371
subst 4386 4388 4340 4395 4396
+ 3603 3633
+ 3466 4398
+ 3729 3769
+ 3673 4400
= 4401 4352
= 4400 1
+ 3458 3533
+ 51 4404
+ 3466 4405
+ 3756 4087
+ 51 4407
+ 3673 4408
= 4409 1
+ 3466 4404
+ 51 4411
+ 3673 4407
+ 51 4413
= 4414 223
spec 4354 3533 4363
refl 4412
law 4417
subst 4415 4411 4380 4416 4418
spec 4370 4404 4371
subst 4410 4412 4381 4419 4420
+ 3602 3633
+ 3466 4422
+ 3728 3769
+ 3673 4424
= 4425 4352
= 4424 1
+ 3458 3532
+ 51 4428
+ 3466 4429
+ 3756 4086
+ 51 4431
+ 3673 4432
= 4433 1
+ 3466 4428
+ 51 4435
+ 3673 4431
+ 51 4437
= 4438 223
spec 4354 3532 4363
refl 4436
law 4441
subst 4439 4435 4404 4440 4442
spec 4370 4428 4371
subst 4434 4436 4405 4443 4444
+ 3601 3633
+ 3466 4446
+ 3727 3769
+ 3673 4448
= 4449 4352
= 4448 1
+ 3458 3531
+ 51 4452
+ 3468 4453
+ 3756 4085
+ 51 4455
+ 3675 4456
= 4457 1
+ 3468 4452
+ 51 4459
+ 3675 4455
+ 51 4461
= 4462 223
+ 3675 4107
+ 3675 1
+ 3756 4465
= 4464 4466
* 107 3891
* 17 4468
+ 4469 8
+ 4469 1
+ 5 4471
= 4470 4472
all 4473
spec 34 3468 464
spec 4474 3458 4475
spec 4467 3531 4476
refl 4460
law 4478
subst 4463 4459 4428 4477 4479
+ 3675 223
+ 51 4465
= 4481 4482
spec 4474 51 4475
spec 4483 4452 4484
subst 4458 4460 4429 4480 4485
+ 3600 3633
+ 3468 4487
+ 3726 3769
+ 3675 4489
= 4490 4465
= 4489 1
+ 3458 3530
+ 51 4493
+ 3468 4494
+ 3756 4084
+ 51 4496
+ 3675 4497
= 4498 1
+ 3468 4493
+ 51 4500
+ 3675 4496
+ 51 4502
= 4503 223
spec 4467 3530 4476
refl 4501
law 4506
subst 4504 4500 4452 4505 4507
spec 4483 4493 4484
subst 4499 4501 4453 4508 4509
+ 3599 3633
+ 3468 4511
+ 3725 3769
+ 3675 4513
= 4514 4465
= 4513 1
+ 3458 3529
+ 51 4517
+ 3468 4518
+ 3756 4083
+ 51 4520
+ 3675 4521
= 4522 1
+ 3468 4517
+ 51 4524
+ 3675 4520
+ 51 4526
= 4527 223
spec 4467 3529 4476
refl 4525
law 4530
subst 4528 4524 4493 4529 4531
spec 4483 4517 4484
subst 4523 4525 4494 4532 4533
+ 3598 3633
+ 3468 4535
+ 3724 3769
+ 3675 4537
= 4538 4465
= 4537 1
+ 3458 3528
+ 51 4541
+ 3468 4542
+ 3756 4082
+ 51 4544
+ 3675 4545
= 4546 1
+ 3468 4541
+ 51 4548
+ 3675 4544
+ 51 4550
= 4551 223
spec 4467 3528 4476
refl 4549
law 4554
subst 4552 4548 4517 4553 4555
spec 4483 4541 4484
subst 4547 4549 4518 4556 4557
+ 3597 3633
+ 3468 4559
+ 3723 3769
+ 3675 4561
= 4562 4465
= 4561 1
+ 3458 3527
+ 51 4565
+ 3468 4566
+ 3756 4081
+ 51 4568
+ 3675 4569
= 4570 1
+ 3468 4565
+ 51 4572
+ 3675 4568
+ 51 4574
= 4575 223
spec 4467 3527 4476
refl 4573
law 4578
subst 4576 4572 4541 4577 4579
spec 4483 4565 4484
subst 4571 4573 4542 4580 4581
+ 3596 3633
+ 3468 4583
+ 3722 3769
+ 3675 4585
= 4586 4465
= 4585 1
+ 3458 3526
+ 51 4589
+ 3468 4590
+ 3756 4080
+ 51 4592
+ 3675 4593
= 4594 1
+ 3468 4589
+ 51 4596
+ 3675 4592
+ 51 4598
= 4599 223
spec 4467 3526 4476
refl 4597
law 4602
subst 4600 4596 4565 4601 4603
spec 4483 4589 4484
subst 4595 4597 4566 4604 4605
+ 3595 3633
+ 3468 4607
+ 3721 3769
+ 3675 4609
= 4610 4465
= 4609 1
+ 3458 3525
+ 51 4613
+ 3468 4614
+ 3756 4079
+ 51 4616
+ 3675 4617
= 4618 1
+ 3468 4613
+ 51 4620
+ 3675 4616
+ 51 4622
= 4623 223
spec 4467 3525 4476
refl 4621
law 4626
subst 4624 4620 4589 4625 4627
spec 4483 4613 4484
subst 4619 4621 4590 4628 4629
+ 3594 3633
+ 3468 4631
+ 3720 3769
+ 3675 4633
= 4634 4465
= 4633 1
+ 3458 3524
+ 51 4637
+ 3468 4638
+ 3756 4078
+ 51 4640
+ 3675 4641
= 4642 1
+ 3468 4637
+ 51 4644
+ 3675 4640
+ 51 4646
= 4647 223
spec 4467 3524 4476
refl 4645
law 4650
subst 4648 4644 4613 4649 4651
spec 4483 4637 4484
subst 4643 4645 4614 4652 4653
+ 3593 3633
+ 3468 4655
+ 3719 3769
+ 3675 4657
= 4658 4465
= 4657 1
+ 3458 3523
+ 51 4661
+ 3470 4662
+ 3756 4077
+ 51 4664
+ 3677 4665
= 4666 1
+ 3470 4661
+ 51 4668
+ 3677 4664
+ 51 4670
= 4671 223
+ 3677 4107
+ 3677 1
+ 3756 4674
= 4673 4675
* 107 3942
* 17 4677
+ 4678 8
+ 4678 1
+ 5 4680
= 4679 4681
all 4682
spec 34 3470 464
spec 4683 3458 4684
spec 4676 3523 4685
refl 4669
law 4687
subst 4672 4668 4637 4686 4688
+ 3677 223
+ 51 4674
= 4690 4691
spec 4683 51 4684
spec 4692 4661 4693
subst 4667 4669 4638 4689 4694
+ 3592 3633
+ 3470 4696
+ 3718 3769
+ 3677 4698
= 4699 4674
= 4698 1
+ 3458 3522
+ 51 4702
+ 3470 4703
+ 3756 4076
+ 51 4705
+ 3677 4706
= 4707 1
+ 3470 4702
+ 51 4709
+ 3677 4705
+ 51 4711
= 4712 223
spec 4676 3522 4685
refl 4710
law 4715
subst 4713 4709 4661 4714 4716
spec 4692 4702 4693
subst 4708 4710 4662 4717 4718
+ 3591 3633
+ 3470 4720
+ 3717 3769
+ 3677 4722
= 4723 4674
= 4722 1
+ 3458 3521
+ 51 4726
+ 3470 4727
+ 3756 4075
+ 51 4729
+ 3677 4730
= 4731 1
+ 3470 4726
+ 51 4733
+ 3677 4729
+ 51 4735
= 4736 223
spec 4676 3521 4685
refl 4734
law 4739
subst 4737 4733 4702 4738 4740
spec 4692 4726 4693
subst 4732 4734 4703 4741 4742
+ 3590 3633
+ 3470 4744
+ 3716 3769
+ 3677 4746
= 4747 4674
= 4746 1
+ 3458 3520
+ 51 4750
+ 3470 4751
+ 3756 4074
+ 51 4753
+ 3677 4754
= 4755 1
+ 3470 4750
+ 51 4757
+ 3677 4753
+ 51 4759
= 4760 223
spec 4676 3520 4685
refl 4758
law 4763
subst 4761 4757 4726 4762 4764
spec 4692 4750 4693
subst 4756 4758 4727 4765 4766
+ 3589 3633
+ 3470 4768
+ 3715 3769
+ 3677 4770
= 4771 4674
= 4770 1
+ 3458 3519
+ 51 4774
+ 3472 4775
+ 3756 4073
+ 51 4777
+ 3679 4778
= 4779 1
+ 3472 4774
+ 51 4781
+ 3679 4777
+ 51 4783
= 4784 223
+ 3679 4107
+ 3679 1
+ 3756 4787
= 4786 4788
* 107 3974
* 17 4790
+ 4791 8
+ 4791 1
+ 5 4793
= 4792 4794
all 4795
spec 34 3472 464
spec 4796 3458 4797
spec 4789 3519 4798
refl 4782
law 4800
subst 4785 4781 4750 4799 4801
+ 3679 223
+ 51 4787
= 4803 4804
spec 4796 51 4797
spec 4805 4774 4806
subst 4780 4782 4751 4802 4807
+ 3588 3633
+ 3472 4809
+ 3714 3769
+ 3679 4811
= 4812 4787
= 4811 1
+ 3458 3518
+ 51 4815
+ 3472 4816
+ 3756 4072
+ 51 4818
+ 3679 4819
= 4820 1
+ 3472 4815
+ 51 4822
+ 3679 4818
+ 51 4824
= 4825 223
spec 4789 3518 4798
refl 4823
law 4828
subst 4826 4822 4774 4827 4829
spec 4805 4815 4806
subst 4821 4823 4775 4830 4831
+ 3587 3633
+ 3472 4833
+ 3713 3769
+ 3679 4835
= 4836 4787
= 4835 1
+ 3458 3517
+ 51 4839
+ 3474 4840
+ 3756 4071
+ 51 4842
+ 3681 4843
= 4844 1
+ 3474 4839
+ 51 4846
+ 3681 4842
+ 51 4848
= 4849 223
+ 3681 4107
+ 3681 1
+ 3756 4852
= 4851 4853
* 107 3997
* 17 4855
+ 4856 8
+ 4856 1
+ 5 4858
= 4857 4859
all 4860
spec 34 3474 464
spec 4861 3458 4862
spec 4854 3517 4863
refl 4847
law 4865
subst 4850 4846 4815 4864 4866
+ 3681 223
+ 51 4852
= 4868 4869
spec 4861 51 4862
spec 4870 4839 4871
subst 4845 4847 4816 4867 4872
+ 3586 3633
+ 3474 4874
+ 3712 3769
+ 3681 4876
= 4877 4852
= 4876 1
+ 3458 3516
+ 51 4880
+ 3474 4881
+ 3756 4070
+ 51 4883
+ 3681 4884
= 4885 1
+ 3474 4880
+ 51 4887
+ 3681 4883
+ 51 4889
= 4890 223
spec 4854 3516 4863
refl 4888
law 4893
subst 4891 4887 4839 4892 4894
spec 4870 4880 4871
subst 4886 4888 4840 4895 4896
+ 3585 3633
+ 3474 4898
+ 3711 3769
+ 3681 4900
= 4901 4852
= 4900 1
+ 3458 3515
+ 51 4904
+ 3474 4905
+ 3756 4069
+ 51 4907
+ 3681 4908
= 4909 1
+ 3474 4904
+ 51 4911
+ 3681 4907
+ 51 4913
= 4914 223
spec 4854 3515 4863
refl 4912
law 4917
subst 4915 4911 4880 4916 4918
spec 4870 4904 4871
subst 4910 4912 4881 4919 4920
+ 3584 3633
+ 3474 4922
+ 3710 3769
+ 3681 4924
= 4925 4852
= 4924 1
+ 3458 3514
+ 51 4928
+ 3474 4929
+ 3756 4068
+ 51 4931
+ 3681 4932
= 4933 1
+ 3474 4928
+ 51 4935
+ 3681 4931
+ 51 4937
= 4938 223
spec 4854 3514 4863
refl 4936
law 4941
subst 4939 4935 4904 4940 4942
spec 4870 4928 4871
subst 4934 4936 4905 4943 4944
+ 3583 3633
+ 3474 4946
+ 3709 3769
+ 3681 4948
= 4949 4852
= 4948 1
+ 3458 3513
+ 51 4952
+ 3476 4953
+ 3756 4067
+ 51 4955
+ 3683 4956
= 4957 1
+ 3476 4952
+ 51 4959
+ 3683 4955
+ 51 4961
= 4962 223
+ 3683 4107
+ 3683 1
+ 3756 4965
= 4964 4966
* 107 4029
* 17 4968
+ 4969 8
+ 4969 1
+ 5 4971
= 4970 4972
all 4973
spec 34 3476 464
spec 4974 3458 4975
spec 4967 3513 4976
refl 4960
law 4978
subst 4963 4959 4928 4977 4979
+ 3683 223
+ 51 4965
= 4981 4982
spec 4974 51 4975
spec 4983 4952 4984
subst 4958 4960 4929 4980 4985
+ 3582 3633
+ 3476 4987
+ 3708 3769
+ 3683 4989
= 4990 4965
= 4989 1
+ 3458 3512
+ 51 4993
+ 3476 4994
+ 3756 4066
+ 51 4996
+ 3683 4997
= 4998 1
+ 3476 4993
+ 51 5000
+ 3683 4996
+ 51 5002
= 5003 223
spec 4967 3512 4976
refl 5001
law 5006
subst 5004 5000 4952 5005 5007
spec 4983 4993 4984
subst 4999 5001 4953 5008 5009
+ 3581 3633
+ 3476 5011
+ 3707 3769
+ 3683 5013
= 5014 4965
= 5013 1
+ 3477 3509
+ 3477 5017
+ 3458 5018
+ 51 5019
+ 3478 5020
+ 3757 4063
+ 3757 5022
+ 3756 5023
+ 51 5024
+ 3684 5025
= 5026 1
+ 3478 5019
+ 51 5028
+ 3684 5024
+ 51 5030
= 5031 223
= 5030 1
+ 3478 5018
+ 3458 5034
+ 3684 5023
+ 3756 5036
= 5037 4107
= 5036 1
+ 3478 5017
+ 3477 5040
+ 3684 5022
+ 3757 5042
+ 3757 1
= 5043 5044
+ 3684 5044
+ 3684 1
+ 3757 5047
= 5046 5048
* 107 4112
+ 5050 8
+ 5050 1
+ 5 5052
= 5051 5053
all 5054
spec 34 3478 464
spec 5055 3477 5056
spec 5049 3509 5057
refl 5041
law 5059
subst 5045 5040 3511 5058 5060
spec 5049 5017 5057
subst 5039 5041 3512 5061 5062
refl 5035
law 5064
subst 5038 5034 3512 5063 5065
+ 3684 4107
+ 3756 5047
= 5067 5068
spec 5055 3458 5056
spec 5069 5018 5070
subst 5033 5035 4993 5066 5071
refl 5029
law 5073
subst 5032 5028 4993 5072 5074
+ 3684 223
+ 51 5047
= 5076 5077
spec 5055 51 5056
spec 5078 5019 5079
subst 5027 5029 4994 5075 5080
+ 3580 3633
+ 3478 5082
+ 3706 3769
+ 3684 5084
= 5085 5047
= 5084 1
+ 3477 3508
+ 3477 5088
+ 3458 5089
+ 51 5090
+ 3479 5091
+ 3757 4062
+ 3757 5093
+ 3756 5094
+ 51 5095
+ 3685 5096
= 5097 1
+ 3479 5090
+ 51 5099
+ 3685 5095
+ 51 5101
= 5102 223
= 5101 1
+ 3479 5089
+ 3458 5105
+ 3685 5094
+ 3756 5107
= 5108 4107
= 5107 1
+ 3479 5088
+ 3477 5111
+ 3685 5093
+ 3757 5113
= 5114 5044
+ 3685 5044
+ 3685 1
+ 3757 5117
= 5116 5118
* 107 4177
+ 5120 8
+ 5120 1
+ 5 5122
= 5121 5123
all 5124
spec 34 3479 464
spec 5125 3477 5126
spec 5119 3508 5127
refl 5112
law 5129
subst 5115 5111 5017 5128 5130
spec 5119 5088 5127
subst 5110 5112 5018 5131 5132
refl 5106
law 5134
subst 5109 5105 5018 5133 5135
+ 3685 4107
+ 3756 5117
= 5137 5138
spec 5125 3458 5126
spec 5139 5089 5140
subst 5104 5106 5019 5136 5141
refl 5100
law 5143
subst 5103 5099 5019 5142 5144
+ 3685 223
+ 51 5117
= 5146 5147
spec 5125 51 5126
spec 5148 5090 5149
subst 5098 5100 5020 5145 5150
+ 3579 3633
+ 3479 5152
+ 3705 3769
+ 3685 5154
= 5155 5117
= 5154 1
+ 3477 3507
+ 3477 5158
+ 3458 5159
+ 51 5160
+ 3479 5161
+ 3757 4061
+ 3757 5163
+ 3756 5164
+ 51 5165
+ 3685 5166
= 5167 1
+ 3479 5160
+ 51 5169
+ 3685 5165
+ 51 5171
= 5172 223
= 5171 1
+ 3479 5159
+ 3458 5175
+ 3685 5164
+ 3756 5177
= 5178 4107
= 5177 1
+ 3479 5158
+ 3477 5181
+ 3685 5163
+ 3757 5183
= 5184 5044
spec 5119 3507 5127
refl 5182
law 5187
subst 5185 5181 5088 5186 5188
spec 5119 5158 5127
subst 5180 5182 5089 5189 5190
refl 5176
law 5192
subst 5179 5175 5089 5191 5193
spec 5139 5159 5140
subst 5174 5176 5090 5194 5195
refl 5170
law 5197
subst 5173 5169 5090 5196 5198
spec 5148 5160 5149
subst 5168 5170 5091 5199 5200
+ 3578 3633
+ 3479 5202
+ 3704 3769
+ 3685 5204
= 5205 5117
= 5204 1
+ 3477 3506
+ 3477 5208
+ 3458 5209
+ 51 5210
+ 3480 5211
+ 3757 4060
+ 3757 5213
+ 3756 5214
+ 51 5215
+ 3686 5216
= 5217 1
+ 3480 5210
+ 51 5219
+ 3686 5215
+ 51 5221
= 5222 223
= 5221 1
+ 3480 5209
+ 3458 5225
+ 3686 5214
+ 3756 5227
= 5228 4107
= 5227 1
+ 3480 5208
+ 3477 5231
+ 3686 5213
+ 3757 5233
= 5234 5044
+ 3686 5044
+ 3686 1
+ 3757 5237
= 5236 5238
* 107 4290
+ 5240 8
+ 5240 1
+ 5 5242
= 5241 5243
all 5244
spec 34 3480 464
spec 5245 3477 5246
spec 5239 3506 5247
refl 5232
law 5249
subst 5235 5231 5158 5248 5250
spec 5239 5208 5247
subst 5230 5232 5159 5251 5252
refl 5226
law 5254
subst 5229 5225 5159 5253 5255
+ 3686 4107
+ 3756 5237
= 5257 5258
spec 5245 3458 5246
spec 5259 5209 5260
subst 5224 5226 5160 5256 5261
refl 5220
law 5263
subst 5223 5219 5160 5262 5264
+ 3686 223
+ 51 5237
= 5266 5267
spec 5245 51 5246
spec 5268 5210 5269
subst 5218 5220 5161 5265 5270
+ 3577 3633
+ 3480 5272
+ 3703 3769
+ 3686 5274
= 5275 5237
= 5274 1
+ 3477 3505
+ 3477 5278
+ 3458 5279
+ 51 5280
+ 3481 5281
+ 3757 4059
+ 3757 5283
+ 3756 5284
+ 51 5285
+ 3687 5286
= 5287 1
+ 3481 5280
+ 51 5289
+ 3687 5285
+ 51 5291
= 5292 223
= 5291 1
+ 3481 5279
+ 3458 5295
+ 3687 5284
+ 3756 5297
= 5298 4107
= 5297 1
+ 3481 5278
+ 3477 5301
+ 3687 5283
+ 3757 5303
= 5304 5044
+ 3687 5044
+ 3687 1
+ 3757 5307
= 5306 5308
* 107 4355
+ 5310 8
+ 5310 1
+ 5 5312
= 5311 5313
all 5314
spec 34 3481 464
spec 5315 3477 5316
spec 5309 3505 5317
refl 5302
law 5319
subst 5305 5301 5208 5318 5320
spec 5309 5278 5317
subst 5300 5302 5209 5321 5322
refl 5296
law 5324
subst 5299 5295 5209 5323 5325
+ 3687 4107
+ 3756 5307
= 5327 5328
spec 5315 3458 5316
spec 5329 5279 5330
subst 5294 5296 5210 5326 5331
refl 5290
law 5333
subst 5293 5289 5210 5332 5334
+ 3687 223
+ 51 5307
= 5336 5337
spec 5315 51 5316
spec 5338 5280 5339
subst 5288 5290 5211 5335 5340
+ 3576 3633
+ 3481 5342
+ 3702 3769
+ 3687 5344
= 5345 5307
= 5344 1
+ 3477 3504
+ 3477 5348
+ 3458 5349
+ 51 5350
+ 3481 5351
+ 3757 4058
+ 3757 5353
+ 3756 5354
+ 51 5355
+ 3687 5356
= 5357 1
+ 3481 5350
+ 51 5359
+ 3687 5355
+ 51 5361
= 5362 223
= 5361 1
+ 3481 5349
+ 3458 5365
+ 3687 5354
+ 3756 5367
= 5368 4107
= 5367 1
+ 3481 5348
+ 3477 5371
+ 3687 5353
+ 3757 5373
= 5374 5044
spec 5309 3504 5317
refl 5372
law 5377
subst 5375 5371 5278 5376 5378
spec 5309 5348 5317
subst 5370 5372 5279 5379 5380
refl 5366
law 5382
subst 5369 5365 5279 5381 5383
spec 5329 5349 5330
subst 5364 5366 5280 5384 5385
refl 5360
law 5387
subst 5363 5359 5280 5386 5388
spec 5338 5350 5339
subst 5358 5360 5281 5389 5390
+ 3575 3633
+ 3481 5392
+ 3701 3769
+ 3687 5394
= 5395 5307
= 5394 1
+ 3477 3503
+ 3477 5398
+ 3458 5399
+ 51 5400
+ 3482 5401
+ 3757 4057
+ 3757 5403
+ 3756 5404
+ 51 5405
+ 3688 5406
= 5407 1
+ 3482 5400
+ 51 5409
+ 3688 5405
+ 51 5411
= 5412 223
= 5411 1
+ 3482 5399
+ 3458 5415
+ 3688 5404
+ 3756 5417
= 5418 4107
= 5417 1
+ 3482 5398
+ 3477 5421
+ 3688 5403
+ 3757 5423
= 5424 5044
+ 3688 5044
+ 3688 1
+ 3757 5427
= 5426 5428
* 107 4468
+ 5430 8
+ 5430 1
+ 5 5432
= 5431 5433
all 5434
spec 34 3482 464
spec 5435 3477 5436
spec 5429 3503 5437
refl 5422
law 5439
subst 5425 5421 5348 5438 5440
spec 5429 5398 5437
subst 5420 5422 5349 5441 5442
refl 5416
law 5444
subst 5419 5415 5349 5443 5445
+ 3688 4107
+ 3756 5427
= 5447 5448
spec 5435 3458 5436
spec 5449 5399 5450
subst 5414 5416 5350 5446 5451
refl 5410
law 5453
subst 5413 5409 5350 5452 5454
+ 3688 223
+ 51 5427
= 5456 5457
spec 5435 51 5436
spec 5458 5400 5459
subst 5408 5410 5351 5455 5460
+ 3574 3633
+ 3482 5462
+ 3700 3769
+ 3688 5464
= 5465 5427
= 5464 1
+ 3477 3502
+ 3477 5468
+ 3458 5469
+ 51 5470
+ 3482 5471
+ 3757 4056
+ 3757 5473
+ 3756 5474
+ 51 5475
+ 3688 5476
= 5477 1
+ 3482 5470
+ 51 5479
+ 3688 5475
+ 51 5481
= 5482 223
= 5481 1
+ 3482 5469
+ 3458 5485
+ 3688 5474
+ 3756 5487
= 5488 4107
= 5487 1
+ 3482 5468
+ 3477 5491
+ 3688 5473
+ 3757 5493
= 5494 5044
spec 5429 3502 5437
refl 5492
law 5497
subst 5495 5491 5398 5496 5498
spec 5429 5468 5437
subst 5490 5492 5399 5499 5500
refl 5486
law 5502
subst 5489 5485 5399 5501 5503
spec 5449 5469 5450
subst 5484 5486 5400 5504 5505
refl 5480
law 5507
subst 5483 5479 5400 5506 5508
spec 5458 5470 5459
subst 5478 5480 5401 5509 5510
+ 3573 3633
+ 3482 5512
+ 3699 3769
+ 3688 5514
= 5515 5427
= 5514 1
+ 3477 3501
+ 3477 5518
+ 3458 5519
+ 51 5520
+ 3482 5521
+ 3757 4055
+ 3757 5523
+ 3756 5524
+ 51 5525
+ 3688 5526
= 5527 1
+ 3482 5520
+ 51 5529
+ 3688 5525
+ 51 5531
= 5532 223
= 5531 1
+ 3482 5519
+ 3458 5535
+ 3688 5524
+ 3756 5537
= 5538 4107
= 5537 1
+ 3482 5518
+ 3477 5541
+ 3688 5523
+ 3757 5543
= 5544 5044
spec 5429 3501 5437
refl 5542
law 5547
subst 5545 5541 5468 5546 5548
spec 5429 5518 5437
subst 5540 5542 5469 5549 5550
refl 5536
law 5552
subst 5539 5535 5469 5551 5553
spec 5449 5519 5450
subst 5534 5536 5470 5554 5555
refl 5530
law 5557
subst 5533 5529 5470 5556 5558
spec 5458 5520 5459
subst 5528 5530 5471 5559 5560
+ 3572 3633
+ 3482 5562
+ 3698 3769
+ 3688 5564
= 5565 5427
= 5564 1
+ 3477 3500
+ 3477 5568
+ 3458 5569
+ 51 5570
+ 3482 5571
+ 3757 4054
+ 3757 5573
+ 3756 5574
+ 51 5575
+ 3688 5576
= 5577 1
+ 3482 5570
+ 51 5579
+ 3688 5575
+ 51 5581
= 5582 223
= 5581 1
+ 3482 5569
+ 3458 5585
+ 3688 5574
+ 3756 5587
= 5588 4107
= 5587 1
+ 3482 5568
+ 3477 5591
+ 3688 5573
+ 3757 5593
= 5594 5044
spec 5429 3500 5437
refl 5592
law 5597
subst 5595 5591 5518 5596 5598
spec 5429 5568 5437
subst 5590 5592 5519 5599 5600
refl 5586
law 5602
subst 5589 5585 5519 5601 5603
spec 5449 5569 5450
subst 5584 5586 5520 5604 5605
refl 5580
law 5607
subst 5583 5579 5520 5606 5608
spec 5458 5570 5459
subst 5578 5580 5521 5609 5610
+ 3571 3633
+ 3482 5612
+ 3697 3769
+ 3688 5614
= 5615 5427
= 5614 1
+ 3477 3499
+ 3477 5618
+ 3458 5619
+ 51 5620
+ 3483 5621
+ 3757 4053
+ 3757 5623
+ 3756 5624
+ 51 5625
+ 3689 5626
= 5627 1
+ 3483 5620
+ 51 5629
+ 3689 5625
+ 51 5631
= 5632 223
= 5631 1
+ 3483 5619
+ 3458 5635
+ 3689 5624
+ 3756 5637
= 5638 4107
= 5637 1
+ 3483 5618
+ 3477 5641
+ 3689 5623
+ 3757 5643
= 5644 5044
+ 3689 5044
+ 3689 1
+ 3757 5647
= 5646 5648
* 107 4677
+ 5650 8
+ 5650 1
+ 5 5652
= 5651 5653
all 5654
spec 34 3483 464
spec 5655 3477 5656
spec 5649 3499 5657
refl 5642
law 5659
subst 5645 5641 5568 5658 5660
spec 5649 5618 5657
subst 5640 5642 5569 5661 5662
refl 5636
law 5664
subst 5639 5635 5569 5663 5665
+ 3689 4107
+ 3756 5647
= 5667 5668
spec 5655 3458 5656
spec 5669 5619 5670
subst 5634 5636 5570 5666 5671
refl 5630
law 5673
subst 5633 5629 5570 5672 5674
+ 3689 223
+ 51 5647
= 5676 5677
spec 5655 51 5656
spec 5678 5620 5679
subst 5628 5630 5571 5675 5680
+ 3570 3633
+ 3483 5682
+ 3696 3769
+ 3689 5684
= 5685 5647
= 5684 1
+ 3477 3498
+ 3477 5688
+ 3458 5689
+ 51 5690
+ 3483 5691
+ 3757 4052
+ 3757 5693
+ 3756 5694
+ 51 5695
+ 3689 5696
= 5697 1
+ 3483 5690
+ 51 5699
+ 3689 5695
+ 51 5701
= 5702 223
= 5701 1
+ 3483 5689
+ 3458 5705
+ 3689 5694
+ 3756 5707
= 5708 4107
= 5707 1
+ 3483 5688
+ 3477 5711
+ 3689 5693
+ 3757 5713
= 5714 5044
spec 5649 3498 5657
refl 5712
law 5717
subst 5715 5711 5618 5716 5718
spec 5649 5688 5657
subst 5710 5712 5619 5719 5720
refl 5706
law 5722
subst 5709 5705 5619 5721 5723
spec 5669 5689 5670
subst 5704 5706 5620 5724 5725
refl 5700
law 5727
subst 5703 5699 5620 5726 5728
spec 5678 5690 5679
subst 5698 5700 5621 5729 5730
+ 3569 3633
+ 3483 5732
+ 3695 3769
+ 3689 5734
= 5735 5647
= 5734 1
+ 3477 3497
+ 3477 5738
+ 3458 5739
+ 51 5740
+ 3484 5741
+ 3757 4051
+ 3757 5743
+ 3756 5744
+ 51 5745
+ 3690 5746
= 5747 1
+ 3484 5740
+ 51 5749
+ 3690 5745
+ 51 5751
= 5752 223
= 5751 1
+ 3484 5739
+ 3458 5755
+ 3690 5744
+ 3756 5757
= 5758 4107
= 5757 1
+ 3484 5738
+ 3477 5761
+ 3690 5743
+ 3757 5763
= 5764 5044
+ 3690 5044
+ 3690 1
+ 3757 5767
= 5766 5768
* 107 4790
+ 5770 8
+ 5770 1
+ 5 5772
= 5771 5773
all 5774
spec 34 3484 464
spec 5775 3477 5776
spec 5769 3497 5777
refl 5762
law 5779
subst 5765 5761 5688 5778 5780
spec 5769 5738 5777
subst 5760 5762 5689 5781 5782
refl 5756
law 5784
subst 5759 5755 5689 5783 5785
+ 3690 4107
+ 3756 5767
= 5787 5788
spec 5775 3458 5776
spec 5789 5739 5790
subst 5754 5756 5690 5786 5791
refl 5750
law 5793
subst 5753 5749 5690 5792 5794
+ 3690 223
+ 51 5767
= 5796 5797
spec 5775 51 5776
spec 5798 5740 5799
subst 5748 5750 5691 5795 5800
+ 3568 3633
+ 3484 5802
+ 3694 3769
+ 3690 5804
= 5805 5767
= 5804 1
+ 3477 3496
+ 3477 5808
+ 3458 5809
+ 51 5810
+ 3485 5811
+ 3757 4050
+ 3757 5813
+ 3756 5814
+ 51 5815
+ 3691 5816
= 5817 1
+ 3485 5810
+ 51 5819
+ 3691 5815
+ 51 5821
= 5822 223
= 5821 1
+ 3485 5809
+ 3458 5825
+ 3691 5814
+ 3756 5827
= 5828 4107
= 5827 1
+ 3485 5808
+ 3477 5831
+ 3691 5813
+ 3757 5833
= 5834 5044
+ 3691 5044
+ 3691 1
+ 3757 5837
= 5836 5838
* 107 4855
+ 5840 8
+ 5840 1
+ 5 5842
= 5841 5843
all 5844
spec 34 3485 464
spec 5845 3477 5846
spec 5839 3496 5847
refl 5832
law 5849
subst 5835 5831 5738 5848 5850
spec 5839 5808 5847
subst 5830 5832 5739 5851 5852
refl 5826
law 5854
subst 5829 5825 5739 5853 5855
+ 3691 4107
+ 3756 5837
= 5857 5858
spec 5845 3458 5846
spec 5859 5809 5860
subst 5824 5826 5740 5856 5861
refl 5820
law 5863
subst 5823 5819 5740 5862 5864
+ 3691 223
+ 51 5837
= 5866 5867
spec 5845 51 5846
spec 5868 5810 5869
subst 5818 5820 5741 5865 5870
+ 3567 3633
+ 3485 5872
+ 3693 3769
+ 3691 5874
= 5875 5837
= 5874 1
+ 3477 3495
+ 3477 5878
+ 3458 5879
+ 51 5880
+ 3485 5881
+ 3757 4049
+ 3757 5883
+ 3756 5884
+ 51 5885
+ 3691 5886
= 5887 1
+ 3485 5880
+ 51 5889
+ 3691 5885
+ 51 5891
= 5892 223
= 5891 1
+ 3485 5879
+ 3458 5895
+ 3691 5884
+ 3756 5897
= 5898 4107
= 5897 1
+ 3485 5878
+ 3477 5901
+ 3691 5883
+ 3757 5903
= 5904 5044
spec 5839 3495 5847
refl 5902
law 5907
subst 5905 5901 5808 5906 5908
spec 5839 5878 5847
subst 5900 5902 5809 5909 5910
refl 5896
law 5912
subst 5899 5895 5809 5911 5913
spec 5859 5879 5860
subst 5894 5896 5810 5914 5915
refl 5890
law 5917
subst 5893 5889 5810 5916 5918
spec 5868 5880 5869
subst 5888 5890 5811 5919 5920
+ 3486 3633
+ 3485 5922
+ 3692 3769
+ 3691 5924
= 5925 5837
= 5924 1
+ 3486 3632
+ 51 5928
+ 3692 3768
+ 51 5930
= 5931 223
= 5930 1
+ 3486 3631
+ 3458 5934
+ 3692 3767
+ 3756 5936
= 5937 4107
= 5936 1
+ 3486 3630
+ 3477 5940
+ 3692 3766
+ 3757 5942
= 5943 5044
+ 3692 5044
+ 3757 3779
= 5945 5946
* 107 4968
+ 5948 8
+ 5948 1
+ 5 5950
= 5949 5951
all 5952
spec 34 3486 464
spec 5953 3477 5954
spec 5947 3494 5955
refl 5941
law 5957
subst 5944 5940 5878 5956 5958
spec 5947 3630 5955
subst 5939 5941 5879 5959 5960
refl 5935
law 5962
subst 5938 5934 5879 5961 5963
+ 3692 4107
+ 3756 3779
= 5965 5966
spec 5953 3458 5954
spec 5967 3631 5968
subst 5933 5935 5880 5964 5969
refl 5929
law 5971
subst 5932 5928 5880 5970 5972
+ 3692 223
+ 51 3779
= 5974 5975
spec 5953 51 5954
spec 5976 3632 5977
subst 5927 5929 5881 5973 5978
refl 5923
law 5980
subst 5926 5922 5881 5979 5981
+ 3693 1
+ 3691 3779
= 5983 5984
+ 5840 5
+ 5986 1
= 5987 5841
all 5988
spec 23 3485 464
spec 5989 3486 5990
spec 5985 3633 5991
subst 5877 5923 5882 5982 5992
subst 5877 5882 5811 5921 5993
refl 5873
law 5995
subst 5876 5872 5811 5994 5996
+ 3694 1
+ 3691 5983
= 5998 5999
spec 5989 3567 5990
spec 6000 3633 6001
subst 5807 5873 5812 5997 6002
subst 5807 5812 5741 5871 6003
refl 5803
law 6005
subst 5806 5802 5741 6004 6006
+ 3695 1
+ 3690 5998
= 6008 6009
+ 5770 5
+ 6011 1
= 6012 5771
all 6013
spec 23 3484 464
spec 6014 3568 6015
spec 6010 3633 6016
subst 5737 5803 5742 6007 6017
subst 5737 5742 5691 5801 6018
refl 5733
law 6020
subst 5736 5732 5691 6019 6021
+ 3696 1
+ 3689 6008
= 6023 6024
+ 5650 5
+ 6026 1
= 6027 5651
all 6028
spec 23 3483 464
spec 6029 3569 6030
spec 6025 3633 6031
subst 5687 5733 5692 6022 6032
subst 5687 5692 5621 5731 6033
refl 5683
law 6035
subst 5686 5682 5621 6034 6036
+ 3697 1
+ 3689 6023
= 6038 6039
spec 6029 3570 6030
spec 6040 3633 6041
subst 5617 5683 5622 6037 6042
subst 5617 5622 5571 5681 6043
refl 5613
law 6045
subst 5616 5612 5571 6044 6046
+ 3698 1
+ 3688 6038
= 6048 6049
+ 5430 5
+ 6051 1
= 6052 5431
all 6053
spec 23 3482 464
spec 6054 3571 6055
spec 6050 3633 6056
subst 5567 5613 5572 6047 6057
subst 5567 5572 5521 5611 6058
refl 5563
law 6060
subst 5566 5562 5521 6059 6061
+ 3699 1
+ 3688 6048
= 6063 6064
spec 6054 3572 6055
spec 6065 3633 6066
subst 5517 5563 5522 6062 6067
subst 5517 5522 5471 5561 6068
refl 5513
law 6070
subst 5516 5512 5471 6069 6071
+ 3700 1
+ 3688 6063
= 6073 6074
spec 6054 3573 6055
spec 6075 3633 6076
subst 5467 5513 5472 6072 6077
subst 5467 5472 5401 5511 6078
refl 5463
law 6080
subst 5466 5462 5401 6079 6081
+ 3701 1
+ 3688 6073
= 6083 6084
spec 6054 3574 6055
spec 6085 3633 6086
subst 5397 5463 5402 6082 6087
subst 5397 5402 5351 5461 6088
refl 5393
law 6090
subst 5396 5392 5351 6089 6091
+ 3702 1
+ 3687 6083
= 6093 6094
+ 5310 5
+ 6096 1
= 6097 5311
all 6098
spec 23 3481 464
spec 6099 3575 6100
spec 6095 3633 6101
subst 5347 5393 5352 6092 6102
subst 5347 5352 5281 5391 6103
refl 5343
law 6105
subst 5346 5342 5281 6104 6106
+ 3703 1
+ 3687 6093
= 6108 6109
spec 6099 3576 6100
spec 6110 3633 6111
subst 5277 5343 5282 6107 6112
subst 5277 5282 5211 5341 6113
refl 5273
law 6115
subst 5276 5272 5211 6114 6116
+ 3704 1
+ 3686 6108
= 6118 6119
+ 5240 5
+ 6121 1
= 6122 5241
all 6123
spec 23 3480 464
spec 6124 3577 6125
spec 6120 3633 6126
subst 5207 5273 5212 6117 6127
subst 5207 5212 5161 5271 6128
refl 5203
law 6130
subst 5206 5202 5161 6129 6131
+ 3705 1
+ 3685 6118
= 6133 6134
+ 5120 5
+ 6136 1
= 6137 5121
all 6138
spec 23 3479 464
spec 6139 3578 6140
spec 6135 3633 6141
subst 5157 5203 5162 6132 6142
subst 5157 5162 5091 5201 6143
refl 5153
law 6145
subst 5156 5152 5091 6144 6146
+ 3706 1
+ 3685 6133
= 6148 6149
spec 6139 3579 6140
spec 6150 3633 6151
subst 5087 5153 5092 6147 6152
subst 5087 5092 5020 5151 6153
refl 5083
law 6155
subst 5086 5082 5020 6154 6156
+ 3707 1
+ 3684 6148
= 6158 6159
+ 5050 5
+ 6161 1
= 6162 5051
all 6163
spec 23 3478 464
spec 6164 3580 6165
spec 6160 3633 6166
subst 5016 5083 5021 6157 6167
subst 5016 5021 4994 5081 6168
refl 5012
law 6170
subst 5015 5011 4994 6169 6171
+ 3708 1
+ 3683 6158
= 6173 6174
+ 4969 5
+ 6176 1
= 6177 4970
all 6178
spec 23 3476 464
spec 6179 3581 6180
spec 6175 3633 6181
subst 4992 5012 4995 6172 6182
subst 4992 4995 4953 5010 6183
refl 4988
law 6185
subst 4991 4987 4953 6184 6186
+ 3709 1
+ 3683 6173
= 6188 6189
spec 6179 3582 6180
spec 6190 3633 6191
subst 4951 4988 4954 6187 6192
subst 4951 4954 4929 4986 6193
refl 4947
law 6195
subst 4950 4946 4929 6194 6196
+ 3710 1
+ 3681 6188
= 6198 6199
+ 4856 5
+ 6201 1
= 6202 4857
all 6203
spec 23 3474 464
spec 6204 3583 6205
spec 6200 3633 6206
subst 4927 4947 4930 6197 6207
subst 4927 4930 4905 4945 6208
refl 4923
law 6210
subst 4926 4922 4905 6209 6211
+ 3711 1
+ 3681 6198
= 6213 6214
spec 6204 3584 6205
spec 6215 3633 6216
subst 4903 4923 4906 6212 6217
subst 4903 4906 4881 4921 6218
refl 4899
law 6220
subst 4902 4898 4881 6219 6221
+ 3712 1
+ 3681 6213
= 6223 6224
spec 6204 3585 6205
spec 6225 3633 6226
subst 4879 4899 4882 6222 6227
subst 4879 4882 4840 4897 6228
refl 4875
law 6230
subst 4878 4874 4840 6229 6231
+ 3713 1
+ 3681 6223
= 6233 6234
spec 6204 3586 6205
spec 6235 3633 6236
subst 4838 4875 4841 6232 6237
subst 4838 4841 4816 4873 6238
refl 4834
law 6240
subst 4837 4833 4816 6239 6241
+ 3714 1
+ 3679 6233
= 6243 6244
+ 4791 5
+ 6246 1
= 6247 4792
all 6248
spec 23 3472 464
spec 6249 3587 6250
spec 6245 3633 6251
subst 4814 4834 4817 6242 6252
subst 4814 4817 4775 4832 6253
refl 4810
law 6255
subst 4813 4809 4775 6254 6256
+ 3715 1
+ 3679 6243
= 6258 6259
spec 6249 3588 6250
spec 6260 3633 6261
subst 4773 4810 4776 6257 6262
subst 4773 4776 4751 4808 6263
refl 4769
law 6265
subst 4772 4768 4751 6264 6266
+ 3716 1
+ 3677 6258
= 6268 6269
+ 4678 5
+ 6271 1
= 6272 4679
all 6273
spec 23 3470 464
spec 6274 3589 6275
spec 6270 3633 6276
subst 4749 4769 4752 6267 6277
subst 4749 4752 4727 4767 6278
refl 4745
law 6280
subst 4748 4744 4727 6279 6281
+ 3717 1
+ 3677 6268
= 6283 6284
spec 6274 3590 6275
spec 6285 3633 6286
subst 4725 4745 4728 6282 6287
subst 4725 4728 4703 4743 6288
refl 4721
law 6290
subst 4724 4720 4703 6289 6291
+ 3718 1
+ 3677 6283
= 6293 6294
spec 6274 3591 6275
spec 6295 3633 6296
subst 4701 4721 4704 6292 6297
subst 4701 4704 4662 4719 6298
refl 4697
law 6300
subst 4700 4696 4662 6299 6301
+ 3719 1
+ 3677 6293
= 6303 6304
spec 6274 3592 6275
spec 6305 3633 6306
subst 4660 4697 4663 6302 6307
subst 4660 4663 4638 4695 6308
refl 4656
law 6310
subst 4659 4655 4638 6309 6311
+ 3720 1
+ 3675 6303
= 6313 6314
+ 4469 5
+ 6316 1
= 6317 4470
all 6318
spec 23 3468 464
spec 6319 3593 6320
spec 6315 3633 6321
subst 4636 4656 4639 6312 6322
subst 4636 4639 4614 4654 6323
refl 4632
law 6325
subst 4635 4631 4614 6324 6326
+ 3721 1
+ 3675 6313
= 6328 6329
spec 6319 3594 6320
spec 6330 3633 6331
subst 4612 4632 4615 6327 6332
subst 4612 4615 4590 4630 6333
refl 4608
law 6335
subst 4611 4607 4590 6334 6336
+ 3722 1
+ 3675 6328
= 6338 6339
spec 6319 3595 6320
spec 6340 3633 6341
subst 4588 4608 4591 6337 6342
subst 4588 4591 4566 4606 6343
refl 4584
law 6345
subst 4587 4583 4566 6344 6346
+ 3723 1
+ 3675 6338
= 6348 6349
spec 6319 3596 6320
spec 6350 3633 6351
subst 4564 4584 4567 6347 6352
subst 4564 4567 4542 4582 6353
refl 4560
law 6355
subst 4563 4559 4542 6354 6356
+ 3724 1
+ 3675 6348
= 6358 6359
spec 6319 3597 6320
spec 6360 3633 6361
subst 4540 4560 4543 6357 6362
subst 4540 4543 4518 4558 6363
refl 4536
law 6365
subst 4539 4535 4518 6364 6366
+ 3725 1
+ 3675 6358
= 6368 6369
spec 6319 3598 6320
spec 6370 3633 6371
subst 4516 4536 4519 6367 6372
subst 4516 4519 4494 4534 6373
refl 4512
law 6375
subst 4515 4511 4494 6374 6376
+ 3726 1
+ 3675 6368
= 6378 6379
spec 6319 3599 6320
spec 6380 3633 6381
subst 4492 4512 4495 6377 6382
subst 4492 4495 4453 4510 6383
refl 4488
law 6385
subst 4491 4487 4453 6384 6386
+ 3727 1
+ 3675 6378
= 6388 6389
spec 6319 3600 6320
spec 6390 3633 6391
subst 4451 4488 4454 6387 6392
subst 4451 4454 4429 4486 6393
refl 4447
law 6395
subst 4450 4446 4429 6394 6396
+ 3728 1
+ 3673 6388
= 6398 6399
+ 4356 5
+ 6401 1
= 6402 4357
all 6403
spec 23 3466 464
spec 6404 3601 6405
spec 6400 3633 6406
subst 4427 4447 4430 6397 6407
subst 4427 4430 4405 4445 6408
refl 4423
law 6410
subst 4426 4422 4405 6409 6411
+ 3729 1
+ 3673 6398
= 6413 6414
spec 6404 3602 6405
spec 6415 3633 6416
subst 4403 4423 4406 6412 6417
subst 4403 4406 4381 4421 6418
refl 4399
law 6420
subst 4402 4398 4381 6419 6421
+ 3730 1
+ 3673 6413
= 6423 6424
spec 6404 3603 6405
spec 6425 3633 6426
subst 4379 4399 4382 6422 6427
subst 4379 4382 4340 4397 6428
refl 4375
law 6430
subst 4378 4374 4340 6429 6431
+ 3731 1
+ 3673 6423
= 6433 6434
spec 6404 3604 6405
spec 6435 3633 6436
subst 4338 4375 4341 6432 6437
subst 4338 4341 4316 4373 6438
refl 4334
law 6440
subst 4337 4333 4316 6439 6441
+ 3732 1
+ 3671 6433
= 6443 6444
+ 4291 5
+ 6446 1
= 6447 4292
all 6448
spec 23 3464 464
spec 6449 3605 6450
spec 6445 3633 6451
subst 4314 4334 4317 6442 6452
subst 4314 4317 4275 4332 6453
refl 4310
law 6455
subst 4313 4309 4275 6454 6456
+ 3733 1
+ 3671 6443
= 6458 6459
spec 6449 3606 6450
spec 6460 3633 6461
subst 4273 4310 4276 6457 6462
subst 4273 4276 4251 4308 6463
refl 4269
law 6465
subst 4272 4268 4251 6464 6466
+ 3734 1
+ 3669 6458
= 6468 6469
+ 4178 5
+ 6471 1
= 6472 4179
all 6473
spec 23 3462 464
spec 6474 3607 6475
spec 6470 3633 6476
subst 4249 4269 4252 6467 6477
subst 4249 4252 4227 4267 6478
refl 4245
law 6480
subst 4248 4244 4227 6479 6481
+ 3735 1
+ 3669 6468
= 6483 6484
spec 6474 3608 6475
spec 6485 3633 6486
subst 4225 4245 4228 6482 6487
subst 4225 4228 4203 4243 6488
refl 4221
law 6490
subst 4224 4220 4203 6489 6491
+ 3736 1
+ 3669 6483
= 6493 6494
spec 6474 3609 6475
spec 6495 3633 6496
subst 4201 4221 4204 6492 6497
subst 4201 4204 4162 4219 6498
refl 4197
law 6500
subst 4200 4196 4162 6499 6501
+ 3737 1
+ 3669 6493
= 6503 6504
spec 6474 3610 6475
spec 6505 3633 6506
subst 4160 4197 4163 6502 6507
subst 4160 4163 4138 4195 6508
refl 4156
law 6510
subst 4159 4155 4138 6509 6511
+ 3738 1
+ 3667 6503
= 6513 6514
+ 4113 5
+ 6516 1
= 6517 4114
all 6518
spec 23 3460 464
spec 6519 3611 6520
spec 6515 3633 6521
subst 4136 4156 4139 6512 6522
subst 4136 4139 4047 4154 6523
refl 4132
law 6525
subst 4135 4131 4047 6524 6526
+ 3739 1
+ 3667 6513
= 6528 6529
spec 6519 3612 6520
spec 6530 3633 6531
subst 4045 4132 4048 6527 6532
subst 4045 4048 4023 4130 6533
refl 4041
law 6535
subst 4044 4040 4023 6534 6536
+ 3740 1
+ 3665 6528
= 6538 6539
+ 4031 5
+ 6541 1
= 6542 4032
all 6543
spec 23 3457 464
spec 6544 3613 6545
spec 6540 3633 6546
subst 4022 4041 4024 6537 6547
subst 4022 4024 4014 4039 6548
refl 4018
law 6550
subst 4021 4017 4014 6549 6551
+ 3741 1
+ 3662 6538
= 6553 6554
+ 3999 5
+ 6556 1
= 6557 4000
all 6558
spec 23 3454 464
spec 6559 3614 6560
spec 6555 3633 6561
subst 4013 4018 4015 6552 6562
subst 4013 4015 3991 4016 6563
refl 4009
law 6565
subst 4012 4008 3991 6564 6566
+ 3742 1
+ 3662 6553
= 6568 6569
spec 6559 3615 6560
spec 6570 3633 6571
subst 3990 4009 3992 6567 6572
subst 3990 3992 3968 4007 6573
refl 3986
law 6575
subst 3989 3985 3968 6574 6576
+ 3743 1
+ 3659 6568
= 6578 6579
+ 3976 5
+ 6581 1
= 6582 3977
all 6583
spec 23 3451 464
spec 6584 3616 6585
spec 6580 3633 6586
subst 3967 3986 3969 6577 6587
subst 3967 3969 3959 3984 6588
refl 3963
law 6590
subst 3966 3962 3959 6589 6591
+ 3744 1
+ 3656 6578
= 6593 6594
+ 3944 5
+ 6596 1
= 6597 3945
all 6598
spec 23 3448 464
spec 6599 3617 6600
spec 6595 3633 6601
subst 3958 3963 3960 6592 6602
subst 3958 3960 3935 3961 6603
refl 3954
law 6605
subst 3957 3953 3935 6604 6606
+ 3745 1
+ 3656 6593
= 6608 6609
spec 6599 3618 6600
spec 6610 3633 6611
subst 3934 3954 3936 6607 6612
subst 3934 3936 3926 3952 6613
refl 3930
law 6615
subst 3933 3929 3926 6614 6616
+ 3746 1
+ 3652 6608
= 6618 6619
+ 3893 5
+ 6621 1
= 6622 3894
all 6623
spec 23 3444 464
spec 6624 3619 6625
spec 6620 3633 6626
subst 3925 3930 3927 6617 6627
subst 3925 3927 3917 3928 6628
refl 3921
law 6630
subst 3924 3920 3917 6629 6631
+ 3747 1
+ 3652 6618
= 6633 6634
spec 6624 3620 6625
spec 6635 3633 6636
subst 3916 3921 3918 6632 6637
subst 3916 3918 3908 3919 6638
refl 3912
law 6640
subst 3915 3911 3908 6639 6641
+ 3748 1
+ 3652 6633
= 6643 6644
spec 6624 3621 6625
spec 6645 3633 6646
subst 3907 3912 3909 6642 6647
subst 3907 3909 3884 3910 6648
refl 3903
law 6650
subst 3906 3902 3884 6649 6651
+ 3749 1
+ 3652 6643
= 6653 6654
spec 6624 3622 6625
spec 6655 3633 6656
subst 3883 3903 3885 6652 6657
subst 3883 3885 3875 3901 6658
refl 3879
law 6660
subst 3882 3878 3875 6659 6661
+ 3750 1
+ 3648 6653
= 6663 6664
+ 3860 5
+ 6666 1
= 6667 3861
all 6668
spec 23 3440 464
spec 6669 3623 6670
spec 6665 3633 6671
subst 3874 3879 3876 6662 6672
subst 3874 3876 3851 3877 6673
refl 3870
law 6675
subst 3873 3869 3851 6674 6676
+ 3751 1
+ 3648 6663
= 6678 6679
spec 6669 3624 6670
spec 6680 3633 6681
subst 3850 3870 3852 6677 6682
subst 3850 3852 3826 3868 6683
refl 3846
law 6685
subst 3849 3845 3826 6684 6686
+ 3752 1
+ 3644 6678
= 6688 6689
+ 3836 5
+ 6691 1
= 6692 3837
all 6693
spec 23 3436 464
spec 6694 3625 6695
spec 6690 3633 6696
subst 3825 3846 3827 6687 6697
subst 3825 3827 3817 3844 6698
refl 3821
law 6700
subst 3824 3820 3817 6699 6701
+ 3753 1
+ 3639 6688
= 6703 6704
+ 3802 5
+ 6706 1
= 6707 3803
all 6708
spec 23 3431 464
spec 6709 3626 6710
spec 6705 3633 6711
subst 3816 3821 3818 6702 6712
subst 3816 3818 3792 3819 6713
refl 3812
law 6715
subst 3815 3811 3792 6714 6716
+ 3754 1
+ 3639 6703
= 6718 6719
spec 6709 3627 6710
spec 6720 3633 6721
subst 3791 3812 3793 6717 6722
subst 3791 3793 3772 3810 6723
refl 3787
law 6725
subst 3790 3786 3772 6724 6726
+ 3755 1
+ 3486 6718
= 6728 6729
+ 3692 5
+ 6731 1
= 6732 3778
all 6733
spec 23 3426 464
spec 6734 3628 6735
spec 6730 3633 6736
subst 3771 3787 3773 6727 6737
subst 3771 3773 3562 3785 6738
+ 3629 3406
+ 3755 3563
= 6741 6728
= 3563 223
= 3415 1
+ 3477 3487
+ 3477 6745
+ 3458 6746
+ 3493 6747
+ 3757 3758
+ 3757 6749
+ 3756 6750
+ 3764 6751
= 6752 1
+ 3487 3492
+ 3477 6754
+ 3477 6755
+ 3458 6756
+ 3488 6757
+ 3758 3763
+ 3757 6759
+ 3757 6760
+ 3756 6761
+ 3759 6762
= 6763 1
+ 3488 6756
+ 3458 6765
+ 3759 6761
+ 3756 6767
= 6768 4107
= 6767 1
+ 3488 6755
+ 3477 6771
+ 3759 6760
+ 3757 6773
= 6774 5044
= 6773 1
+ 3488 6754
+ 3477 6777
+ 3759 6759
+ 3757 6779
= 6780 5044
+ 3758 1
+ 3759 6782
+ 3759 1
+ 3758 6784
= 6783 6785
* 260 2008
+ 6787 8
+ 6787 1
+ 5 6789
= 6788 6790
all 6791
spec 34 3488 464
spec 6792 3487 6793
spec 6786 3492 6794
refl 6778
law 6796
subst 6781 6777 3494 6795 6797
+ 3759 5044
+ 3757 6784
= 6799 6800
spec 6792 3477 6793
spec 6801 6754 6802
subst 6776 6778 3630 6798 6803
refl 6772
law 6805
subst 6775 6771 3630 6804 6806
spec 6801 6755 6802
subst 6770 6772 3631 6807 6808
refl 6766
law 6810
subst 6769 6765 3631 6809 6811
+ 3759 4107
+ 3756 6784
= 6813 6814
spec 6792 3458 6793
spec 6815 6756 6816
subst 6764 6766 3632 6812 6817
+ 3492 6747
+ 3488 6819
+ 3763 6751
+ 3759 6821
= 6822 6784
= 6821 1
+ 3487 3491
+ 3477 6825
+ 3477 6826
+ 3458 6827
+ 3489 6828
+ 3758 3762
+ 3757 6830
+ 3757 6831
+ 3756 6832
+ 3760 6833
= 6834 1
+ 3489 6827
+ 3458 6836
+ 3760 6832
+ 3756 6838
= 6839 4107
= 6838 1
+ 3489 6826
+ 3477 6842
+ 3760 6831
+ 3757 6844
= 6845 5044
= 6844 1
+ 3489 6825
+ 3477 6848
+ 3760 6830
+ 3757 6850
= 6851 5044
+ 3760 6782
+ 3760 1
+ 3758 6854
= 6853 6855
* 260 1960
+ 6857 8
+ 6857 1
+ 5 6859
= 6858 6860
all 6861
spec 34 3489 464
spec 6862 3487 6863
spec 6856 3491 6864
refl 6849
law 6866
subst 6852 6848 6754 6865 6867
+ 3760 5044
+ 3757 6854
= 6869 6870
spec 6862 3477 6863
spec 6871 6825 6872
subst 6847 6849 6755 6868 6873
refl 6843
law 6875
subst 6846 6842 6755 6874 6876
spec 6871 6826 6872
subst 6841 6843 6756 6877 6878
refl 6837
law 6880
subst 6840 6836 6756 6879 6881
+ 3760 4107
+ 3756 6854
= 6883 6884
spec 6862 3458 6863
spec 6885 6827 6886
subst 6835 6837 6757 6882 6887
+ 3491 6747
+ 3489 6889
+ 3762 6751
+ 3760 6891
= 6892 6854
= 6891 1
+ 3487 3490
+ 3477 6895
+ 3477 6896
+ 3458 6897
+ 3489 6898
+ 3758 3761
+ 3757 6900
+ 3757 6901
+ 3756 6902
+ 3760 6903
= 6904 1
+ 3489 6897
+ 3458 6906
+ 3760 6902
+ 3756 6908
= 6909 4107
= 6908 1
+ 3489 6896
+ 3477 6912
+ 3760 6901
+ 3757 6914
= 6915 5044
= 6914 1
+ 3489 6895
+ 3477 6918
+ 3760 6900
+ 3757 6920
= 6921 5044
spec 6856 3490 6864
refl 6919
law 6924
subst 6922 6918 6825 6923 6925
spec 6871 6895 6872
subst 6917 6919 6826 6926 6927
refl 6913
law 6929
subst 6916 6912 6826 6928 6930
spec 6871 6896 6872
subst 6911 6913 6827 6931 6932
refl 6907
law 6934
subst 6910 6906 6827 6933 6935
spec 6885 6897 6886
subst 6905 6907 6828 6936 6937
+ 3490 6747
+ 3489 6939
+ 3761 6751
+ 3760 6941
= 6942 6854
= 6941 1
+ 3490 6746
+ 3458 6945
+ 3761 6750
+ 3756 6947
= 6948 4107
= 6947 1
+ 3490 6745
+ 3477 6951
+ 3761 6749
+ 3757 6953
= 6954 5044
= 6953 1
+ 3490 3487
+ 3477 6957
+ 3761 3758
+ 3757 6959
= 6960 5044
+ 3761 1
+ 1 3761
= 6962 6963
spec 15 3490 464
spec 6964 3487 6965
refl 6958
law 6967
subst 6961 6957 6895 6966 6968
+ 3761 5044
+ 3757 6962
= 6970 6971
* 309 1960
+ 6973 8
+ 6973 1
+ 5 6975
= 6974 6976
all 6977
spec 34 3490 464
spec 6978 3477 6979
spec 6972 3487 6980
subst 6956 6958 6896 6969 6981
refl 6952
law 6983
subst 6955 6951 6896 6982 6984
spec 6972 6745 6980
subst 6950 6952 6897 6985 6986
refl 6946
law 6988
subst 6949 6945 6897 6987 6989
+ 3761 4107
+ 3756 6962
= 6991 6992
spec 6978 3458 6979
spec 6993 6746 6994
subst 6944 6946 6898 6990 6995
refl 6940
law 6997
subst 6943 6939 6898 6996 6998
+ 3762 1
+ 3760 6962
= 7000 7001
+ 6857 5
+ 7003 1
= 7004 6858
all 7005
spec 23 3489 464
spec 7006 3490 7007
spec 7002 6747 7008
subst 6894 6940 6899 6999 7009
subst 6894 6899 6828 6938 7010
refl 6890
law 7012
subst 6893 6889 6828 7011 7013
+ 3763 1
+ 3760 7000
= 7015 7016
spec 7006 3491 7007
spec 7017 6747 7018
subst 6824 6890 6829 7014 7019
subst 6824 6829 6757 6888 7020
refl 6820
law 7022
subst 6823 6819 6757 7021 7023
+ 3764 1
+ 3759 7015
= 7025 7026
+ 6787 5
+ 7028 1
= 7029 6788
all 7030
spec 23 3488 464
spec 7031 3492 7032
spec 7027 6747 7033
subst 6753 6820 6758 7024 7034
subst 6753 6758 3632 6818 7035
+ 3493 323
+ 3764 3414
= 7038 7025
= 3414 1
* 1 1
+ 64 240
+ 64 7042
+ 7041 7043
* 305 7044
+ 2998 295
+ 2998 7046
+ 240 7047
* 338 7048
= 7049 1
* 305 7041
* 305 7043
+ 7051 7052
* 338 240
* 338 7047
+ 7054 7055
= 7056 1
+ 3458 7052
+ 3756 7055
= 7059 4107
= 7055 1
* 305 64
* 305 7042
+ 7062 7063
* 338 2998
* 338 7046
+ 7065 7066
= 7067 1
+ 3477 7063
+ 3757 7066
= 7070 5044
= 7066 1
* 305 240
+ 7062 7073
* 338 295
+ 7065 7075
= 7076 1
+ 3477 7073
+ 3757 7075
= 7079 5044
= 7075 1
* 5 711
* 17 1381
= 7083 70
refl 7082
law 7085
subst 7084 711 1367 1384 7086
* 1367 5
spec 1372 5 1378
* 711 5
* 1381 17
= 7091 537
refl 7090
law 7093
subst 7092 711 1367 1384 7094
= 1 7091
spec 1391 5 1398
subst 7096 7090 7073 7097 7094
subst 7081 7090 7088 7095 7098
subst 7081 7088 7082 7089 7099
subst 7081 7082 3487 7087 7100
refl 7078
law 7102
subst 7080 7073 3487 7101 7103
+ 1 7075
= 7076 7105
= 7065 1
* 1 711
* 5 1381
= 7109 59
refl 7108
law 7111
subst 7110 711 1367 1384 7112
* 1460 5
spec 1465 5 1467
* 1469 5
* 1471 17
= 7117 537
refl 7116
law 7119
subst 7118 1469 1460 1474 7120
= 1 7117
spec 1481 5 1482
subst 7122 7116 7062 7123 7120
subst 7107 7116 7114 7121 7124
subst 7107 7114 7108 7115 7125
subst 7107 7108 3477 7113 7126
refl 7074
law 7128
subst 7106 7062 3477 7127 7129
subst 7077 7078 6745 7104 7130
+ 2998 1
* 338 7132
+ 7065 1359
= 7133 7134
spec 1443 64 1444
spec 7135 240 7136
subst 7072 7074 6745 7131 7137
refl 7069
law 7139
subst 7071 7063 6745 7138 7140
+ 1 7066
= 7067 7142
refl 7064
law 7144
subst 7143 7062 3477 7127 7145
subst 7068 7069 6746 7141 7146
spec 7135 7042 7136
subst 7061 7064 6746 7147 7148
refl 7058
law 7150
subst 7060 7052 6746 7149 7151
+ 1 7055
= 7056 7153
= 7054 1
* 1 1469
* 5 1471
= 7157 59
refl 7156
law 7159
subst 7158 1469 1460 1474 7160
* 1460 1
spec 1465 1 1467
* 1469 1
* 1471 5
= 7165 64
refl 7164
law 7167
subst 7166 1469 1460 1474 7168
= 1 7165
spec 1481 1 1482
subst 7170 7164 7051 7171 7168
subst 7155 7164 7162 7169 7172
subst 7155 7162 7156 7163 7173
subst 7155 7156 3458 7161 7174
refl 7053
law 7176
subst 7154 7051 3458 7175 7177
subst 7057 7058 6747 7152 7178
+ 240 1
* 338 7180
+ 7054 1359
= 7181 7182
spec 1443 7041 1444
spec 7183 7043 7184
subst 7050 7053 6747 7179 7185
= 3414 1359
= 3413 1
* 13 13
* 1755 1755
= 7190 1
+ 7041 64
+ 7192 7042
+ 240 2998
+ 7194 1
+ 240 7132
= 7195 7196
+ 295 5
+ 7198 1
+ 295 8
= 7199 7200
all 7201
spec 23 7041 464
spec 7202 64 7203
spec 7197 7042 7204
* 1 13
* 5 13
+ 7206 7207
* 5 1755
* 17 1755
+ 7209 7210
= 7211 1
+ 7192 7207
+ 7194 7210
= 7214 7195
= 7210 1
+ 59 240
+ 69 295
+ 1 295
= 7218 7219
refl 7217
law 7221
subst 7220 59 64 3003 7222
* 107 8
* 107 1
+ 143 7225
= 7224 7226
all 7227
spec 74 5 464
spec 7228 1 7229
spec 72 5 7230
subst 7216 7217 7042 7223 7231
refl 7213
law 7233
subst 7215 7207 7042 7232 7234
+ 1 7210
= 7211 7236
* 5 8
+ 240 59
= 7238 7239
spec 74 1 464
spec 73 1 7241
spec 7240 5 7242
refl 7208
law 7244
subst 7237 7206 7192 7243 7245
subst 7212 7213 7193 7235 7246
* 1755 1
+ 59 70
= 7248 7249
spec 80 1 464
spec 79 5 7251
spec 7250 13 7252
subst 7191 7208 7193 7247 7253
subst 7191 7193 7044 7205 7254
* 13 8
* 1755 18
= 7257 7248
refl 7256
law 7259
subst 7258 8 13 1891 7260
= 3413 1895
refl 254
law 7263
subst 7262 8 13 1891 7264
subst 7188 7256 7189 7261 7265
subst 7188 7189 7044 7255 7266
refl 323
law 7268
subst 7187 254 7044 7267 7269
subst 7040 7045 6747 7186 7270
refl 7037
law 7272
subst 7039 323 6747 7271 7273
+ 1 3414
= 3415 7275
= 2429 1
* 122 122
* 122 247
* 247 247
+ 7279 7280
+ 7279 7281
+ 7278 7282
* 305 7283
* 247 260
* 260 260
+ 7285 7286
+ 7285 7287
+ 7280 7288
* 338 7289
= 7290 1
* 305 7278
* 305 7282
+ 7292 7293
* 338 7280
* 338 7288
+ 7295 7296
= 7297 1
+ 3488 7293
+ 3759 7296
= 7300 6784
= 7296 1
* 305 7279
* 305 7281
+ 7303 7304
* 338 7285
* 338 7287
+ 7306 7307
= 7308 1
+ 3489 7304
+ 3760 7307
= 7311 6854
= 7307 1
* 305 7280
+ 7303 7314
* 338 7286
+ 7306 7316
= 7317 1
+ 3489 7314
+ 3760 7316
= 7320 6854
= 7316 1
* 247 1354
* 260 1356
= 7324 500
refl 7323
law 7326
subst 7325 1354 1092 1363 7327
* 1092 247
* 1140 1
* 260 1359
= 7330 7331
* 435 1
* 309 59
= 7333 7334
all 7335
spec 86 247 464
spec 7336 305 7337
spec 7332 247 7338
* 1354 247
* 1356 260
= 7341 829
refl 7340
law 7343
subst 7342 1354 1092 1363 7344
= 1 7341
* 1356 1
* 338 500
= 7347 7348
spec 1396 247 1397
spec 7349 247 7350
subst 7346 7340 7314 7351 7344
subst 7322 7340 7329 7345 7352
subst 7322 7329 7323 7339 7353
subst 7322 7323 3490 7328 7354
refl 7319
law 7356
subst 7321 7314 3490 7355 7357
+ 1 7316
= 7317 7359
= 7306 1
* 122 1354
* 247 1356
= 7363 996
refl 7362
law 7365
subst 7364 1354 1092 1363 7366
* 1088 247
* 1138 1
* 247 1359
= 7369 7370
* 383 1
* 260 59
= 7372 7373
all 7374
spec 86 122 464
spec 7375 305 7376
spec 7371 247 7377
* 504 247
* 1002 260
= 7380 829
refl 7379
law 7382
subst 7381 504 1088 1413 7383
= 1 7380
* 1002 1
* 338 996
= 7386 7387
spec 1396 122 1397
spec 7388 247 7389
subst 7385 7379 7303 7390 7383
subst 7361 7379 7368 7384 7391
subst 7361 7368 7362 7378 7392
subst 7361 7362 3489 7367 7393
refl 7315
law 7395
subst 7360 7303 3489 7394 7396
subst 7318 7319 3491 7358 7397
+ 7285 1
* 338 7399
+ 7306 1359
= 7400 7401
spec 1443 7279 1444
spec 7402 7280 7403
subst 7313 7315 3491 7398 7404
refl 7310
law 7406
subst 7312 7304 3491 7405 7407
+ 1 7307
= 7308 7409
refl 7305
law 7411
subst 7410 7303 3489 7394 7412
subst 7309 7310 3492 7408 7413
spec 7402 7281 7403
subst 7302 7305 3492 7414 7415
refl 7299
law 7417
subst 7301 7293 3492 7416 7418
+ 1 7296
= 7297 7420
= 7295 1
* 122 504
* 247 1002
= 7424 996
refl 7423
law 7426
subst 7425 504 1088 1413 7427
* 1088 122
spec 7371 122 7377
* 504 122
* 1002 247
= 7432 1108
refl 7431
law 7434
subst 7433 504 1088 1413 7435
= 1 7432
spec 7388 122 7389
subst 7437 7431 7292 7438 7435
subst 7422 7431 7429 7436 7439
subst 7422 7429 7423 7430 7440
subst 7422 7423 3488 7428 7441
refl 7294
law 7443
subst 7421 7292 3488 7442 7444
subst 7298 7299 3493 7419 7445
+ 7280 1
* 338 7447
+ 7295 1359
= 7448 7449
spec 1443 7278 1444
spec 7450 7282 7451
subst 7291 7294 3493 7446 7452
= 2429 1359
= 2426 1
* 1752 1752
* 1754 1754
= 7457 1
+ 7278 7279
+ 7459 7281
+ 7280 7285
+ 7461 1
+ 7280 7399
= 7462 7463
+ 7286 5
+ 7465 1
+ 7286 8
= 7466 7467
all 7468
spec 23 7278 464
spec 7469 7279 7470
spec 7464 7281 7471
* 122 1752
* 247 1752
+ 7473 7474
* 247 1754
* 260 1754
+ 7476 7477
= 7478 1
+ 7459 7474
+ 7461 7477
= 7481 7462
= 7477 1
+ 248 7280
+ 485 7286
+ 1 7286
= 7485 7486
spec 830 122 831
refl 7484
law 7489
subst 7487 248 7279 7488 7490
+ 247 1
* 260 7492
+ 485 500
= 7493 7494
spec 1831 122 1832
spec 7495 247 7496
subst 7483 7484 7281 7491 7497
refl 7480
law 7499
subst 7482 7474 7281 7498 7500
+ 1 7477
= 7478 7502
* 247 7492
+ 7280 996
= 7504 7505
spec 1864 122 1865
spec 7506 247 7507
refl 7475
law 7509
subst 7503 7473 7459 7508 7510
subst 7479 7480 7460 7501 7511
spec 1875 1752 1882
subst 7458 7475 7460 7512 7513
subst 7458 7460 7283 7472 7514
* 1752 314
* 1754 340
= 7517 1873
refl 7516
law 7519
subst 7518 314 1752 1901 7520
* 1 340
= 2426 7522
refl 315
law 7524
subst 7523 314 1752 1901 7525
subst 7455 7516 7456 7521 7526
subst 7455 7456 7283 7515 7527
refl 318
law 7529
subst 7454 315 7283 7528 7530
subst 7277 7284 3493 7453 7531
refl 3405
law 7533
subst 7276 318 3493 7532 7534
subst 6744 7037 6748 7274 7535
subst 6744 6748 3632 7036 7536
refl 3406
law 7538
subst 6743 3405 3632 7537 7539
refl 6740
law 7541
subst 6742 3406 3633 7540 7542
+ 1 3563
= 3564 7544
= 3381 1
* 1104 1104
+ 1141 1947
+ 1132 7548
+ 1139 7549
+ 1097 7550
* 7551 7551
= 7552 1
+ 3466 3468
+ 3462 7554
+ 3460 7555
+ 3444 7556
+ 3440 7557
+ 3431 7558
+ 3426 7559
+ 3466 3600
+ 3466 7561
+ 3466 7562
+ 3464 7563
+ 3464 7564
+ 3462 7565
+ 3462 7566
+ 3462 7567
+ 3460 7568
+ 3457 7569
+ 3454 7570
+ 3454 7571
+ 3451 7572
+ 3448 7573
+ 3448 7574
+ 3444 7575
+ 3444 7576
+ 3444 7577
+ 3440 7578
+ 3436 7579
+ 3431 7580
+ 7560 7581
+ 3673 3675
+ 3669 7583
+ 3667 7584
+ 3652 7585
+ 3648 7586
+ 3639 7587
+ 3486 7588
+ 3673 3726
+ 3673 7590
+ 3673 7591
+ 3671 7592
+ 3671 7593
+ 3669 7594
+ 3669 7595
+ 3669 7596
+ 3667 7597
+ 3665 7598
+ 3662 7599
+ 3662 7600
+ 3659 7601
+ 3656 7602
+ 3656 7603
+ 3652 7604
+ 3652 7605
+ 3652 7606
+ 3648 7607
+ 3644 7608
+ 3639 7609
+ 7589 7610
= 7611 1
+ 7559 7581
+ 3426 7613
+ 7588 7610
+ 3486 7615
= 7616 3775
= 7615 1
+ 7558 7581
+ 3431 7619
+ 7587 7610
+ 3639 7621
= 7622 3795
= 7621 1
+ 3436 3624
+ 3431 7625
+ 3440 7626
+ 3644 3750
+ 3639 7628
+ 3648 7629
= 7630 1
+ 3440 7625
+ 3431 7632
+ 3648 7628
+ 3639 7634
= 7635 3795
+ 3648 3829
+ 3644 3854
= 7637 7638
spec 3865 3436 3866
spec 7639 3624 7640
refl 7633
law 7642
subst 7636 7632 3626 7641 7643
+ 3648 3795
+ 3639 3854
= 7645 7646
spec 3865 3431 3866
spec 7647 7625 7648
subst 7631 7633 3627 7644 7649
+ 7557 7581
+ 3440 7651
+ 7586 7610
+ 3648 7653
= 7654 3854
= 7653 1
+ 3440 3622
+ 3436 7657
+ 3431 7658
+ 3444 7659
+ 3648 3748
+ 3644 7661
+ 3639 7662
+ 3652 7663
= 7664 1
+ 3444 7658
+ 3431 7666
+ 3652 7662
+ 3639 7668
= 7669 3795
= 7668 1
+ 3444 7657
+ 3436 7672
+ 3652 7661
+ 3644 7674
= 7675 3829
+ 3652 3854
+ 3648 3887
= 7677 7678
spec 3898 3440 3899
spec 7679 3622 7680
refl 7673
law 7682
subst 7676 7672 3624 7681 7683
+ 3652 3829
+ 3644 3887
= 7685 7686
spec 3898 3436 3899
spec 7687 7657 7688
subst 7671 7673 7625 7684 7689
refl 7667
law 7691
subst 7670 7666 7625 7690 7692
+ 3652 3795
+ 3639 3887
= 7694 7695
spec 3898 3431 3899
spec 7696 7658 7697
subst 7665 7667 7626 7693 7698
+ 7556 7581
+ 3444 7700
+ 7585 7610
+ 3652 7702
= 7703 3887
= 7702 1
+ 3457 3612
+ 3454 7706
+ 3454 7707
+ 3451 7708
+ 3448 7709
+ 3448 7710
+ 3444 7711
+ 3444 7712
+ 3444 7713
+ 3440 7714
+ 3436 7715
+ 3431 7716
+ 3460 7717
+ 3665 3738
+ 3662 7719
+ 3662 7720
+ 3659 7721
+ 3656 7722
+ 3656 7723
+ 3652 7724
+ 3652 7725
+ 3652 7726
+ 3648 7727
+ 3644 7728
+ 3639 7729
+ 3667 7730
= 7731 1
+ 3460 7716
+ 3431 7733
+ 3667 7729
+ 3639 7735
= 7736 3795
= 7735 1
+ 3460 7715
+ 3436 7739
+ 3667 7728
+ 3644 7741
= 7742 3829
= 7741 1
+ 3460 7714
+ 3440 7745
+ 3667 7727
+ 3648 7747
= 7748 3854
= 7747 1
+ 3460 7713
+ 3444 7751
+ 3667 7726
+ 3652 7753
= 7754 3887
= 7753 1
+ 3460 7712
+ 3444 7757
+ 3667 7725
+ 3652 7759
= 7760 3887
= 7759 1
+ 3460 7711
+ 3444 7763
+ 3667 7724
+ 3652 7765
= 7766 3887
= 7765 1
+ 3460 7710
+ 3448 7769
+ 3667 7723
+ 3656 7771
= 7772 3938
= 7771 1
+ 3460 7709
+ 3448 7775
+ 3667 7722
+ 3656 7777
= 7778 3938
= 7777 1
+ 3460 7708
+ 3451 7781
+ 3667 7721
+ 3659 7783
= 7784 3971
= 7783 1
+ 3460 7707
+ 3454 7787
+ 3667 7720
+ 3662 7789
= 7790 3994
= 7789 1
+ 3460 7706
+ 3454 7793
+ 3667 7719
+ 3662 7795
= 7796 3994
+ 3667 4026
+ 3665 4109
= 7798 7799
spec 4118 3457 4119
spec 7800 3612 7801
refl 7794
law 7803
subst 7797 7793 3614 7802 7804
+ 3667 3994
+ 3662 4109
= 7806 7807
spec 4118 3454 4119
spec 7808 7706 7809
subst 7792 7794 3615 7805 7810
refl 7788
law 7812
subst 7791 7787 3615 7811 7813
spec 7808 7707 7809
subst 7786 7788 3616 7814 7815
refl 7782
law 7817
subst 7785 7781 3616 7816 7818
+ 3667 3971
+ 3659 4109
= 7820 7821
spec 4118 3451 4119
spec 7822 7708 7823
subst 7780 7782 3617 7819 7824
refl 7776
law 7826
subst 7779 7775 3617 7825 7827
+ 3667 3938
+ 3656 4109
= 7829 7830
spec 4118 3448 4119
spec 7831 7709 7832
subst 7774 7776 3618 7828 7833
refl 7770
law 7835
subst 7773 7769 3618 7834 7836
spec 7831 7710 7832
subst 7768 7770 3619 7837 7838
refl 7764
law 7840
subst 7767 7763 3619 7839 7841
+ 3667 3887
+ 3652 4109
= 7843 7844
spec 4118 3444 4119
spec 7845 7711 7846
subst 7762 7764 3620 7842 7847
refl 7758
law 7849
subst 7761 7757 3620 7848 7850
spec 7845 7712 7846
subst 7756 7758 3621 7851 7852
refl 7752
law 7854
subst 7755 7751 3621 7853 7855
spec 7845 7713 7846
subst 7750 7752 3622 7856 7857
refl 7746
law 7859
subst 7749 7745 3622 7858 7860
+ 3667 3854
+ 3648 4109
= 7862 7863
spec 4118 3440 4119
spec 7864 7714 7865
subst 7744 7746 7657 7861 7866
refl 7740
law 7868
subst 7743 7739 7657 7867 7869
+ 3667 3829
+ 3644 4109
= 7871 7872
spec 4118 3436 4119
spec 7873 7715 7874
subst 7738 7740 7658 7870 7875
refl 7734
law 7877
subst 7737 7733 7658 7876 7878
+ 3667 3795
+ 3639 4109
= 7880 7881
spec 4118 3431 4119
spec 7882 7716 7883
subst 7732 7734 7659 7879 7884
+ 7555 7581
+ 3460 7886
+ 7584 7610
+ 3667 7888
= 7889 4109
= 7888 1
+ 3460 3610
+ 3457 7892
+ 3454 7893
+ 3454 7894
+ 3451 7895
+ 3448 7896
+ 3448 7897
+ 3444 7898
+ 3444 7899
+ 3444 7900
+ 3440 7901
+ 3436 7902
+ 3431 7903
+ 3462 7904
+ 3667 3736
+ 3665 7906
+ 3662 7907
+ 3662 7908
+ 3659 7909
+ 3656 7910
+ 3656 7911
+ 3652 7912
+ 3652 7913
+ 3652 7914
+ 3648 7915
+ 3644 7916
+ 3639 7917
+ 3669 7918
= 7919 1
+ 3462 7903
+ 3431 7921
+ 3669 7917
+ 3639 7923
= 7924 3795
= 7923 1
+ 3462 7902
+ 3436 7927
+ 3669 7916
+ 3644 7929
= 7930 3829
= 7929 1
+ 3462 7901
+ 3440 7933
+ 3669 7915
+ 3648 7935
= 7936 3854
= 7935 1
+ 3462 7900
+ 3444 7939
+ 3669 7914
+ 3652 7941
= 7942 3887
= 7941 1
+ 3462 7899
+ 3444 7945
+ 3669 7913
+ 3652 7947
= 7948 3887
= 7947 1
+ 3462 7898
+ 3444 7951
+ 3669 7912
+ 3652 7953
= 7954 3887
= 7953 1
+ 3462 7897
+ 3448 7957
+ 3669 7911
+ 3656 7959
= 7960 3938
= 7959 1
+ 3462 7896
+ 3448 7963
+ 3669 7910
+ 3656 7965
= 7966 3938
= 7965 1
+ 3462 7895
+ 3451 7969
+ 3669 7909
+ 3659 7971
= 7972 3971
= 7971 1
+ 3462 7894
+ 3454 7975
+ 3669 7908
+ 3662 7977
= 7978 3994
= 7977 1
+ 3462 7893
+ 3454 7981
+ 3669 7907
+ 3662 7983
= 7984 3994
= 7983 1
+ 3462 7892
+ 3457 7987
+ 3669 7906
+ 3665 7989
= 7990 4026
+ 3669 4109
+ 3667 4174
= 7992 7993
spec 4183 3460 4184
spec 7994 3610 7995
refl 7988
law 7997
subst 7991 7987 3612 7996 7998
+ 3669 4026
+ 3665 4174
= 8000 8001
spec 4183 3457 4184
spec 8002 7892 8003
subst 7986 7988 7706 7999 8004
refl 7982
law 8006
subst 7985 7981 7706 8005 8007
+ 3669 3994
+ 3662 4174
= 8009 8010
spec 4183 3454 4184
spec 8011 7893 8012
subst 7980 7982 7707 8008 8013
refl 7976
law 8015
subst 7979 7975 7707 8014 8016
spec 8011 7894 8012
subst 7974 7976 7708 8017 8018
refl 7970
law 8020
subst 7973 7969 7708 8019 8021
+ 3669 3971
+ 3659 4174
= 8023 8024
spec 4183 3451 4184
spec 8025 7895 8026
subst 7968 7970 7709 8022 8027
refl 7964
law 8029
subst 7967 7963 7709 8028 8030
+ 3669 3938
+ 3656 4174
= 8032 8033
spec 4183 3448 4184
spec 8034 7896 8035
subst 7962 7964 7710 8031 8036
refl 7958
law 8038
subst 7961 7957 7710 8037 8039
spec 8034 7897 8035
subst 7956 7958 7711 8040 8041
refl 7952
law 8043
subst 7955 7951 7711 8042 8044
+ 3669 3887
+ 3652 4174
= 8046 8047
spec 4183 3444 4184
spec 8048 7898 8049
subst 7950 7952 7712 8045 8050
refl 7946
law 8052
subst 7949 7945 7712 8051 8053
spec 8048 7899 8049
subst 7944 7946 7713 8054 8055
refl 7940
law 8057
subst 7943 7939 7713 8056 8058
spec 8048 7900 8049
subst 7938 7940 7714 8059 8060
refl 7934
law 8062
subst 7937 7933 7714 8061 8063
+ 3669 3854
+ 3648 4174
= 8065 8066
spec 4183 3440 4184
spec 8067 7901 8068
subst 7932 7934 7715 8064 8069
refl 7928
law 8071
subst 7931 7927 7715 8070 8072
+ 3669 3829
+ 3644 4174
= 8074 8075
spec 4183 3436 4184
spec 8076 7902 8077
subst 7926 7928 7716 8073 8078
refl 7922
law 8080
subst 7925 7921 7716 8079 8081
+ 3669 3795
+ 3639 4174
= 8083 8084
spec 4183 3431 4184
spec 8085 7903 8086
subst 7920 7922 7717 8082 8087
+ 7554 7581
+ 3462 8089
+ 7583 7610
+ 3669 8091
= 8092 4174
= 8091 1
+ 3464 3604
+ 3464 8095
+ 3462 8096
+ 3462 8097
+ 3462 8098
+ 3460 8099
+ 3457 8100
+ 3454 8101
+ 3454 8102
+ 3451 8103
+ 3448 8104
+ 3448 8105
+ 3444 8106
+ 3444 8107
+ 3444 8108
+ 3440 8109
+ 3436 8110
+ 3431 8111
+ 3466 8112
+ 3671 3730
+ 3671 8114
+ 3669 8115
+ 3669 8116
+ 3669 8117
+ 3667 8118
+ 3665 8119
+ 3662 8120
+ 3662 8121
+ 3659 8122
+ 3656 8123
+ 3656 8124
+ 3652 8125
+ 3652 8126
+ 3652 8127
+ 3648 8128
+ 3644 8129
+ 3639 8130
+ 3673 8131
= 8132 1
+ 3466 8111
+ 3431 8134
+ 3673 8130
+ 3639 8136
= 8137 3795
= 8136 1
+ 3466 8110
+ 3436 8140
+ 3673 8129
+ 3644 8142
= 8143 3829
= 8142 1
+ 3466 8109
+ 3440 8146
+ 3673 8128
+ 3648 8148
= 8149 3854
= 8148 1
+ 3466 8108
+ 3444 8152
+ 3673 8127
+ 3652 8154
= 8155 3887
= 8154 1
+ 3466 8107
+ 3444 8158
+ 3673 8126
+ 3652 8160
= 8161 3887
= 8160 1
+ 3466 8106
+ 3444 8164
+ 3673 8125
+ 3652 8166
= 8167 3887
= 8166 1
+ 3466 8105
+ 3448 8170
+ 3673 8124
+ 3656 8172
= 8173 3938
= 8172 1
+ 3466 8104
+ 3448 8176
+ 3673 8123
+ 3656 8178
= 8179 3938
= 8178 1
+ 3466 8103
+ 3451 8182
+ 3673 8122
+ 3659 8184
= 8185 3971
= 8184 1
+ 3466 8102
+ 3454 8188
+ 3673 8121
+ 3662 8190
= 8191 3994
= 8190 1
+ 3466 8101
+ 3454 8194
+ 3673 8120
+ 3662 8196
= 8197 3994
= 8196 1
+ 3466 8100
+ 3457 8200
+ 3673 8119
+ 3665 8202
= 8203 4026
= 8202 1
+ 3466 8099
+ 3460 8206
+ 3673 8118
+ 3667 8208
= 8209 4109
= 8208 1
+ 3466 8098
+ 3462 8212
+ 3673 8117
+ 3669 8214
= 8215 4174
= 8214 1
+ 3466 8097
+ 3462 8218
+ 3673 8116
+ 3669 8220
= 8221 4174
= 8220 1
+ 3466 8096
+ 3462 8224
+ 3673 8115
+ 3669 8226
= 8227 4174
= 8226 1
+ 3466 8095
+ 3464 8230
+ 3673 8114
+ 3671 8232
= 8233 4287
+ 3673 4287
+ 3671 4352
= 8235 8236
spec 4361 3464 4362
spec 8237 3604 8238
refl 8231
law 8240
subst 8234 8230 3606 8239 8241
spec 8237 8095 8238
subst 8229 8231 3607 8242 8243
refl 8225
law 8245
subst 8228 8224 3607 8244 8246
+ 3673 4174
+ 3669 4352
= 8248 8249
spec 4361 3462 4362
spec 8250 8096 8251
subst 8223 8225 3608 8247 8252
refl 8219
law 8254
subst 8222 8218 3608 8253 8255
spec 8250 8097 8251
subst 8217 8219 3609 8256 8257
refl 8213
law 8259
subst 8216 8212 3609 8258 8260
spec 8250 8098 8251
subst 8211 8213 3610 8261 8262
refl 8207
law 8264
subst 8210 8206 3610 8263 8265
+ 3673 4109
+ 3667 4352
= 8267 8268
spec 4361 3460 4362
spec 8269 8099 8270
subst 8205 8207 7892 8266 8271
refl 8201
law 8273
subst 8204 8200 7892 8272 8274
+ 3673 4026
+ 3665 4352
= 8276 8277
spec 4361 3457 4362
spec 8278 8100 8279
subst 8199 8201 7893 8275 8280
refl 8195
law 8282
subst 8198 8194 7893 8281 8283
+ 3673 3994
+ 3662 4352
= 8285 8286
spec 4361 3454 4362
spec 8287 8101 8288
subst 8193 8195 7894 8284 8289
refl 8189
law 8291
subst 8192 8188 7894 8290 8292
spec 8287 8102 8288
subst 8187 8189 7895 8293 8294
refl 8183
law 8296
subst 8186 8182 7895 8295 8297
+ 3673 3971
+ 3659 4352
= 8299 8300
spec 4361 3451 4362
spec 8301 8103 8302
subst 8181 8183 7896 8298 8303
refl 8177
law 8305
subst 8180 8176 7896 8304 8306
+ 3673 3938
+ 3656 4352
= 8308 8309
spec 4361 3448 4362
spec 8310 8104 8311
subst 8175 8177 7897 8307 8312
refl 8171
law 8314
subst 8174 8170 7897 8313 8315
spec 8310 8105 8311
subst 8169 8171 7898 8316 8317
refl 8165
law 8319
subst 8168 8164 7898 8318 8320
+ 3673 3887
+ 3652 4352
= 8322 8323
spec 4361 3444 4362
spec 8324 8106 8325
subst 8163 8165 7899 8321 8326
refl 8159
law 8328
subst 8162 8158 7899 8327 8329
spec 8324 8107 8325
subst 8157 8159 7900 8330 8331
refl 8153
law 8333
subst 8156 8152 7900 8332 8334
spec 8324 8108 8325
subst 8151 8153 7901 8335 8336
refl 8147
law 8338
subst 8150 8146 7901 8337 8339
+ 3673 3854
+ 3648 4352
= 8341 8342
spec 4361 3440 4362
spec 8343 8109 8344
subst 8145 8147 7902 8340 8345
refl 8141
law 8347
subst 8144 8140 7902 8346 8348
+ 3673 3829
+ 3644 4352
= 8350 8351
spec 4361 3436 4362
spec 8352 8110 8353
subst 8139 8141 7903 8349 8354
refl 8135
law 8356
subst 8138 8134 7903 8355 8357
+ 3673 3795
+ 3639 4352
= 8359 8360
spec 4361 3431 4362
spec 8361 8111 8362
subst 8133 8135 7904 8358 8363
+ 3468 7581
+ 3466 8365
+ 3675 7610
+ 3673 8367
= 8368 4352
= 8367 1
+ 3468 7580
+ 3431 8371
+ 3675 7609
+ 3639 8373
= 8374 3795
= 8373 1
+ 3468 7579
+ 3436 8377
+ 3675 7608
+ 3644 8379
= 8380 3829
= 8379 1
+ 3468 7578
+ 3440 8383
+ 3675 7607
+ 3648 8385
= 8386 3854
= 8385 1
+ 3468 7577
+ 3444 8389
+ 3675 7606
+ 3652 8391
= 8392 3887
= 8391 1
+ 3468 7576
+ 3444 8395
+ 3675 7605
+ 3652 8397
= 8398 3887
= 8397 1
+ 3468 7575
+ 3444 8401
+ 3675 7604
+ 3652 8403
= 8404 3887
= 8403 1
+ 3468 7574
+ 3448 8407
+ 3675 7603
+ 3656 8409
= 8410 3938
= 8409 1
+ 3468 7573
+ 3448 8413
+ 3675 7602
+ 3656 8415
= 8416 3938
= 8415 1
+ 3468 7572
+ 3451 8419
+ 3675 7601
+ 3659 8421
= 8422 3971
= 8421 1
+ 3468 7571
+ 3454 8425
+ 3675 7600
+ 3662 8427
= 8428 3994
= 8427 1
+ 3468 7570
+ 3454 8431
+ 3675 7599
+ 3662 8433
= 8434 3994
= 8433 1
+ 3468 7569
+ 3457 8437
+ 3675 7598
+ 3665 8439
= 8440 4026
= 8439 1
+ 3468 7568
+ 3460 8443
+ 3675 7597
+ 3667 8445
= 8446 4109
= 8445 1
+ 3468 7567
+ 3462 8449
+ 3675 7596
+ 3669 8451
= 8452 4174
= 8451 1
+ 3468 7566
+ 3462 8455
+ 3675 7595
+ 3669 8457
= 8458 4174
= 8457 1
+ 3468 7565
+ 3462 8461
+ 3675 7594
+ 3669 8463
= 8464 4174
= 8463 1
+ 3468 7564
+ 3464 8467
+ 3675 7593
+ 3671 8469
= 8470 4287
= 8469 1
+ 3468 7563
+ 3464 8473
+ 3675 7592
+ 3671 8475
= 8476 4287
= 8475 1
+ 3468 7562
+ 3466 8479
+ 3675 7591
+ 3673 8481
= 8482 4352
= 8481 1
+ 3468 7561
+ 3466 8485
+ 3675 7590
+ 3673 8487
= 8488 4352
+ 3675 4352
+ 3673 4465
= 8490 8491
spec 4474 3466 4475
spec 8492 3600 8493
refl 8486
law 8495
subst 8489 8485 3602 8494 8496
spec 8492 7561 8493
subst 8484 8486 3603 8497 8498
refl 8480
law 8500
subst 8483 8479 3603 8499 8501
spec 8492 7562 8493
subst 8478 8480 3604 8502 8503
refl 8474
law 8505
subst 8477 8473 3604 8504 8506
+ 3675 4287
+ 3671 4465
= 8508 8509
spec 4474 3464 4475
spec 8510 7563 8511
subst 8472 8474 8095 8507 8512
refl 8468
law 8514
subst 8471 8467 8095 8513 8515
spec 8510 7564 8511
subst 8466 8468 8096 8516 8517
refl 8462
law 8519
subst 8465 8461 8096 8518 8520
+ 3675 4174
+ 3669 4465
= 8522 8523
spec 4474 3462 4475
spec 8524 7565 8525
subst 8460 8462 8097 8521 8526
refl 8456
law 8528
subst 8459 8455 8097 8527 8529
spec 8524 7566 8525
subst 8454 8456 8098 8530 8531
refl 8450
law 8533
subst 8453 8449 8098 8532 8534
spec 8524 7567 8525
subst 8448 8450 8099 8535 8536
refl 8444
law 8538
subst 8447 8443 8099 8537 8539
+ 3675 4109
+ 3667 4465
= 8541 8542
spec 4474 3460 4475
spec 8543 7568 8544
subst 8442 8444 8100 8540 8545
refl 8438
law 8547
subst 8441 8437 8100 8546 8548
+ 3675 4026
+ 3665 4465
= 8550 8551
spec 4474 3457 4475
spec 8552 7569 8553
subst 8436 8438 8101 8549 8554
refl 8432
law 8556
subst 8435 8431 8101 8555 8557
+ 3675 3994
+ 3662 4465
= 8559 8560
spec 4474 3454 4475
spec 8561 7570 8562
subst 8430 8432 8102 8558 8563
refl 8426
law 8565
subst 8429 8425 8102 8564 8566
spec 8561 7571 8562
subst 8424 8426 8103 8567 8568
refl 8420
law 8570
subst 8423 8419 8103 8569 8571
+ 3675 3971
+ 3659 4465
= 8573 8574
spec 4474 3451 4475
spec 8575 7572 8576
subst 8418 8420 8104 8572 8577
refl 8414
law 8579
subst 8417 8413 8104 8578 8580
+ 3675 3938
+ 3656 4465
= 8582 8583
spec 4474 3448 4475
spec 8584 7573 8585
subst 8412 8414 8105 8581 8586
refl 8408
law 8588
subst 8411 8407 8105 8587 8589
spec 8584 7574 8585
subst 8406 8408 8106 8590 8591
refl 8402
law 8593
subst 8405 8401 8106 8592 8594
+ 3675 3887
+ 3652 4465
= 8596 8597
spec 4474 3444 4475
spec 8598 7575 8599
subst 8400 8402 8107 8595 8600
refl 8396
law 8602
subst 8399 8395 8107 8601 8603
spec 8598 7576 8599
subst 8394 8396 8108 8604 8605
refl 8390
law 8607
subst 8393 8389 8108 8606 8608
spec 8598 7577 8599
subst 8388 8390 8109 8609 8610
refl 8384
law 8612
subst 8387 8383 8109 8611 8613
+ 3675 3854
+ 3648 4465
= 8615 8616
spec 4474 3440 4475
spec 8617 7578 8618
subst 8382 8384 8110 8614 8619
refl 8378
law 8621
subst 8381 8377 8110 8620 8622
+ 3675 3829
+ 3644 4465
= 8624 8625
spec 4474 3436 4475
spec 8626 7579 8627
subst 8376 8378 8111 8623 8628
refl 8372
law 8630
subst 8375 8371 8111 8629 8631
+ 3675 3795
+ 3639 4465
= 8633 8634
spec 4474 3431 4475
spec 8635 7580 8636
subst 8370 8372 8112 8632 8637
refl 8366
law 8639
subst 8369 8365 8112 8638 8640
+ 7583 1
= 8642 8491
spec 6404 3468 6405
spec 8643 7581 8644
subst 8094 8366 8113 8641 8645
subst 8094 8113 7904 8364 8646
refl 8090
law 8648
subst 8093 8089 7904 8647 8649
+ 7584 1
+ 3669 8642
= 8651 8652
spec 6474 7554 6475
spec 8653 7581 8654
subst 7891 8090 7905 8650 8655
subst 7891 7905 7717 8088 8656
refl 7887
law 8658
subst 7890 7886 7717 8657 8659
+ 7585 1
+ 3667 8651
= 8661 8662
spec 6519 7555 6520
spec 8663 7581 8664
subst 7705 7887 7718 8660 8665
subst 7705 7718 7659 7885 8666
refl 7701
law 8668
subst 7704 7700 7659 8667 8669
+ 7586 1
+ 3652 8661
= 8671 8672
spec 6624 7556 6625
spec 8673 7581 8674
subst 7656 7701 7660 8670 8675
subst 7656 7660 7626 7699 8676
refl 7652
law 8678
subst 7655 7651 7626 8677 8679
+ 7587 1
+ 3648 8671
= 8681 8682
spec 6669 7557 6670
spec 8683 7581 8684
subst 7624 7652 7627 8680 8685
subst 7624 7627 3627 7650 8686
refl 7620
law 8688
subst 7623 7619 3627 8687 8689
+ 7588 1
+ 3639 8681
= 8691 8692
spec 6709 7558 6710
spec 8693 7581 8694
subst 7618 7620 3628 8690 8695
refl 7614
law 8697
subst 7617 7613 3628 8696 8698
+ 7589 1
+ 3486 8691
= 8700 8701
spec 6734 7559 6735
spec 8702 7581 8703
subst 7612 7614 3629 8699 8704
* 1087 1104
* 1103 1104
+ 8706 8707
* 1097 7551
* 7550 7551
+ 8709 8710
= 8711 1
+ 7560 8707
+ 7589 8710
= 8714 8700
= 8710 1
+ 3468 3470
+ 3464 8717
+ 3462 8718
+ 3448 8719
+ 3444 8720
+ 3436 8721
+ 3431 8722
+ 3468 3592
+ 3468 8724
+ 3468 8725
+ 3468 8726
+ 3468 8727
+ 3468 8728
+ 3466 8729
+ 3466 8730
+ 3466 8731
+ 3464 8732
+ 3462 8733
+ 3462 8734
+ 3460 8735
+ 3457 8736
+ 3454 8737
+ 3454 8738
+ 3451 8739
+ 3448 8740
+ 3444 8741
+ 3444 8742
+ 3440 8743
+ 8723 8744
+ 3675 3677
+ 3671 8746
+ 3669 8747
+ 3656 8748
+ 3652 8749
+ 3644 8750
+ 3639 8751
+ 3675 3718
+ 3675 8753
+ 3675 8754
+ 3675 8755
+ 3675 8756
+ 3675 8757
+ 3673 8758
+ 3673 8759
+ 3673 8760
+ 3671 8761
+ 3669 8762
+ 3669 8763
+ 3667 8764
+ 3665 8765
+ 3662 8766
+ 3662 8767
+ 3659 8768
+ 3656 8769
+ 3652 8770
+ 3652 8771
+ 3648 8772
+ 8752 8773
= 8774 1
+ 8722 8744
+ 3431 8776
+ 8751 8773
+ 3639 8778
= 8779 3795
= 8778 1
+ 8721 8744
+ 3436 8782
+ 8750 8773
+ 3644 8784
= 8785 3829
= 8784 1
+ 3440 7577
+ 3444 8788
spec 7679 7577 7680
+ 8720 8744
+ 3444 8791
+ 8749 8773
+ 3652 8793
= 8794 3887
= 8793 1
+ 3444 7574
+ 3444 8797
+ 3440 8798
+ 3448 8799
+ 3652 7603
+ 3652 8801
+ 3648 8802
+ 3656 8803
= 8804 1
+ 3448 8798
+ 3440 8806
+ 3656 8802
+ 3648 8808
= 8809 3854
= 8808 1
+ 3448 8797
+ 3444 8812
+ 3656 8801
+ 3652 8814
= 8815 3887
+ 3656 3887
+ 3652 3938
= 8817 8818
spec 3949 3444 3950
spec 8819 7574 8820
refl 8813
law 8822
subst 8816 8812 7576 8821 8823
spec 8819 8797 8820
subst 8811 8813 7577 8824 8825
refl 8807
law 8827
subst 8810 8806 7577 8826 8828
+ 3656 3854
+ 3648 3938
= 8830 8831
spec 3949 3440 3950
spec 8832 8798 8833
subst 8805 8807 8788 8829 8834
+ 8719 8744
+ 3448 8836
+ 8748 8773
+ 3656 8838
= 8839 3938
= 8838 1
+ 3460 7567
+ 3457 8842
+ 3454 8843
+ 3454 8844
+ 3451 8845
+ 3448 8846
+ 3444 8847
+ 3444 8848
+ 3440 8849
+ 3462 8850
+ 3667 7596
+ 3665 8852
+ 3662 8853
+ 3662 8854
+ 3659 8855
+ 3656 8856
+ 3652 8857
+ 3652 8858
+ 3648 8859
+ 3669 8860
= 8861 1
+ 3462 8849
+ 3440 8863
+ 3669 8859
+ 3648 8865
= 8866 3854
= 8865 1
+ 3462 8848
+ 3444 8869
+ 3669 8858
+ 3652 8871
= 8872 3887
= 8871 1
+ 3462 8847
+ 3444 8875
+ 3669 8857
+ 3652 8877
= 8878 3887
= 8877 1
+ 3462 8846
+ 3448 8881
+ 3669 8856
+ 3656 8883
= 8884 3938
= 8883 1
+ 3462 8845
+ 3451 8887
+ 3669 8855
+ 3659 8889
= 8890 3971
= 8889 1
+ 3462 8844
+ 3454 8893
+ 3669 8854
+ 3662 8895
= 8896 3994
= 8895 1
+ 3462 8843
+ 3454 8899
+ 3669 8853
+ 3662 8901
= 8902 3994
= 8901 1
+ 3462 8842
+ 3457 8905
+ 3669 8852
+ 3665 8907
= 8908 4026
spec 7994 7567 7995
refl 8906
law 8911
subst 8909 8905 7569 8910 8912
spec 8002 8842 8003
subst 8904 8906 7570 8913 8914
refl 8900
law 8916
subst 8903 8899 7570 8915 8917
spec 8011 8843 8012
subst 8898 8900 7571 8918 8919
refl 8894
law 8921
subst 8897 8893 7571 8920 8922
spec 8011 8844 8012
subst 8892 8894 7572 8923 8924
refl 8888
law 8926
subst 8891 8887 7572 8925 8927
spec 8025 8845 8026
subst 8886 8888 7573 8928 8929
refl 8882
law 8931
subst 8885 8881 7573 8930 8932
spec 8034 8846 8035
subst 8880 8882 7574 8933 8934
refl 8876
law 8936
subst 8879 8875 7574 8935 8937
spec 8048 8847 8049
subst 8874 8876 8797 8938 8939
refl 8870
law 8941
subst 8873 8869 8797 8940 8942
spec 8048 8848 8049
subst 8868 8870 8798 8943 8944
refl 8864
law 8946
subst 8867 8863 8798 8945 8947
spec 8067 8849 8068
subst 8862 8864 8799 8948 8949
+ 8718 8744
+ 3462 8951
+ 8747 8773
+ 3669 8953
= 8954 4174
= 8953 1
+ 3462 7564
+ 3462 8957
+ 3460 8958
+ 3457 8959
+ 3454 8960
+ 3454 8961
+ 3451 8962
+ 3448 8963
+ 3444 8964
+ 3444 8965
+ 3440 8966
+ 3464 8967
+ 3669 7593
+ 3669 8969
+ 3667 8970
+ 3665 8971
+ 3662 8972
+ 3662 8973
+ 3659 8974
+ 3656 8975
+ 3652 8976
+ 3652 8977
+ 3648 8978
+ 3671 8979
= 8980 1
+ 3464 8966
+ 3440 8982
+ 3671 8978
+ 3648 8984
= 8985 3854
= 8984 1
+ 3464 8965
+ 3444 8988
+ 3671 8977
+ 3652 8990
= 8991 3887
= 8990 1
+ 3464 8964
+ 3444 8994
+ 3671 8976
+ 3652 8996
= 8997 3887
= 8996 1
+ 3464 8963
+ 3448 9000
+ 3671 8975
+ 3656 9002
= 9003 3938
= 9002 1
+ 3464 8962
+ 3451 9006
+ 3671 8974
+ 3659 9008
= 9009 3971
= 9008 1
+ 3464 8961
+ 3454 9012
+ 3671 8973
+ 3662 9014
= 9015 3994
= 9014 1
+ 3464 8960
+ 3454 9018
+ 3671 8972
+ 3662 9020
= 9021 3994
= 9020 1
+ 3464 8959
+ 3457 9024
+ 3671 8971
+ 3665 9026
= 9027 4026
= 9026 1
+ 3464 8958
+ 3460 9030
+ 3671 8970
+ 3667 9032
= 9033 4109
= 9032 1
+ 3464 8957
+ 3462 9036
+ 3671 8969
+ 3669 9038
= 9039 4174
+ 3671 4174
+ 3669 4287
= 9041 9042
spec 4296 3462 4297
spec 9043 7564 9044
refl 9037
law 9046
subst 9040 9036 7566 9045 9047
spec 9043 8957 9044
subst 9035 9037 7567 9048 9049
refl 9031
law 9051
subst 9034 9030 7567 9050 9052
+ 3671 4109
+ 3667 4287
= 9054 9055
spec 4296 3460 4297
spec 9056 8958 9057
subst 9029 9031 8842 9053 9058
refl 9025
law 9060
subst 9028 9024 8842 9059 9061
+ 3671 4026
+ 3665 4287
= 9063 9064
spec 4296 3457 4297
spec 9065 8959 9066
subst 9023 9025 8843 9062 9067
refl 9019
law 9069
subst 9022 9018 8843 9068 9070
+ 3671 3994
+ 3662 4287
= 9072 9073
spec 4296 3454 4297
spec 9074 8960 9075
subst 9017 9019 8844 9071 9076
refl 9013
law 9078
subst 9016 9012 8844 9077 9079
spec 9074 8961 9075
subst 9011 9013 8845 9080 9081
refl 9007
law 9083
subst 9010 9006 8845 9082 9084
+ 3671 3971
+ 3659 4287
= 9086 9087
spec 4296 3451 4297
spec 9088 8962 9089
subst 9005 9007 8846 9085 9090
refl 9001
law 9092
subst 9004 9000 8846 9091 9093
+ 3671 3938
+ 3656 4287
= 9095 9096
spec 4296 3448 4297
spec 9097 8963 9098
subst 8999 9001 8847 9094 9099
refl 8995
law 9101
subst 8998 8994 8847 9100 9102
+ 3671 3887
+ 3652 4287
= 9104 9105
spec 4296 3444 4297
spec 9106 8964 9107
subst 8993 8995 8848 9103 9108
refl 8989
law 9110
subst 8992 8988 8848 9109 9111
spec 9106 8965 9107
subst 8987 8989 8849 9112 9113
refl 8983
law 9115
subst 8986 8982 8849 9114 9116
+ 3671 3854
+ 3648 4287
= 9118 9119
spec 4296 3440 4297
spec 9120 8966 9121
subst 8981 8983 8850 9117 9122
+ 8717 8744
+ 3464 9124
+ 8746 8773
+ 3671 9126
= 9127 4287
= 9126 1
+ 3466 3599
+ 3466 9130
+ 3466 9131
+ 3464 9132
+ 3462 9133
+ 3462 9134
+ 3460 9135
+ 3457 9136
+ 3454 9137
+ 3454 9138
+ 3451 9139
+ 3448 9140
+ 3444 9141
+ 3444 9142
+ 3440 9143
+ 3468 9144
+ 3673 3725
+ 3673 9146
+ 3673 9147
+ 3671 9148
+ 3669 9149
+ 3669 9150
+ 3667 9151
+ 3665 9152
+ 3662 9153
+ 3662 9154
+ 3659 9155
+ 3656 9156
+ 3652 9157
+ 3652 9158
+ 3648 9159
+ 3675 9160
= 9161 1
+ 3468 9143
+ 3440 9163
+ 3675 9159
+ 3648 9165
= 9166 3854
= 9165 1
+ 3468 9142
+ 3444 9169
+ 3675 9158
+ 3652 9171
= 9172 3887
= 9171 1
+ 3468 9141
+ 3444 9175
+ 3675 9157
+ 3652 9177
= 9178 3887
= 9177 1
+ 3468 9140
+ 3448 9181
+ 3675 9156
+ 3656 9183
= 9184 3938
= 9183 1
+ 3468 9139
+ 3451 9187
+ 3675 9155
+ 3659 9189
= 9190 3971
= 9189 1
+ 3468 9138
+ 3454 9193
+ 3675 9154
+ 3662 9195
= 9196 3994
= 9195 1
+ 3468 9137
+ 3454 9199
+ 3675 9153
+ 3662 9201
= 9202 3994
= 9201 1
+ 3468 9136
+ 3457 9205
+ 3675 9152
+ 3665 9207
= 9208 4026
= 9207 1
+ 3468 9135
+ 3460 9211
+ 3675 9151
+ 3667 9213
= 9214 4109
= 9213 1
+ 3468 9134
+ 3462 9217
+ 3675 9150
+ 3669 9219
= 9220 4174
= 9219 1
+ 3468 9133
+ 3462 9223
+ 3675 9149
+ 3669 9225
= 9226 4174
= 9225 1
+ 3468 9132
+ 3464 9229
+ 3675 9148
+ 3671 9231
= 9232 4287
= 9231 1
+ 3468 9131
+ 3466 9235
+ 3675 9147
+ 3673 9237
= 9238 4352
= 9237 1
+ 3468 9130
+ 3466 9241
+ 3675 9146
+ 3673 9243
= 9244 4352
spec 8492 3599 8493
refl 9242
law 9247
subst 9245 9241 7561 9246 9248
spec 8492 9130 8493
subst 9240 9242 7562 9249 9250
refl 9236
law 9252
subst 9239 9235 7562 9251 9253
spec 8492 9131 8493
subst 9234 9236 7563 9254 9255
refl 9230
law 9257
subst 9233 9229 7563 9256 9258
spec 8510 9132 8511
subst 9228 9230 7564 9259 9260
refl 9224
law 9262
subst 9227 9223 7564 9261 9263
spec 8524 9133 8525
subst 9222 9224 8957 9264 9265
refl 9218
law 9267
subst 9221 9217 8957 9266 9268
spec 8524 9134 8525
subst 9216 9218 8958 9269 9270
refl 9212
law 9272
subst 9215 9211 8958 9271 9273
spec 8543 9135 8544
subst 9210 9212 8959 9274 9275
refl 9206
law 9277
subst 9209 9205 8959 9276 9278
spec 8552 9136 8553
subst 9204 9206 8960 9279 9280
refl 9200
law 9282
subst 9203 9199 8960 9281 9283
spec 8561 9137 8562
subst 9198 9200 8961 9284 9285
refl 9194
law 9287
subst 9197 9193 8961 9286 9288
spec 8561 9138 8562
subst 9192 9194 8962 9289 9290
refl 9188
law 9292
subst 9191 9187 8962 9291 9293
spec 8575 9139 8576
subst 9186 9188 8963 9294 9295
refl 9182
law 9297
subst 9185 9181 8963 9296 9298
spec 8584 9140 8585
subst 9180 9182 8964 9299 9300
refl 9176
law 9302
subst 9179 9175 8964 9301 9303
spec 8598 9141 8599
subst 9174 9176 8965 9304 9305
refl 9170
law 9307
subst 9173 9169 8965 9306 9308
spec 8598 9142 8599
subst 9168 9170 8966 9309 9310
refl 9164
law 9312
subst 9167 9163 8966 9311 9313
spec 8617 9143 8618
subst 9162 9164 8967 9314 9315
+ 3470 8744
+ 3468 9317
+ 3677 8773
+ 3675 9319
= 9320 4465
= 9319 1
+ 3470 8743
+ 3440 9323
+ 3677 8772
+ 3648 9325
= 9326 3854
= 9325 1
+ 3470 8742
+ 3444 9329
+ 3677 8771
+ 3652 9331
= 9332 3887
= 9331 1
+ 3470 8741
+ 3444 9335
+ 3677 8770
+ 3652 9337
= 9338 3887
= 9337 1
+ 3470 8740
+ 3448 9341
+ 3677 8769
+ 3656 9343
= 9344 3938
= 9343 1
+ 3470 8739
+ 3451 9347
+ 3677 8768
+ 3659 9349
= 9350 3971
= 9349 1
+ 3470 8738
+ 3454 9353
+ 3677 8767
+ 3662 9355
= 9356 3994
= 9355 1
+ 3470 8737
+ 3454 9359
+ 3677 8766
+ 3662 9361
= 9362 3994
= 9361 1
+ 3470 8736
+ 3457 9365
+ 3677 8765
+ 3665 9367
= 9368 4026
= 9367 1
+ 3470 8735
+ 3460 9371
+ 3677 8764
+ 3667 9373
= 9374 4109
= 9373 1
+ 3470 8734
+ 3462 9377
+ 3677 8763
+ 3669 9379
= 9380 4174
= 9379 1
+ 3470 8733
+ 3462 9383
+ 3677 8762
+ 3669 9385
= 9386 4174
= 9385 1
+ 3470 8732
+ 3464 9389
+ 3677 8761
+ 3671 9391
= 9392 4287
= 9391 1
+ 3470 8731
+ 3466 9395
+ 3677 8760
+ 3673 9397
= 9398 4352
= 9397 1
+ 3470 8730
+ 3466 9401
+ 3677 8759
+ 3673 9403
= 9404 4352
= 9403 1
+ 3470 8729
+ 3466 9407
+ 3677 8758
+ 3673 9409
= 9410 4352
= 9409 1
+ 3470 8728
+ 3468 9413
+ 3677 8757
+ 3675 9415
= 9416 4465
= 9415 1
+ 3470 8727
+ 3468 9419
+ 3677 8756
+ 3675 9421
= 9422 4465
= 9421 1
+ 3470 8726
+ 3468 9425
+ 3677 8755
+ 3675 9427
= 9428 4465
= 9427 1
+ 3470 8725
+ 3468 9431
+ 3677 8754
+ 3675 9433
= 9434 4465
= 9433 1
+ 3470 8724
+ 3468 9437
+ 3677 8753
+ 3675 9439
= 9440 4465
+ 3677 4465
+ 3675 4674
= 9442 9443
spec 4683 3468 4684
spec 9444 3592 9445
refl 9438
law 9447
subst 9441 9437 3594 9446 9448
spec 9444 8724 9445
subst 9436 9438 3595 9449 9450
refl 9432
law 9452
subst 9435 9431 3595 9451 9453
spec 9444 8725 9445
subst 9430 9432 3596 9454 9455
refl 9426
law 9457
subst 9429 9425 3596 9456 9458
spec 9444 8726 9445
subst 9424 9426 3597 9459 9460
refl 9420
law 9462
subst 9423 9419 3597 9461 9463
spec 9444 8727 9445
subst 9418 9420 3598 9464 9465
refl 9414
law 9467
subst 9417 9413 3598 9466 9468
spec 9444 8728 9445
subst 9412 9414 3599 9469 9470
refl 9408
law 9472
subst 9411 9407 3599 9471 9473
+ 3677 4352
+ 3673 4674
= 9475 9476
spec 4683 3466 4684
spec 9477 8729 9478
subst 9406 9408 9130 9474 9479
refl 9402
law 9481
subst 9405 9401 9130 9480 9482
spec 9477 8730 9478
subst 9400 9402 9131 9483 9484
refl 9396
law 9486
subst 9399 9395 9131 9485 9487
spec 9477 8731 9478
subst 9394 9396 9132 9488 9489
refl 9390
law 9491
subst 9393 9389 9132 9490 9492
+ 3677 4287
+ 3671 4674
= 9494 9495
spec 4683 3464 4684
spec 9496 8732 9497
subst 9388 9390 9133 9493 9498
refl 9384
law 9500
subst 9387 9383 9133 9499 9501
+ 3677 4174
+ 3669 4674
= 9503 9504
spec 4683 3462 4684
spec 9505 8733 9506
subst 9382 9384 9134 9502 9507
refl 9378
law 9509
subst 9381 9377 9134 9508 9510
spec 9505 8734 9506
subst 9376 9378 9135 9511 9512
refl 9372
law 9514
subst 9375 9371 9135 9513 9515
+ 3677 4109
+ 3667 4674
= 9517 9518
spec 4683 3460 4684
spec 9519 8735 9520
subst 9370 9372 9136 9516 9521
refl 9366
law 9523
subst 9369 9365 9136 9522 9524
+ 3677 4026
+ 3665 4674
= 9526 9527
spec 4683 3457 4684
spec 9528 8736 9529
subst 9364 9366 9137 9525 9530
refl 9360
law 9532
subst 9363 9359 9137 9531 9533
+ 3677 3994
+ 3662 4674
= 9535 9536
spec 4683 3454 4684
spec 9537 8737 9538
subst 9358 9360 9138 9534 9539
refl 9354
law 9541
subst 9357 9353 9138 9540 9542
spec 9537 8738 9538
subst 9352 9354 9139 9543 9544
refl 9348
law 9546
subst 9351 9347 9139 9545 9547
+ 3677 3971
+ 3659 4674
= 9549 9550
spec 4683 3451 4684
spec 9551 8739 9552
subst 9346 9348 9140 9548 9553
refl 9342
law 9555
subst 9345 9341 9140 9554 9556
+ 3677 3938
+ 3656 4674
= 9558 9559
spec 4683 3448 4684
spec 9560 8740 9561
subst 9340 9342 9141 9557 9562
refl 9336
law 9564
subst 9339 9335 9141 9563 9565
+ 3677 3887
+ 3652 4674
= 9567 9568
spec 4683 3444 4684
spec 9569 8741 9570
subst 9334 9336 9142 9566 9571
refl 9330
law 9573
subst 9333 9329 9142 9572 9574
spec 9569 8742 9570
subst 9328 9330 9143 9575 9576
refl 9324
law 9578
subst 9327 9323 9143 9577 9579
+ 3677 3854
+ 3648 4674
= 9581 9582
spec 4683 3440 4684
spec 9583 8743 9584
subst 9322 9324 9144 9580 9585
refl 9318
law 9587
subst 9321 9317 9144 9586 9588
+ 8746 1
= 9590 9443
spec 6319 3470 6320
spec 9591 8744 9592
subst 9129 9318 9145 9589 9593
subst 9129 9145 8967 9316 9594
refl 9125
law 9596
subst 9128 9124 8967 9595 9597
+ 8747 1
+ 3671 9590
= 9599 9600
spec 6449 8717 6450
spec 9601 8744 9602
subst 8956 9125 8968 9598 9603
subst 8956 8968 8850 9123 9604
refl 8952
law 9606
subst 8955 8951 8850 9605 9607
+ 8748 1
+ 3669 9599
= 9609 9610
spec 6474 8718 6475
spec 9611 8744 9612
subst 8841 8952 8851 9608 9613
subst 8841 8851 8799 8950 9614
refl 8837
law 9616
subst 8840 8836 8799 9615 9617
+ 8749 1
+ 3656 9609
= 9619 9620
spec 6599 8719 6600
spec 9621 8744 9622
subst 8796 8837 8800 9618 9623
subst 8796 8800 8788 8835 9624
refl 8792
law 9626
subst 8795 8791 8788 9625 9627
+ 8750 1
+ 3652 9619
= 9629 9630
spec 6624 8720 6625
spec 9631 8744 9632
subst 8787 8792 8789 9628 9633
subst 8787 8789 7579 8790 9634
refl 8783
law 9636
subst 8786 8782 7579 9635 9637
+ 8751 1
+ 3644 9629
= 9639 9640
spec 6694 8721 6695
spec 9641 8744 9642
subst 8781 8783 7580 9638 9643
refl 8777
law 9645
subst 8780 8776 7580 9644 9646
+ 8752 1
+ 3639 9639
= 9648 9649
spec 6709 8722 6710
spec 9650 8744 9651
subst 8775 8777 7581 9647 9652
* 1089 1104
* 1102 1104
+ 9654 9655
* 1139 7551
* 7549 7551
+ 9657 9658
= 9659 1
+ 8723 9655
+ 8752 9658
= 9662 9648
= 9658 1
+ 3472 3474
+ 3468 9665
+ 3466 9666
+ 3454 9667
+ 3451 9668
+ 3444 9669
+ 3440 9670
+ 3472 3586
+ 3470 9672
+ 3470 9673
+ 3470 9674
+ 3468 9675
+ 3468 9676
+ 3468 9677
+ 3468 9678
+ 3468 9679
+ 3466 9680
+ 3466 9681
+ 3464 9682
+ 3462 9683
+ 3462 9684
+ 3460 9685
+ 3457 9686
+ 3454 9687
+ 3448 9688
+ 3444 9689
+ 9671 9690
+ 3679 3681
+ 3675 9692
+ 3673 9693
+ 3662 9694
+ 3659 9695
+ 3652 9696
+ 3648 9697
+ 3679 3712
+ 3677 9699
+ 3677 9700
+ 3677 9701
+ 3675 9702
+ 3675 9703
+ 3675 9704
+ 3675 9705
+ 3675 9706
+ 3673 9707
+ 3673 9708
+ 3671 9709
+ 3669 9710
+ 3669 9711
+ 3667 9712
+ 3665 9713
+ 3662 9714
+ 3656 9715
+ 3652 9716
+ 9698 9717
= 9718 1
+ 9670 9690
+ 3440 9720
+ 9697 9717
+ 3648 9722
= 9723 3854
= 9722 1
+ 9669 9690
+ 3444 9726
+ 9696 9717
+ 3652 9728
= 9729 3887
= 9728 1
+ 3448 8739
+ 3444 9732
+ 3451 9733
+ 3656 8768
+ 3652 9735
+ 3659 9736
= 9737 1
+ 3451 9732
+ 3444 9739
+ 3659 9735
+ 3652 9741
= 9742 3887
+ 3659 3938
+ 3656 3971
= 9744 9745
spec 3981 3448 3982
spec 9746 8739 9747
refl 9740
law 9749
subst 9743 9739 8741 9748 9750
+ 3659 3887
+ 3652 3971
= 9752 9753
spec 3981 3444 3982
spec 9754 9732 9755
subst 9738 9740 8742 9751 9756
+ 9668 9690
+ 3451 9758
+ 9695 9717
+ 3659 9760
= 9761 3971
= 9760 1
+ 3448 8738
+ 3444 9764
+ 3454 9765
+ 3656 8767
+ 3652 9767
+ 3662 9768
= 9769 1
+ 3454 9764
+ 3444 9771
+ 3662 9767
+ 3652 9773
= 9774 3887
+ 3662 3938
+ 3656 3994
= 9776 9777
spec 4004 3448 4005
spec 9778 8738 9779
refl 9772
law 9781
subst 9775 9771 9732 9780 9782
+ 3662 3887
+ 3652 3994
= 9784 9785
spec 4004 3444 4005
spec 9786 9764 9787
subst 9770 9772 9733 9783 9788
+ 9667 9690
+ 3454 9790
+ 9694 9717
+ 3662 9792
= 9793 3994
= 9792 1
+ 3464 8731
+ 3462 9796
+ 3462 9797
+ 3460 9798
+ 3457 9799
+ 3454 9800
+ 3448 9801
+ 3444 9802
+ 3466 9803
+ 3671 8760
+ 3669 9805
+ 3669 9806
+ 3667 9807
+ 3665 9808
+ 3662 9809
+ 3656 9810
+ 3652 9811
+ 3673 9812
= 9813 1
+ 3466 9802
+ 3444 9815
+ 3673 9811
+ 3652 9817
= 9818 3887
= 9817 1
+ 3466 9801
+ 3448 9821
+ 3673 9810
+ 3656 9823
= 9824 3938
= 9823 1
+ 3466 9800
+ 3454 9827
+ 3673 9809
+ 3662 9829
= 9830 3994
= 9829 1
+ 3466 9799
+ 3457 9833
+ 3673 9808
+ 3665 9835
= 9836 4026
= 9835 1
+ 3466 9798
+ 3460 9839
+ 3673 9807
+ 3667 9841
= 9842 4109
= 9841 1
+ 3466 9797
+ 3462 9845
+ 3673 9806
+ 3669 9847
= 9848 4174
= 9847 1
+ 3466 9796
+ 3462 9851
+ 3673 9805
+ 3669 9853
= 9854 4174
spec 8237 8731 8238
refl 9852
law 9857
subst 9855 9851 8733 9856 9858
spec 8250 9796 8251
subst 9850 9852 8734 9859 9860
refl 9846
law 9862
subst 9849 9845 8734 9861 9863
spec 8250 9797 8251
subst 9844 9846 8735 9864 9865
refl 9840
law 9867
subst 9843 9839 8735 9866 9868
spec 8269 9798 8270
subst 9838 9840 8736 9869 9870
refl 9834
law 9872
subst 9837 9833 8736 9871 9873
spec 8278 9799 8279
subst 9832 9834 8737 9874 9875
refl 9828
law 9877
subst 9831 9827 8737 9876 9878
spec 8287 9800 8288
subst 9826 9828 8738 9879 9880
refl 9822
law 9882
subst 9825 9821 8738 9881 9883
spec 8310 9801 8311
subst 9820 9822 9764 9884 9885
refl 9816
law 9887
subst 9819 9815 9764 9886 9888
spec 8324 9802 8325
subst 9814 9816 9765 9889 9890
+ 9666 9690
+ 3466 9892
+ 9693 9717
+ 3673 9894
= 9895 4352
= 9894 1
+ 3466 8728
+ 3466 9898
+ 3464 9899
+ 3462 9900
+ 3462 9901
+ 3460 9902
+ 3457 9903
+ 3454 9904
+ 3448 9905
+ 3444 9906
+ 3468 9907
+ 3673 8757
+ 3673 9909
+ 3671 9910
+ 3669 9911
+ 3669 9912
+ 3667 9913
+ 3665 9914
+ 3662 9915
+ 3656 9916
+ 3652 9917
+ 3675 9918
= 9919 1
+ 3468 9906
+ 3444 9921
+ 3675 9917
+ 3652 9923
= 9924 3887
= 9923 1
+ 3468 9905
+ 3448 9927
+ 3675 9916
+ 3656 9929
= 9930 3938
= 9929 1
+ 3468 9904
+ 3454 9933
+ 3675 9915
+ 3662 9935
= 9936 3994
= 9935 1
+ 3468 9903
+ 3457 9939
+ 3675 9914
+ 3665 9941
= 9942 4026
= 9941 1
+ 3468 9902
+ 3460 9945
+ 3675 9913
+ 3667 9947
= 9948 4109
= 9947 1
+ 3468 9901
+ 3462 9951
+ 3675 9912
+ 3669 9953
= 9954 4174
= 9953 1
+ 3468 9900
+ 3462 9957
+ 3675 9911
+ 3669 9959
= 9960 4174
= 9959 1
+ 3468 9899
+ 3464 9963
+ 3675 9910
+ 3671 9965
= 9966 4287
= 9965 1
+ 3468 9898
+ 3466 9969
+ 3675 9909
+ 3673 9971
= 9972 4352
spec 8492 8728 8493
refl 9970
law 9975
subst 9973 9969 8730 9974 9976
spec 8492 9898 8493
subst 9968 9970 8731 9977 9978
refl 9964
law 9980
subst 9967 9963 8731 9979 9981
spec 8510 9899 8511
subst 9962 9964 9796 9982 9983
refl 9958
law 9985
subst 9961 9957 9796 9984 9986
spec 8524 9900 8525
subst 9956 9958 9797 9987 9988
refl 9952
law 9990
subst 9955 9951 9797 9989 9991
spec 8524 9901 8525
subst 9950 9952 9798 9992 9993
refl 9946
law 9995
subst 9949 9945 9798 9994 9996
spec 8543 9902 8544
subst 9944 9946 9799 9997 9998
refl 9940
law 10000
subst 9943 9939 9799 9999 10001
spec 8552 9903 8553
subst 9938 9940 9800 10002 10003
refl 9934
law 10005
subst 9937 9933 9800 10004 10006
spec 8561 9904 8562
subst 9932 9934 9801 10007 10008
refl 9928
law 10010
subst 9931 9927 9801 10009 10011
spec 8584 9905 8585
subst 9926 9928 9802 10012 10013
refl 9922
law 10015
subst 9925 9921 9802 10014 10016
spec 8598 9906 8599
subst 9920 9922 9803 10017 10018
+ 9665 9690
+ 3468 10020
+ 9692 9717
+ 3675 10022
= 10023 4465
= 10022 1
+ 3470 3588
+ 3470 10026
+ 3470 10027
+ 3468 10028
+ 3468 10029
+ 3468 10030
+ 3468 10031
+ 3468 10032
+ 3466 10033
+ 3466 10034
+ 3464 10035
+ 3462 10036
+ 3462 10037
+ 3460 10038
+ 3457 10039
+ 3454 10040
+ 3448 10041
+ 3444 10042
+ 3472 10043
+ 3677 3714
+ 3677 10045
+ 3677 10046
+ 3675 10047
+ 3675 10048
+ 3675 10049
+ 3675 10050
+ 3675 10051
+ 3673 10052
+ 3673 10053
+ 3671 10054
+ 3669 10055
+ 3669 10056
+ 3667 10057
+ 3665 10058
+ 3662 10059
+ 3656 10060
+ 3652 10061
+ 3679 10062
= 10063 1
+ 3472 10042
+ 3444 10065
+ 3679 10061
+ 3652 10067
= 10068 3887
= 10067 1
+ 3472 10041
+ 3448 10071
+ 3679 10060
+ 3656 10073
= 10074 3938
= 10073 1
+ 3472 10040
+ 3454 10077
+ 3679 10059
+ 3662 10079
= 10080 3994
= 10079 1
+ 3472 10039
+ 3457 10083
+ 3679 10058
+ 3665 10085
= 10086 4026
= 10085 1
+ 3472 10038
+ 3460 10089
+ 3679 10057
+ 3667 10091
= 10092 4109
= 10091 1
+ 3472 10037
+ 3462 10095
+ 3679 10056
+ 3669 10097
= 10098 4174
= 10097 1
+ 3472 10036
+ 3462 10101
+ 3679 10055
+ 3669 10103
= 10104 4174
= 10103 1
+ 3472 10035
+ 3464 10107
+ 3679 10054
+ 3671 10109
= 10110 4287
= 10109 1
+ 3472 10034
+ 3466 10113
+ 3679 10053
+ 3673 10115
= 10116 4352
= 10115 1
+ 3472 10033
+ 3466 10119
+ 3679 10052
+ 3673 10121
= 10122 4352
= 10121 1
+ 3472 10032
+ 3468 10125
+ 3679 10051
+ 3675 10127
= 10128 4465
= 10127 1
+ 3472 10031
+ 3468 10131
+ 3679 10050
+ 3675 10133
= 10134 4465
= 10133 1
+ 3472 10030
+ 3468 10137
+ 3679 10049
+ 3675 10139
= 10140 4465
= 10139 1
+ 3472 10029
+ 3468 10143
+ 3679 10048
+ 3675 10145
= 10146 4465
= 10145 1
+ 3472 10028
+ 3468 10149
+ 3679 10047
+ 3675 10151
= 10152 4465
= 10151 1
+ 3472 10027
+ 3470 10155
+ 3679 10046
+ 3677 10157
= 10158 4674
= 10157 1
+ 3472 10026
+ 3470 10161
+ 3679 10045
+ 3677 10163
= 10164 4674
+ 3679 4674
+ 3677 4787
= 10166 10167
spec 4796 3470 4797
spec 10168 3588 10169
refl 10162
law 10171
subst 10165 10161 3590 10170 10172
spec 10168 10026 10169
subst 10160 10162 3591 10173 10174
refl 10156
law 10176
subst 10159 10155 3591 10175 10177
spec 10168 10027 10169
subst 10154 10156 3592 10178 10179
refl 10150
law 10181
subst 10153 10149 3592 10180 10182
+ 3679 4465
+ 3675 4787
= 10184 10185
spec 4796 3468 4797
spec 10186 10028 10187
subst 10148 10150 8724 10183 10188
refl 10144
law 10190
subst 10147 10143 8724 10189 10191
spec 10186 10029 10187
subst 10142 10144 8725 10192 10193
refl 10138
law 10195
subst 10141 10137 8725 10194 10196
spec 10186 10030 10187
subst 10136 10138 8726 10197 10198
refl 10132
law 10200
subst 10135 10131 8726 10199 10201
spec 10186 10031 10187
subst 10130 10132 8727 10202 10203
refl 10126
law 10205
subst 10129 10125 8727 10204 10206
spec 10186 10032 10187
subst 10124 10126 8728 10207 10208
refl 10120
law 10210
subst 10123 10119 8728 10209 10211
+ 3679 4352
+ 3673 4787
= 10213 10214
spec 4796 3466 4797
spec 10215 10033 10216
subst 10118 10120 9898 10212 10217
refl 10114
law 10219
subst 10117 10113 9898 10218 10220
spec 10215 10034 10216
subst 10112 10114 9899 10221 10222
refl 10108
law 10224
subst 10111 10107 9899 10223 10225
+ 3679 4287
+ 3671 4787
= 10227 10228
spec 4796 3464 4797
spec 10229 10035 10230
subst 10106 10108 9900 10226 10231
refl 10102
law 10233
subst 10105 10101 9900 10232 10234
+ 3679 4174
+ 3669 4787
= 10236 10237
spec 4796 3462 4797
spec 10238 10036 10239
subst 10100 10102 9901 10235 10240
refl 10096
law 10242
subst 10099 10095 9901 10241 10243
spec 10238 10037 10239
subst 10094 10096 9902 10244 10245
refl 10090
law 10247
subst 10093 10089 9902 10246 10248
+ 3679 4109
+ 3667 4787
= 10250 10251
spec 4796 3460 4797
spec 10252 10038 10253
subst 10088 10090 9903 10249 10254
refl 10084
law 10256
subst 10087 10083 9903 10255 10257
+ 3679 4026
+ 3665 4787
= 10259 10260
spec 4796 3457 4797
spec 10261 10039 10262
subst 10082 10084 9904 10258 10263
refl 10078
law 10265
subst 10081 10077 9904 10264 10266
+ 3679 3994
+ 3662 4787
= 10268 10269
spec 4796 3454 4797
spec 10270 10040 10271
subst 10076 10078 9905 10267 10272
refl 10072
law 10274
subst 10075 10071 9905 10273 10275
+ 3679 3938
+ 3656 4787
= 10277 10278
spec 4796 3448 4797
spec 10279 10041 10280
subst 10070 10072 9906 10276 10281
refl 10066
law 10283
subst 10069 10065 9906 10282 10284
+ 3679 3887
+ 3652 4787
= 10286 10287
spec 4796 3444 4797
spec 10288 10042 10289
subst 10064 10066 9907 10285 10290
+ 3474 9690
+ 3472 10292
+ 3681 9717
+ 3679 10294
= 10295 4787
= 10294 1
+ 3474 9689
+ 3444 10298
+ 3681 9716
+ 3652 10300
= 10301 3887
= 10300 1
+ 3474 9688
+ 3448 10304
+ 3681 9715
+ 3656 10306
= 10307 3938
= 10306 1
+ 3474 9687
+ 3454 10310
+ 3681 9714
+ 3662 10312
= 10313 3994
= 10312 1
+ 3474 9686
+ 3457 10316
+ 3681 9713
+ 3665 10318
= 10319 4026
= 10318 1
+ 3474 9685
+ 3460 10322
+ 3681 9712
+ 3667 10324
= 10325 4109
= 10324 1
+ 3474 9684
+ 3462 10328
+ 3681 9711
+ 3669 10330
= 10331 4174
= 10330 1
+ 3474 9683
+ 3462 10334
+ 3681 9710
+ 3669 10336
= 10337 4174
= 10336 1
+ 3474 9682
+ 3464 10340
+ 3681 9709
+ 3671 10342
= 10343 4287
= 10342 1
+ 3474 9681
+ 3466 10346
+ 3681 9708
+ 3673 10348
= 10349 4352
= 10348 1
+ 3474 9680
+ 3466 10352
+ 3681 9707
+ 3673 10354
= 10355 4352
= 10354 1
+ 3474 9679
+ 3468 10358
+ 3681 9706
+ 3675 10360
= 10361 4465
= 10360 1
+ 3474 9678
+ 3468 10364
+ 3681 9705
+ 3675 10366
= 10367 4465
= 10366 1
+ 3474 9677
+ 3468 10370
+ 3681 9704
+ 3675 10372
= 10373 4465
= 10372 1
+ 3474 9676
+ 3468 10376
+ 3681 9703
+ 3675 10378
= 10379 4465
= 10378 1
+ 3474 9675
+ 3468 10382
+ 3681 9702
+ 3675 10384
= 10385 4465
= 10384 1
+ 3474 9674
+ 3470 10388
+ 3681 9701
+ 3677 10390
= 10391 4674
= 10390 1
+ 3474 9673
+ 3470 10394
+ 3681 9700
+ 3677 10396
= 10397 4674
= 10396 1
+ 3474 9672
+ 3470 10400
+ 3681 9699
+ 3677 10402
= 10403 4674
+ 3681 4787
+ 3679 4852
= 10405 10406
spec 4861 3472 4862
spec 10407 3586 10408
refl 10401
law 10410
subst 10404 10400 3588 10409 10411
+ 3681 4674
+ 3677 4852
= 10413 10414
spec 4861 3470 4862
spec 10415 9672 10416
subst 10399 10401 10026 10412 10417
refl 10395
law 10419
subst 10398 10394 10026 10418 10420
spec 10415 9673 10416
subst 10393 10395 10027 10421 10422
refl 10389
law 10424
subst 10392 10388 10027 10423 10425
spec 10415 9674 10416
subst 10387 10389 10028 10426 10427
refl 10383
law 10429
subst 10386 10382 10028 10428 10430
+ 3681 4465
+ 3675 4852
= 10432 10433
spec 4861 3468 4862
spec 10434 9675 10435
subst 10381 10383 10029 10431 10436
refl 10377
law 10438
subst 10380 10376 10029 10437 10439
spec 10434 9676 10435
subst 10375 10377 10030 10440 10441
refl 10371
law 10443
subst 10374 10370 10030 10442 10444
spec 10434 9677 10435
subst 10369 10371 10031 10445 10446
refl 10365
law 10448
subst 10368 10364 10031 10447 10449
spec 10434 9678 10435
subst 10363 10365 10032 10450 10451
refl 10359
law 10453
subst 10362 10358 10032 10452 10454
spec 10434 9679 10435
subst 10357 10359 10033 10455 10456
refl 10353
law 10458
subst 10356 10352 10033 10457 10459
+ 3681 4352
+ 3673 4852
= 10461 10462
spec 4861 3466 4862
spec 10463 9680 10464
subst 10351 10353 10034 10460 10465
refl 10347
law 10467
subst 10350 10346 10034 10466 10468
spec 10463 9681 10464
subst 10345 10347 10035 10469 10470
refl 10341
law 10472
subst 10344 10340 10035 10471 10473
+ 3681 4287
+ 3671 4852
= 10475 10476
spec 4861 3464 4862
spec 10477 9682 10478
subst 10339 10341 10036 10474 10479
refl 10335
law 10481
subst 10338 10334 10036 10480 10482
+ 3681 4174
+ 3669 4852
= 10484 10485
spec 4861 3462 4862
spec 10486 9683 10487
subst 10333 10335 10037 10483 10488
refl 10329
law 10490
subst 10332 10328 10037 10489 10491
spec 10486 9684 10487
subst 10327 10329 10038 10492 10493
refl 10323
law 10495
subst 10326 10322 10038 10494 10496
+ 3681 4109
+ 3667 4852
= 10498 10499
spec 4861 3460 4862
spec 10500 9685 10501
subst 10321 10323 10039 10497 10502
refl 10317
law 10504
subst 10320 10316 10039 10503 10505
+ 3681 4026
+ 3665 4852
= 10507 10508
spec 4861 3457 4862
spec 10509 9686 10510
subst 10315 10317 10040 10506 10511
refl 10311
law 10513
subst 10314 10310 10040 10512 10514
+ 3681 3994
+ 3662 4852
= 10516 10517
spec 4861 3454 4862
spec 10518 9687 10519
subst 10309 10311 10041 10515 10520
refl 10305
law 10522
subst 10308 10304 10041 10521 10523
+ 3681 3938
+ 3656 4852
= 10525 10526
spec 4861 3448 4862
spec 10527 9688 10528
subst 10303 10305 10042 10524 10529
refl 10299
law 10531
subst 10302 10298 10042 10530 10532
+ 3681 3887
+ 3652 4852
= 10534 10535
spec 4861 3444 4862
spec 10536 9689 10537
subst 10297 10299 10043 10533 10538
refl 10293
law 10540
subst 10296 10292 10043 10539 10541
+ 9692 1
= 10543 10406
spec 6249 3474 6250
spec 10544 9690 10545
subst 10025 10293 10044 10542 10546
subst 10025 10044 9907 10291 10547
refl 10021
law 10549
subst 10024 10020 9907 10548 10550
+ 9693 1
+ 3675 10543
= 10552 10553
spec 6319 9665 6320
spec 10554 9690 10555
subst 9897 10021 9908 10551 10556
subst 9897 9908 9803 10019 10557
refl 9893
law 10559
subst 9896 9892 9803 10558 10560
+ 9694 1
+ 3673 10552
= 10562 10563
spec 6404 9666 6405
spec 10564 9690 10565
subst 9795 9893 9804 10561 10566
subst 9795 9804 9765 9891 10567
refl 9791
law 10569
subst 9794 9790 9765 10568 10570
+ 9695 1
+ 3662 10562
= 10572 10573
spec 6559 9667 6560
spec 10574 9690 10575
subst 9763 9791 9766 10571 10576
subst 9763 9766 9733 9789 10577
refl 9759
law 10579
subst 9762 9758 9733 10578 10580
+ 9696 1
+ 3659 10572
= 10582 10583
spec 6584 9668 6585
spec 10584 9690 10585
subst 9731 9759 9734 10581 10586
subst 9731 9734 8742 9757 10587
refl 9727
law 10589
subst 9730 9726 8742 10588 10590
+ 9697 1
+ 3652 10582
= 10592 10593
spec 6624 9669 6625
spec 10594 9690 10595
subst 9725 9727 8743 10591 10596
refl 9721
law 10598
subst 9724 9720 8743 10597 10599
+ 9698 1
+ 3648 10592
= 10601 10602
spec 6669 9670 6670
spec 10603 9690 10604
subst 9719 9721 8744 10600 10605
* 1091 1104
* 1101 1104
+ 10607 10608
* 1132 7551
* 7548 7551
+ 10610 10611
= 10612 1
+ 9671 10608
+ 9698 10611
= 10615 10601
= 10611 1
+ 3474 3476
+ 3470 10618
+ 3468 10619
+ 3457 10620
+ 3454 10621
+ 3448 10622
+ 3444 10623
+ 3474 3582
+ 3474 10625
+ 3472 10626
+ 3470 10627
+ 3470 10628
+ 3468 10629
+ 3468 10630
+ 3468 10631
+ 3468 10632
+ 3466 10633
+ 3466 10634
+ 3464 10635
+ 3462 10636
+ 3462 10637
+ 3460 10638
+ 10624 10639
+ 3681 3683
+ 3677 10641
+ 3675 10642
+ 3665 10643
+ 3662 10644
+ 3656 10645
+ 3652 10646
+ 3681 3708
+ 3681 10648
+ 3679 10649
+ 3677 10650
+ 3677 10651
+ 3675 10652
+ 3675 10653
+ 3675 10654
+ 3675 10655
+ 3673 10656
+ 3673 10657
+ 3671 10658
+ 3669 10659
+ 3669 10660
+ 3667 10661
+ 10647 10662
= 10663 1
+ 10623 10639
+ 3444 10665
+ 10646 10662
+ 3652 10667
= 10668 3887
= 10667 1
+ 10622 10639
+ 3448 10671
+ 10645 10662
+ 3656 10673
= 10674 3938
= 10673 1
+ 10621 10639
+ 3454 10677
+ 10644 10662
+ 3662 10679
= 10680 3994
= 10679 1
+ 10620 10639
+ 3457 10683
+ 10643 10662
+ 3665 10685
= 10686 4026
= 10685 1
+ 3466 9679
+ 3466 10689
+ 3464 10690
+ 3462 10691
+ 3462 10692
+ 3460 10693
+ 3468 10694
+ 3673 9706
+ 3673 10696
+ 3671 10697
+ 3669 10698
+ 3669 10699
+ 3667 10700
+ 3675 10701
= 10702 1
+ 3468 10693
+ 3460 10704
+ 3675 10700
+ 3667 10706
= 10707 4109
= 10706 1
+ 3468 10692
+ 3462 10710
+ 3675 10699
+ 3669 10712
= 10713 4174
= 10712 1
+ 3468 10691
+ 3462 10716
+ 3675 10698
+ 3669 10718
= 10719 4174
= 10718 1
+ 3468 10690
+ 3464 10722
+ 3675 10697
+ 3671 10724
= 10725 4287
= 10724 1
+ 3468 10689
+ 3466 10728
+ 3675 10696
+ 3673 10730
= 10731 4352
spec 8492 9679 8493
refl 10729
law 10734
subst 10732 10728 9681 10733 10735
spec 8492 10689 8493
subst 10727 10729 9682 10736 10737
refl 10723
law 10739
subst 10726 10722 9682 10738 10740
spec 8510 10690 8511
subst 10721 10723 9683 10741 10742
refl 10717
law 10744
subst 10720 10716 9683 10743 10745
spec 8524 10691 8525
subst 10715 10717 9684 10746 10747
refl 10711
law 10749
subst 10714 10710 9684 10748 10750
spec 8524 10692 8525
subst 10709 10711 9685 10751 10752
refl 10705
law 10754
subst 10708 10704 9685 10753 10755
spec 8543 10693 8544
subst 10703 10705 9686 10756 10757
+ 10619 10639
+ 3468 10759
+ 10642 10662
+ 3675 10761
= 10762 4465
= 10761 1
+ 3468 9674
+ 3468 10765
+ 3468 10766
+ 3468 10767
+ 3466 10768
+ 3466 10769
+ 3464 10770
+ 3462 10771
+ 3462 10772
+ 3460 10773
+ 3470 10774
+ 3675 9701
+ 3675 10776
+ 3675 10777
+ 3675 10778
+ 3673 10779
+ 3673 10780
+ 3671 10781
+ 3669 10782
+ 3669 10783
+ 3667 10784
+ 3677 10785
= 10786 1
+ 3470 10773
+ 3460 10788
+ 3677 10784
+ 3667 10790
= 10791 4109
= 10790 1
+ 3470 10772
+ 3462 10794
+ 3677 10783
+ 3669 10796
= 10797 4174
= 10796 1
+ 3470 10771
+ 3462 10800
+ 3677 10782
+ 3669 10802
= 10803 4174
= 10802 1
+ 3470 10770
+ 3464 10806
+ 3677 10781
+ 3671 10808
= 10809 4287
= 10808 1
+ 3470 10769
+ 3466 10812
+ 3677 10780
+ 3673 10814
= 10815 4352
= 10814 1
+ 3470 10768
+ 3466 10818
+ 3677 10779
+ 3673 10820
= 10821 4352
= 10820 1
+ 3470 10767
+ 3468 10824
+ 3677 10778
+ 3675 10826
= 10827 4465
= 10826 1
+ 3470 10766
+ 3468 10830
+ 3677 10777
+ 3675 10832
= 10833 4465
= 10832 1
+ 3470 10765
+ 3468 10836
+ 3677 10776
+ 3675 10838
= 10839 4465
spec 9444 9674 9445
refl 10837
law 10842
subst 10840 10836 9676 10841 10843
spec 9444 10765 9445
subst 10835 10837 9677 10844 10845
refl 10831
law 10847
subst 10834 10830 9677 10846 10848
spec 9444 10766 9445
subst 10829 10831 9678 10849 10850
refl 10825
law 10852
subst 10828 10824 9678 10851 10853
spec 9444 10767 9445
subst 10823 10825 9679 10854 10855
refl 10819
law 10857
subst 10822 10818 9679 10856 10858
spec 9477 10768 9478
subst 10817 10819 10689 10859 10860
refl 10813
law 10862
subst 10816 10812 10689 10861 10863
spec 9477 10769 9478
subst 10811 10813 10690 10864 10865
refl 10807
law 10867
subst 10810 10806 10690 10866 10868
spec 9496 10770 9497
subst 10805 10807 10691 10869 10870
refl 10801
law 10872
subst 10804 10800 10691 10871 10873
spec 9505 10771 9506
subst 10799 10801 10692 10874 10875
refl 10795
law 10877
subst 10798 10794 10692 10876 10878
spec 9505 10772 9506
subst 10793 10795 10693 10879 10880
refl 10789
law 10882
subst 10792 10788 10693 10881 10883
spec 9519 10773 9520
subst 10787 10789 10694 10884 10885
+ 10618 10639
+ 3470 10887
+ 10641 10662
+ 3677 10889
= 10890 4674
= 10889 1
+ 3472 3585
+ 3470 10893
+ 3470 10894
+ 3468 10895
+ 3468 10896
+ 3468 10897
+ 3468 10898
+ 3466 10899
+ 3466 10900
+ 3464 10901
+ 3462 10902
+ 3462 10903
+ 3460 10904
+ 3474 10905
+ 3679 3711
+ 3677 10907
+ 3677 10908
+ 3675 10909
+ 3675 10910
+ 3675 10911
+ 3675 10912
+ 3673 10913
+ 3673 10914
+ 3671 10915
+ 3669 10916
+ 3669 10917
+ 3667 10918
+ 3681 10919
= 10920 1
+ 3474 10904
+ 3460 10922
+ 3681 10918
+ 3667 10924
= 10925 4109
= 10924 1
+ 3474 10903
+ 3462 10928
+ 3681 10917
+ 3669 10930
= 10931 4174
= 10930 1
+ 3474 10902
+ 3462 10934
+ 3681 10916
+ 3669 10936
= 10937 4174
= 10936 1
+ 3474 10901
+ 3464 10940
+ 3681 10915
+ 3671 10942
= 10943 4287
= 10942 1
+ 3474 10900
+ 3466 10946
+ 3681 10914
+ 3673 10948
= 10949 4352
= 10948 1
+ 3474 10899
+ 3466 10952
+ 3681 10913
+ 3673 10954
= 10955 4352
= 10954 1
+ 3474 10898
+ 3468 10958
+ 3681 10912
+ 3675 10960
= 10961 4465
= 10960 1
+ 3474 10897
+ 3468 10964
+ 3681 10911
+ 3675 10966
= 10967 4465
= 10966 1
+ 3474 10896
+ 3468 10970
+ 3681 10910
+ 3675 10972
= 10973 4465
= 10972 1
+ 3474 10895
+ 3468 10976
+ 3681 10909
+ 3675 10978
= 10979 4465
= 10978 1
+ 3474 10894
+ 3470 10982
+ 3681 10908
+ 3677 10984
= 10985 4674
= 10984 1
+ 3474 10893
+ 3470 10988
+ 3681 10907
+ 3677 10990
= 10991 4674
spec 10407 3585 10408
refl 10989
law 10994
subst 10992 10988 9672 10993 10995
spec 10415 10893 10416
subst 10987 10989 9673 10996 10997
refl 10983
law 10999
subst 10986 10982 9673 10998 11000
spec 10415 10894 10416
subst 10981 10983 9674 11001 11002
refl 10977
law 11004
subst 10980 10976 9674 11003 11005
spec 10434 10895 10435
subst 10975 10977 10765 11006 11007
refl 10971
law 11009
subst 10974 10970 10765 11008 11010
spec 10434 10896 10435
subst 10969 10971 10766 11011 11012
refl 10965
law 11014
subst 10968 10964 10766 11013 11015
spec 10434 10897 10435
subst 10963 10965 10767 11016 11017
refl 10959
law 11019
subst 10962 10958 10767 11018 11020
spec 10434 10898 10435
subst 10957 10959 10768 11021 11022
refl 10953
law 11024
subst 10956 10952 10768 11023 11025
spec 10463 10899 10464
subst 10951 10953 10769 11026 11027
refl 10947
law 11029
subst 10950 10946 10769 11028 11030
spec 10463 10900 10464
subst 10945 10947 10770 11031 11032
refl 10941
law 11034
subst 10944 10940 10770 11033 11035
spec 10477 10901 10478
subst 10939 10941 10771 11036 11037
refl 10935
law 11039
subst 10938 10934 10771 11038 11040
spec 10486 10902 10487
subst 10933 10935 10772 11041 11042
refl 10929
law 11044
subst 10932 10928 10772 11043 11045
spec 10486 10903 10487
subst 10927 10929 10773 11046 11047
refl 10923
law 11049
subst 10926 10922 10773 11048 11050
spec 10500 10904 10501
subst 10921 10923 10774 11051 11052
+ 3476 10639
+ 3474 11054
+ 3683 10662
+ 3681 11056
= 11057 4852
= 11056 1
+ 3476 10638
+ 3460 11060
+ 3683 10661
+ 3667 11062
= 11063 4109
= 11062 1
+ 3476 10637
+ 3462 11066
+ 3683 10660
+ 3669 11068
= 11069 4174
= 11068 1
+ 3476 10636
+ 3462 11072
+ 3683 10659
+ 3669 11074
= 11075 4174
= 11074 1
+ 3476 10635
+ 3464 11078
+ 3683 10658
+ 3671 11080
= 11081 4287
= 11080 1
+ 3476 10634
+ 3466 11084
+ 3683 10657
+ 3673 11086
= 11087 4352
= 11086 1
+ 3476 10633
+ 3466 11090
+ 3683 10656
+ 3673 11092
= 11093 4352
= 11092 1
+ 3476 10632
+ 3468 11096
+ 3683 10655
+ 3675 11098
= 11099 4465
= 11098 1
+ 3476 10631
+ 3468 11102
+ 3683 10654
+ 3675 11104
= 11105 4465
= 11104 1
+ 3476 10630
+ 3468 11108
+ 3683 10653
+ 3675 11110
= 11111 4465
= 11110 1
+ 3476 10629
+ 3468 11114
+ 3683 10652
+ 3675 11116
= 11117 4465
= 11116 1
+ 3476 10628
+ 3470 11120
+ 3683 10651
+ 3677 11122
= 11123 4674
= 11122 1
+ 3476 10627
+ 3470 11126
+ 3683 10650
+ 3677 11128
= 11129 4674
= 11128 1
+ 3476 10626
+ 3472 11132
+ 3683 10649
+ 3679 11134
= 11135 4787
= 11134 1
+ 3476 10625
+ 3474 11138
+ 3683 10648
+ 3681 11140
= 11141 4852
+ 3683 4852
+ 3681 4965
= 11143 11144
spec 4974 3474 4975
spec 11145 3582 11146
refl 11139
law 11148
subst 11142 11138 3584 11147 11149
spec 11145 10625 11146
subst 11137 11139 3585 11150 11151
refl 11133
law 11153
subst 11136 11132 3585 11152 11154
+ 3683 4787
+ 3679 4965
= 11156 11157
spec 4974 3472 4975
spec 11158 10626 11159
subst 11131 11133 10893 11155 11160
refl 11127
law 11162
subst 11130 11126 10893 11161 11163
+ 3683 4674
+ 3677 4965
= 11165 11166
spec 4974 3470 4975
spec 11167 10627 11168
subst 11125 11127 10894 11164 11169
refl 11121
law 11171
subst 11124 11120 10894 11170 11172
spec 11167 10628 11168
subst 11119 11121 10895 11173 11174
refl 11115
law 11176
subst 11118 11114 10895 11175 11177
+ 3683 4465
+ 3675 4965
= 11179 11180
spec 4974 3468 4975
spec 11181 10629 11182
subst 11113 11115 10896 11178 11183
refl 11109
law 11185
subst 11112 11108 10896 11184 11186
spec 11181 10630 11182
subst 11107 11109 10897 11187 11188
refl 11103
law 11190
subst 11106 11102 10897 11189 11191
spec 11181 10631 11182
subst 11101 11103 10898 11192 11193
refl 11097
law 11195
subst 11100 11096 10898 11194 11196
spec 11181 10632 11182
subst 11095 11097 10899 11197 11198
refl 11091
law 11200
subst 11094 11090 10899 11199 11201
+ 3683 4352
+ 3673 4965
= 11203 11204
spec 4974 3466 4975
spec 11205 10633 11206
subst 11089 11091 10900 11202 11207
refl 11085
law 11209
subst 11088 11084 10900 11208 11210
spec 11205 10634 11206
subst 11083 11085 10901 11211 11212
refl 11079
law 11214
subst 11082 11078 10901 11213 11215
+ 3683 4287
+ 3671 4965
= 11217 11218
spec 4974 3464 4975
spec 11219 10635 11220
subst 11077 11079 10902 11216 11221
refl 11073
law 11223
subst 11076 11072 10902 11222 11224
+ 3683 4174
+ 3669 4965
= 11226 11227
spec 4974 3462 4975
spec 11228 10636 11229
subst 11071 11073 10903 11225 11230
refl 11067
law 11232
subst 11070 11066 10903 11231 11233
spec 11228 10637 11229
subst 11065 11067 10904 11234 11235
refl 11061
law 11237
subst 11064 11060 10904 11236 11238
+ 3683 4109
+ 3667 4965
= 11240 11241
spec 4974 3460 4975
spec 11242 10638 11243
subst 11059 11061 10905 11239 11244
refl 11055
law 11246
subst 11058 11054 10905 11245 11247
+ 10641 1
= 11249 11144
spec 6204 3476 6205
spec 11250 10639 11251
subst 10892 11055 10906 11248 11252
subst 10892 10906 10774 11053 11253
refl 10888
law 11255
subst 10891 10887 10774 11254 11256
+ 10642 1
+ 3677 11249
= 11258 11259
spec 6274 10618 6275
spec 11260 10639 11261
subst 10764 10888 10775 11257 11262
subst 10764 10775 10694 10886 11263
refl 10760
law 11265
subst 10763 10759 10694 11264 11266
+ 10643 1
+ 3675 11258
= 11268 11269
spec 6319 10619 6320
spec 11270 10639 11271
subst 10688 10760 10695 11267 11272
subst 10688 10695 9686 10758 11273
refl 10684
law 11275
subst 10687 10683 9686 11274 11276
+ 10644 1
+ 3665 11268
= 11278 11279
spec 6544 10620 6545
spec 11280 10639 11281
subst 10682 10684 9687 11277 11282
refl 10678
law 11284
subst 10681 10677 9687 11283 11285
+ 10645 1
+ 3662 11278
= 11287 11288
spec 6559 10621 6560
spec 11289 10639 11290
subst 10676 10678 9688 11286 11291
refl 10672
law 11293
subst 10675 10671 9688 11292 11294
+ 10646 1
+ 3656 11287
= 11296 11297
spec 6599 10622 6600
spec 11298 10639 11299
subst 10670 10672 9689 11295 11300
refl 10666
law 11302
subst 10669 10665 9689 11301 11303
+ 10647 1
+ 3652 11296
= 11305 11306
spec 6624 10623 6625
spec 11307 10639 11308
subst 10664 10666 9690 11304 11309
* 1093 1104
* 1100 1104
+ 11311 11312
* 1141 7551
* 1947 7551
+ 11314 11315
= 11316 1
+ 10624 11312
+ 10647 11315
= 11319 11305
= 11315 1
+ 3481 3482
+ 3479 11322
+ 3478 11323
+ 3468 11324
+ 3466 11325
+ 3462 11326
+ 3460 11327
+ 3481 3574
+ 3480 11329
+ 3479 11330
+ 3476 11331
+ 3474 11332
+ 3474 11333
+ 3472 11334
+ 3470 11335
+ 3470 11336
+ 3468 11337
+ 3468 11338
+ 3468 11339
+ 3466 11340
+ 3464 11341
+ 3462 11342
+ 11328 11343
+ 3687 3688
+ 3685 11345
+ 3684 11346
+ 3675 11347
+ 3673 11348
+ 3669 11349
+ 3667 11350
+ 3687 3700
+ 3686 11352
+ 3685 11353
+ 3683 11354
+ 3681 11355
+ 3681 11356
+ 3679 11357
+ 3677 11358
+ 3677 11359
+ 3675 11360
+ 3675 11361
+ 3675 11362
+ 3673 11363
+ 3671 11364
+ 3669 11365
+ 11351 11366
= 11367 1
+ 11327 11343
+ 3460 11369
+ 11350 11366
+ 3667 11371
= 11372 4109
= 11371 1
+ 11326 11343
+ 3462 11375
+ 11349 11366
+ 3669 11377
= 11378 4174
= 11377 1
+ 3464 10634
+ 3462 11381
+ 3466 11382
+ 3671 10657
+ 3669 11384
+ 3673 11385
= 11386 1
+ 3466 11381
+ 3462 11388
+ 3673 11384
+ 3669 11390
= 11391 4174
spec 8237 10634 8238
refl 11389
law 11394
subst 11392 11388 10636 11393 11395
spec 8250 11381 8251
subst 11387 11389 10637 11396 11397
+ 11325 11343
+ 3466 11399
+ 11348 11366
+ 3673 11401
= 11402 4352
= 11401 1
+ 3466 10632
+ 3464 11405
+ 3462 11406
+ 3468 11407
+ 3673 10655
+ 3671 11409
+ 3669 11410
+ 3675 11411
= 11412 1
+ 3468 11406
+ 3462 11414
+ 3675 11410
+ 3669 11416
= 11417 4174
= 11416 1
+ 3468 11405
+ 3464 11420
+ 3675 11409
+ 3671 11422
= 11423 4287
spec 8492 10632 8493
refl 11421
law 11426
subst 11424 11420 10634 11425 11427
spec 8510 11405 8511
subst 11419 11421 11381 11428 11429
refl 11415
law 11431
subst 11418 11414 11381 11430 11432
spec 8524 11406 8525
subst 11413 11415 11382 11433 11434
+ 11324 11343
+ 3468 11436
+ 11347 11366
+ 3675 11438
= 11439 4465
= 11438 1
+ 3476 3580
+ 3474 11442
+ 3474 11443
+ 3472 11444
+ 3470 11445
+ 3470 11446
+ 3468 11447
+ 3468 11448
+ 3468 11449
+ 3466 11450
+ 3464 11451
+ 3462 11452
+ 3478 11453
+ 3683 3706
+ 3681 11455
+ 3681 11456
+ 3679 11457
+ 3677 11458
+ 3677 11459
+ 3675 11460
+ 3675 11461
+ 3675 11462
+ 3673 11463
+ 3671 11464
+ 3669 11465
+ 3684 11466
= 11467 1
+ 3478 11452
+ 3462 11469
+ 3684 11465
+ 3669 11471
= 11472 4174
= 11471 1
+ 3478 11451
+ 3464 11475
+ 3684 11464
+ 3671 11477
= 11478 4287
= 11477 1
+ 3478 11450
+ 3466 11481
+ 3684 11463
+ 3673 11483
= 11484 4352
= 11483 1
+ 3478 11449
+ 3468 11487
+ 3684 11462
+ 3675 11489
= 11490 4465
= 11489 1
+ 3478 11448
+ 3468 11493
+ 3684 11461
+ 3675 11495
= 11496 4465
= 11495 1
+ 3478 11447
+ 3468 11499
+ 3684 11460
+ 3675 11501
= 11502 4465
= 11501 1
+ 3478 11446
+ 3470 11505
+ 3684 11459
+ 3677 11507
= 11508 4674
= 11507 1
+ 3478 11445
+ 3470 11511
+ 3684 11458
+ 3677 11513
= 11514 4674
= 11513 1
+ 3478 11444
+ 3472 11517
+ 3684 11457
+ 3679 11519
= 11520 4787
= 11519 1
+ 3478 11443
+ 3474 11523
+ 3684 11456
+ 3681 11525
= 11526 4852
= 11525 1
+ 3478 11442
+ 3474 11529
+ 3684 11455
+ 3681 11531
= 11532 4852
+ 3684 4965
+ 3683 5047
= 11534 11535
spec 5055 3476 5056
spec 11536 3580 11537
refl 11530
law 11539
subst 11533 11529 3582 11538 11540
+ 3684 4852
+ 3681 5047
= 11542 11543
spec 5055 3474 5056
spec 11544 11442 11545
subst 11528 11530 10625 11541 11546
refl 11524
law 11548
subst 11527 11523 10625 11547 11549
spec 11544 11443 11545
subst 11522 11524 10626 11550 11551
refl 11518
law 11553
subst 11521 11517 10626 11552 11554
+ 3684 4787
+ 3679 5047
= 11556 11557
spec 5055 3472 5056
spec 11558 11444 11559
subst 11516 11518 10627 11555 11560
refl 11512
law 11562
subst 11515 11511 10627 11561 11563
+ 3684 4674
+ 3677 5047
= 11565 11566
spec 5055 3470 5056
spec 11567 11445 11568
subst 11510 11512 10628 11564 11569
refl 11506
law 11571
subst 11509 11505 10628 11570 11572
spec 11567 11446 11568
subst 11504 11506 10629 11573 11574
refl 11500
law 11576
subst 11503 11499 10629 11575 11577
+ 3684 4465
+ 3675 5047
= 11579 11580
spec 5055 3468 5056
spec 11581 11447 11582
subst 11498 11500 10630 11578 11583
refl 11494
law 11585
subst 11497 11493 10630 11584 11586
spec 11581 11448 11582
subst 11492 11494 10631 11587 11588
refl 11488
law 11590
subst 11491 11487 10631 11589 11591
spec 11581 11449 11582
subst 11486 11488 10632 11592 11593
refl 11482
law 11595
subst 11485 11481 10632 11594 11596
+ 3684 4352
+ 3673 5047
= 11598 11599
spec 5055 3466 5056
spec 11600 11450 11601
subst 11480 11482 11405 11597 11602
refl 11476
law 11604
subst 11479 11475 11405 11603 11605
+ 3684 4287
+ 3671 5047
= 11607 11608
spec 5055 3464 5056
spec 11609 11451 11610
subst 11474 11476 11406 11606 11611
refl 11470
law 11613
subst 11473 11469 11406 11612 11614
+ 3684 4174
+ 3669 5047
= 11616 11617
spec 5055 3462 5056
spec 11618 11452 11619
subst 11468 11470 11407 11615 11620
+ 11323 11343
+ 3478 11622
+ 11346 11366
+ 3684 11624
= 11625 5047
= 11624 1
+ 3476 3579
+ 3474 11628
+ 3474 11629
+ 3472 11630
+ 3470 11631
+ 3470 11632
+ 3468 11633
+ 3468 11634
+ 3468 11635
+ 3466 11636
+ 3464 11637
+ 3462 11638
+ 3479 11639
+ 3683 3705
+ 3681 11641
+ 3681 11642
+ 3679 11643
+ 3677 11644
+ 3677 11645
+ 3675 11646
+ 3675 11647
+ 3675 11648
+ 3673 11649
+ 3671 11650
+ 3669 11651
+ 3685 11652
= 11653 1
+ 3479 11638
+ 3462 11655
+ 3685 11651
+ 3669 11657
= 11658 4174
= 11657 1
+ 3479 11637
+ 3464 11661
+ 3685 11650
+ 3671 11663
= 11664 4287
= 11663 1
+ 3479 11636
+ 3466 11667
+ 3685 11649
+ 3673 11669
= 11670 4352
= 11669 1
+ 3479 11635
+ 3468 11673
+ 3685 11648
+ 3675 11675
= 11676 4465
= 11675 1
+ 3479 11634
+ 3468 11679
+ 3685 11647
+ 3675 11681
= 11682 4465
= 11681 1
+ 3479 11633
+ 3468 11685
+ 3685 11646
+ 3675 11687
= 11688 4465
= 11687 1
+ 3479 11632
+ 3470 11691
+ 3685 11645
+ 3677 11693
= 11694 4674
= 11693 1
+ 3479 11631
+ 3470 11697
+ 3685 11644
+ 3677 11699
= 11700 4674
= 11699 1
+ 3479 11630
+ 3472 11703
+ 3685 11643
+ 3679 11705
= 11706 4787
= 11705 1
+ 3479 11629
+ 3474 11709
+ 3685 11642
+ 3681 11711
= 11712 4852
= 11711 1
+ 3479 11628
+ 3474 11715
+ 3685 11641
+ 3681 11717
= 11718 4852
+ 3685 4965
+ 3683 5117
= 11720 11721
spec 5125 3476 5126
spec 11722 3579 11723
refl 11716
law 11725
subst 11719 11715 11442 11724 11726
+ 3685 4852
+ 3681 5117
= 11728 11729
spec 5125 3474 5126
spec 11730 11628 11731
subst 11714 11716 11443 11727 11732
refl 11710
law 11734
subst 11713 11709 11443 11733 11735
spec 11730 11629 11731
subst 11708 11710 11444 11736 11737
refl 11704
law 11739
subst 11707 11703 11444 11738 11740
+ 3685 4787
+ 3679 5117
= 11742 11743
spec 5125 3472 5126
spec 11744 11630 11745
subst 11702 11704 11445 11741 11746
refl 11698
law 11748
subst 11701 11697 11445 11747 11749
+ 3685 4674
+ 3677 5117
= 11751 11752
spec 5125 3470 5126
spec 11753 11631 11754
subst 11696 11698 11446 11750 11755
refl 11692
law 11757
subst 11695 11691 11446 11756 11758
spec 11753 11632 11754
subst 11690 11692 11447 11759 11760
refl 11686
law 11762
subst 11689 11685 11447 11761 11763
+ 3685 4465
+ 3675 5117
= 11765 11766
spec 5125 3468 5126
spec 11767 11633 11768
subst 11684 11686 11448 11764 11769
refl 11680
law 11771
subst 11683 11679 11448 11770 11772
spec 11767 11634 11768
subst 11678 11680 11449 11773 11774
refl 11674
law 11776
subst 11677 11673 11449 11775 11777
spec 11767 11635 11768
subst 11672 11674 11450 11778 11779
refl 11668
law 11781
subst 11671 11667 11450 11780 11782
+ 3685 4352
+ 3673 5117
= 11784 11785
spec 5125 3466 5126
spec 11786 11636 11787
subst 11666 11668 11451 11783 11788
refl 11662
law 11790
subst 11665 11661 11451 11789 11791
+ 3685 4287
+ 3671 5117
= 11793 11794
spec 5125 3464 5126
spec 11795 11637 11796
subst 11660 11662 11452 11792 11797
refl 11656
law 11799
subst 11659 11655 11452 11798 11800
+ 3685 4174
+ 3669 5117
= 11802 11803
spec 5125 3462 5126
spec 11804 11638 11805
subst 11654 11656 11453 11801 11806
+ 11322 11343
+ 3479 11808
+ 11345 11366
+ 3685 11810
= 11811 5117
= 11810 1
+ 3480 3576
+ 3479 11814
+ 3476 11815
+ 3474 11816
+ 3474 11817
+ 3472 11818
+ 3470 11819
+ 3470 11820
+ 3468 11821
+ 3468 11822
+ 3468 11823
+ 3466 11824
+ 3464 11825
+ 3462 11826
+ 3481 11827
+ 3686 3702
+ 3685 11829
+ 3683 11830
+ 3681 11831
+ 3681 11832
+ 3679 11833
+ 3677 11834
+ 3677 11835
+ 3675 11836
+ 3675 11837
+ 3675 11838
+ 3673 11839
+ 3671 11840
+ 3669 11841
+ 3687 11842
= 11843 1
+ 3481 11826
+ 3462 11845
+ 3687 11841
+ 3669 11847
= 11848 4174
= 11847 1
+ 3481 11825
+ 3464 11851
+ 3687 11840
+ 3671 11853
= 11854 4287
= 11853 1
+ 3481 11824
+ 3466 11857
+ 3687 11839
+ 3673 11859
= 11860 4352
= 11859 1
+ 3481 11823
+ 3468 11863
+ 3687 11838
+ 3675 11865
= 11866 4465
= 11865 1
+ 3481 11822
+ 3468 11869
+ 3687 11837
+ 3675 11871
= 11872 4465
= 11871 1
+ 3481 11821
+ 3468 11875
+ 3687 11836
+ 3675 11877
= 11878 4465
= 11877 1
+ 3481 11820
+ 3470 11881
+ 3687 11835
+ 3677 11883
= 11884 4674
= 11883 1
+ 3481 11819
+ 3470 11887
+ 3687 11834
+ 3677 11889
= 11890 4674
= 11889 1
+ 3481 11818
+ 3472 11893
+ 3687 11833
+ 3679 11895
= 11896 4787
= 11895 1
+ 3481 11817
+ 3474 11899
+ 3687 11832
+ 3681 11901
= 11902 4852
= 11901 1
+ 3481 11816
+ 3474 11905
+ 3687 11831
+ 3681 11907
= 11908 4852
= 11907 1
+ 3481 11815
+ 3476 11911
+ 3687 11830
+ 3683 11913
= 11914 4965
= 11913 1
+ 3481 11814
+ 3479 11917
+ 3687 11829
+ 3685 11919
= 11920 5117
+ 3687 5237
+ 3686 5307
= 11922 11923
spec 5315 3480 5316
spec 11924 3576 11925
refl 11918
law 11927
subst 11921 11917 3578 11926 11928
+ 3687 5117
+ 3685 5307
= 11930 11931
spec 5315 3479 5316
spec 11932 11814 11933
subst 11916 11918 3579 11929 11934
refl 11912
law 11936
subst 11915 11911 3579 11935 11937
+ 3687 4965
+ 3683 5307
= 11939 11940
spec 5315 3476 5316
spec 11941 11815 11942
subst 11910 11912 11628 11938 11943
refl 11906
law 11945
subst 11909 11905 11628 11944 11946
+ 3687 4852
+ 3681 5307
= 11948 11949
spec 5315 3474 5316
spec 11950 11816 11951
subst 11904 11906 11629 11947 11952
refl 11900
law 11954
subst 11903 11899 11629 11953 11955
spec 11950 11817 11951
subst 11898 11900 11630 11956 11957
refl 11894
law 11959
subst 11897 11893 11630 11958 11960
+ 3687 4787
+ 3679 5307
= 11962 11963
spec 5315 3472 5316
spec 11964 11818 11965
subst 11892 11894 11631 11961 11966
refl 11888
law 11968
subst 11891 11887 11631 11967 11969
+ 3687 4674
+ 3677 5307
= 11971 11972
spec 5315 3470 5316
spec 11973 11819 11974
subst 11886 11888 11632 11970 11975
refl 11882
law 11977
subst 11885 11881 11632 11976 11978
spec 11973 11820 11974
subst 11880 11882 11633 11979 11980
refl 11876
law 11982
subst 11879 11875 11633 11981 11983
+ 3687 4465
+ 3675 5307
= 11985 11986
spec 5315 3468 5316
spec 11987 11821 11988
subst 11874 11876 11634 11984 11989
refl 11870
law 11991
subst 11873 11869 11634 11990 11992
spec 11987 11822 11988
subst 11868 11870 11635 11993 11994
refl 11864
law 11996
subst 11867 11863 11635 11995 11997
spec 11987 11823 11988
subst 11862 11864 11636 11998 11999
refl 11858
law 12001
subst 11861 11857 11636 12000 12002
+ 3687 4352
+ 3673 5307
= 12004 12005
spec 5315 3466 5316
spec 12006 11824 12007
subst 11856 11858 11637 12003 12008
refl 11852
law 12010
subst 11855 11851 11637 12009 12011
+ 3687 4287
+ 3671 5307
= 12013 12014
spec 5315 3464 5316
spec 12015 11825 12016
subst 11850 11852 11638 12012 12017
refl 11846
law 12019
subst 11849 11845 11638 12018 12020
+ 3687 4174
+ 3669 5307
= 12022 12023
spec 5315 3462 5316
spec 12024 11826 12025
subst 11844 11846 11639 12021 12026
+ 3482 11343
+ 3481 12028
+ 3688 11366
+ 3687 12030
= 12031 5307
= 12030 1
+ 3482 11342
+ 3462 12034
+ 3688 11365
+ 3669 12036
= 12037 4174
= 12036 1
+ 3482 11341
+ 3464 12040
+ 3688 11364
+ 3671 12042
= 12043 4287
= 12042 1
+ 3482 11340
+ 3466 12046
+ 3688 11363
+ 3673 12048
= 12049 4352
= 12048 1
+ 3482 11339
+ 3468 12052
+ 3688 11362
+ 3675 12054
= 12055 4465
= 12054 1
+ 3482 11338
+ 3468 12058
+ 3688 11361
+ 3675 12060
= 12061 4465
= 12060 1
+ 3482 11337
+ 3468 12064
+ 3688 11360
+ 3675 12066
= 12067 4465
= 12066 1
+ 3482 11336
+ 3470 12070
+ 3688 11359
+ 3677 12072
= 12073 4674
= 12072 1
+ 3482 11335
+ 3470 12076
+ 3688 11358
+ 3677 12078
= 12079 4674
= 12078 1
+ 3482 11334
+ 3472 12082
+ 3688 11357
+ 3679 12084
= 12085 4787
= 12084 1
+ 3482 11333
+ 3474 12088
+ 3688 11356
+ 3681 12090
= 12091 4852
= 12090 1
+ 3482 11332
+ 3474 12094
+ 3688 11355
+ 3681 12096
= 12097 4852
= 12096 1
+ 3482 11331
+ 3476 12100
+ 3688 11354
+ 3683 12102
= 12103 4965
= 12102 1
+ 3482 11330
+ 3479 12106
+ 3688 11353
+ 3685 12108
= 12109 5117
= 12108 1
+ 3482 11329
+ 3480 12112
+ 3688 11352
+ 3686 12114
= 12115 5237
+ 3688 5307
+ 3687 5427
= 12117 12118
spec 5435 3481 5436
spec 12119 3574 12120
refl 12113
law 12122
subst 12116 12112 3576 12121 12123
+ 3688 5237
+ 3686 5427
= 12125 12126
spec 5435 3480 5436
spec 12127 11329 12128
subst 12111 12113 11814 12124 12129
refl 12107
law 12131
subst 12110 12106 11814 12130 12132
+ 3688 5117
+ 3685 5427
= 12134 12135
spec 5435 3479 5436
spec 12136 11330 12137
subst 12105 12107 11815 12133 12138
refl 12101
law 12140
subst 12104 12100 11815 12139 12141
+ 3688 4965
+ 3683 5427
= 12143 12144
spec 5435 3476 5436
spec 12145 11331 12146
subst 12099 12101 11816 12142 12147
refl 12095
law 12149
subst 12098 12094 11816 12148 12150
+ 3688 4852
+ 3681 5427
= 12152 12153
spec 5435 3474 5436
spec 12154 11332 12155
subst 12093 12095 11817 12151 12156
refl 12089
law 12158
subst 12092 12088 11817 12157 12159
spec 12154 11333 12155
subst 12087 12089 11818 12160 12161
refl 12083
law 12163
subst 12086 12082 11818 12162 12164
+ 3688 4787
+ 3679 5427
= 12166 12167
spec 5435 3472 5436
spec 12168 11334 12169
subst 12081 12083 11819 12165 12170
refl 12077
law 12172
subst 12080 12076 11819 12171 12173
+ 3688 4674
+ 3677 5427
= 12175 12176
spec 5435 3470 5436
spec 12177 11335 12178
subst 12075 12077 11820 12174 12179
refl 12071
law 12181
subst 12074 12070 11820 12180 12182
spec 12177 11336 12178
subst 12069 12071 11821 12183 12184
refl 12065
law 12186
subst 12068 12064 11821 12185 12187
+ 3688 4465
+ 3675 5427
= 12189 12190
spec 5435 3468 5436
spec 12191 11337 12192
subst 12063 12065 11822 12188 12193
refl 12059
law 12195
subst 12062 12058 11822 12194 12196
spec 12191 11338 12192
subst 12057 12059 11823 12197 12198
refl 12053
law 12200
subst 12056 12052 11823 12199 12201
spec 12191 11339 12192
subst 12051 12053 11824 12202 12203
refl 12047
law 12205
subst 12050 12046 11824 12204 12206
+ 3688 4352
+ 3673 5427
= 12208 12209
spec 5435 3466 5436
spec 12210 11340 12211
subst 12045 12047 11825 12207 12212
refl 12041
law 12214
subst 12044 12040 11825 12213 12215
+ 3688 4287
+ 3671 5427
= 12217 12218
spec 5435 3464 5436
spec 12219 11341 12220
subst 12039 12041 11826 12216 12221
refl 12035
law 12223
subst 12038 12034 11826 12222 12224
+ 3688 4174
+ 3669 5427
= 12226 12227
spec 5435 3462 5436
spec 12228 11342 12229
subst 12033 12035 11827 12225 12230
refl 12029
law 12232
subst 12032 12028 11827 12231 12233
+ 11345 1
= 12235 12118
spec 6099 3482 6100
spec 12236 11343 12237
subst 11813 12029 11828 12234 12238
subst 11813 11828 11639 12027 12239
refl 11809
law 12241
subst 11812 11808 11639 12240 12242
+ 11346 1
+ 3685 12235
= 12244 12245
spec 6139 11322 6140
spec 12246 11343 12247
subst 11627 11809 11640 12243 12248
subst 11627 11640 11453 11807 12249
refl 11623
law 12251
subst 11626 11622 11453 12250 12252
+ 11347 1
+ 3684 12244
= 12254 12255
spec 6164 11323 6165
spec 12256 11343 12257
subst 11441 11623 11454 12253 12258
subst 11441 11454 11407 11621 12259
refl 11437
law 12261
subst 11440 11436 11407 12260 12262
+ 11348 1
+ 3675 12254
= 12264 12265
spec 6319 11324 6320
spec 12266 11343 12267
subst 11404 11437 11408 12263 12268
subst 11404 11408 11382 11435 12269
refl 11400
law 12271
subst 11403 11399 11382 12270 12272
+ 11349 1
+ 3673 12264
= 12274 12275
spec 6404 11325 6405
spec 12276 11343 12277
subst 11380 11400 11383 12273 12278
subst 11380 11383 10637 11398 12279
refl 11376
law 12281
subst 11379 11375 10637 12280 12282
+ 11350 1
+ 3669 12274
= 12284 12285
spec 6474 11326 6475
spec 12286 11343 12287
subst 11374 11376 10638 12283 12288
refl 11370
law 12290
subst 11373 11369 10638 12289 12291
+ 11351 1
+ 3667 12284
= 12293 12294
spec 6519 11327 6520
spec 12295 11343 12296
subst 11368 11370 10639 12292 12297
* 1094 1104
* 1099 1104
+ 12299 12300
* 1133 7551
* 1183 7551
+ 12302 12303
= 12304 1
+ 11328 12300
+ 11351 12303
= 12307 12293
= 12303 1
+ 3482 3483
+ 3480 12310
+ 3479 12311
+ 3470 12312
+ 3468 12313
+ 3464 12314
+ 3462 12315
+ 3482 3570
+ 3482 12317
+ 3481 12318
+ 3476 12319
+ 3474 12320
+ 3474 12321
+ 3472 12322
+ 3470 12323
+ 3468 12324
+ 3468 12325
+ 3466 12326
+ 12316 12327
+ 3688 3689
+ 3686 12329
+ 3685 12330
+ 3677 12331
+ 3675 12332
+ 3671 12333
+ 3669 12334
+ 3688 3696
+ 3688 12336
+ 3687 12337
+ 3683 12338
+ 3681 12339
+ 3681 12340
+ 3679 12341
+ 3677 12342
+ 3675 12343
+ 3675 12344
+ 3673 12345
+ 12335 12346
= 12347 1
+ 12315 12327
+ 3462 12349
+ 12334 12346
+ 3669 12351
= 12352 4174
= 12351 1
+ 12314 12327
+ 3464 12355
+ 12333 12346
+ 3671 12357
= 12358 4287
= 12357 1
+ 3466 11339
+ 3468 12361
spec 8492 11339 8493
+ 12313 12327
+ 3468 12364
+ 12332 12346
+ 3675 12366
= 12367 4465
= 12366 1
+ 3468 11336
+ 3468 12370
+ 3466 12371
+ 3470 12372
+ 3675 11359
+ 3675 12374
+ 3673 12375
+ 3677 12376
= 12377 1
+ 3470 12371
+ 3466 12379
+ 3677 12375
+ 3673 12381
= 12382 4352
= 12381 1
+ 3470 12370
+ 3468 12385
+ 3677 12374
+ 3675 12387
= 12388 4465
spec 9444 11336 9445
refl 12386
law 12391
subst 12389 12385 11338 12390 12392
spec 9444 12370 9445
subst 12384 12386 11339 12393 12394
refl 12380
law 12396
subst 12383 12379 11339 12395 12397
spec 9477 12371 9478
subst 12378 12380 12361 12398 12399
+ 12312 12327
+ 3470 12401
+ 12331 12346
+ 3677 12403
= 12404 4674
= 12403 1
+ 3476 11330
+ 3474 12407
+ 3474 12408
+ 3472 12409
+ 3470 12410
+ 3468 12411
+ 3468 12412
+ 3466 12413
+ 3479 12414
+ 3683 11353
+ 3681 12416
+ 3681 12417
+ 3679 12418
+ 3677 12419
+ 3675 12420
+ 3675 12421
+ 3673 12422
+ 3685 12423
= 12424 1
+ 3479 12413
+ 3466 12426
+ 3685 12422
+ 3673 12428
= 12429 4352
= 12428 1
+ 3479 12412
+ 3468 12432
+ 3685 12421
+ 3675 12434
= 12435 4465
= 12434 1
+ 3479 12411
+ 3468 12438
+ 3685 12420
+ 3675 12440
= 12441 4465
= 12440 1
+ 3479 12410
+ 3470 12444
+ 3685 12419
+ 3677 12446
= 12447 4674
= 12446 1
+ 3479 12409
+ 3472 12450
+ 3685 12418
+ 3679 12452
= 12453 4787
= 12452 1
+ 3479 12408
+ 3474 12456
+ 3685 12417
+ 3681 12458
= 12459 4852
= 12458 1
+ 3479 12407
+ 3474 12462
+ 3685 12416
+ 3681 12464
= 12465 4852
spec 11722 11330 11723
refl 12463
law 12468
subst 12466 12462 11332 12467 12469
spec 11730 12407 11731
subst 12461 12463 11333 12470 12471
refl 12457
law 12473
subst 12460 12456 11333 12472 12474
spec 11730 12408 11731
subst 12455 12457 11334 12475 12476
refl 12451
law 12478
subst 12454 12450 11334 12477 12479
spec 11744 12409 11745
subst 12449 12451 11335 12480 12481
refl 12445
law 12483
subst 12448 12444 11335 12482 12484
spec 11753 12410 11754
subst 12443 12445 11336 12485 12486
refl 12439
law 12488
subst 12442 12438 11336 12487 12489
spec 11767 12411 11768
subst 12437 12439 12370 12490 12491
refl 12433
law 12493
subst 12436 12432 12370 12492 12494
spec 11767 12412 11768
subst 12431 12433 12371 12495 12496
refl 12427
law 12498
subst 12430 12426 12371 12497 12499
spec 11786 12413 11787
subst 12425 12427 12372 12500 12501
+ 12311 12327
+ 3479 12503
+ 12330 12346
+ 3685 12505
= 12506 5117
= 12505 1
+ 3476 11329
+ 3474 12509
+ 3474 12510
+ 3472 12511
+ 3470 12512
+ 3468 12513
+ 3468 12514
+ 3466 12515
+ 3480 12516
+ 3683 11352
+ 3681 12518
+ 3681 12519
+ 3679 12520
+ 3677 12521
+ 3675 12522
+ 3675 12523
+ 3673 12524
+ 3686 12525
= 12526 1
+ 3480 12515
+ 3466 12528
+ 3686 12524
+ 3673 12530
= 12531 4352
= 12530 1
+ 3480 12514
+ 3468 12534
+ 3686 12523
+ 3675 12536
= 12537 4465
= 12536 1
+ 3480 12513
+ 3468 12540
+ 3686 12522
+ 3675 12542
= 12543 4465
= 12542 1
+ 3480 12512
+ 3470 12546
+ 3686 12521
+ 3677 12548
= 12549 4674
= 12548 1
+ 3480 12511
+ 3472 12552
+ 3686 12520
+ 3679 12554
= 12555 4787
= 12554 1
+ 3480 12510
+ 3474 12558
+ 3686 12519
+ 3681 12560
= 12561 4852
= 12560 1
+ 3480 12509
+ 3474 12564
+ 3686 12518
+ 3681 12566
= 12567 4852
+ 3686 4965
+ 3683 5237
= 12569 12570
spec 5245 3476 5246
spec 12571 11329 12572
refl 12565
law 12574
subst 12568 12564 12407 12573 12575
+ 3686 4852
+ 3681 5237
= 12577 12578
spec 5245 3474 5246
spec 12579 12509 12580
subst 12563 12565 12408 12576 12581
refl 12559
law 12583
subst 12562 12558 12408 12582 12584
spec 12579 12510 12580
subst 12557 12559 12409 12585 12586
refl 12553
law 12588
subst 12556 12552 12409 12587 12589
+ 3686 4787
+ 3679 5237
= 12591 12592
spec 5245 3472 5246
spec 12593 12511 12594
subst 12551 12553 12410 12590 12595
refl 12547
law 12597
subst 12550 12546 12410 12596 12598
+ 3686 4674
+ 3677 5237
= 12600 12601
spec 5245 3470 5246
spec 12602 12512 12603
subst 12545 12547 12411 12599 12604
refl 12541
law 12606
subst 12544 12540 12411 12605 12607
+ 3686 4465
+ 3675 5237
= 12609 12610
spec 5245 3468 5246
spec 12611 12513 12612
subst 12539 12541 12412 12608 12613
refl 12535
law 12615
subst 12538 12534 12412 12614 12616
spec 12611 12514 12612
subst 12533 12535 12413 12617 12618
refl 12529
law 12620
subst 12532 12528 12413 12619 12621
+ 3686 4352
+ 3673 5237
= 12623 12624
spec 5245 3466 5246
spec 12625 12515 12626
subst 12527 12529 12414 12622 12627
+ 12310 12327
+ 3480 12629
+ 12329 12346
+ 3686 12631
= 12632 5237
= 12631 1
+ 3481 3573
+ 3476 12635
+ 3474 12636
+ 3474 12637
+ 3472 12638
+ 3470 12639
+ 3468 12640
+ 3468 12641
+ 3466 12642
+ 3482 12643
+ 3687 3699
+ 3683 12645
+ 3681 12646
+ 3681 12647
+ 3679 12648
+ 3677 12649
+ 3675 12650
+ 3675 12651
+ 3673 12652
+ 3688 12653
= 12654 1
+ 3482 12642
+ 3466 12656
+ 3688 12652
+ 3673 12658
= 12659 4352
= 12658 1
+ 3482 12641
+ 3468 12662
+ 3688 12651
+ 3675 12664
= 12665 4465
= 12664 1
+ 3482 12640
+ 3468 12668
+ 3688 12650
+ 3675 12670
= 12671 4465
= 12670 1
+ 3482 12639
+ 3470 12674
+ 3688 12649
+ 3677 12676
= 12677 4674
= 12676 1
+ 3482 12638
+ 3472 12680
+ 3688 12648
+ 3679 12682
= 12683 4787
= 12682 1
+ 3482 12637
+ 3474 12686
+ 3688 12647
+ 3681 12688
= 12689 4852
= 12688 1
+ 3482 12636
+ 3474 12692
+ 3688 12646
+ 3681 12694
= 12695 4852
= 12694 1
+ 3482 12635
+ 3476 12698
+ 3688 12645
+ 3683 12700
= 12701 4965
spec 12119 3573 12120
refl 12699
law 12704
subst 12702 12698 11329 12703 12705
spec 12145 12635 12146
subst 12697 12699 12509 12706 12707
refl 12693
law 12709
subst 12696 12692 12509 12708 12710
spec 12154 12636 12155
subst 12691 12693 12510 12711 12712
refl 12687
law 12714
subst 12690 12686 12510 12713 12715
spec 12154 12637 12155
subst 12685 12687 12511 12716 12717
refl 12681
law 12719
subst 12684 12680 12511 12718 12720
spec 12168 12638 12169
subst 12679 12681 12512 12721 12722
refl 12675
law 12724
subst 12678 12674 12512 12723 12725
spec 12177 12639 12178
subst 12673 12675 12513 12726 12727
refl 12669
law 12729
subst 12672 12668 12513 12728 12730
spec 12191 12640 12192
subst 12667 12669 12514 12731 12732
refl 12663
law 12734
subst 12666 12662 12514 12733 12735
spec 12191 12641 12192
subst 12661 12663 12515 12736 12737
refl 12657
law 12739
subst 12660 12656 12515 12738 12740
spec 12210 12642 12211
subst 12655 12657 12516 12741 12742
+ 3483 12327
+ 3482 12744
+ 3689 12346
+ 3688 12746
= 12747 5427
= 12746 1
+ 3483 12326
+ 3466 12750
+ 3689 12345
+ 3673 12752
= 12753 4352
= 12752 1
+ 3483 12325
+ 3468 12756
+ 3689 12344
+ 3675 12758
= 12759 4465
= 12758 1
+ 3483 12324
+ 3468 12762
+ 3689 12343
+ 3675 12764
= 12765 4465
= 12764 1
+ 3483 12323
+ 3470 12768
+ 3689 12342
+ 3677 12770
= 12771 4674
= 12770 1
+ 3483 12322
+ 3472 12774
+ 3689 12341
+ 3679 12776
= 12777 4787
= 12776 1
+ 3483 12321
+ 3474 12780
+ 3689 12340
+ 3681 12782
= 12783 4852
= 12782 1
+ 3483 12320
+ 3474 12786
+ 3689 12339
+ 3681 12788
= 12789 4852
= 12788 1
+ 3483 12319
+ 3476 12792
+ 3689 12338
+ 3683 12794
= 12795 4965
= 12794 1
+ 3483 12318
+ 3481 12798
+ 3689 12337
+ 3687 12800
= 12801 5307
= 12800 1
+ 3483 12317
+ 3482 12804
+ 3689 12336
+ 3688 12806
= 12807 5427
+ 3689 5427
+ 3688 5647
= 12809 12810
spec 5655 3482 5656
spec 12811 3570 12812
refl 12805
law 12814
subst 12808 12804 3572 12813 12815
spec 12811 12317 12812
subst 12803 12805 3573 12816 12817
refl 12799
law 12819
subst 12802 12798 3573 12818 12820
+ 3689 5307
+ 3687 5647
= 12822 12823
spec 5655 3481 5656
spec 12824 12318 12825
subst 12797 12799 12635 12821 12826
refl 12793
law 12828
subst 12796 12792 12635 12827 12829
+ 3689 4965
+ 3683 5647
= 12831 12832
spec 5655 3476 5656
spec 12833 12319 12834
subst 12791 12793 12636 12830 12835
refl 12787
law 12837
subst 12790 12786 12636 12836 12838
+ 3689 4852
+ 3681 5647
= 12840 12841
spec 5655 3474 5656
spec 12842 12320 12843
subst 12785 12787 12637 12839 12844
refl 12781
law 12846
subst 12784 12780 12637 12845 12847
spec 12842 12321 12843
subst 12779 12781 12638 12848 12849
refl 12775
law 12851
subst 12778 12774 12638 12850 12852
+ 3689 4787
+ 3679 5647
= 12854 12855
spec 5655 3472 5656
spec 12856 12322 12857
subst 12773 12775 12639 12853 12858
refl 12769
law 12860
subst 12772 12768 12639 12859 12861
+ 3689 4674
+ 3677 5647
= 12863 12864
spec 5655 3470 5656
spec 12865 12323 12866
subst 12767 12769 12640 12862 12867
refl 12763
law 12869
subst 12766 12762 12640 12868 12870
+ 3689 4465
+ 3675 5647
= 12872 12873
spec 5655 3468 5656
spec 12874 12324 12875
subst 12761 12763 12641 12871 12876
refl 12757
law 12878
subst 12760 12756 12641 12877 12879
spec 12874 12325 12875
subst 12755 12757 12642 12880 12881
refl 12751
law 12883
subst 12754 12750 12642 12882 12884
+ 3689 4352
+ 3673 5647
= 12886 12887
spec 5655 3466 5656
spec 12888 12326 12889
subst 12749 12751 12643 12885 12890
refl 12745
law 12892
subst 12748 12744 12643 12891 12893
+ 12329 1
= 12895 12810
spec 6054 3483 6055
spec 12896 12327 12897
subst 12634 12745 12644 12894 12898
subst 12634 12644 12516 12743 12899
refl 12630
law 12901
subst 12633 12629 12516 12900 12902
+ 12330 1
+ 3686 12895
= 12904 12905
spec 6124 12310 6125
spec 12906 12327 12907
subst 12508 12630 12517 12903 12908
subst 12508 12517 12414 12628 12909
refl 12504
law 12911
subst 12507 12503 12414 12910 12912
+ 12331 1
+ 3685 12904
= 12914 12915
spec 6139 12311 6140
spec 12916 12327 12917
subst 12406 12504 12415 12913 12918
subst 12406 12415 12372 12502 12919
refl 12402
law 12921
subst 12405 12401 12372 12920 12922
+ 12332 1
+ 3677 12914
= 12924 12925
spec 6274 12312 6275
spec 12926 12327 12927
subst 12369 12402 12373 12923 12928
subst 12369 12373 12361 12400 12929
refl 12365
law 12931
subst 12368 12364 12361 12930 12932
+ 12333 1
+ 3675 12924
= 12934 12935
spec 6319 12313 6320
spec 12936 12327 12937
subst 12360 12365 12362 12933 12938
subst 12360 12362 11341 12363 12939
refl 12356
law 12941
subst 12359 12355 11341 12940 12942
+ 12334 1
+ 3671 12934
= 12944 12945
spec 6449 12314 6450
spec 12946 12327 12947
subst 12354 12356 11342 12943 12948
refl 12350
law 12950
subst 12353 12349 11342 12949 12951
+ 12335 1
+ 3669 12944
= 12953 12954
spec 6474 12315 6475
spec 12955 12327 12956
subst 12348 12350 11343 12952 12957
* 1095 1104
* 1098 1104
+ 12959 12960
* 1142 7551
* 1182 7551
+ 12962 12963
= 12964 1
+ 12316 12960
+ 12335 12963
= 12967 12953
= 12963 1
+ 3484 3485
+ 3482 12970
+ 3481 12971
+ 3474 12972
+ 3472 12973
+ 3468 12974
+ 3466 12975
+ 3483 3567
+ 3482 12977
+ 3476 12978
+ 3474 12979
+ 3470 12980
+ 3468 12981
+ 12976 12982
+ 3690 3691
+ 3688 12984
+ 3687 12985
+ 3681 12986
+ 3679 12987
+ 3675 12988
+ 3673 12989
+ 3689 3693
+ 3688 12991
+ 3683 12992
+ 3681 12993
+ 3677 12994
+ 3675 12995
+ 12990 12996
= 12997 1
+ 12975 12982
+ 3466 12999
+ 12989 12996
+ 3673 13001
= 13002 4352
= 13001 1
+ 12974 12982
+ 3468 13005
+ 12988 12996
+ 3675 13007
= 13008 4465
= 13007 1
+ 3470 12322
+ 3468 13011
+ 3472 13012
+ 3677 12341
+ 3675 13014
+ 3679 13015
= 13016 1
+ 3472 13011
+ 3468 13018
+ 3679 13014
+ 3675 13020
= 13021 4465
spec 10168 12322 10169
refl 13019
law 13024
subst 13022 13018 12324 13023 13025
spec 10186 13011 10187
subst 13017 13019 12325 13026 13027
+ 12973 12982
+ 3472 13029
+ 12987 12996
+ 3679 13031
= 13032 4787
= 13031 1
+ 3470 12321
+ 3468 13035
+ 3474 13036
+ 3677 12340
+ 3675 13038
+ 3681 13039
= 13040 1
+ 3474 13035
+ 3468 13042
+ 3681 13038
+ 3675 13044
= 13045 4465
spec 10415 12321 10416
refl 13043
law 13048
subst 13046 13042 13011 13047 13049
spec 10434 13035 10435
subst 13041 13043 13012 13050 13051
+ 12972 12982
+ 3474 13053
+ 12986 12996
+ 3681 13055
= 13056 4852
= 13055 1
+ 3476 12318
+ 3474 13059
+ 3470 13060
+ 3468 13061
+ 3481 13062
+ 3683 12337
+ 3681 13064
+ 3677 13065
+ 3675 13066
+ 3687 13067
= 13068 1
+ 3481 13061
+ 3468 13070
+ 3687 13066
+ 3675 13072
= 13073 4465
= 13072 1
+ 3481 13060
+ 3470 13076
+ 3687 13065
+ 3677 13078
= 13079 4674
= 13078 1
+ 3481 13059
+ 3474 13082
+ 3687 13064
+ 3681 13084
= 13085 4852
spec 11941 12318 11942
refl 13083
law 13088
subst 13086 13082 12320 13087 13089
spec 11950 13059 11951
subst 13081 13083 12321 13090 13091
refl 13077
law 13093
subst 13080 13076 12321 13092 13094
spec 11973 13060 11974
subst 13075 13077 13035 13095 13096
refl 13071
law 13098
subst 13074 13070 13035 13097 13099
spec 11987 13061 11988
subst 13069 13071 13036 13100 13101
+ 12971 12982
+ 3481 13103
+ 12985 12996
+ 3687 13105
= 13106 5307
= 13105 1
+ 3476 12317
+ 3474 13109
+ 3470 13110
+ 3468 13111
+ 3482 13112
+ 3683 12336
+ 3681 13114
+ 3677 13115
+ 3675 13116
+ 3688 13117
= 13118 1
+ 3482 13111
+ 3468 13120
+ 3688 13116
+ 3675 13122
= 13123 4465
= 13122 1
+ 3482 13110
+ 3470 13126
+ 3688 13115
+ 3677 13128
= 13129 4674
= 13128 1
+ 3482 13109
+ 3474 13132
+ 3688 13114
+ 3681 13134
= 13135 4852
spec 12145 12317 12146
refl 13133
law 13138
subst 13136 13132 13059 13137 13139
spec 12154 13109 12155
subst 13131 13133 13060 13140 13141
refl 13127
law 13143
subst 13130 13126 13060 13142 13144
spec 12177 13110 12178
subst 13125 13127 13061 13145 13146
refl 13121
law 13148
subst 13124 13120 13061 13147 13149
spec 12191 13111 12192
subst 13119 13121 13062 13150 13151
+ 12970 12982
+ 3482 13153
+ 12984 12996
+ 3688 13155
= 13156 5427
= 13155 1
+ 3483 3568
+ 3482 13159
+ 3476 13160
+ 3474 13161
+ 3470 13162
+ 3468 13163
+ 3484 13164
+ 3689 3694
+ 3688 13166
+ 3683 13167
+ 3681 13168
+ 3677 13169
+ 3675 13170
+ 3690 13171
= 13172 1
+ 3484 13163
+ 3468 13174
+ 3690 13170
+ 3675 13176
= 13177 4465
= 13176 1
+ 3484 13162
+ 3470 13180
+ 3690 13169
+ 3677 13182
= 13183 4674
= 13182 1
+ 3484 13161
+ 3474 13186
+ 3690 13168
+ 3681 13188
= 13189 4852
= 13188 1
+ 3484 13160
+ 3476 13192
+ 3690 13167
+ 3683 13194
= 13195 4965
= 13194 1
+ 3484 13159
+ 3482 13198
+ 3690 13166
+ 3688 13200
= 13201 5427
+ 3690 5647
+ 3689 5767
= 13203 13204
spec 5775 3483 5776
spec 13205 3568 13206
refl 13199
law 13208
subst 13202 13198 3570 13207 13209
+ 3690 5427
+ 3688 5767
= 13211 13212
spec 5775 3482 5776
spec 13213 13159 13214
subst 13197 13199 12317 13210 13215
refl 13193
law 13217
subst 13196 13192 12317 13216 13218
+ 3690 4965
+ 3683 5767
= 13220 13221
spec 5775 3476 5776
spec 13222 13160 13223
subst 13191 13193 13109 13219 13224
refl 13187
law 13226
subst 13190 13186 13109 13225 13227
+ 3690 4852
+ 3681 5767
= 13229 13230
spec 5775 3474 5776
spec 13231 13161 13232
subst 13185 13187 13110 13228 13233
refl 13181
law 13235
subst 13184 13180 13110 13234 13236
+ 3690 4674
+ 3677 5767
= 13238 13239
spec 5775 3470 5776
spec 13240 13162 13241
subst 13179 13181 13111 13237 13242
refl 13175
law 13244
subst 13178 13174 13111 13243 13245
+ 3690 4465
+ 3675 5767
= 13247 13248
spec 5775 3468 5776
spec 13249 13163 13250
subst 13173 13175 13112 13246 13251
+ 3485 12982
+ 3484 13253
+ 3691 12996
+ 3690 13255
= 13256 5767
= 13255 1
+ 3485 12981
+ 3468 13259
+ 3691 12995
+ 3675 13261
= 13262 4465
= 13261 1
+ 3485 12980
+ 3470 13265
+ 3691 12994
+ 3677 13267
= 13268 4674
= 13267 1
+ 3485 12979
+ 3474 13271
+ 3691 12993
+ 3681 13273
= 13274 4852
= 13273 1
+ 3485 12978
+ 3476 13277
+ 3691 12992
+ 3683 13279
= 13280 4965
= 13279 1
+ 3485 12977
+ 3482 13283
+ 3691 12991
+ 3688 13285
= 13286 5427
+ 3691 5647
+ 3689 5837
= 13288 13289
spec 5845 3483 5846
spec 13290 3567 13291
refl 13284
law 13293
subst 13287 13283 13159 13292 13294
+ 3691 5427
+ 3688 5837
= 13296 13297
spec 5845 3482 5846
spec 13298 12977 13299
subst 13282 13284 13160 13295 13300
refl 13278
law 13302
subst 13281 13277 13160 13301 13303
+ 3691 4965
+ 3683 5837
= 13305 13306
spec 5845 3476 5846
spec 13307 12978 13308
subst 13276 13278 13161 13304 13309
refl 13272
law 13311
subst 13275 13271 13161 13310 13312
+ 3691 4852
+ 3681 5837
= 13314 13315
spec 5845 3474 5846
spec 13316 12979 13317
subst 13270 13272 13162 13313 13318
refl 13266
law 13320
subst 13269 13265 13162 13319 13321
+ 3691 4674
+ 3677 5837
= 13323 13324
spec 5845 3470 5846
spec 13325 12980 13326
subst 13264 13266 13163 13322 13327
refl 13260
law 13329
subst 13263 13259 13163 13328 13330
+ 3691 4465
+ 3675 5837
= 13332 13333
spec 5845 3468 5846
spec 13334 12981 13335
subst 13258 13260 13164 13331 13336
refl 13254
law 13338
subst 13257 13253 13164 13337 13339
+ 12984 1
+ 3690 5837
= 13341 13342
spec 6014 3485 6015
spec 13343 12982 13344
subst 13158 13254 13165 13340 13345
subst 13158 13165 13112 13252 13346
refl 13154
law 13348
subst 13157 13153 13112 13347 13349
+ 12985 1
+ 3688 13341
= 13351 13352
spec 6054 12970 6055
spec 13353 12982 13354
subst 13108 13154 13113 13350 13355
subst 13108 13113 13062 13152 13356
refl 13104
law 13358
subst 13107 13103 13062 13357 13359
+ 12986 1
+ 3687 13351
= 13361 13362
spec 6099 12971 6100
spec 13363 12982 13364
subst 13058 13104 13063 13360 13365
subst 13058 13063 13036 13102 13366
refl 13054
law 13368
subst 13057 13053 13036 13367 13369
+ 12987 1
+ 3681 13361
= 13371 13372
spec 6204 12972 6205
spec 13373 12982 13374
subst 13034 13054 13037 13370 13375
subst 13034 13037 13012 13052 13376
refl 13030
law 13378
subst 13033 13029 13012 13377 13379
+ 12988 1
+ 3679 13371
= 13381 13382
spec 6249 12973 6250
spec 13383 12982 13384
subst 13010 13030 13013 13380 13385
subst 13010 13013 12325 13028 13386
refl 13006
law 13388
subst 13009 13005 12325 13387 13389
+ 12989 1
+ 3675 13381
= 13391 13392
spec 6319 12974 6320
spec 13393 12982 13394
subst 13004 13006 12326 13390 13395
refl 13000
law 13397
subst 13003 12999 12326 13396 13398
+ 12990 1
+ 3673 13391
= 13400 13401
spec 6404 12975 6405
spec 13402 12982 13403
subst 12998 13000 12327 13399 13404
* 1096 1104
* 1097 1104
+ 13406 13407
* 1134 7551
* 1143 7551
+ 13409 13410
= 13411 1
+ 12976 13407
+ 12990 13410
= 13414 13400
= 13410 1
* 1097 1087
* 1097 1103
+ 13417 13418
* 1143 1097
* 1143 7550
+ 13420 13421
= 13422 1
+ 3468 13418
+ 3675 13421
= 13425 4465
= 13421 1
* 1097 1089
* 1097 1102
+ 13428 13429
* 1143 1139
* 1143 7549
+ 13431 13432
= 13433 1
+ 3470 13429
+ 3677 13432
= 13436 4674
= 13432 1
* 1097 1091
* 1097 1101
+ 13439 13440
* 1143 1132
* 1143 7548
+ 13442 13443
= 13444 1
+ 3474 13440
+ 3681 13443
= 13447 4852
= 13443 1
* 1097 1093
* 1097 1100
+ 13450 13451
* 1143 1141
* 1143 1947
+ 13453 13454
= 13455 1
+ 3476 13451
+ 3683 13454
= 13458 4965
= 13454 1
* 1097 1094
* 1097 1099
+ 13461 13462
* 1143 1133
* 1143 1183
+ 13464 13465
= 13466 1
+ 3482 13462
+ 3688 13465
= 13469 5427
= 13465 1
* 1097 1095
* 1097 1098
+ 13472 13473
* 1143 1142
* 1143 1182
+ 13475 13476
= 13477 1
+ 3483 13473
+ 3689 13476
= 13480 5647
= 13476 1
* 1097 1096
* 1097 1097
+ 13483 13484
* 1143 1134
* 1143 1143
+ 13486 13487
= 13488 1
+ 3485 13484
+ 3691 13487
= 13491 5837
= 13487 1
* 1092 1097
* 5 13494
* 1140 1143
* 17 13496
= 13497 70
= 13496 1
* 5 3445
* 247 13500
* 17 3653
* 260 13502
= 13503 1
* 1110 3445
* 1118 1
* 17 500
= 13506 13507
spec 1376 247 1377
spec 13508 3445 13509
* 379 3445
* 378 3653
* 1 3653
= 13512 13513
refl 13511
law 13515
subst 13514 379 1110 1814 13516
= 1 13512
* 378 1
* 260 70
= 13519 13520
spec 7336 5 7337
spec 13521 3445 13522
subst 13518 13511 13501 13523 13516
subst 13504 13511 13505 13517 13524
subst 13504 13505 3475 13510 13525
* 305 1097
* 247 13527
* 338 1143
* 260 13529
= 13530 500
= 13529 1
* 305 1092
* 5 13533
* 338 1140
* 17 13535
= 13536 70
= 13535 1
* 1092 305
spec 7332 305 7338
* 1354 305
* 1356 338
= 13542 1360
refl 13541
law 13544
subst 13543 1354 1092 1363 13545
= 1 13542
spec 7349 305 7350
subst 13547 13541 13533 13548 13545
subst 13538 13541 13539 13546 13549
subst 13538 13539 3445 13540 13550
refl 13534
law 13552
subst 13537 13533 3445 13551 13553
* 1367 1092
spec 1372 1092 1378
* 711 1092
* 1381 1140
* 1 1140
= 13558 13559
refl 13557
law 13561
subst 13560 711 1367 1384 13562
= 1 13558
spec 1391 1092 1398
subst 13564 13557 13527 13565 13562
subst 13532 13557 13555 13563 13566
subst 13532 13555 13534 13556 13567
subst 13532 13534 13500 13554 13568
refl 13528
law 13570
subst 13531 13527 13500 13569 13571
spec 7332 1097 7338
subst 13499 13528 13501 13572 13573
subst 13499 13501 3475 13526 13574
refl 13495
law 13576
subst 13498 13494 3475 13575 13577
* 1143 1
* 17 7330
= 13579 13580
spec 1376 1092 1377
spec 13581 1097 13582
subst 13493 13495 3486 13578 13583
refl 13490
law 13585
subst 13492 13484 3486 13584 13586
+ 1 13487
= 13488 13588
= 13486 1
* 1092 1096
* 5 13591
* 1140 1134
* 17 13593
= 13594 70
= 13593 1
* 5 3441
* 247 13597
* 17 3649
* 260 13599
= 13600 1
* 1110 3441
spec 13508 3441 13509
* 379 3441
* 378 3649
* 1 3649
= 13605 13606
refl 13604
law 13608
subst 13607 379 1110 1814 13609
= 1 13605
spec 13521 3441 13522
subst 13611 13604 13598 13612 13609
subst 13601 13604 13602 13610 13613
subst 13601 13602 3473 13603 13614
* 305 1096
* 247 13616
* 338 1134
* 260 13618
= 13619 500
= 13618 1
* 305 1090
* 5 13622
* 338 1131
* 17 13624
= 13625 70
= 13624 1
* 247 307
* 260 2419
= 13629 500
spec 1361 306 1362
refl 13628
law 13632
subst 13630 307 3427 13631 13633
* 1092 306
spec 7332 306 7338
* 1354 306
* 1356 305
= 13638 1460
refl 13637
law 13640
subst 13639 1354 1092 1363 13641
= 1 13638
spec 7349 306 7350
subst 13643 13637 13622 13644 13641
subst 13627 13637 13635 13642 13645
subst 13627 13635 13628 13636 13646
subst 13627 13628 3441 13634 13647
refl 13623
law 13649
subst 13626 13622 3441 13648 13650
* 1367 1090
spec 1372 1090 1378
* 711 1090
* 1381 1131
* 1 1131
= 13655 13656
refl 13654
law 13658
subst 13657 711 1367 1384 13659
= 1 13655
spec 1391 1090 1398
subst 13661 13654 13616 13662 13659
subst 13621 13654 13652 13660 13663
subst 13621 13652 13623 13653 13664
subst 13621 13623 13597 13651 13665
refl 13617
law 13667
subst 13620 13616 13597 13666 13668
spec 7332 1096 7338
subst 13596 13617 13598 13669 13670
subst 13596 13598 3473 13615 13671
refl 13592
law 13673
subst 13595 13591 3473 13672 13674
spec 13581 1096 13582
subst 13590 13592 3485 13675 13676
refl 13485
law 13678
subst 13589 13483 3485 13677 13679
subst 13489 13490 3567 13587 13680
* 1143 1235
+ 13486 13579
= 13682 13683
* 2142 8
* 2142 5
* 2142 1
+ 13686 13687
= 13685 13688
all 13689
spec 74 1097 464
spec 13690 1096 13691
spec 13684 1097 13692
subst 13482 13485 3567 13681 13693
refl 13479
law 13695
subst 13481 13473 3567 13694 13696
+ 1 13476
= 13477 13698
= 13475 1
* 1092 1095
* 5 13701
* 1140 1142
* 17 13703
= 13704 70
= 13703 1
* 5 3433
* 247 13707
* 17 3641
* 260 13709
= 13710 1
* 247 3433
* 5 13712
* 260 3641
* 17 13714
= 13715 70
= 13714 1
* 7279 3432
* 7285 1
* 247 500
= 13719 13720
spec 7375 247 7376
spec 13721 3432 13722
* 248 3432
* 485 3640
* 1 3640
= 13725 13726
refl 13724
law 13728
subst 13727 248 7279 7488 13729
= 1 13725
* 485 1
* 260 996
= 13732 13733
spec 7336 122 7337
spec 13734 3432 13735
subst 13731 13724 13712 13736 13729
subst 13717 13724 13718 13730 13737
subst 13717 13718 3446 13723 13738
refl 13713
law 13740
subst 13716 13712 3446 13739 13741
* 1110 3433
spec 13508 3433 13509
* 379 3433
* 378 3641
* 1 3641
= 13746 13747
refl 13745
law 13749
subst 13748 379 1110 1814 13750
= 1 13746
spec 13521 3433 13522
subst 13752 13745 13708 13753 13750
subst 13711 13745 13743 13751 13754
subst 13711 13743 13713 13744 13755
subst 13711 13713 3469 13742 13756
* 305 1095
* 247 13758
* 338 1142
* 260 13760
= 13761 500
= 13760 1
* 305 1088
* 5 13764
* 338 1138
* 17 13766
= 13767 70
= 13766 1
* 1088 305
spec 7371 305 7377
* 504 305
* 1002 338
= 13773 1360
refl 13772
law 13775
subst 13774 504 1088 1413 13776
= 1 13773
spec 7388 305 7389
subst 13778 13772 13764 13779 13776
subst 13769 13772 13770 13777 13780
subst 13769 13770 3433 13771 13781
refl 13765
law 13783
subst 13768 13764 3433 13782 13784
* 1367 1088
spec 1372 1088 1378
* 711 1088
* 1381 1138
* 1 1138
= 13789 13790
refl 13788
law 13792
subst 13791 711 1367 1384 13793
= 1 13789
spec 1391 1088 1398
subst 13795 13788 13758 13796 13793
subst 13763 13788 13786 13794 13797
subst 13763 13786 13765 13787 13798
subst 13763 13765 13707 13785 13799
refl 13759
law 13801
subst 13762 13758 13707 13800 13802
spec 7332 1095 7338
subst 13706 13759 13708 13803 13804
subst 13706 13708 3469 13757 13805
refl 13702
law 13807
subst 13705 13701 3469 13806 13808
spec 13581 1095 13582
subst 13700 13702 3483 13809 13810
refl 13474
law 13812
subst 13699 13472 3483 13811 13813
subst 13478 13479 12977 13697 13814
* 1143 1233
+ 13475 13579
= 13816 13817
spec 13690 1095 13691
spec 13818 1098 13819
subst 13471 13474 12977 13815 13820
refl 13468
law 13822
subst 13470 13462 12977 13821 13823
+ 1 13465
= 13466 13825
= 13464 1
* 1092 1094
* 5 13828
* 1140 1133
* 17 13830
= 13831 70
= 13830 1
* 5 3428
* 247 13834
* 17 3636
* 260 13836
= 13837 1
* 247 3428
* 5 13839
* 260 3636
* 17 13841
= 13842 70
= 13841 1
* 7279 3427
spec 13721 3427 13722
* 248 3427
* 485 3635
* 1 3635
= 13848 13849
refl 13847
law 13851
subst 13850 248 7279 7488 13852
= 1 13848
spec 13734 3427 13735
subst 13854 13847 13839 13855 13852
subst 13844 13847 13845 13853 13856
subst 13844 13845 3442 13846 13857
refl 13840
law 13859
subst 13843 13839 3442 13858 13860
* 1110 3428
spec 13508 3428 13509
* 379 3428
* 378 3636
* 1 3636
= 13865 13866
refl 13864
law 13868
subst 13867 379 1110 1814 13869
= 1 13865
spec 13521 3428 13522
subst 13871 13864 13835 13872 13869
subst 13838 13864 13862 13870 13873
subst 13838 13862 13840 13863 13874
subst 13838 13840 3467 13861 13875
* 305 1094
* 247 13877
* 338 1133
* 260 13879
= 13880 500
= 13879 1
* 305 1086
* 5 13883
* 338 1092
* 17 13885
= 13886 70
= 13885 1
* 122 307
* 247 2419
= 13890 996
refl 13889
law 13892
subst 13891 307 3427 13631 13893
* 1088 306
spec 7371 306 7377
* 504 306
* 1002 305
= 13898 1460
refl 13897
law 13900
subst 13899 504 1088 1413 13901
= 1 13898
spec 7388 306 7389
subst 13903 13897 13883 13904 13901
subst 13888 13897 13895 13902 13905
subst 13888 13895 13889 13896 13906
subst 13888 13889 3428 13894 13907
refl 13884
law 13909
subst 13887 13883 3428 13908 13910
* 1367 1086
spec 1372 1086 1378
* 711 1086
* 1381 1092
= 13915 1093
refl 13914
law 13917
subst 13916 711 1367 1384 13918
= 1 13915
spec 1391 1086 1398
subst 13920 13914 13877 13921 13918
subst 13882 13914 13912 13919 13922
subst 13882 13912 13884 13913 13923
subst 13882 13884 13834 13911 13924
refl 13878
law 13926
subst 13881 13877 13834 13925 13927
spec 7332 1094 7338
subst 13833 13878 13835 13928 13929
subst 13833 13835 3467 13876 13930
refl 13829
law 13932
subst 13832 13828 3467 13931 13933
spec 13581 1094 13582
subst 13827 13829 3482 13934 13935
refl 13463
law 13937
subst 13826 13461 3482 13936 13938
subst 13467 13468 12978 13824 13939
* 1143 1195
+ 13464 13579
= 13941 13942
spec 13690 1094 13691
spec 13943 1099 13944
subst 13460 13463 12978 13940 13945
refl 13457
law 13947
subst 13459 13451 12978 13946 13948
+ 1 13454
= 13455 13950
= 13453 1
* 5 3456
* 17 3664
= 13954 1
* 64 3455
* 2998 1
* 5 70
= 13957 13958
spec 85 5 1466
spec 13959 3455 13960
* 59 3455
* 69 3663
* 1 3663
= 13963 13964
refl 13962
law 13966
subst 13965 59 64 3003 13967
= 1 13963
spec 1376 1 1377
spec 84 3455 13970
subst 13969 13962 13953 13971 13967
subst 13955 13962 13956 13968 13972
subst 13955 13956 3476 13961 13973
* 1092 1093
* 5 13975
* 1140 1141
* 17 13977
= 13978 70
= 13977 1
* 1 3445
* 247 13981
* 5 3653
* 260 13983
= 13984 1
* 1108 3445
* 1116 1
* 5 500
= 13987 13988
spec 85 247 1466
spec 13989 3445 13990
* 996 3445
* 383 3653
= 13993 13513
refl 13992
law 13995
subst 13994 996 1108 1820 13996
= 1 13993
spec 7336 1 7337
spec 7374 3445 13999
subst 13998 13992 13982 14000 13996
subst 13985 13992 13986 13997 14001
subst 13985 13986 3456 13991 14002
* 305 1093
* 247 14004
* 338 1141
* 260 14006
= 14007 500
= 14006 1
* 1 13533
* 5 13535
= 14011 59
refl 14010
law 14013
subst 14012 13533 3445 13551 14014
* 1460 1092
spec 1465 1092 1467
* 1469 1092
* 1471 1140
= 14019 13559
refl 14018
law 14021
subst 14020 1469 1460 1474 14022
= 1 14019
spec 1481 1092 1482
subst 14024 14018 14004 14025 14022
subst 14009 14018 14016 14023 14026
subst 14009 14016 14010 14017 14027
subst 14009 14010 13981 14015 14028
refl 14005
law 14030
subst 14008 14004 13981 14029 14031
spec 7332 1093 7338
subst 13980 14005 13982 14032 14033
subst 13980 13982 3456 14003 14034
refl 13976
law 14036
subst 13979 13975 3456 14035 14037
spec 13581 1093 13582
subst 13952 13976 13953 14038 14039
subst 13952 13953 3476 13974 14040
refl 13452
law 14042
subst 13951 13450 3476 14041 14043
subst 13456 13457 12979 13949 14044
* 1143 1193
+ 13453 13579
= 14046 14047
spec 13690 1093 13691
spec 14048 1100 14049
subst 13449 13452 12979 14045 14050
refl 13446
law 14052
subst 13448 13440 12979 14051 14053
+ 1 13443
= 13444 14055
= 13442 1
* 5 3453
* 17 3661
= 14059 1
* 64 3452
spec 13959 3452 13960
* 59 3452
* 69 3660
* 1 3660
= 14064 14065
refl 14063
law 14067
subst 14066 59 64 3003 14068
= 1 14064
spec 84 3452 13970
subst 14070 14063 14058 14071 14068
subst 14060 14063 14061 14069 14072
subst 14060 14061 3474 14062 14073
* 1092 1091
* 5 14075
* 1140 1132
* 17 14077
= 14078 70
= 14077 1
* 1 3441
* 247 14081
* 5 3649
* 260 14083
= 14084 1
* 1108 3441
spec 13989 3441 13990
* 996 3441
* 383 3649
= 14089 13606
refl 14088
law 14091
subst 14090 996 1108 1820 14092
= 1 14089
spec 7374 3441 13999
subst 14094 14088 14082 14095 14092
subst 14085 14088 14086 14093 14096
subst 14085 14086 3453 14087 14097
* 305 1091
* 247 14099
* 338 1132
* 260 14101
= 14102 500
= 14101 1
* 1 13622
* 5 13624
= 14106 59
refl 14105
law 14108
subst 14107 13622 3441 13648 14109
* 1460 1090
spec 1465 1090 1467
* 1469 1090
* 1471 1131
= 14114 13656
refl 14113
law 14116
subst 14115 1469 1460 1474 14117
= 1 14114
spec 1481 1090 1482
subst 14119 14113 14099 14120 14117
subst 14104 14113 14111 14118 14121
subst 14104 14111 14105 14112 14122
subst 14104 14105 14081 14110 14123
refl 14100
law 14125
subst 14103 14099 14081 14124 14126
spec 7332 1091 7338
subst 14080 14100 14082 14127 14128
subst 14080 14082 3453 14098 14129
refl 14076
law 14131
subst 14079 14075 3453 14130 14132
spec 13581 1091 13582
subst 14057 14076 14058 14133 14134
subst 14057 14058 3474 14074 14135
refl 13441
law 14137
subst 14056 13439 3474 14136 14138
subst 13445 13446 12980 14054 14139
* 1143 1160
+ 13442 13579
= 14141 14142
spec 13690 1091 13691
spec 14143 1101 14144
subst 13438 13441 12980 14140 14145
refl 13435
law 14147
subst 13437 13429 12980 14146 14148
+ 1 13432
= 13433 14150
= 13431 1
* 5 3447
* 17 3655
= 14154 1
* 64 3446
spec 13959 3446 13960
* 59 3446
* 69 3654
* 1 3654
= 14159 14160
refl 14158
law 14162
subst 14161 59 64 3003 14163
= 1 14159
spec 84 3446 13970
subst 14165 14158 14153 14166 14163
subst 14155 14158 14156 14164 14167
subst 14155 14156 3470 14157 14168
* 1092 1089
* 5 14170
* 1140 1139
* 17 14172
= 14173 70
= 14172 1
* 1 3433
* 247 14176
* 5 3641
* 260 14178
= 14179 1
* 1 13712
* 5 13714
= 14182 59
refl 14181
law 14184
subst 14183 13712 3446 13739 14185
* 1108 3433
spec 13989 3433 13990
* 996 3433
* 383 3641
= 14190 13747
refl 14189
law 14192
subst 14191 996 1108 1820 14193
= 1 14190
spec 7374 3433 13999
subst 14195 14189 14177 14196 14193
subst 14180 14189 14187 14194 14197
subst 14180 14187 14181 14188 14198
subst 14180 14181 3447 14186 14199
* 305 1089
* 247 14201
* 338 1139
* 260 14203
= 14204 500
= 14203 1
* 1 13764
* 5 13766
= 14208 59
refl 14207
law 14210
subst 14209 13764 3433 13782 14211
* 1460 1088
spec 1465 1088 1467
* 1469 1088
* 1471 1138
= 14216 13790
refl 14215
law 14218
subst 14217 1469 1460 1474 14219
= 1 14216
spec 1481 1088 1482
subst 14221 14215 14201 14222 14219
subst 14206 14215 14213 14220 14223
subst 14206 14213 14207 14214 14224
subst 14206 14207 14176 14212 14225
refl 14202
law 14227
subst 14205 14201 14176 14226 14228
spec 7332 1089 7338
subst 14175 14202 14177 14229 14230
subst 14175 14177 3447 14200 14231
refl 14171
law 14233
subst 14174 14170 3447 14232 14234
spec 13581 1089 13582
subst 14152 14171 14153 14235 14236
subst 14152 14153 3470 14169 14237
refl 13430
law 14239
subst 14151 13428 3470 14238 14240
subst 13434 13435 12981 14149 14241
* 1143 1158
+ 13431 13579
= 14243 14244
spec 13690 1089 13691
spec 14245 1102 14246
subst 13427 13430 12981 14242 14247
refl 13424
law 14249
subst 13426 13418 12981 14248 14250
+ 1 13421
= 13422 14252
= 13420 1
* 5 3443
* 17 3651
= 14256 1
* 64 3442
spec 13959 3442 13960
* 59 3442
* 69 3650
* 1 3650
= 14261 14262
refl 14260
law 14264
subst 14263 59 64 3003 14265
= 1 14261
spec 84 3442 13970
subst 14267 14260 14255 14268 14265
subst 14257 14260 14258 14266 14269
subst 14257 14258 3468 14259 14270
* 1092 1087
* 5 14272
* 1140 1097
* 17 14274
= 14275 70
= 14274 1
* 1 3428
* 247 14278
* 5 3636
* 260 14280
= 14281 1
* 1 13839
* 5 13841
= 14284 59
refl 14283
law 14286
subst 14285 13839 3442 13858 14287
* 1108 3428
spec 13989 3428 13990
* 996 3428
* 383 3636
= 14292 13866
refl 14291
law 14294
subst 14293 996 1108 1820 14295
= 1 14292
spec 7374 3428 13999
subst 14297 14291 14279 14298 14295
subst 14282 14291 14289 14296 14299
subst 14282 14289 14283 14290 14300
subst 14282 14283 3443 14288 14301
* 305 1087
* 247 14303
* 338 1097
* 260 14305
= 14306 500
= 14305 1
* 1 13883
* 5 13885
= 14310 59
refl 14309
law 14312
subst 14311 13883 3428 13908 14313
* 1460 1086
spec 1465 1086 1467
* 1469 1086
* 1471 1092
= 14318 1093
refl 14317
law 14320
subst 14319 1469 1460 1474 14321
= 1 14318
spec 1481 1086 1482
subst 14323 14317 14303 14324 14321
subst 14308 14317 14315 14322 14325
subst 14308 14315 14309 14316 14326
subst 14308 14309 14278 14314 14327
refl 14304
law 14329
subst 14307 14303 14278 14328 14330
spec 7332 1087 7338
subst 14277 14304 14279 14331 14332
subst 14277 14279 3443 14302 14333
refl 14273
law 14335
subst 14276 14272 3443 14334 14336
spec 13581 1087 13582
subst 14254 14273 14255 14337 14338
subst 14254 14255 3468 14271 14339
refl 13419
law 14341
subst 14253 13417 3468 14340 14342
subst 13423 13424 12982 14251 14343
* 1143 1153
+ 13420 13579
= 14345 14346
spec 13690 1087 13691
spec 14347 1103 14348
subst 13416 13419 12982 14344 14349
refl 13413
law 14351
subst 13415 13407 12982 14350 14352
+ 1 13410
= 13411 14354
= 13409 1
* 1096 1087
* 1096 1103
+ 14357 14358
* 1134 1097
* 1134 7550
+ 14360 14361
= 14362 1
+ 3466 14358
+ 3673 14361
= 14365 4352
= 14361 1
* 1096 1089
* 1096 1102
+ 14368 14369
* 1134 1139
* 1134 7549
+ 14371 14372
= 14373 1
+ 3468 14369
+ 3675 14372
= 14376 4465
= 14372 1
* 1096 1091
* 1096 1101
+ 14379 14380
* 1134 1132
* 1134 7548
+ 14382 14383
= 14384 1
+ 3472 14380
+ 3679 14383
= 14387 4787
= 14383 1
* 1096 1093
* 1096 1100
+ 14390 14391
* 1134 1141
* 1134 1947
+ 14393 14394
= 14395 1
+ 3474 14391
+ 3681 14394
= 14398 4852
= 14394 1
* 1096 1094
* 1096 1099
+ 14401 14402
* 1134 1133
* 1134 1183
+ 14404 14405
= 14406 1
+ 3481 14402
+ 3687 14405
= 14409 5307
= 14405 1
* 1096 1095
* 1096 1098
+ 14412 14413
* 1134 1142
* 1134 1182
+ 14415 14416
= 14417 1
+ 3482 14413
+ 3688 14416
= 14420 5427
= 14416 1
* 1096 1096
* 1096 1097
+ 14423 14424
* 1134 1134
* 1134 1143
+ 14426 14427
= 14428 1
+ 3484 14424
+ 3690 14427
= 14431 5767
= 14427 1
* 1090 1097
* 5 14434
* 1131 1143
* 17 14436
= 14437 70
= 14436 1
* 306 1097
* 247 14440
* 305 1143
* 260 14442
= 14443 500
= 14442 1
* 306 1092
* 5 14446
* 305 1140
* 17 14448
= 14449 70
= 14448 1
* 1090 305
* 1131 1
* 260 1469
= 14453 14454
spec 7336 306 7337
spec 14455 305 14456
* 507 305
* 1001 338
= 14459 1360
refl 14458
law 14461
subst 14460 507 1090 1579 14462
= 1 14459
* 1001 1
* 305 500
= 14465 14466
spec 1602 247 1603
spec 14467 305 14468
subst 14464 14458 14446 14469 14462
subst 14451 14458 14452 14463 14470
subst 14451 14452 3441 14457 14471
refl 14447
law 14473
subst 14450 14446 3441 14472 14474
* 1583 1092
spec 1588 1092 1589
* 427 1092
* 483 1140
= 14479 13559
refl 14478
law 14481
subst 14480 427 1583 1594 14482
= 1 14479
spec 1601 1092 1604
subst 14484 14478 14440 14485 14482
subst 14445 14478 14476 14483 14486
subst 14445 14476 14447 14477 14487
subst 14445 14447 13597 14475 14488
refl 14441
law 14490
subst 14444 14440 13597 14489 14491
spec 14455 1097 14456
subst 14439 14441 13598 14492 14493
subst 14439 13598 3473 13615 14494
refl 14435
law 14496
subst 14438 14434 3473 14495 14497
* 1134 1
* 17 14453
= 14499 14500
spec 1376 1090 1377
spec 14501 1097 14502
subst 14433 14435 3485 14498 14503
refl 14430
law 14505
subst 14432 14424 3485 14504 14506
+ 1 14427
= 14428 14508
= 14426 1
* 1090 1096
* 5 14511
* 1131 1134
* 17 14513
= 14514 70
= 14513 1
* 5 3437
* 247 14517
* 17 3645
* 260 14519
= 14520 1
* 1110 3437
spec 13508 3437 13509
* 379 3437
* 378 3645
* 1 3645
= 14525 14526
refl 14524
law 14528
subst 14527 379 1110 1814 14529
= 1 14525
spec 13521 3437 13522
subst 14531 14524 14518 14532 14529
subst 14521 14524 14522 14530 14533
subst 14521 14522 3471 14523 14534
* 306 1096
* 247 14536
* 305 1134
* 260 14538
= 14539 500
= 14538 1
* 306 1090
* 5 14542
* 305 1131
* 17 14544
= 14545 70
= 14544 1
* 1090 306
spec 14455 306 14456
* 507 306
* 1001 305
= 14551 1460
refl 14550
law 14553
subst 14552 507 1090 1579 14554
= 1 14551
spec 14467 306 14468
subst 14556 14550 14542 14557 14554
subst 14547 14550 14548 14555 14558
subst 14547 14548 3437 14549 14559
refl 14543
law 14561
subst 14546 14542 3437 14560 14562
* 1583 1090
spec 1588 1090 1589
* 427 1090
* 483 1131
= 14567 13656
refl 14566
law 14569
subst 14568 427 1583 1594 14570
= 1 14567
spec 1601 1090 1604
subst 14572 14566 14536 14573 14570
subst 14541 14566 14564 14571 14574
subst 14541 14564 14543 14565 14575
subst 14541 14543 14517 14563 14576
refl 14537
law 14578
subst 14540 14536 14517 14577 14579
spec 14455 1096 14456
subst 14516 14537 14518 14580 14581
subst 14516 14518 3471 14535 14582
refl 14512
law 14584
subst 14515 14511 3471 14583 14585
spec 14501 1096 14502
subst 14510 14512 3484 14586 14587
refl 14425
law 14589
subst 14509 14423 3484 14588 14590
subst 14429 14430 12970 14507 14591
* 1134 1235
+ 14426 14499
= 14593 14594
* 1238 8
* 1238 5
* 1238 1
+ 14597 14598
= 14596 14599
all 14600
spec 74 1096 464
spec 14601 1096 14602
spec 14595 1097 14603
subst 14422 14425 12970 14592 14604
refl 14419
law 14606
subst 14421 14413 12970 14605 14607
+ 1 14416
= 14417 14609
= 14415 1
* 1090 1095
* 5 14612
* 1131 1142
* 17 14614
= 14615 70
= 14614 1
* 306 1095
* 247 14618
* 305 1142
* 260 14620
= 14621 500
= 14620 1
* 306 1088
* 5 14624
* 305 1138
* 17 14626
= 14627 70
= 14626 1
* 1086 305
* 1092 1
* 247 1469
= 14631 14632
spec 7375 306 7376
spec 14633 305 14634
* 390 305
* 1354 338
= 14637 1360
refl 14636
law 14639
subst 14638 390 1086 1619 14640
= 1 14637
* 1354 1
* 305 996
= 14643 14644
spec 1602 122 1603
spec 14645 305 14646
subst 14642 14636 14624 14647 14640
subst 14629 14636 14630 14641 14648
subst 14629 14630 3428 14635 14649
refl 14625
law 14651
subst 14628 14624 3428 14650 14652
* 1583 1088
spec 1588 1088 1589
* 427 1088
* 483 1138
= 14657 13790
refl 14656
law 14659
subst 14658 427 1583 1594 14660
= 1 14657
spec 1601 1088 1604
subst 14662 14656 14618 14663 14660
subst 14623 14656 14654 14661 14664
subst 14623 14654 14625 14655 14665
subst 14623 14625 13834 14653 14666
refl 14619
law 14668
subst 14622 14618 13834 14667 14669
spec 14455 1095 14456
subst 14617 14619 13835 14670 14671
subst 14617 13835 3467 13876 14672
refl 14613
law 14674
subst 14616 14612 3467 14673 14675
spec 14501 1095 14502
subst 14611 14613 3482 14676 14677
refl 14414
law 14679
subst 14610 14412 3482 14678 14680
subst 14418 14419 12971 14608 14681
* 1134 1233
+ 14415 14499
= 14683 14684
spec 14601 1095 14602
spec 14685 1098 14686
subst 14411 14414 12971 14682 14687
refl 14408
law 14689
subst 14410 14402 12971 14688 14690
+ 1 14405
= 14406 14692
= 14404 1
* 1090 1094
* 5 14695
* 1131 1133
* 17 14697
= 14698 70
= 14697 1
* 5 3423
* 247 14701
* 17 3445
* 260 14703
= 14704 1
* 247 3423
* 5 14706
* 260 3445
* 17 14708
= 14709 70
= 14708 1
* 7279 3422
spec 13721 3422 13722
* 248 3422
* 485 3432
* 1 3432
= 14715 14716
refl 14714
law 14718
subst 14717 248 7279 7488 14719
= 1 14715
spec 13734 3422 13735
subst 14721 14714 14706 14722 14719
subst 14711 14714 14712 14720 14723
subst 14711 14712 3438 14713 14724
refl 14707
law 14726
subst 14710 14706 3438 14725 14727
* 1110 3423
spec 13508 3423 13509
* 379 3423
* 378 3445
= 14732 13981
refl 14731
law 14734
subst 14733 379 1110 1814 14735
= 1 14732
spec 13521 3423 13522
subst 14737 14731 14702 14738 14735
subst 14705 14731 14729 14736 14739
subst 14705 14729 14707 14730 14740
subst 14705 14707 3465 14728 14741
* 306 1094
* 247 14743
* 305 1133
* 260 14745
= 14746 500
= 14745 1
* 306 1086
* 5 14749
* 17 13533
= 14751 70
= 13533 1
* 1086 306
spec 14633 306 14634
* 390 306
= 13541 1460
refl 14756
law 14758
subst 14757 390 1086 1619 14759
= 1 13541
spec 14645 306 14646
subst 14761 14756 14749 14762 14759
subst 14753 14756 14754 14760 14763
subst 14753 14754 3423 14755 14764
refl 14750
law 14766
subst 14752 14749 3423 14765 14767
* 1583 1086
spec 1588 1086 1589
* 427 1086
* 483 1092
= 14772 1093
refl 14771
law 14774
subst 14773 427 1583 1594 14775
= 1 14772
spec 1601 1086 1604
subst 14777 14771 14743 14778 14775
subst 14748 14771 14769 14776 14779
subst 14748 14769 14750 14770 14780
subst 14748 14750 14701 14768 14781
refl 14744
law 14783
subst 14747 14743 14701 14782 14784
spec 14455 1094 14456
subst 14700 14744 14702 14785 14786
subst 14700 14702 3465 14742 14787
refl 14696
law 14789
subst 14699 14695 3465 14788 14790
spec 14501 1094 14502
subst 14694 14696 3481 14791 14792
refl 14403
law 14794
subst 14693 14401 3481 14793 14795
subst 14407 14408 12972 14691 14796
* 1134 1195
+ 14404 14499
= 14798 14799
spec 14601 1094 14602
spec 14800 1099 14801
subst 14400 14403 12972 14797 14802
refl 14397
law 14804
subst 14399 14391 12972 14803 14805
+ 1 14394
= 14395 14807
= 14393 1
* 1090 1093
* 5 14810
* 1131 1141
* 17 14812
= 14813 70
= 14812 1
* 306 1093
* 247 14816
* 305 1141
* 260 14818
= 14819 500
= 14818 1
* 1 14446
* 5 14448
= 14823 59
refl 14822
law 14825
subst 14824 14446 3441 14472 14826
* 854 1092
spec 1667 1092 1668
* 566 1092
* 711 1140
= 14831 13559
refl 14830
law 14833
subst 14832 566 854 1673 14834
= 1 14831
spec 1680 1092 1681
subst 14836 14830 14816 14837 14834
subst 14821 14830 14828 14835 14838
subst 14821 14828 14822 14829 14839
subst 14821 14822 14081 14827 14840
refl 14817
law 14842
subst 14820 14816 14081 14841 14843
spec 14455 1093 14456
subst 14815 14817 14082 14844 14845
subst 14815 14082 3453 14098 14846
refl 14811
law 14848
subst 14814 14810 3453 14847 14849
spec 14501 1093 14502
subst 14809 14811 14058 14850 14851
subst 14809 14058 3474 14074 14852
refl 14392
law 14854
subst 14808 14390 3474 14853 14855
subst 14396 14397 12973 14806 14856
* 1134 1193
+ 14393 14499
= 14858 14859
spec 14601 1093 14602
spec 14860 1100 14861
subst 14389 14392 12973 14857 14862
refl 14386
law 14864
subst 14388 14380 12973 14863 14865
+ 1 14383
= 14384 14867
= 14382 1
* 5 3450
* 17 3658
= 14871 1
* 64 3449
spec 13959 3449 13960
* 59 3449
* 69 3657
* 1 3657
= 14876 14877
refl 14875
law 14879
subst 14878 59 64 3003 14880
= 1 14876
spec 84 3449 13970
subst 14882 14875 14870 14883 14880
subst 14872 14875 14873 14881 14884
subst 14872 14873 3472 14874 14885
* 1090 1091
* 5 14887
* 1131 1132
* 17 14889
= 14890 70
= 14889 1
* 1 3437
* 247 14893
* 5 3645
* 260 14895
= 14896 1
* 1108 3437
spec 13989 3437 13990
* 996 3437
* 383 3645
= 14901 14526
refl 14900
law 14903
subst 14902 996 1108 1820 14904
= 1 14901
spec 7374 3437 13999
subst 14906 14900 14894 14907 14904
subst 14897 14900 14898 14905 14908
subst 14897 14898 3450 14899 14909
* 306 1091
* 247 14911
* 305 1132
* 260 14913
= 14914 500
= 14913 1
* 1 14542
* 5 14544
= 14918 59
refl 14917
law 14920
subst 14919 14542 3437 14560 14921
* 854 1090
spec 1667 1090 1668
* 566 1090
* 711 1131
= 14926 13656
refl 14925
law 14928
subst 14927 566 854 1673 14929
= 1 14926
spec 1680 1090 1681
subst 14931 14925 14911 14932 14929
subst 14916 14925 14923 14930 14933
subst 14916 14923 14917 14924 14934
subst 14916 14917 14893 14922 14935
refl 14912
law 14937
subst 14915 14911 14893 14936 14938
spec 14455 1091 14456
subst 14892 14912 14894 14939 14940
subst 14892 14894 3450 14910 14941
refl 14888
law 14943
subst 14891 14887 3450 14942 14944
spec 14501 1091 14502
subst 14869 14888 14870 14945 14946
subst 14869 14870 3472 14886 14947
refl 14381
law 14949
subst 14868 14379 3472 14948 14950
subst 14385 14386 12974 14866 14951
* 1134 1160
+ 14382 14499
= 14953 14954
spec 14601 1091 14602
spec 14955 1101 14956
subst 14378 14381 12974 14952 14957
refl 14375
law 14959
subst 14377 14369 12974 14958 14960
+ 1 14372
= 14373 14962
= 14371 1
* 1090 1089
* 5 14965
* 1131 1139
* 17 14967
= 14968 70
= 14967 1
* 306 1089
* 247 14971
* 305 1139
* 260 14973
= 14974 500
= 14973 1
* 1 14624
* 5 14626
= 14978 59
refl 14977
law 14980
subst 14979 14624 3428 14650 14981
* 854 1088
spec 1667 1088 1668
* 566 1088
* 711 1138
= 14986 13790
refl 14985
law 14988
subst 14987 566 854 1673 14989
= 1 14986
spec 1680 1088 1681
subst 14991 14985 14971 14992 14989
subst 14976 14985 14983 14990 14993
subst 14976 14983 14977 14984 14994
subst 14976 14977 14278 14982 14995
refl 14972
law 14997
subst 14975 14971 14278 14996 14998
spec 14455 1089 14456
subst 14970 14972 14279 14999 15000
subst 14970 14279 3443 14302 15001
refl 14966
law 15003
subst 14969 14965 3443 15002 15004
spec 14501 1089 14502
subst 14964 14966 14255 15005 15006
subst 14964 14255 3468 14271 15007
refl 14370
law 15009
subst 14963 14368 3468 15008 15010
subst 14374 14375 12975 14961 15011
* 1134 1158
+ 14371 14499
= 15013 15014
spec 14601 1089 14602
spec 15015 1102 15016
subst 14367 14370 12975 15012 15017
refl 14364
law 15019
subst 14366 14358 12975 15018 15020
+ 1 14361
= 14362 15022
= 14360 1
* 5 3439
* 17 3647
= 15026 1
* 64 3438
spec 13959 3438 13960
* 59 3438
* 69 3646
* 1 3646
= 15031 15032
refl 15030
law 15034
subst 15033 59 64 3003 15035
= 1 15031
spec 84 3438 13970
subst 15037 15030 15025 15038 15035
subst 15027 15030 15028 15036 15039
subst 15027 15028 3466 15029 15040
* 1090 1087
* 5 15042
* 1131 1097
* 17 15044
= 15045 70
= 15044 1
* 1 3423
* 247 15048
* 260 13500
= 15050 1
* 1 14706
* 5 14708
= 15053 59
refl 15052
law 15055
subst 15054 14706 3438 14725 15056
* 1108 3423
spec 13989 3423 13990
* 996 3423
* 383 3445
= 15061 13981
refl 15060
law 15063
subst 15062 996 1108 1820 15064
= 1 15061
spec 7374 3423 13999
subst 15066 15060 15049 15067 15064
subst 15051 15060 15058 15065 15068
subst 15051 15058 15052 15059 15069
subst 15051 15052 3439 15057 15070
* 306 1087
* 247 15072
* 260 13527
= 15074 500
= 13527 1
* 1 14749
= 13534 59
refl 15077
law 15079
subst 15078 14749 3423 14765 15080
* 854 1086
spec 1667 1086 1668
* 566 1086
= 13557 1093
refl 15084
law 15086
subst 15085 566 854 1673 15087
= 1 13557
spec 1680 1086 1681
subst 15089 15084 15072 15090 15087
subst 15076 15084 15082 15088 15091
subst 15076 15082 15077 15083 15092
subst 15076 15077 15048 15081 15093
refl 15073
law 15095
subst 15075 15072 15048 15094 15096
spec 14455 1087 14456
subst 15047 15073 15049 15097 15098
subst 15047 15049 3439 15071 15099
refl 15043
law 15101
subst 15046 15042 3439 15100 15102
spec 14501 1087 14502
subst 15024 15043 15025 15103 15104
subst 15024 15025 3466 15041 15105
refl 14359
law 15107
subst 15023 14357 3466 15106 15108
subst 14363 14364 12976 15021 15109
* 1134 1153
+ 14360 14499
= 15111 15112
spec 14601 1087 14602
spec 15113 1103 15114
subst 14356 14359 12976 15110 15115
refl 13408
law 15117
subst 14355 13406 12976 15116 15118
subst 13412 13413 12983 14353 15119
* 1182 1
+ 14499 13579
= 15121 15122
+ 1238 5
* 15124 1
+ 14598 59
= 15125 15126
all 15127
spec 80 1096 464
spec 15128 1097 15129
spec 15123 1104 15130
subst 12969 13408 12983 15120 15131
subst 12969 12983 12327 13405 15132
refl 12966
law 15134
subst 12968 12960 12327 15133 15135
+ 1 12963
= 12964 15137
= 12962 1
* 1095 1087
* 1095 1103
+ 15140 15141
* 1142 1097
* 1142 7550
+ 15143 15144
= 15145 1
+ 3462 15141
+ 3669 15144
= 15148 4174
= 15144 1
* 1095 1089
* 1095 1102
+ 15151 15152
* 1142 1139
* 1142 7549
+ 15154 15155
= 15156 1
+ 3464 15152
+ 3671 15155
= 15159 4287
= 15155 1
* 1095 1091
* 1095 1101
+ 15162 15163
* 1142 1132
* 1142 7548
+ 15165 15166
= 15167 1
+ 3468 15163
+ 3675 15166
= 15170 4465
= 15166 1
* 1095 1093
* 1095 1100
+ 15173 15174
* 1142 1141
* 1142 1947
+ 15176 15177
= 15178 1
+ 3470 15174
+ 3677 15177
= 15181 4674
= 15177 1
* 1095 1094
* 1095 1099
+ 15184 15185
* 1142 1133
* 1142 1183
+ 15187 15188
= 15189 1
+ 3479 15185
+ 3685 15188
= 15192 5117
= 15188 1
* 1095 1095
* 1095 1098
+ 15195 15196
* 1142 1142
* 1142 1182
+ 15198 15199
= 15200 1
+ 3480 15196
+ 3686 15199
= 15203 5237
= 15199 1
* 1095 1096
* 1095 1097
+ 15206 15207
* 1142 1134
* 1142 1143
+ 15209 15210
= 15211 1
+ 3482 15207
+ 3688 15210
= 15214 5427
= 15210 1
* 1088 1097
* 5 15217
* 1138 1143
* 17 15219
= 15220 70
= 15219 1
* 122 13500
* 247 13502
= 15224 1
* 1109 3445
* 1117 1
* 17 996
= 15227 15228
spec 1376 122 1377
spec 15229 3445 15230
* 995 3445
* 382 3653
= 15233 13513
refl 15232
law 15235
subst 15234 995 1109 1850 15236
= 1 15233
* 382 1
* 247 70
= 15239 15240
spec 7375 5 7376
spec 15241 3445 15242
subst 15238 15232 15223 15243 15236
subst 15225 15232 15226 15237 15244
subst 15225 15226 3469 15231 15245
* 122 13527
* 247 13529
= 15248 996
refl 15247
law 15250
subst 15249 13527 13500 13569 15251
spec 7371 1097 7377
subst 15222 15247 15223 15252 15253
subst 15222 15223 3469 15246 15254
refl 15218
law 15256
subst 15221 15217 3469 15255 15257
* 1142 1
* 17 7369
= 15259 15260
spec 1376 1088 1377
spec 15261 1097 15262
subst 15216 15218 3483 15258 15263
refl 15213
law 15265
subst 15215 15207 3483 15264 15266
+ 1 15210
= 15211 15268
= 15209 1
* 1088 1096
* 5 15271
* 1138 1134
* 17 15273
= 15274 70
= 15273 1
* 122 13597
* 247 13599
= 15278 1
* 1109 3441
spec 15229 3441 15230
* 995 3441
* 382 3649
= 15283 13606
refl 15282
law 15285
subst 15284 995 1109 1850 15286
= 1 15283
spec 15241 3441 15242
subst 15288 15282 15277 15289 15286
subst 15279 15282 15280 15287 15290
subst 15279 15280 3467 15281 15291
* 122 13616
* 247 13618
= 15294 996
refl 15293
law 15296
subst 15295 13616 13597 13666 15297
spec 7371 1096 7377
subst 15276 15293 15277 15298 15299
subst 15276 15277 3467 15292 15300
refl 15272
law 15302
subst 15275 15271 3467 15301 15303
spec 15261 1096 15262
subst 15270 15272 3482 15304 15305
refl 15208
law 15307
subst 15269 15206 3482 15306 15308
subst 15212 15213 12310 15267 15309
* 1142 1235
+ 15209 15259
= 15311 15312
* 2009 8
* 2009 5
* 2009 1
+ 15315 15316
= 15314 15317
all 15318
spec 74 1095 464
spec 15319 1096 15320
spec 15313 1097 15321
subst 15205 15208 12310 15310 15322
refl 15202
law 15324
subst 15204 15196 12310 15323 15325
+ 1 15199
= 15200 15327
= 15198 1
* 1088 1095
* 5 15330
* 1138 1142
* 17 15332
= 15333 70
= 15332 1
* 122 13707
* 247 13709
= 15337 1
* 1109 3433
spec 15229 3433 15230
* 995 3433
* 382 3641
= 15342 13747
refl 15341
law 15344
subst 15343 995 1109 1850 15345
= 1 15342
spec 15241 3433 15242
subst 15347 15341 15336 15348 15345
subst 15338 15341 15339 15346 15349
subst 15338 15339 3463 15340 15350
* 122 13758
* 247 13760
= 15353 996
refl 15352
law 15355
subst 15354 13758 13707 13800 15356
spec 7371 1095 7377
subst 15335 15352 15336 15357 15358
subst 15335 15336 3463 15351 15359
refl 15331
law 15361
subst 15334 15330 3463 15360 15362
spec 15261 1095 15262
subst 15329 15331 3480 15363 15364
refl 15197
law 15366
subst 15328 15195 3480 15365 15367
subst 15201 15202 12311 15326 15368
* 1142 1233
+ 15198 15259
= 15370 15371
spec 15319 1095 15320
spec 15372 1098 15373
subst 15194 15197 12311 15369 15374
refl 15191
law 15376
subst 15193 15185 12311 15375 15377
+ 1 15188
= 15189 15379
= 15187 1
* 1088 1094
* 5 15382
* 1138 1133
* 17 15384
= 15385 70
= 15384 1
* 122 13834
* 247 13836
= 15389 1
* 1109 3428
spec 15229 3428 15230
* 995 3428
* 382 3636
= 15394 13866
refl 15393
law 15396
subst 15395 995 1109 1850 15397
= 1 15394
spec 15241 3428 15242
subst 15399 15393 15388 15400 15397
subst 15390 15393 15391 15398 15401
subst 15390 15391 3461 15392 15402
* 122 13877
* 247 13879
= 15405 996
refl 15404
law 15407
subst 15406 13877 13834 13925 15408
spec 7371 1094 7377
subst 15387 15404 15388 15409 15410
subst 15387 15388 3461 15403 15411
refl 15383
law 15413
subst 15386 15382 3461 15412 15414
spec 15261 1094 15262
subst 15381 15383 3479 15415 15416
refl 15186
law 15418
subst 15380 15184 3479 15417 15419
subst 15190 15191 12312 15378 15420
* 1142 1195
+ 15187 15259
= 15422 15423
spec 15319 1094 15320
spec 15424 1099 15425
subst 15183 15186 12312 15421 15426
refl 15180
law 15428
subst 15182 15174 12312 15427 15429
+ 1 15177
= 15178 15431
= 15176 1
* 1088 1093
* 5 15434
* 1138 1141
* 17 15436
= 15437 70
= 15436 1
* 122 13981
* 247 13983
= 15441 1
* 548 3445
* 1110 1
* 5 996
= 15444 15445
spec 85 122 1466
spec 15446 3445 15447
* 900 3445
* 379 3653
= 15450 13513
refl 15449
law 15452
subst 15451 900 548 1856 15453
= 1 15450
* 379 1
* 247 59
= 15456 15457
spec 7375 1 7376
spec 15458 3445 15459
subst 15455 15449 15440 15460 15453
subst 15442 15449 15443 15454 15461
subst 15442 15443 3447 15448 15462
* 122 14004
* 247 14006
= 15465 996
refl 15464
law 15467
subst 15466 14004 13981 14029 15468
spec 7371 1093 7377
subst 15439 15464 15440 15469 15470
subst 15439 15440 3447 15463 15471
refl 15435
law 15473
subst 15438 15434 3447 15472 15474
spec 15261 1093 15262
subst 15433 15435 14153 15475 15476
subst 15433 14153 3470 14169 15477
refl 15175
law 15479
subst 15432 15173 3470 15478 15480
subst 15179 15180 12313 15430 15481
* 1142 1193
+ 15176 15259
= 15483 15484
spec 15319 1093 15320
spec 15485 1100 15486
subst 15172 15175 12313 15482 15487
refl 15169
law 15489
subst 15171 15163 12313 15488 15490
+ 1 15166
= 15167 15492
= 15165 1
* 1088 1091
* 5 15495
* 1138 1132
* 17 15497
= 15498 70
= 15497 1
* 122 14081
* 247 14083
= 15502 1
* 548 3441
spec 15446 3441 15447
* 900 3441
* 379 3649
= 15507 13606
refl 15506
law 15509
subst 15508 900 548 1856 15510
= 1 15507
spec 15458 3441 15459
subst 15512 15506 15501 15513 15510
subst 15503 15506 15504 15511 15514
subst 15503 15504 3443 15505 15515
* 122 14099
* 247 14101
= 15518 996
refl 15517
law 15520
subst 15519 14099 14081 14124 15521
spec 7371 1091 7377
subst 15500 15517 15501 15522 15523
subst 15500 15501 3443 15516 15524
refl 15496
law 15526
subst 15499 15495 3443 15525 15527
spec 15261 1091 15262
subst 15494 15496 14255 15528 15529
subst 15494 14255 3468 14271 15530
refl 15164
law 15532
subst 15493 15162 3468 15531 15533
subst 15168 15169 12314 15491 15534
* 1142 1160
+ 15165 15259
= 15536 15537
spec 15319 1091 15320
spec 15538 1101 15539
subst 15161 15164 12314 15535 15540
refl 15158
law 15542
subst 15160 15152 12314 15541 15543
+ 1 15155
= 15156 15545
= 15154 1
* 5 3435
* 17 3643
= 15549 1
* 64 3434
spec 13959 3434 13960
* 59 3434
* 69 3642
* 1 3642
= 15554 15555
refl 15553
law 15557
subst 15556 59 64 3003 15558
= 1 15554
spec 84 3434 13970
subst 15560 15553 15548 15561 15558
subst 15550 15553 15551 15559 15562
subst 15550 15551 3464 15552 15563
* 1088 1089
* 5 15565
* 1138 1139
* 17 15567
= 15568 70
= 15567 1
* 122 14176
* 247 14178
= 15572 1
* 548 3433
spec 15446 3433 15447
* 900 3433
* 379 3641
= 15577 13747
refl 15576
law 15579
subst 15578 900 548 1856 15580
= 1 15577
spec 15458 3433 15459
subst 15582 15576 15571 15583 15580
subst 15573 15576 15574 15581 15584
subst 15573 15574 3435 15575 15585
* 122 14201
* 247 14203
= 15588 996
refl 15587
law 15590
subst 15589 14201 14176 14226 15591
spec 7371 1089 7377
subst 15570 15587 15571 15592 15593
subst 15570 15571 3435 15586 15594
refl 15566
law 15596
subst 15569 15565 3435 15595 15597
spec 15261 1089 15262
subst 15547 15566 15548 15598 15599
subst 15547 15548 3464 15564 15600
refl 15153
law 15602
subst 15546 15151 3464 15601 15603
subst 15157 15158 12315 15544 15604
* 1142 1158
+ 15154 15259
= 15606 15607
spec 15319 1089 15320
spec 15608 1102 15609
subst 15150 15153 12315 15605 15610
refl 15147
law 15612
subst 15149 15141 12315 15611 15613
+ 1 15144
= 15145 15615
= 15143 1
* 5 3430
* 17 3638
= 15619 1
* 64 3429
spec 13959 3429 13960
* 59 3429
* 69 3637
* 1 3637
= 15624 15625
refl 15623
law 15627
subst 15626 59 64 3003 15628
= 1 15624
spec 84 3429 13970
subst 15630 15623 15618 15631 15628
subst 15620 15623 15621 15629 15632
subst 15620 15621 3462 15622 15633
* 1088 1087
* 5 15635
* 1138 1097
* 17 15637
= 15638 70
= 15637 1
* 122 14278
* 247 14280
= 15642 1
* 548 3428
spec 15446 3428 15447
* 900 3428
* 379 3636
= 15647 13866
refl 15646
law 15649
subst 15648 900 548 1856 15650
= 1 15647
spec 15458 3428 15459
subst 15652 15646 15641 15653 15650
subst 15643 15646 15644 15651 15654
subst 15643 15644 3430 15645 15655
* 122 14303
* 247 14305
= 15658 996
refl 15657
law 15660
subst 15659 14303 14278 14328 15661
spec 7371 1087 7377
subst 15640 15657 15641 15662 15663
subst 15640 15641 3430 15656 15664
refl 15636
law 15666
subst 15639 15635 3430 15665 15667
spec 15261 1087 15262
subst 15617 15636 15618 15668 15669
subst 15617 15618 3462 15634 15670
refl 15142
law 15672
subst 15616 15140 3462 15671 15673
subst 15146 15147 12316 15614 15674
* 1142 1153
+ 15143 15259
= 15676 15677
spec 15319 1087 15320
spec 15678 1103 15679
subst 15139 15142 12316 15675 15680
refl 12961
law 15682
subst 15138 12959 12316 15681 15683
subst 12965 12966 12328 15136 15684
* 1183 1
+ 15259 15121
= 15686 15687
* 2076 1
+ 15316 59
= 15689 15690
all 15691
spec 80 1095 464
spec 15692 1098 15693
spec 15688 1104 15694
subst 12309 12961 12328 15685 15695
subst 12309 12328 11343 12958 15696
refl 12306
law 15698
subst 12308 12300 11343 15697 15699
+ 1 12303
= 12304 15701
= 12302 1
* 1094 1087
* 1094 1103
+ 15704 15705
* 1133 1097
* 1133 7550
+ 15707 15708
= 15709 1
+ 3460 15705
+ 3667 15708
= 15712 4109
= 15708 1
* 1094 1089
* 1094 1102
+ 15715 15716
* 1133 1139
* 1133 7549
+ 15718 15719
= 15720 1
+ 3462 15716
+ 3669 15719
= 15723 4174
= 15719 1
* 1094 1091
* 1094 1101
+ 15726 15727
* 1133 1132
* 1133 7548
+ 15729 15730
= 15731 1
+ 3466 15727
+ 3673 15730
= 15734 4352
= 15730 1
* 1094 1093
* 1094 1100
+ 15737 15738
* 1133 1141
* 1133 1947
+ 15740 15741
= 15742 1
+ 3468 15738
+ 3675 15741
= 15745 4465
= 15741 1
* 1094 1094
* 1094 1099
+ 15748 15749
* 1133 1133
* 1133 1183
+ 15751 15752
= 15753 1
+ 3478 15749
+ 3684 15752
= 15756 5047
= 15752 1
* 1094 1095
* 1094 1098
+ 15759 15760
* 1133 1142
* 1133 1182
+ 15762 15763
= 15764 1
+ 3479 15760
+ 3685 15763
= 15767 5117
= 15763 1
* 1094 1096
* 1094 1097
+ 15770 15771
* 1133 1134
* 1133 1143
+ 15773 15774
= 15775 1
+ 3481 15771
+ 3687 15774
= 15778 5307
= 15774 1
* 1086 1097
* 5 15781
* 1092 1143
* 17 15783
= 15784 70
= 15783 1
* 122 14440
* 247 14442
= 15788 996
refl 15787
law 15790
subst 15789 14440 13597 14489 15791
spec 14633 1097 14634
subst 15786 15787 15277 15792 15793
subst 15786 15277 3467 15292 15794
refl 15782
law 15796
subst 15785 15781 3467 15795 15797
* 1133 1
* 17 14631
= 15799 15800
spec 1376 1086 1377
spec 15801 1097 15802
subst 15780 15782 3482 15798 15803
refl 15777
law 15805
subst 15779 15771 3482 15804 15806
+ 1 15774
= 15775 15808
= 15773 1
* 1086 1096
* 5 15811
* 1092 1134
* 17 15813
= 15814 70
= 15813 1
* 122 14517
* 247 14519
= 15818 1
* 1109 3437
spec 15229 3437 15230
* 995 3437
* 382 3645
= 15823 14526
refl 15822
law 15825
subst 15824 995 1109 1850 15826
= 1 15823
spec 15241 3437 15242
subst 15828 15822 15817 15829 15826
subst 15819 15822 15820 15827 15830
subst 15819 15820 3465 15821 15831
* 122 14536
* 247 14538
= 15834 996
refl 15833
law 15836
subst 15835 14536 14517 14577 15837
spec 14633 1096 14634
subst 15816 15833 15817 15838 15839
subst 15816 15817 3465 15832 15840
refl 15812
law 15842
subst 15815 15811 3465 15841 15843
spec 15801 1096 15802
subst 15810 15812 3481 15844 15845
refl 15772
law 15847
subst 15809 15770 3481 15846 15848
subst 15776 15777 11322 15807 15849
* 1133 1235
+ 15773 15799
= 15851 15852
* 1198 8
* 1198 5
* 1198 1
+ 15855 15856
= 15854 15857
all 15858
spec 74 1094 464
spec 15859 1096 15860
spec 15853 1097 15861
subst 15769 15772 11322 15850 15862
refl 15766
law 15864
subst 15768 15760 11322 15863 15865
+ 1 15763
= 15764 15867
= 15762 1
* 1086 1095
* 5 15870
* 1092 1142
* 17 15872
= 15873 70
= 15872 1
* 122 14618
* 247 14620
= 15877 996
refl 15876
law 15879
subst 15878 14618 13834 14667 15880
spec 14633 1095 14634
subst 15875 15876 15388 15881 15882
subst 15875 15388 3461 15403 15883
refl 15871
law 15885
subst 15874 15870 3461 15884 15886
spec 15801 1095 15802
subst 15869 15871 3479 15887 15888
refl 15761
law 15890
subst 15868 15759 3479 15889 15891
subst 15765 15766 11323 15866 15892
* 1133 1233
+ 15762 15799
= 15894 15895
spec 15859 1095 15860
spec 15896 1098 15897
subst 15758 15761 11323 15893 15898
refl 15755
law 15900
subst 15757 15749 11323 15899 15901
+ 1 15752
= 15753 15903
= 15751 1
* 1086 1094
* 5 15906
* 1092 1133
* 17 15908
= 15909 70
= 15908 1
* 122 14701
* 247 14703
= 15913 1
* 1109 3423
spec 15229 3423 15230
* 995 3423
* 382 3445
= 15918 13981
refl 15917
law 15920
subst 15919 995 1109 1850 15921
= 1 15918
spec 15241 3423 15242
subst 15923 15917 15912 15924 15921
subst 15914 15917 15915 15922 15925
subst 15914 15915 3459 15916 15926
* 122 14743
* 247 14745
= 15929 996
refl 15928
law 15931
subst 15930 14743 14701 14782 15932
spec 14633 1094 14634
subst 15911 15928 15912 15933 15934
subst 15911 15912 3459 15927 15935
refl 15907
law 15937
subst 15910 15906 3459 15936 15938
spec 15801 1094 15802
subst 15905 15907 3478 15939 15940
refl 15750
law 15942
subst 15904 15748 3478 15941 15943
subst 15754 15755 11324 15902 15944
* 1133 1195
+ 15751 15799
= 15946 15947
spec 15859 1094 15860
spec 15948 1099 15949
subst 15747 15750 11324 15945 15950
refl 15744
law 15952
subst 15746 15738 11324 15951 15953
+ 1 15741
= 15742 15955
= 15740 1
* 1086 1093
* 5 15958
* 1092 1141
* 17 15960
= 15961 70
= 15960 1
* 122 14816
* 247 14818
= 15965 996
refl 15964
law 15967
subst 15966 14816 14081 14841 15968
spec 14633 1093 14634
subst 15963 15964 15501 15969 15970
subst 15963 15501 3443 15516 15971
refl 15959
law 15973
subst 15962 15958 3443 15972 15974
spec 15801 1093 15802
subst 15957 15959 14255 15975 15976
subst 15957 14255 3468 14271 15977
refl 15739
law 15979
subst 15956 15737 3468 15978 15980
subst 15743 15744 11325 15954 15981
* 1133 1193
+ 15740 15799
= 15983 15984
spec 15859 1093 15860
spec 15985 1100 15986
subst 15736 15739 11325 15982 15987
refl 15733
law 15989
subst 15735 15727 11325 15988 15990
+ 1 15730
= 15731 15992
= 15729 1
* 1086 1091
* 5 15995
* 1092 1132
* 17 15997
= 15998 70
= 15997 1
* 122 14893
* 247 14895
= 16002 1
* 548 3437
spec 15446 3437 15447
* 900 3437
* 379 3645
= 16007 14526
refl 16006
law 16009
subst 16008 900 548 1856 16010
= 1 16007
spec 15458 3437 15459
subst 16012 16006 16001 16013 16010
subst 16003 16006 16004 16011 16014
subst 16003 16004 3439 16005 16015
* 122 14911
* 247 14913
= 16018 996
refl 16017
law 16020
subst 16019 14911 14893 14936 16021
spec 14633 1091 14634
subst 16000 16017 16001 16022 16023
subst 16000 16001 3439 16016 16024
refl 15996
law 16026
subst 15999 15995 3439 16025 16027
spec 15801 1091 15802
subst 15994 15996 15025 16028 16029
subst 15994 15025 3466 15041 16030
refl 15728
law 16032
subst 15993 15726 3466 16031 16033
subst 15732 15733 11326 15991 16034
* 1133 1160
+ 15729 15799
= 16036 16037
spec 15859 1091 15860
spec 16038 1101 16039
subst 15725 15728 11326 16035 16040
refl 15722
law 16042
subst 15724 15716 11326 16041 16043
+ 1 15719
= 15720 16045
= 15718 1
* 1086 1089
* 5 16048
* 1092 1139
* 17 16050
= 16051 70
= 16050 1
* 122 14971
* 247 14973
= 16055 996
refl 16054
law 16057
subst 16056 14971 14278 14996 16058
spec 14633 1089 14634
subst 16053 16054 15641 16059 16060
subst 16053 15641 3430 15656 16061
refl 16049
law 16063
subst 16052 16048 3430 16062 16064
spec 15801 1089 15802
subst 16047 16049 15618 16065 16066
subst 16047 15618 3462 15634 16067
refl 15717
law 16069
subst 16046 15715 3462 16068 16070
subst 15721 15722 11327 16044 16071
* 1133 1158
+ 15718 15799
= 16073 16074
spec 15859 1089 15860
spec 16075 1102 16076
subst 15714 15717 11327 16072 16077
refl 15711
law 16079
subst 15713 15705 11327 16078 16080
+ 1 15708
= 15709 16082
= 15707 1
* 5 3425
* 17 3475
= 16086 1
* 64 3424
spec 13959 3424 13960
* 59 3424
* 69 3455
= 16091 3456
refl 16090
law 16093
subst 16092 59 64 3003 16094
= 1 16091
spec 84 3424 13970
subst 16096 16090 16085 16097 16094
subst 16087 16090 16088 16095 16098
subst 16087 16088 3460 16089 16099
* 1086 1087
* 5 16101
* 17 13494
= 16103 70
= 13494 1
* 122 15048
= 13501 1
* 548 3423
spec 15446 3423 15447
* 900 3423
= 13511 13981
refl 16110
law 16112
subst 16111 900 548 1856 16113
= 1 13511
spec 15458 3423 15459
subst 16115 16110 16106 16116 16113
subst 16107 16110 16108 16114 16117
subst 16107 16108 3425 16109 16118
* 122 15072
= 13528 996
refl 16120
law 16122
subst 16121 15072 15048 15094 16123
spec 14633 1087 14634
subst 16105 16120 16106 16124 16125
subst 16105 16106 3425 16119 16126
refl 16102
law 16128
subst 16104 16101 3425 16127 16129
spec 15801 1087 15802
subst 16084 16102 16085 16130 16131
subst 16084 16085 3460 16100 16132
refl 15706
law 16134
subst 16083 15704 3460 16133 16135
subst 15710 15711 11328 16081 16136
* 1133 1153
+ 15707 15799
= 16138 16139
spec 15859 1087 15860
spec 16140 1103 16141
subst 15703 15706 11328 16137 16142
refl 12301
law 16144
subst 15702 12299 11328 16143 16145
subst 12305 12306 11344 15700 16146
* 1947 1
+ 15799 15686
= 16148 16149
* 1271 1
+ 15856 59
= 16151 16152
all 16153
spec 80 1094 464
spec 16154 1099 16155
spec 16150 1104 16156
subst 11321 12301 11344 16147 16157
subst 11321 11344 10639 12298 16158
refl 11318
law 16160
subst 11320 11312 10639 16159 16161
+ 1 11315
= 11316 16163
= 11314 1
* 1093 1087
* 1093 1103
+ 16166 16167
* 1141 1097
* 1141 7550
+ 16169 16170
= 16171 1
+ 3444 16167
+ 3652 16170
= 16174 3887
= 16170 1
* 1093 1089
* 1093 1102
+ 16177 16178
* 1141 1139
* 1141 7549
+ 16180 16181
= 16182 1
+ 3448 16178
+ 3656 16181
= 16185 3938
= 16181 1
* 1093 1091
* 1093 1101
+ 16188 16189
* 1141 1132
* 1141 7548
+ 16191 16192
= 16193 1
+ 3454 16189
+ 3662 16192
= 16196 3994
= 16192 1
* 1093 1093
* 1093 1100
+ 16199 16200
* 1141 1141
* 1141 1947
+ 16202 16203
= 16204 1
+ 3457 16200
+ 3665 16203
= 16207 4026
= 16203 1
* 1093 1094
* 1093 1099
+ 16210 16211
* 1141 1133
* 1141 1183
+ 16213 16214
= 16215 1
+ 3468 16211
+ 3675 16214
= 16218 4465
= 16214 1
* 1093 1095
* 1093 1098
+ 16221 16222
* 1141 1142
* 1141 1182
+ 16224 16225
= 16226 1
+ 3470 16222
+ 3677 16225
= 16229 4674
= 16225 1
* 1093 1096
* 1093 1097
+ 16232 16233
* 1141 1134
* 1141 1143
+ 16235 16236
= 16237 1
+ 3474 16233
+ 3681 16236
= 16240 4852
= 16236 1
* 1 13494
* 5 13496
= 16244 59
refl 16243
law 16246
subst 16245 13494 3475 13575 16247
* 1141 1
* 5 7330
= 16249 16250
spec 85 1092 1466
spec 16251 1097 16252
subst 16242 16243 3476 16248 16253
refl 16239
law 16255
subst 16241 16233 3476 16254 16256
+ 1 16236
= 16237 16258
= 16235 1
* 1 13591
* 5 13593
= 16262 59
refl 16261
law 16264
subst 16263 13591 3473 13672 16265
spec 16251 1096 16252
subst 16260 16261 3474 16266 16267
refl 16234
law 16269
subst 16259 16232 3474 16268 16270
subst 16238 16239 10618 16257 16271
* 1141 1235
+ 16235 16249
= 16273 16274
* 1961 8
* 1961 5
* 1961 1
+ 16277 16278
= 16276 16279
all 16280
spec 74 1093 464
spec 16281 1096 16282
spec 16275 1097 16283
subst 16231 16234 10618 16272 16284
refl 16228
law 16286
subst 16230 16222 10618 16285 16287
+ 1 16225
= 16226 16289
= 16224 1
* 1 13701
* 5 13703
= 16293 59
refl 16292
law 16295
subst 16294 13701 3469 13806 16296
spec 16251 1095 16252
subst 16291 16292 3470 16297 16298
refl 16223
law 16300
subst 16290 16221 3470 16299 16301
subst 16227 16228 10619 16288 16302
* 1141 1233
+ 16224 16249
= 16304 16305
spec 16281 1095 16282
spec 16306 1098 16307
subst 16220 16223 10619 16303 16308
refl 16217
law 16310
subst 16219 16211 10619 16309 16311
+ 1 16214
= 16215 16313
= 16213 1
* 1 13828
* 5 13830
= 16317 59
refl 16316
law 16319
subst 16318 13828 3467 13931 16320
spec 16251 1094 16252
subst 16315 16316 3468 16321 16322
refl 16212
law 16324
subst 16314 16210 3468 16323 16325
subst 16216 16217 10620 16312 16326
* 1141 1195
+ 16213 16249
= 16328 16329
spec 16281 1094 16282
spec 16330 1099 16331
subst 16209 16212 10620 16327 16332
refl 16206
law 16334
subst 16208 16200 10620 16333 16335
+ 1 16203
= 16204 16337
= 16202 1
* 1 13975
* 5 13977
= 16341 59
refl 16340
law 16343
subst 16342 13975 3456 14035 16344
spec 16251 1093 16252
subst 16339 16340 3457 16345 16346
refl 16201
law 16348
subst 16338 16199 3457 16347 16349
subst 16205 16206 10621 16336 16350
* 1141 1193
+ 16202 16249
= 16352 16353
spec 16281 1093 16282
spec 16354 1100 16355
subst 16198 16201 10621 16351 16356
refl 16195
law 16358
subst 16197 16189 10621 16357 16359
+ 1 16192
= 16193 16361
= 16191 1
* 1 14075
* 5 14077
= 16365 59
refl 16364
law 16367
subst 16366 14075 3453 14130 16368
spec 16251 1091 16252
subst 16363 16364 3454 16369 16370
refl 16190
law 16372
subst 16362 16188 3454 16371 16373
subst 16194 16195 10622 16360 16374
* 1141 1160
+ 16191 16249
= 16376 16377
spec 16281 1091 16282
spec 16378 1101 16379
subst 16187 16190 10622 16375 16380
refl 16184
law 16382
subst 16186 16178 10622 16381 16383
+ 1 16181
= 16182 16385
= 16180 1
* 1 14170
* 5 14172
= 16389 59
refl 16388
law 16391
subst 16390 14170 3447 14232 16392
spec 16251 1089 16252
subst 16387 16388 3448 16393 16394
refl 16179
law 16396
subst 16386 16177 3448 16395 16397
subst 16183 16184 10623 16384 16398
* 1141 1158
+ 16180 16249
= 16400 16401
spec 16281 1089 16282
spec 16402 1102 16403
subst 16176 16179 10623 16399 16404
refl 16173
law 16406
subst 16175 16167 10623 16405 16407
+ 1 16170
= 16171 16409
= 16169 1
* 1 14272
* 5 14274
= 16413 59
refl 16412
law 16415
subst 16414 14272 3443 14334 16416
spec 16251 1087 16252
subst 16411 16412 3444 16417 16418
refl 16168
law 16420
subst 16410 16166 3444 16419 16421
subst 16172 16173 10624 16408 16422
* 1141 1153
+ 16169 16249
= 16424 16425
spec 16281 1087 16282
spec 16426 1103 16427
subst 16165 16168 10624 16423 16428
refl 11313
law 16430
subst 16164 11311 10624 16429 16431
subst 11317 11318 10640 16162 16432
* 7548 1
+ 16249 16148
= 16434 16435
* 2091 1
+ 16278 59
= 16437 16438
all 16439
spec 80 1093 464
spec 16440 1100 16441
spec 16436 1104 16442
subst 10617 11313 10640 16433 16443
subst 10617 10640 9690 11310 16444
refl 10614
law 16446
subst 10616 10608 9690 16445 16447
+ 1 10611
= 10612 16449
= 10610 1
* 1091 1087
* 1091 1103
+ 16452 16453
* 1132 1097
* 1132 7550
+ 16455 16456
= 16457 1
+ 3440 16453
+ 3648 16456
= 16460 3854
= 16456 1
* 1091 1089
* 1091 1102
+ 16463 16464
* 1132 1139
* 1132 7549
+ 16466 16467
= 16468 1
+ 3444 16464
+ 3652 16467
= 16471 3887
= 16467 1
* 1091 1091
* 1091 1101
+ 16474 16475
* 1132 1132
* 1132 7548
+ 16477 16478
= 16479 1
+ 3451 16475
+ 3659 16478
= 16482 3971
= 16478 1
* 1091 1093
* 1091 1100
+ 16485 16486
* 1132 1141
* 1132 1947
+ 16488 16489
= 16490 1
+ 3454 16486
+ 3662 16489
= 16493 3994
= 16489 1
* 1091 1094
* 1091 1099
+ 16496 16497
* 1132 1133
* 1132 1183
+ 16499 16500
= 16501 1
+ 3466 16497
+ 3673 16500
= 16504 4352
= 16500 1
* 1091 1095
* 1091 1098
+ 16507 16508
* 1132 1142
* 1132 1182
+ 16510 16511
= 16512 1
+ 3468 16508
+ 3675 16511
= 16515 4465
= 16511 1
* 1091 1096
* 1091 1097
+ 16518 16519
* 1132 1134
* 1132 1143
+ 16521 16522
= 16523 1
+ 3472 16519
+ 3679 16522
= 16526 4787
= 16522 1
* 1 14434
* 5 14436
= 16530 59
refl 16529
law 16532
subst 16531 14434 3473 14495 16533
* 1132 1
* 5 14453
= 16535 16536
spec 85 1090 1466
spec 16537 1097 16538
subst 16528 16529 3474 16534 16539
refl 16525
law 16541
subst 16527 16519 3474 16540 16542
+ 1 16522
= 16523 16544
= 16521 1
* 1 14511
* 5 14513
= 16548 59
refl 16547
law 16550
subst 16549 14511 3471 14583 16551
spec 16537 1096 16538
subst 16546 16547 3472 16552 16553
refl 16520
law 16555
subst 16545 16518 3472 16554 16556
subst 16524 16525 9665 16543 16557
* 1132 1235
+ 16521 16535
= 16559 16560
* 1164 8
* 1164 5
* 1164 1
+ 16563 16564
= 16562 16565
all 16566
spec 74 1091 464
spec 16567 1096 16568
spec 16561 1097 16569
subst 16517 16520 9665 16558 16570
refl 16514
law 16572
subst 16516 16508 9665 16571 16573
+ 1 16511
= 16512 16575
= 16510 1
* 1 14612
* 5 14614
= 16579 59
refl 16578
law 16581
subst 16580 14612 3467 14673 16582
spec 16537 1095 16538
subst 16577 16578 3468 16583 16584
refl 16509
law 16586
subst 16576 16507 3468 16585 16587
subst 16513 16514 9666 16574 16588
* 1132 1233
+ 16510 16535
= 16590 16591
spec 16567 1095 16568
spec 16592 1098 16593
subst 16506 16509 9666 16589 16594
refl 16503
law 16596
subst 16505 16497 9666 16595 16597
+ 1 16500
= 16501 16599
= 16499 1
* 1 14695
* 5 14697
= 16603 59
refl 16602
law 16605
subst 16604 14695 3465 14788 16606
spec 16537 1094 16538
subst 16601 16602 3466 16607 16608
refl 16498
law 16610
subst 16600 16496 3466 16609 16611
subst 16502 16503 9667 16598 16612
* 1132 1195
+ 16499 16535
= 16614 16615
spec 16567 1094 16568
spec 16616 1099 16617
subst 16495 16498 9667 16613 16618
refl 16492
law 16620
subst 16494 16486 9667 16619 16621
+ 1 16489
= 16490 16623
= 16488 1
* 1 14810
* 5 14812
= 16627 59
refl 16626
law 16629
subst 16628 14810 3453 14847 16630
spec 16537 1093 16538
subst 16625 16626 3454 16631 16632
refl 16487
law 16634
subst 16624 16485 3454 16633 16635
subst 16491 16492 9668 16622 16636
* 1132 1193
+ 16488 16535
= 16638 16639
spec 16567 1093 16568
spec 16640 1100 16641
subst 16484 16487 9668 16637 16642
refl 16481
law 16644
subst 16483 16475 9668 16643 16645
+ 1 16478
= 16479 16647
= 16477 1
* 1 14887
* 5 14889
= 16651 59
refl 16650
law 16653
subst 16652 14887 3450 14942 16654
spec 16537 1091 16538
subst 16649 16650 3451 16655 16656
refl 16476
law 16658
subst 16648 16474 3451 16657 16659
subst 16480 16481 9669 16646 16660
* 1132 1160
+ 16477 16535
= 16662 16663
spec 16567 1091 16568
spec 16664 1101 16665
subst 16473 16476 9669 16661 16666
refl 16470
law 16668
subst 16472 16464 9669 16667 16669
+ 1 16467
= 16468 16671
= 16466 1
* 1 14965
* 5 14967
= 16675 59
refl 16674
law 16677
subst 16676 14965 3443 15002 16678
spec 16537 1089 16538
subst 16673 16674 3444 16679 16680
refl 16465
law 16682
subst 16672 16463 3444 16681 16683
subst 16469 16470 9670 16670 16684
* 1132 1158
+ 16466 16535
= 16686 16687
spec 16567 1089 16568
spec 16688 1102 16689
subst 16462 16465 9670 16685 16690
refl 16459
law 16692
subst 16461 16453 9670 16691 16693
+ 1 16456
= 16457 16695
= 16455 1
* 1 15042
* 5 15044
= 16699 59
refl 16698
law 16701
subst 16700 15042 3439 15100 16702
spec 16537 1087 16538
subst 16697 16698 3440 16703 16704
refl 16454
law 16706
subst 16696 16452 3440 16705 16707
subst 16458 16459 9671 16694 16708
* 1132 1153
+ 16455 16535
= 16710 16711
spec 16567 1087 16568
spec 16712 1103 16713
subst 16451 16454 9671 16709 16714
refl 10609
law 16716
subst 16450 10607 9671 16715 16717
subst 10613 10614 9691 16448 16718
* 7549 1
+ 16535 16434
= 16720 16721
* 1286 1
+ 16564 59
= 16723 16724
all 16725
spec 80 1091 464
spec 16726 1101 16727
spec 16722 1104 16728
subst 9664 10609 9691 16719 16729
subst 9664 9691 8744 10606 16730
refl 9661
law 16732
subst 9663 9655 8744 16731 16733
+ 1 9658
= 9659 16735
= 9657 1
* 1089 1087
* 1089 1103
+ 16738 16739
* 1139 1097
* 1139 7550
+ 16741 16742
= 16743 1
+ 3431 16739
+ 3639 16742
= 16746 3795
= 16742 1
* 1089 1089
* 1089 1102
+ 16749 16750
* 1139 1139
* 1139 7549
+ 16752 16753
= 16754 1
+ 3436 16750
+ 3644 16753
= 16757 3829
= 16753 1
* 1089 1091
* 1089 1101
+ 16760 16761
* 1139 1132
* 1139 7548
+ 16763 16764
= 16765 1
+ 3444 16761
+ 3652 16764
= 16768 3887
= 16764 1
* 1089 1093
* 1089 1100
+ 16771 16772
* 1139 1141
* 1139 1947
+ 16774 16775
= 16776 1
+ 3448 16772
+ 3656 16775
= 16779 3938
= 16775 1
* 1089 1094
* 1089 1099
+ 16782 16783
* 1139 1133
* 1139 1183
+ 16785 16786
= 16787 1
+ 3462 16783
+ 3669 16786
= 16790 4174
= 16786 1
* 1089 1095
* 1089 1098
+ 16793 16794
* 1139 1142
* 1139 1182
+ 16796 16797
= 16798 1
+ 3464 16794
+ 3671 16797
= 16801 4287
= 16797 1
* 1089 1096
* 1089 1097
+ 16804 16805
* 1139 1134
* 1139 1143
+ 16807 16808
= 16809 1
+ 3468 16805
+ 3675 16808
= 16812 4465
= 16808 1
* 1 15217
* 5 15219
= 16816 59
refl 16815
law 16818
subst 16817 15217 3469 15255 16819
* 1139 1
* 5 7369
= 16821 16822
spec 85 1088 1466
spec 16823 1097 16824
subst 16814 16815 3470 16820 16825
refl 16811
law 16827
subst 16813 16805 3470 16826 16828
+ 1 16808
= 16809 16830
= 16807 1
* 1 15271
* 5 15273
= 16834 59
refl 16833
law 16836
subst 16835 15271 3467 15301 16837
spec 16823 1096 16824
subst 16832 16833 3468 16838 16839
refl 16806
law 16841
subst 16831 16804 3468 16840 16842
subst 16810 16811 8717 16829 16843
* 1139 1235
+ 16807 16821
= 16845 16846
* 2158 8
* 2158 5
* 2158 1
+ 16849 16850
= 16848 16851
all 16852
spec 74 1089 464
spec 16853 1096 16854
spec 16847 1097 16855
subst 16803 16806 8717 16844 16856
refl 16800
law 16858
subst 16802 16794 8717 16857 16859
+ 1 16797
= 16798 16861
= 16796 1
* 1 15330
* 5 15332
= 16865 59
refl 16864
law 16867
subst 16866 15330 3463 15360 16868
spec 16823 1095 16824
subst 16863 16864 3464 16869 16870
refl 16795
law 16872
subst 16862 16793 3464 16871 16873
subst 16799 16800 8718 16860 16874
* 1139 1233
+ 16796 16821
= 16876 16877
spec 16853 1095 16854
spec 16878 1098 16879
subst 16792 16795 8718 16875 16880
refl 16789
law 16882
subst 16791 16783 8718 16881 16883
+ 1 16786
= 16787 16885
= 16785 1
* 1 15382
* 5 15384
= 16889 59
refl 16888
law 16891
subst 16890 15382 3461 15412 16892
spec 16823 1094 16824
subst 16887 16888 3462 16893 16894
refl 16784
law 16896
subst 16886 16782 3462 16895 16897
subst 16788 16789 8719 16884 16898
* 1139 1195
+ 16785 16821
= 16900 16901
spec 16853 1094 16854
spec 16902 1099 16903
subst 16781 16784 8719 16899 16904
refl 16778
law 16906
subst 16780 16772 8719 16905 16907
+ 1 16775
= 16776 16909
= 16774 1
* 1 15434
* 5 15436
= 16913 59
refl 16912
law 16915
subst 16914 15434 3447 15472 16916
spec 16823 1093 16824
subst 16911 16912 3448 16917 16918
refl 16773
law 16920
subst 16910 16771 3448 16919 16921
subst 16777 16778 8720 16908 16922
* 1139 1193
+ 16774 16821
= 16924 16925
spec 16853 1093 16854
spec 16926 1100 16927
subst 16770 16773 8720 16923 16928
refl 16767
law 16930
subst 16769 16761 8720 16929 16931
+ 1 16764
= 16765 16933
= 16763 1
* 1 15495
* 5 15497
= 16937 59
refl 16936
law 16939
subst 16938 15495 3443 15525 16940
spec 16823 1091 16824
subst 16935 16936 3444 16941 16942
refl 16762
law 16944
subst 16934 16760 3444 16943 16945
subst 16766 16767 8721 16932 16946
* 1139 1160
+ 16763 16821
= 16948 16949
spec 16853 1091 16854
spec 16950 1101 16951
subst 16759 16762 8721 16947 16952
refl 16756
law 16954
subst 16758 16750 8721 16953 16955
+ 1 16753
= 16754 16957
= 16752 1
* 1 15565
* 5 15567
= 16961 59
refl 16960
law 16963
subst 16962 15565 3435 15595 16964
spec 16823 1089 16824
subst 16959 16960 3436 16965 16966
refl 16751
law 16968
subst 16958 16749 3436 16967 16969
subst 16755 16756 8722 16956 16970
* 1139 1158
+ 16752 16821
= 16972 16973
spec 16853 1089 16854
spec 16974 1102 16975
subst 16748 16751 8722 16971 16976
refl 16745
law 16978
subst 16747 16739 8722 16977 16979
+ 1 16742
= 16743 16981
= 16741 1
* 1 15635
* 5 15637
= 16985 59
refl 16984
law 16987
subst 16986 15635 3430 15665 16988
spec 16823 1087 16824
subst 16983 16984 3431 16989 16990
refl 16740
law 16992
subst 16982 16738 3431 16991 16993
subst 16744 16745 8723 16980 16994
* 1139 1153
+ 16741 16821
= 16996 16997
spec 16853 1087 16854
spec 16998 1103 16999
subst 16737 16740 8723 16995 17000
refl 9656
law 17002
subst 16736 9654 8723 17001 17003
subst 9660 9661 8745 16734 17004
* 7550 1
+ 16821 16720
= 17006 17007
* 2159 1
+ 16850 59
= 17009 17010
all 17011
spec 80 1089 464
spec 17012 1102 17013
spec 17008 1104 17014
subst 8716 9656 8745 17005 17015
subst 8716 8745 7581 9653 17016
refl 8713
law 17018
subst 8715 8707 7581 17017 17019
+ 1 8710
= 8711 17021
= 8709 1
* 1087 1087
* 1087 1103
+ 17024 17025
* 1097 7550
+ 13484 17027
= 17028 1
+ 3426 17025
+ 3486 17027
= 17031 3775
= 17027 1
* 1087 1089
* 1087 1102
+ 17034 17035
* 1097 1139
* 1097 7549
+ 17037 17038
= 17039 1
+ 3431 17035
+ 3639 17038
= 17042 3795
= 17038 1
* 1087 1091
* 1087 1101
+ 17045 17046
* 1097 1132
* 1097 7548
+ 17048 17049
= 17050 1
+ 3440 17046
+ 3648 17049
= 17053 3854
= 17049 1
* 1087 1093
* 1087 1100
+ 17056 17057
* 1097 1141
* 1097 1947
+ 17059 17060
= 17061 1
+ 3444 17057
+ 3652 17060
= 17064 3887
= 17060 1
* 1087 1094
* 1087 1099
+ 17067 17068
* 1097 1133
* 1097 1183
+ 17070 17071
= 17072 1
+ 3460 17068
+ 3667 17071
= 17075 4109
= 17071 1
* 1087 1095
* 1087 1098
+ 17078 17079
* 1097 1142
* 1097 1182
+ 17081 17082
= 17083 1
+ 3462 17079
+ 3669 17082
= 17086 4174
= 17082 1
* 1087 1096
* 1087 1097
+ 17089 17090
* 1097 1134
* 1097 1143
+ 17092 17093
= 17094 1
+ 3466 17090
+ 3673 17093
= 17097 4352
= 17093 1
* 1 15781
* 5 15783
= 17101 59
refl 17100
law 17103
subst 17102 15781 3467 15795 17104
* 1097 1
* 5 14631
= 17106 17107
spec 85 1086 1466
spec 17108 1097 17109
subst 17099 17100 3468 17105 17110
refl 17096
law 17112
subst 17098 17090 3468 17111 17113
+ 1 17093
= 17094 17115
= 17092 1
* 1 15811
* 5 15813
= 17119 59
refl 17118
law 17121
subst 17120 15811 3465 15841 17122
spec 17108 1096 17109
subst 17117 17118 3466 17123 17124
refl 17091
law 17126
subst 17116 17089 3466 17125 17127
subst 17095 17096 7554 17114 17128
* 1097 1235
+ 17092 17106
= 17130 17131
* 1143 8
* 1143 5
+ 17134 13579
= 17133 17135
all 17136
spec 74 1087 464
spec 17137 1096 17138
spec 17132 1097 17139
subst 17088 17091 7554 17129 17140
refl 17085
law 17142
subst 17087 17079 7554 17141 17143
+ 1 17082
= 17083 17145
= 17081 1
* 1 15870
* 5 15872
= 17149 59
refl 17148
law 17151
subst 17150 15870 3461 15884 17152
spec 17108 1095 17109
subst 17147 17148 3462 17153 17154
refl 17080
law 17156
subst 17146 17078 3462 17155 17157
subst 17084 17085 7555 17144 17158
* 1097 1233
+ 17081 17106
= 17160 17161
spec 17137 1095 17138
spec 17162 1098 17163
subst 17077 17080 7555 17159 17164
refl 17074
law 17166
subst 17076 17068 7555 17165 17167
+ 1 17071
= 17072 17169
= 17070 1
* 1 15906
* 5 15908
= 17173 59
refl 17172
law 17175
subst 17174 15906 3459 15936 17176
spec 17108 1094 17109
subst 17171 17172 3460 17177 17178
refl 17069
law 17180
subst 17170 17067 3460 17179 17181
subst 17073 17074 7556 17168 17182
* 1097 1195
+ 17070 17106
= 17184 17185
spec 17137 1094 17138
spec 17186 1099 17187
subst 17066 17069 7556 17183 17188
refl 17063
law 17190
subst 17065 17057 7556 17189 17191
+ 1 17060
= 17061 17193
= 17059 1
* 1 15958
* 5 15960
= 17197 59
refl 17196
law 17199
subst 17198 15958 3443 15972 17200
spec 17108 1093 17109
subst 17195 17196 3444 17201 17202
refl 17058
law 17204
subst 17194 17056 3444 17203 17205
subst 17062 17063 7557 17192 17206
* 1097 1193
+ 17059 17106
= 17208 17209
spec 17137 1093 17138
spec 17210 1100 17211
subst 17055 17058 7557 17207 17212
refl 17052
law 17214
subst 17054 17046 7557 17213 17215
+ 1 17049
= 17050 17217
= 17048 1
* 1 15995
* 5 15997
= 17221 59
refl 17220
law 17223
subst 17222 15995 3439 16025 17224
spec 17108 1091 17109
subst 17219 17220 3440 17225 17226
refl 17047
law 17228
subst 17218 17045 3440 17227 17229
subst 17051 17052 7558 17216 17230
* 1097 1160
+ 17048 17106
= 17232 17233
spec 17137 1091 17138
spec 17234 1101 17235
subst 17044 17047 7558 17231 17236
refl 17041
law 17238
subst 17043 17035 7558 17237 17239
+ 1 17038
= 17039 17241
= 17037 1
* 1 16048
* 5 16050
= 17245 59
refl 17244
law 17247
subst 17246 16048 3430 16062 17248
spec 17108 1089 17109
subst 17243 17244 3431 17249 17250
refl 17036
law 17252
subst 17242 17034 3431 17251 17253
subst 17040 17041 7559 17240 17254
* 1097 1158
+ 17037 17106
= 17256 17257
spec 17137 1089 17138
spec 17258 1102 17259
subst 17033 17036 7559 17255 17260
refl 17030
law 17262
subst 17032 17025 7559 17261 17263
+ 1 17027
= 17028 17265
= 13484 1
* 1 16101
= 13495 59
refl 17268
law 17270
subst 17269 16101 3425 16127 17271
spec 17108 1087 17109
subst 17267 17268 3426 17272 17273
refl 17026
law 17275
subst 17266 17024 3426 17274 17276
subst 17029 17030 7560 17264 17277
* 1097 1153
+ 13484 17106
= 17279 17280
spec 17137 1087 17138
spec 17281 1103 17282
subst 17023 17026 7560 17278 17283
refl 8708
law 17285
subst 17022 8706 7560 17284 17286
subst 8712 8713 7582 17020 17287
* 7551 1
+ 17106 17006
= 17289 17290
* 1301 1
+ 13579 59
= 17292 17293
all 17294
spec 80 1087 464
spec 17295 1103 17296
spec 17291 1104 17297
subst 7553 8708 7582 17288 17298
subst 7553 7582 3629 8705 17299
* 1104 1050
* 7551 342
= 17302 17289
refl 17301
law 17304
subst 17303 1050 1104 1921 17305
* 1 342
= 3381 17307
refl 3404
law 17309
subst 17308 1050 1104 1921 17310
subst 7546 17301 7547 17306 17311
subst 7546 7547 3629 17300 17312
refl 3407
law 17314
subst 7545 3404 3629 17313 17315
subst 3566 6740 3634 7543 17316
subst 3566 3634 3562 6739 17317
subst 3565 3407 3562 17318 17315
+ 51 3629
+ 17320 3632
+ 51 3755
+ 17322 3768
= 17323 1
+ 3629 3632
+ 51 17325
+ 3755 3768
+ 51 17327
= 17328 223
= 17327 1
+ 3628 3632
+ 3426 17331
+ 3754 3768
+ 3486 17333
= 17334 3775
= 17333 1
+ 3627 3632
+ 3431 17337
+ 3753 3768
+ 3639 17339
= 17340 3795
= 17339 1
+ 3626 3632
+ 3431 17343
+ 3752 3768
+ 3639 17345
= 17346 3795
= 17345 1
+ 3625 3632
+ 3436 17349
+ 3751 3768
+ 3644 17351
= 17352 3829
= 17351 1
+ 3624 3632
+ 3440 17355
+ 3750 3768
+ 3648 17357
= 17358 3854
= 17357 1
+ 3623 3632
+ 3440 17361
+ 3749 3768
+ 3648 17363
= 17364 3854
= 17363 1
+ 3622 3632
+ 3444 17367
+ 3748 3768
+ 3652 17369
= 17370 3887
= 17369 1
+ 3621 3632
+ 3444 17373
+ 3747 3768
+ 3652 17375
= 17376 3887
= 17375 1
+ 3620 3632
+ 3444 17379
+ 3746 3768
+ 3652 17381
= 17382 3887
= 17381 1
+ 3619 3632
+ 3444 17385
+ 3745 3768
+ 3652 17387
= 17388 3887
= 17387 1
+ 3618 3632
+ 3448 17391
+ 3744 3768
+ 3656 17393
= 17394 3938
= 17393 1
+ 3617 3632
+ 3448 17397
+ 3743 3768
+ 3656 17399
= 17400 3938
= 17399 1
+ 3616 3632
+ 3451 17403
+ 3742 3768
+ 3659 17405
= 17406 3971
= 17405 1
+ 3615 3632
+ 3454 17409
+ 3741 3768
+ 3662 17411
= 17412 3994
= 17411 1
+ 3614 3632
+ 3454 17415
+ 3740 3768
+ 3662 17417
= 17418 3994
= 17417 1
+ 3613 3632
+ 3457 17421
+ 3739 3768
+ 3665 17423
= 17424 4026
= 17423 1
+ 3612 3632
+ 3460 17427
+ 3738 3768
+ 3667 17429
= 17430 4109
= 17429 1
+ 3611 3632
+ 3460 17433
+ 3737 3768
+ 3667 17435
= 17436 4109
= 17435 1
+ 3610 3632
+ 3462 17439
+ 3736 3768
+ 3669 17441
= 17442 4174
= 17441 1
+ 3609 3632
+ 3462 17445
+ 3735 3768
+ 3669 17447
= 17448 4174
= 17447 1
+ 3608 3632
+ 3462 17451
+ 3734 3768
+ 3669 17453
= 17454 4174
= 17453 1
+ 3607 3632
+ 3462 17457
+ 3733 3768
+ 3669 17459
= 17460 4174
= 17459 1
+ 3606 3632
+ 3464 17463
+ 3732 3768
+ 3671 17465
= 17466 4287
= 17465 1
+ 3605 3632
+ 3464 17469
+ 3731 3768
+ 3671 17471
= 17472 4287
= 17471 1
+ 3604 3632
+ 3466 17475
+ 3730 3768
+ 3673 17477
= 17478 4352
= 17477 1
+ 3603 3632
+ 3466 17481
+ 3729 3768
+ 3673 17483
= 17484 4352
= 17483 1
+ 3602 3632
+ 3466 17487
+ 3728 3768
+ 3673 17489
= 17490 4352
= 17489 1
+ 3601 3632
+ 3466 17493
+ 3727 3768
+ 3673 17495
= 17496 4352
= 17495 1
+ 3600 3632
+ 3468 17499
+ 3726 3768
+ 3675 17501
= 17502 4465
= 17501 1
+ 3599 3632
+ 3468 17505
+ 3725 3768
+ 3675 17507
= 17508 4465
= 17507 1
+ 3598 3632
+ 3468 17511
+ 3724 3768
+ 3675 17513
= 17514 4465
= 17513 1
+ 3597 3632
+ 3468 17517
+ 3723 3768
+ 3675 17519
= 17520 4465
= 17519 1
+ 3596 3632
+ 3468 17523
+ 3722 3768
+ 3675 17525
= 17526 4465
= 17525 1
+ 3595 3632
+ 3468 17529
+ 3721 3768
+ 3675 17531
= 17532 4465
= 17531 1
+ 3594 3632
+ 3468 17535
+ 3720 3768
+ 3675 17537
= 17538 4465
= 17537 1
+ 3593 3632
+ 3468 17541
+ 3719 3768
+ 3675 17543
= 17544 4465
= 17543 1
+ 3592 3632
+ 3470 17547
+ 3718 3768
+ 3677 17549
= 17550 4674
= 17549 1
+ 3591 3632
+ 3470 17553
+ 3717 3768
+ 3677 17555
= 17556 4674
= 17555 1
+ 3590 3632
+ 3470 17559
+ 3716 3768
+ 3677 17561
= 17562 4674
= 17561 1
+ 3589 3632
+ 3470 17565
+ 3715 3768
+ 3677 17567
= 17568 4674
= 17567 1
+ 3588 3632
+ 3472 17571
+ 3714 3768
+ 3679 17573
= 17574 4787
= 17573 1
+ 3587 3632
+ 3472 17577
+ 3713 3768
+ 3679 17579
= 17580 4787
= 17579 1
+ 3586 3632
+ 3474 17583
+ 3712 3768
+ 3681 17585
= 17586 4852
= 17585 1
+ 3585 3632
+ 3474 17589
+ 3711 3768
+ 3681 17591
= 17592 4852
= 17591 1
+ 3584 3632
+ 3474 17595
+ 3710 3768
+ 3681 17597
= 17598 4852
= 17597 1
+ 3583 3632
+ 3474 17601
+ 3709 3768
+ 3681 17603
= 17604 4852
= 17603 1
+ 3582 3632
+ 3476 17607
+ 3708 3768
+ 3683 17609
= 17610 4965
= 17609 1
+ 3581 3632
+ 3476 17613
+ 3707 3768
+ 3683 17615
= 17616 4965
= 17615 1
+ 3580 3632
+ 3478 17619
+ 3706 3768
+ 3684 17621
= 17622 5047
= 17621 1
+ 3579 3632
+ 3479 17625
+ 3705 3768
+ 3685 17627
= 17628 5117
= 17627 1
+ 3578 3632
+ 3479 17631
+ 3704 3768
+ 3685 17633
= 17634 5117
= 17633 1
+ 3577 3632
+ 3480 17637
+ 3703 3768
+ 3686 17639
= 17640 5237
= 17639 1
+ 3576 3632
+ 3481 17643
+ 3702 3768
+ 3687 17645
= 17646 5307
= 17645 1
+ 3575 3632
+ 3481 17649
+ 3701 3768
+ 3687 17651
= 17652 5307
= 17651 1
+ 3574 3632
+ 3482 17655
+ 3700 3768
+ 3688 17657
= 17658 5427
= 17657 1
+ 3573 3632
+ 3482 17661
+ 3699 3768
+ 3688 17663
= 17664 5427
= 17663 1
+ 3572 3632
+ 3482 17667
+ 3698 3768
+ 3688 17669
= 17670 5427
= 17669 1
+ 3571 3632
+ 3482 17673
+ 3697 3768
+ 3688 17675
= 17676 5427
= 17675 1
+ 3570 3632
+ 3483 17679
+ 3696 3768
+ 3689 17681
= 17682 5647
= 17681 1
+ 3569 3632
+ 3483 17685
+ 3695 3768
+ 3689 17687
= 17688 5647
= 17687 1
+ 3568 3632
+ 3484 17691
+ 3694 3768
+ 3690 17693
= 17694 5767
= 17693 1
+ 3567 3632
+ 3485 17697
+ 3693 3768
+ 3691 17699
= 17700 5837
= 17699 1
+ 3485 5928
+ 3691 5930
= 17704 5837
refl 17703
law 17706
subst 17705 5928 5880 5970 17707
spec 5985 3632 5991
subst 17702 17703 5889 17708 17709
subst 17702 5889 5810 5916 17710
refl 17698
law 17712
subst 17701 17697 5810 17711 17713
spec 6000 3632 6001
subst 17696 17698 5819 17714 17715
subst 17696 5819 5740 5862 17716
refl 17692
law 17718
subst 17695 17691 5740 17717 17719
spec 6010 3632 6016
subst 17690 17692 5749 17720 17721
subst 17690 5749 5690 5792 17722
refl 17686
law 17724
subst 17689 17685 5690 17723 17725
spec 6025 3632 6031
subst 17684 17686 5699 17726 17727
subst 17684 5699 5620 5726 17728
refl 17680
law 17730
subst 17683 17679 5620 17729 17731
spec 6040 3632 6041
subst 17678 17680 5629 17732 17733
subst 17678 5629 5570 5672 17734
refl 17674
law 17736
subst 17677 17673 5570 17735 17737
spec 6050 3632 6056
subst 17672 17674 5579 17738 17739
subst 17672 5579 5520 5606 17740
refl 17668
law 17742
subst 17671 17667 5520 17741 17743
spec 6065 3632 6066
subst 17666 17668 5529 17744 17745
subst 17666 5529 5470 5556 17746
refl 17662
law 17748
subst 17665 17661 5470 17747 17749
spec 6075 3632 6076
subst 17660 17662 5479 17750 17751
subst 17660 5479 5400 5506 17752
refl 17656
law 17754
subst 17659 17655 5400 17753 17755
spec 6085 3632 6086
subst 17654 17656 5409 17756 17757
subst 17654 5409 5350 5452 17758
refl 17650
law 17760
subst 17653 17649 5350 17759 17761
spec 6095 3632 6101
subst 17648 17650 5359 17762 17763
subst 17648 5359 5280 5386 17764
refl 17644
law 17766
subst 17647 17643 5280 17765 17767
spec 6110 3632 6111
subst 17642 17644 5289 17768 17769
subst 17642 5289 5210 5332 17770
refl 17638
law 17772
subst 17641 17637 5210 17771 17773
spec 6120 3632 6126
subst 17636 17638 5219 17774 17775
subst 17636 5219 5160 5262 17776
refl 17632
law 17778
subst 17635 17631 5160 17777 17779
spec 6135 3632 6141
subst 17630 17632 5169 17780 17781
subst 17630 5169 5090 5196 17782
refl 17626
law 17784
subst 17629 17625 5090 17783 17785
spec 6150 3632 6151
subst 17624 17626 5099 17786 17787
subst 17624 5099 5019 5142 17788
refl 17620
law 17790
subst 17623 17619 5019 17789 17791
spec 6160 3632 6166
subst 17618 17620 5028 17792 17793
subst 17618 5028 4993 5072 17794
refl 17614
law 17796
subst 17617 17613 4993 17795 17797
spec 6175 3632 6181
subst 17612 17614 5000 17798 17799
subst 17612 5000 4952 5005 17800
refl 17608
law 17802
subst 17611 17607 4952 17801 17803
spec 6190 3632 6191
subst 17606 17608 4959 17804 17805
subst 17606 4959 4928 4977 17806
refl 17602
law 17808
subst 17605 17601 4928 17807 17809
spec 6200 3632 6206
subst 17600 17602 4935 17810 17811
subst 17600 4935 4904 4940 17812
refl 17596
law 17814
subst 17599 17595 4904 17813 17815
spec 6215 3632 6216
subst 17594 17596 4911 17816 17817
subst 17594 4911 4880 4916 17818
refl 17590
law 17820
subst 17593 17589 4880 17819 17821
spec 6225 3632 6226
subst 17588 17590 4887 17822 17823
subst 17588 4887 4839 4892 17824
refl 17584
law 17826
subst 17587 17583 4839 17825 17827
spec 6235 3632 6236
subst 17582 17584 4846 17828 17829
subst 17582 4846 4815 4864 17830
refl 17578
law 17832
subst 17581 17577 4815 17831 17833
spec 6245 3632 6251
subst 17576 17578 4822 17834 17835
subst 17576 4822 4774 4827 17836
refl 17572
law 17838
subst 17575 17571 4774 17837 17839
spec 6260 3632 6261
subst 17570 17572 4781 17840 17841
subst 17570 4781 4750 4799 17842
refl 17566
law 17844
subst 17569 17565 4750 17843 17845
spec 6270 3632 6276
subst 17564 17566 4757 17846 17847
subst 17564 4757 4726 4762 17848
refl 17560
law 17850
subst 17563 17559 4726 17849 17851
spec 6285 3632 6286
subst 17558 17560 4733 17852 17853
subst 17558 4733 4702 4738 17854
refl 17554
law 17856
subst 17557 17553 4702 17855 17857
spec 6295 3632 6296
subst 17552 17554 4709 17858 17859
subst 17552 4709 4661 4714 17860
refl 17548
law 17862
subst 17551 17547 4661 17861 17863
spec 6305 3632 6306
subst 17546 17548 4668 17864 17865
subst 17546 4668 4637 4686 17866
refl 17542
law 17868
subst 17545 17541 4637 17867 17869
spec 6315 3632 6321
subst 17540 17542 4644 17870 17871
subst 17540 4644 4613 4649 17872
refl 17536
law 17874
subst 17539 17535 4613 17873 17875
spec 6330 3632 6331
subst 17534 17536 4620 17876 17877
subst 17534 4620 4589 4625 17878
refl 17530
law 17880
subst 17533 17529 4589 17879 17881
spec 6340 3632 6341
subst 17528 17530 4596 17882 17883
subst 17528 4596 4565 4601 17884
refl 17524
law 17886
subst 17527 17523 4565 17885 17887
spec 6350 3632 6351
subst 17522 17524 4572 17888 17889
subst 17522 4572 4541 4577 17890
refl 17518
law 17892
subst 17521 17517 4541 17891 17893
spec 6360 3632 6361
subst 17516 17518 4548 17894 17895
subst 17516 4548 4517 4553 17896
refl 17512
law 17898
subst 17515 17511 4517 17897 17899
spec 6370 3632 6371
subst 17510 17512 4524 17900 17901
subst 17510 4524 4493 4529 17902
refl 17506
law 17904
subst 17509 17505 4493 17903 17905
spec 6380 3632 6381
subst 17504 17506 4500 17906 17907
subst 17504 4500 4452 4505 17908
refl 17500
law 17910
subst 17503 17499 4452 17909 17911
spec 6390 3632 6391
subst 17498 17500 4459 17912 17913
subst 17498 4459 4428 4477 17914
refl 17494
law 17916
subst 17497 17493 4428 17915 17917
spec 6400 3632 6406
subst 17492 17494 4435 17918 17919
subst 17492 4435 4404 4440 17920
refl 17488
law 17922
subst 17491 17487 4404 17921 17923
spec 6415 3632 6416
subst 17486 17488 4411 17924 17925
subst 17486 4411 4380 4416 17926
refl 17482
law 17928
subst 17485 17481 4380 17927 17929
spec 6425 3632 6426
subst 17480 17482 4387 17930 17931
subst 17480 4387 4339 4392 17932
refl 17476
law 17934
subst 17479 17475 4339 17933 17935
spec 6435 3632 6436
subst 17474 17476 4346 17936 17937
subst 17474 4346 4315 4364 17938
refl 17470
law 17940
subst 17473 17469 4315 17939 17941
spec 6445 3632 6451
subst 17468 17470 4322 17942 17943
subst 17468 4322 4274 4327 17944
refl 17464
law 17946
subst 17467 17463 4274 17945 17947
spec 6460 3632 6461
subst 17462 17464 4281 17948 17949
subst 17462 4281 4250 4299 17950
refl 17458
law 17952
subst 17461 17457 4250 17951 17953
spec 6470 3632 6476
subst 17456 17458 4257 17954 17955
subst 17456 4257 4226 4262 17956
refl 17452
law 17958
subst 17455 17451 4226 17957 17959
spec 6485 3632 6486
subst 17450 17452 4233 17960 17961
subst 17450 4233 4202 4238 17962
refl 17446
law 17964
subst 17449 17445 4202 17963 17965
spec 6495 3632 6496
subst 17444 17446 4209 17966 17967
subst 17444 4209 4161 4214 17968
refl 17440
law 17970
subst 17443 17439 4161 17969 17971
spec 6505 3632 6506
subst 17438 17440 4168 17972 17973
subst 17438 4168 4137 4186 17974
refl 17434
law 17976
subst 17437 17433 4137 17975 17977
spec 6515 3632 6521
subst 17432 17434 4144 17978 17979
subst 17432 4144 4046 4149 17980
refl 17428
law 17982
subst 17431 17427 4046 17981 17983
spec 6530 3632 6531
subst 17426 17428 4102 17984 17985
subst 17426 4102 3545 4121 17986
refl 17422
law 17988
subst 17425 17421 3545 17987 17989
spec 6540 3632 6546
subst 17420 17422 3546 17990 17991
refl 17416
law 17993
subst 17419 17415 3546 17992 17994
spec 6555 3632 6561
subst 17414 17416 3547 17995 17996
refl 17410
law 17998
subst 17413 17409 3547 17997 17999
spec 6570 3632 6571
subst 17408 17410 3548 18000 18001
refl 17404
law 18003
subst 17407 17403 3548 18002 18004
spec 6580 3632 6586
subst 17402 17404 3549 18005 18006
refl 17398
law 18008
subst 17401 17397 3549 18007 18009
spec 6595 3632 6601
subst 17396 17398 3550 18010 18011
refl 17392
law 18013
subst 17395 17391 3550 18012 18014
spec 6610 3632 6611
subst 17390 17392 3551 18015 18016
refl 17386
law 18018
subst 17389 17385 3551 18017 18019
spec 6620 3632 6626
subst 17384 17386 3552 18020 18021
refl 17380
law 18023
subst 17383 17379 3552 18022 18024
spec 6635 3632 6636
subst 17378 17380 3553 18025 18026
refl 17374
law 18028
subst 17377 17373 3553 18027 18029
spec 6645 3632 6646
subst 17372 17374 3554 18030 18031
refl 17368
law 18033
subst 17371 17367 3554 18032 18034
spec 6655 3632 6656
subst 17366 17368 3555 18035 18036
refl 17362
law 18038
subst 17365 17361 3555 18037 18039
spec 6665 3632 6671
subst 17360 17362 3556 18040 18041
refl 17356
law 18043
subst 17359 17355 3556 18042 18044
spec 6680 3632 6681
subst 17354 17356 3557 18045 18046
refl 17350
law 18048
subst 17353 17349 3557 18047 18049
spec 6690 3632 6696
subst 17348 17350 3558 18050 18051
refl 17344
law 18053
subst 17347 17343 3558 18052 18054
spec 6705 3632 6711
subst 17342 17344 3559 18055 18056
refl 17338
law 18058
subst 17341 17337 3559 18057 18059
spec 6720 3632 6721
subst 17336 17338 3560 18060 18061
refl 17332
law 18063
subst 17335 17331 3560 18062 18064
spec 6730 3632 6736
subst 17330 17332 3561 18065 18066
refl 17326
law 18068
subst 17329 17325 3561 18067 18069
+ 17322 1
+ 51 6728
= 18071 18072
+ 51 5
+ 18074 1
+ 51 8
= 18075 18076
all 18077
spec 23 51 464
spec 18078 3629 18079
spec 18073 3632 18080
subst 17324 17326 3562 18070 18081
+ 17320 3405
+ 17322 3415
= 18084 18071
refl 18083
law 18086
subst 18085 3405 3632 7537 18087
+ 1 3415
= 3416 18089
= 3382 1
+ 3629 51
+ 3755 51
= 18093 1
+ 51 3628
+ 3426 18095
spec 3777 3628 3784
+ 3628 51
+ 3426 18098
+ 3754 51
+ 3486 18100
= 18101 3775
= 18100 1
+ 51 3627
+ 3431 18104
spec 3797 3627 3809
+ 3627 51
+ 3431 18107
+ 3753 51
+ 3639 18109
= 18110 3795
= 18109 1
+ 51 3626
+ 3431 18113
spec 3797 3626 3809
+ 3626 51
+ 3431 18116
+ 3752 51
+ 3639 18118
= 18119 3795
= 18118 1
+ 51 3625
+ 3436 18122
spec 3831 3625 3843
+ 3625 51
+ 3436 18125
+ 3751 51
+ 3644 18127
= 18128 3829
= 18127 1
+ 51 3624
+ 3440 18131
spec 3856 3624 3867
+ 3624 51
+ 3440 18134
+ 3750 51
+ 3648 18136
= 18137 3854
= 18136 1
+ 51 3623
+ 3440 18140
spec 3856 3623 3867
+ 3623 51
+ 3440 18143
+ 3749 51
+ 3648 18145
= 18146 3854
= 18145 1
+ 51 3622
+ 3444 18149
spec 3889 3622 3900
+ 3622 51
+ 3444 18152
+ 3748 51
+ 3652 18154
= 18155 3887
= 18154 1
+ 51 3621
+ 3444 18158
spec 3889 3621 3900
+ 3621 51
+ 3444 18161
+ 3747 51
+ 3652 18163
= 18164 3887
= 18163 1
+ 51 3620
+ 3444 18167
spec 3889 3620 3900
+ 3620 51
+ 3444 18170
+ 3746 51
+ 3652 18172
= 18173 3887
= 18172 1
+ 51 3619
+ 3444 18176
spec 3889 3619 3900
+ 3619 51
+ 3444 18179
+ 3745 51
+ 3652 18181
= 18182 3887
= 18181 1
+ 51 3618
+ 3448 18185
spec 3940 3618 3951
+ 3618 51
+ 3448 18188
+ 3744 51
+ 3656 18190
= 18191 3938
= 18190 1
+ 51 3617
+ 3448 18194
spec 3940 3617 3951
+ 3617 51
+ 3448 18197
+ 3743 51
+ 3656 18199
= 18200 3938
= 18199 1
+ 51 3616
+ 3451 18203
spec 3973 3616 3983
+ 3616 51
+ 3451 18206
+ 3742 51
+ 3659 18208
= 18209 3971
= 18208 1
+ 51 3615
+ 3454 18212
spec 3996 3615 4006
+ 3615 51
+ 3454 18215
+ 3741 51
+ 3662 18217
= 18218 3994
= 18217 1
+ 51 3614
+ 3454 18221
spec 3996 3614 4006
+ 3614 51
+ 3454 18224
+ 3740 51
+ 3662 18226
= 18227 3994
= 18226 1
+ 51 3613
+ 3457 18230
spec 4028 3613 4038
+ 3613 51
+ 3457 18233
+ 3739 51
+ 3665 18235
= 18236 4026
= 18235 1
+ 51 3612
+ 3460 18239
spec 4127 3612 4128
+ 3612 51
+ 3460 18242
+ 3738 51
+ 3667 18244
= 18245 4109
= 18244 1
+ 51 3611
+ 3460 18248
spec 4127 3611 4128
+ 3611 51
+ 3460 18251
+ 3737 51
+ 3667 18253
= 18254 4109
= 18253 1
+ 51 3610
+ 3462 18257
spec 4192 3610 4193
+ 3610 51
+ 3462 18260
+ 3736 51
+ 3669 18262
= 18263 4174
= 18262 1
+ 51 3609
+ 3462 18266
spec 4192 3609 4193
+ 3609 51
+ 3462 18269
+ 3735 51
+ 3669 18271
= 18272 4174
= 18271 1
+ 51 3608
+ 3462 18275
spec 4192 3608 4193
+ 3608 51
+ 3462 18278
+ 3734 51
+ 3669 18280
= 18281 4174
= 18280 1
+ 51 3607
+ 3462 18284
spec 4192 3607 4193
+ 3607 51
+ 3462 18287
+ 3733 51
+ 3669 18289
= 18290 4174
= 18289 1
+ 51 3606
+ 3464 18293
spec 4305 3606 4306
+ 3606 51
+ 3464 18296
+ 3732 51
+ 3671 18298
= 18299 4287
= 18298 1
+ 51 3605
+ 3464 18302
spec 4305 3605 4306
+ 3605 51
+ 3464 18305
+ 3731 51
+ 3671 18307
= 18308 4287
= 18307 1
+ 51 3604
+ 3466 18311
spec 4370 3604 4371
+ 3604 51
+ 3466 18314
+ 3730 51
+ 3673 18316
= 18317 4352
= 18316 1
+ 51 3603
+ 3466 18320
spec 4370 3603 4371
+ 3603 51
+ 3466 18323
+ 3729 51
+ 3673 18325
= 18326 4352
= 18325 1
+ 51 3602
+ 3466 18329
spec 4370 3602 4371
+ 3602 51
+ 3466 18332
+ 3728 51
+ 3673 18334
= 18335 4352
= 18334 1
+ 51 3601
+ 3466 18338
spec 4370 3601 4371
+ 3601 51
+ 3466 18341
+ 3727 51
+ 3673 18343
= 18344 4352
= 18343 1
+ 51 3600
+ 3468 18347
spec 4483 3600 4484
+ 3600 51
+ 3468 18350
+ 3726 51
+ 3675 18352
= 18353 4465
= 18352 1
+ 51 3599
+ 3468 18356
spec 4483 3599 4484
+ 3599 51
+ 3468 18359
+ 3725 51
+ 3675 18361
= 18362 4465
= 18361 1
+ 51 3598
+ 3468 18365
spec 4483 3598 4484
+ 3598 51
+ 3468 18368
+ 3724 51
+ 3675 18370
= 18371 4465
= 18370 1
+ 51 3597
+ 3468 18374
spec 4483 3597 4484
+ 3597 51
+ 3468 18377
+ 3723 51
+ 3675 18379
= 18380 4465
= 18379 1
+ 51 3596
+ 3468 18383
spec 4483 3596 4484
+ 3596 51
+ 3468 18386
+ 3722 51
+ 3675 18388
= 18389 4465
= 18388 1
+ 51 3595
+ 3468 18392
spec 4483 3595 4484
+ 3595 51
+ 3468 18395
+ 3721 51
+ 3675 18397
= 18398 4465
= 18397 1
+ 51 3594
+ 3468 18401
spec 4483 3594 4484
+ 3594 51
+ 3468 18404
+ 3720 51
+ 3675 18406
= 18407 4465
= 18406 1
+ 51 3593
+ 3468 18410
spec 4483 3593 4484
+ 3593 51
+ 3468 18413
+ 3719 51
+ 3675 18415
= 18416 4465
= 18415 1
+ 51 3592
+ 3470 18419
spec 4692 3592 4693
+ 3592 51
+ 3470 18422
+ 3718 51
+ 3677 18424
= 18425 4674
= 18424 1
+ 51 3591
+ 3470 18428
spec 4692 3591 4693
+ 3591 51
+ 3470 18431
+ 3717 51
+ 3677 18433
= 18434 4674
= 18433 1
+ 51 3590
+ 3470 18437
spec 4692 3590 4693
+ 3590 51
+ 3470 18440
+ 3716 51
+ 3677 18442
= 18443 4674
= 18442 1
+ 51 3589
+ 3470 18446
spec 4692 3589 4693
+ 3589 51
+ 3470 18449
+ 3715 51
+ 3677 18451
= 18452 4674
= 18451 1
+ 51 3588
+ 3472 18455
spec 4805 3588 4806
+ 3588 51
+ 3472 18458
+ 3714 51
+ 3679 18460
= 18461 4787
= 18460 1
+ 51 3587
+ 3472 18464
spec 4805 3587 4806
+ 3587 51
+ 3472 18467
+ 3713 51
+ 3679 18469
= 18470 4787
= 18469 1
+ 51 3586
+ 3474 18473
spec 4870 3586 4871
+ 3586 51
+ 3474 18476
+ 3712 51
+ 3681 18478
= 18479 4852
= 18478 1
+ 51 3585
+ 3474 18482
spec 4870 3585 4871
+ 3585 51
+ 3474 18485
+ 3711 51
+ 3681 18487
= 18488 4852
= 18487 1
+ 51 3584
+ 3474 18491
spec 4870 3584 4871
+ 3584 51
+ 3474 18494
+ 3710 51
+ 3681 18496
= 18497 4852
= 18496 1
+ 51 3583
+ 3474 18500
spec 4870 3583 4871
+ 3583 51
+ 3474 18503
+ 3709 51
+ 3681 18505
= 18506 4852
= 18505 1
+ 51 3582
+ 3476 18509
spec 4983 3582 4984
+ 3582 51
+ 3476 18512
+ 3708 51
+ 3683 18514
= 18515 4965
= 18514 1
+ 51 3581
+ 3476 18518
spec 4983 3581 4984
+ 3581 51
+ 3476 18521
+ 3707 51
+ 3683 18523
= 18524 4965
= 18523 1
+ 51 3580
+ 3478 18527
spec 5078 3580 5079
+ 3580 51
+ 3478 18530
+ 3706 51
+ 3684 18532
= 18533 5047
= 18532 1
+ 51 3579
+ 3479 18536
spec 5148 3579 5149
+ 3579 51
+ 3479 18539
+ 3705 51
+ 3685 18541
= 18542 5117
= 18541 1
+ 51 3578
+ 3479 18545
spec 5148 3578 5149
+ 3578 51
+ 3479 18548
+ 3704 51
+ 3685 18550
= 18551 5117
= 18550 1
+ 51 3577
+ 3480 18554
spec 5268 3577 5269
+ 3577 51
+ 3480 18557
+ 3703 51
+ 3686 18559
= 18560 5237
= 18559 1
+ 51 3576
+ 3481 18563
spec 5338 3576 5339
+ 3576 51
+ 3481 18566
+ 3702 51
+ 3687 18568
= 18569 5307
= 18568 1
+ 51 3575
+ 3481 18572
spec 5338 3575 5339
+ 3575 51
+ 3481 18575
+ 3701 51
+ 3687 18577
= 18578 5307
= 18577 1
+ 51 3574
+ 3482 18581
spec 5458 3574 5459
+ 3574 51
+ 3482 18584
+ 3700 51
+ 3688 18586
= 18587 5427
= 18586 1
+ 51 3573
+ 3482 18590
spec 5458 3573 5459
+ 3573 51
+ 3482 18593
+ 3699 51
+ 3688 18595
= 18596 5427
= 18595 1
+ 51 3572
+ 3482 18599
spec 5458 3572 5459
+ 3572 51
+ 3482 18602
+ 3698 51
+ 3688 18604
= 18605 5427
= 18604 1
+ 51 3571
+ 3482 18608
spec 5458 3571 5459
+ 3571 51
+ 3482 18611
+ 3697 51
+ 3688 18613
= 18614 5427
= 18613 1
+ 51 3570
+ 3483 18617
spec 5678 3570 5679
+ 3570 51
+ 3483 18620
+ 3696 51
+ 3689 18622
= 18623 5647
= 18622 1
+ 51 3569
+ 3483 18626
spec 5678 3569 5679
+ 3569 51
+ 3483 18629
+ 3695 51
+ 3689 18631
= 18632 5647
= 18631 1
+ 51 3568
+ 3484 18635
spec 5798 3568 5799
+ 3568 51
+ 3484 18638
+ 3694 51
+ 3690 18640
= 18641 5767
= 18640 1
+ 51 3567
+ 3485 18644
spec 5868 3567 5869
+ 3567 51
+ 3485 18647
+ 3693 51
+ 3691 18649
= 18650 5837
= 18649 1
+ 51 3486
+ 3485 18653
spec 5868 3486 5869
+ 3486 51
+ 3485 18656
+ 3692 51
+ 3691 18658
= 18659 5837
+ 1 3692
= 3779 18661
spec 15 3486 464
spec 18662 51 18663
refl 18657
law 18665
subst 18660 18656 18653 18664 18666
spec 5985 51 5991
subst 18652 18657 18654 18667 18668
subst 18652 18654 18644 18655 18669
refl 18648
law 18671
subst 18651 18647 18644 18670 18672
spec 6000 51 6001
subst 18643 18648 18645 18673 18674
subst 18643 18645 18635 18646 18675
refl 18639
law 18677
subst 18642 18638 18635 18676 18678
spec 6010 51 6016
subst 18634 18639 18636 18679 18680
subst 18634 18636 18626 18637 18681
refl 18630
law 18683
subst 18633 18629 18626 18682 18684
spec 6025 51 6031
subst 18625 18630 18627 18685 18686
subst 18625 18627 18617 18628 18687
refl 18621
law 18689
subst 18624 18620 18617 18688 18690
spec 6040 51 6041
subst 18616 18621 18618 18691 18692
subst 18616 18618 18608 18619 18693
refl 18612
law 18695
subst 18615 18611 18608 18694 18696
spec 6050 51 6056
subst 18607 18612 18609 18697 18698
subst 18607 18609 18599 18610 18699
refl 18603
law 18701
subst 18606 18602 18599 18700 18702
spec 6065 51 6066
subst 18598 18603 18600 18703 18704
subst 18598 18600 18590 18601 18705
refl 18594
law 18707
subst 18597 18593 18590 18706 18708
spec 6075 51 6076
subst 18589 18594 18591 18709 18710
subst 18589 18591 18581 18592 18711
refl 18585
law 18713
subst 18588 18584 18581 18712 18714
spec 6085 51 6086
subst 18580 18585 18582 18715 18716
subst 18580 18582 18572 18583 18717
refl 18576
law 18719
subst 18579 18575 18572 18718 18720
spec 6095 51 6101
subst 18571 18576 18573 18721 18722
subst 18571 18573 18563 18574 18723
refl 18567
law 18725
subst 18570 18566 18563 18724 18726
spec 6110 51 6111
subst 18562 18567 18564 18727 18728
subst 18562 18564 18554 18565 18729
refl 18558
law 18731
subst 18561 18557 18554 18730 18732
spec 6120 51 6126
subst 18553 18558 18555 18733 18734
subst 18553 18555 18545 18556 18735
refl 18549
law 18737
subst 18552 18548 18545 18736 18738
spec 6135 51 6141
subst 18544 18549 18546 18739 18740
subst 18544 18546 18536 18547 18741
refl 18540
law 18743
subst 18543 18539 18536 18742 18744
spec 6150 51 6151
subst 18535 18540 18537 18745 18746
subst 18535 18537 18527 18538 18747
refl 18531
law 18749
subst 18534 18530 18527 18748 18750
spec 6160 51 6166
subst 18526 18531 18528 18751 18752
subst 18526 18528 18518 18529 18753
refl 18522
law 18755
subst 18525 18521 18518 18754 18756
spec 6175 51 6181
subst 18517 18522 18519 18757 18758
subst 18517 18519 18509 18520 18759
refl 18513
law 18761
subst 18516 18512 18509 18760 18762
spec 6190 51 6191
subst 18508 18513 18510 18763 18764
subst 18508 18510 18500 18511 18765
refl 18504
law 18767
subst 18507 18503 18500 18766 18768
spec 6200 51 6206
subst 18499 18504 18501 18769 18770
subst 18499 18501 18491 18502 18771
refl 18495
law 18773
subst 18498 18494 18491 18772 18774
spec 6215 51 6216
subst 18490 18495 18492 18775 18776
subst 18490 18492 18482 18493 18777
refl 18486
law 18779
subst 18489 18485 18482 18778 18780
spec 6225 51 6226
subst 18481 18486 18483 18781 18782
subst 18481 18483 18473 18484 18783
refl 18477
law 18785
subst 18480 18476 18473 18784 18786
spec 6235 51 6236
subst 18472 18477 18474 18787 18788
subst 18472 18474 18464 18475 18789
refl 18468
law 18791
subst 18471 18467 18464 18790 18792
spec 6245 51 6251
subst 18463 18468 18465 18793 18794
subst 18463 18465 18455 18466 18795
refl 18459
law 18797
subst 18462 18458 18455 18796 18798
spec 6260 51 6261
subst 18454 18459 18456 18799 18800
subst 18454 18456 18446 18457 18801
refl 18450
law 18803
subst 18453 18449 18446 18802 18804
spec 6270 51 6276
subst 18445 18450 18447 18805 18806
subst 18445 18447 18437 18448 18807
refl 18441
law 18809
subst 18444 18440 18437 18808 18810
spec 6285 51 6286
subst 18436 18441 18438 18811 18812
subst 18436 18438 18428 18439 18813
refl 18432
law 18815
subst 18435 18431 18428 18814 18816
spec 6295 51 6296
subst 18427 18432 18429 18817 18818
subst 18427 18429 18419 18430 18819
refl 18423
law 18821
subst 18426 18422 18419 18820 18822
spec 6305 51 6306
subst 18418 18423 18420 18823 18824
subst 18418 18420 18410 18421 18825
refl 18414
law 18827
subst 18417 18413 18410 18826 18828
spec 6315 51 6321
subst 18409 18414 18411 18829 18830
subst 18409 18411 18401 18412 18831
refl 18405
law 18833
subst 18408 18404 18401 18832 18834
spec 6330 51 6331
subst 18400 18405 18402 18835 18836
subst 18400 18402 18392 18403 18837
refl 18396
law 18839
subst 18399 18395 18392 18838 18840
spec 6340 51 6341
subst 18391 18396 18393 18841 18842
subst 18391 18393 18383 18394 18843
refl 18387
law 18845
subst 18390 18386 18383 18844 18846
spec 6350 51 6351
subst 18382 18387 18384 18847 18848
subst 18382 18384 18374 18385 18849
refl 18378
law 18851
subst 18381 18377 18374 18850 18852
spec 6360 51 6361
subst 18373 18378 18375 18853 18854
subst 18373 18375 18365 18376 18855
refl 18369
law 18857
subst 18372 18368 18365 18856 18858
spec 6370 51 6371
subst 18364 18369 18366 18859 18860
subst 18364 18366 18356 18367 18861
refl 18360
law 18863
subst 18363 18359 18356 18862 18864
spec 6380 51 6381
subst 18355 18360 18357 18865 18866
subst 18355 18357 18347 18358 18867
refl 18351
law 18869
subst 18354 18350 18347 18868 18870
spec 6390 51 6391
subst 18346 18351 18348 18871 18872
subst 18346 18348 18338 18349 18873
refl 18342
law 18875
subst 18345 18341 18338 18874 18876
spec 6400 51 6406
subst 18337 18342 18339 18877 18878
subst 18337 18339 18329 18340 18879
refl 18333
law 18881
subst 18336 18332 18329 18880 18882
spec 6415 51 6416
subst 18328 18333 18330 18883 18884
subst 18328 18330 18320 18331 18885
refl 18324
law 18887
subst 18327 18323 18320 18886 18888
spec 6425 51 6426
subst 18319 18324 18321 18889 18890
subst 18319 18321 18311 18322 18891
refl 18315
law 18893
subst 18318 18314 18311 18892 18894
spec 6435 51 6436
subst 18310 18315 18312 18895 18896
subst 18310 18312 18302 18313 18897
refl 18306
law 18899
subst 18309 18305 18302 18898 18900
spec 6445 51 6451
subst 18301 18306 18303 18901 18902
subst 18301 18303 18293 18304 18903
refl 18297
law 18905
subst 18300 18296 18293 18904 18906
spec 6460 51 6461
subst 18292 18297 18294 18907 18908
subst 18292 18294 18284 18295 18909
refl 18288
law 18911
subst 18291 18287 18284 18910 18912
spec 6470 51 6476
subst 18283 18288 18285 18913 18914
subst 18283 18285 18275 18286 18915
refl 18279
law 18917
subst 18282 18278 18275 18916 18918
spec 6485 51 6486
subst 18274 18279 18276 18919 18920
subst 18274 18276 18266 18277 18921
refl 18270
law 18923
subst 18273 18269 18266 18922 18924
spec 6495 51 6496
subst 18265 18270 18267 18925 18926
subst 18265 18267 18257 18268 18927
refl 18261
law 18929
subst 18264 18260 18257 18928 18930
spec 6505 51 6506
subst 18256 18261 18258 18931 18932
subst 18256 18258 18248 18259 18933
refl 18252
law 18935
subst 18255 18251 18248 18934 18936
spec 6515 51 6521
subst 18247 18252 18249 18937 18938
subst 18247 18249 18239 18250 18939
refl 18243
law 18941
subst 18246 18242 18239 18940 18942
spec 6530 51 6531
subst 18238 18243 18240 18943 18944
subst 18238 18240 18230 18241 18945
refl 18234
law 18947
subst 18237 18233 18230 18946 18948
spec 6540 51 6546
subst 18229 18234 18231 18949 18950
subst 18229 18231 18221 18232 18951
refl 18225
law 18953
subst 18228 18224 18221 18952 18954
spec 6555 51 6561
subst 18220 18225 18222 18955 18956
subst 18220 18222 18212 18223 18957
refl 18216
law 18959
subst 18219 18215 18212 18958 18960
spec 6570 51 6571
subst 18211 18216 18213 18961 18962
subst 18211 18213 18203 18214 18963
refl 18207
law 18965
subst 18210 18206 18203 18964 18966
spec 6580 51 6586
subst 18202 18207 18204 18967 18968
subst 18202 18204 18194 18205 18969
refl 18198
law 18971
subst 18201 18197 18194 18970 18972
spec 6595 51 6601
subst 18193 18198 18195 18973 18974
subst 18193 18195 18185 18196 18975
refl 18189
law 18977
subst 18192 18188 18185 18976 18978
spec 6610 51 6611
subst 18184 18189 18186 18979 18980
subst 18184 18186 18176 18187 18981
refl 18180
law 18983
subst 18183 18179 18176 18982 18984
spec 6620 51 6626
subst 18175 18180 18177 18985 18986
subst 18175 18177 18167 18178 18987
refl 18171
law 18989
subst 18174 18170 18167 18988 18990
spec 6635 51 6636
subst 18166 18171 18168 18991 18992
subst 18166 18168 18158 18169 18993
refl 18162
law 18995
subst 18165 18161 18158 18994 18996
spec 6645 51 6646
subst 18157 18162 18159 18997 18998
subst 18157 18159 18149 18160 18999
refl 18153
law 19001
subst 18156 18152 18149 19000 19002
spec 6655 51 6656
subst 18148 18153 18150 19003 19004
subst 18148 18150 18140 18151 19005
refl 18144
law 19007
subst 18147 18143 18140 19006 19008
spec 6665 51 6671
subst 18139 18144 18141 19009 19010
subst 18139 18141 18131 18142 19011
refl 18135
law 19013
subst 18138 18134 18131 19012 19014
spec 6680 51 6681
subst 18130 18135 18132 19015 19016
subst 18130 18132 18122 18133 19017
refl 18126
law 19019
subst 18129 18125 18122 19018 19020
spec 6690 51 6696
subst 18121 18126 18123 19021 19022
subst 18121 18123 18113 18124 19023
refl 18117
law 19025
subst 18120 18116 18113 19024 19026
spec 6705 51 6711
subst 18112 18117 18114 19027 19028
subst 18112 18114 18104 18115 19029
refl 18108
law 19031
subst 18111 18107 18104 19030 19032
spec 6720 51 6721
subst 18103 18108 18105 19033 19034
subst 18103 18105 18095 18106 19035
refl 18099
law 19037
subst 18102 18098 18095 19036 19038
spec 6730 51 6736
subst 18094 18099 18096 19039 19040
subst 18094 18096 17320 18097 19041
s 3629
= 1 18093
+ 3629 0
s 19045
+ 3755 0
s 19047
= 19048 179
add0 3629
law 19050
refl 19046
law 19052
subst 19049 19045 3629 19051 19053
addS 3629 0
law 19055
subst 18094 19046 19043 19054 19056
refl 18092
law 19058
subst 19044 18092 19043 19057 19059
= 3382 179
refl 3409
law 19062
subst 19061 3404 3629 17313 19063
subst 18091 19043 18092 19060 19064
subst 18091 18092 17320 19042 19065
refl 3410
law 19067
subst 18090 3409 17320 19066 19068
subst 3417 18083 17321 18088 19069
subst 3417 17321 3562 18082 19070
subst 3417 3562 3407 17319 19071
subst 3417 3407 3403 3421 19072
mp 3411 3412 19073
intro 19074
intro 19075
= 3384 1
* 313 253
* 2425 2432
= 19079 1
* 319 253
* 2430 2432
= 19082 1
* 319 324
+ 51 3414
* 2430 19085
* 1912 341
* 19087 19087
+ 19088 3563
= 19086 19089
= 1 305
refl 306
law 19092
subst 19091 306 0 464 19093
= 19086 1
+ 3483 3495
+ 3483 19096
+ 3480 19097
+ 3477 19098
+ 3477 19099
+ 3476 19100
+ 3476 19101
+ 3470 19102
+ 3470 19103
+ 3470 19104
+ 3470 19105
+ 3464 19106
+ 3464 19107
+ 3458 19108
+ 3457 19109
+ 3448 19110
+ 3448 19111
+ 3436 19112
+ 51 19113
+ 305 0
* 19115 1049
* 19116 19116
+ 19117 3406
+ 338 0
* 19119 341
* 19120 19120
+ 19121 3563
= 1 19122
= 19122 1
+ 3483 3486
+ 3483 19125
+ 3480 19126
+ 3476 19127
+ 3476 19128
+ 3470 19129
+ 3470 19130
+ 3470 19131
+ 3470 19132
+ 3464 19133
+ 3464 19134
+ 3457 19135
+ 3448 19136
+ 3448 19137
+ 3436 19138
+ 19139 3633
+ 3689 3692
+ 3689 19141
+ 3686 19142
+ 3683 19143
+ 3683 19144
+ 3677 19145
+ 3677 19146
+ 3677 19147
+ 3677 19148
+ 3671 19149
+ 3671 19150
+ 3665 19151
+ 3656 19152
+ 3656 19153
+ 3644 19154
+ 19155 3769
= 19156 1
+ 51 19112
+ 3436 19158
spec 3831 19112 3843
+ 19138 3633
+ 3436 19161
+ 19154 3769
+ 3644 19163
= 19164 3829
= 19163 1
+ 51 19111
+ 3448 19167
spec 3940 19111 3951
+ 19137 3633
+ 3448 19170
+ 19153 3769
+ 3656 19172
= 19173 3938
= 19172 1
+ 51 19110
+ 3448 19176
spec 3940 19110 3951
+ 19136 3633
+ 3448 19179
+ 19152 3769
+ 3656 19181
= 19182 3938
= 19181 1
+ 51 19109
+ 3457 19185
spec 4028 19109 4038
+ 19135 3633
+ 3457 19188
+ 19151 3769
+ 3665 19190
= 19191 4026
= 19190 1
+ 3458 19107
+ 51 19194
+ 3464 19195
+ 3689 4049
+ 3689 19197
+ 3686 19198
+ 3757 19199
+ 3757 19200
+ 3683 19201
+ 3683 19202
+ 3677 19203
+ 3677 19204
+ 3677 19205
+ 3677 19206
+ 3671 19207
+ 3756 19208
+ 51 19209
+ 3671 19210
= 19211 1
+ 3464 19194
+ 51 19213
+ 3671 19209
+ 51 19215
= 19216 223
spec 4289 19107 4298
refl 19214
law 19219
subst 19217 19213 19109 19218 19220
spec 4305 19194 4306
subst 19212 19214 19185 19221 19222
+ 19134 3633
+ 3464 19224
+ 19150 3769
+ 3671 19226
= 19227 4287
= 19226 1
+ 3458 19106
+ 51 19230
+ 3464 19231
+ 3756 19207
+ 51 19233
+ 3671 19234
= 19235 1
+ 3464 19230
+ 51 19237
+ 3671 19233
+ 51 19239
= 19240 223
spec 4289 19106 4298
refl 19238
law 19243
subst 19241 19237 19194 19242 19244
spec 4305 19230 4306
subst 19236 19238 19195 19245 19246
+ 19133 3633
+ 3464 19248
+ 19149 3769
+ 3671 19250
= 19251 4287
= 19250 1
+ 3458 19105
+ 51 19254
+ 3470 19255
+ 3756 19206
+ 51 19257
+ 3677 19258
= 19259 1
+ 3470 19254
+ 51 19261
+ 3677 19257
+ 51 19263
= 19264 223
spec 4676 19105 4685
refl 19262
law 19267
subst 19265 19261 19230 19266 19268
spec 4692 19254 4693
subst 19260 19262 19231 19269 19270
+ 19132 3633
+ 3470 19272
+ 19148 3769
+ 3677 19274
= 19275 4674
= 19274 1
+ 3458 19104
+ 51 19278
+ 3470 19279
+ 3756 19205
+ 51 19281
+ 3677 19282
= 19283 1
+ 3470 19278
+ 51 19285
+ 3677 19281
+ 51 19287
= 19288 223
spec 4676 19104 4685
refl 19286
law 19291
subst 19289 19285 19254 19290 19292
spec 4692 19278 4693
subst 19284 19286 19255 19293 19294
+ 19131 3633
+ 3470 19296
+ 19147 3769
+ 3677 19298
= 19299 4674
= 19298 1
+ 3458 19103
+ 51 19302
+ 3470 19303
+ 3756 19204
+ 51 19305
+ 3677 19306
= 19307 1
+ 3470 19302
+ 51 19309
+ 3677 19305
+ 51 19311
= 19312 223
spec 4676 19103 4685
refl 19310
law 19315
subst 19313 19309 19278 19314 19316
spec 4692 19302 4693
subst 19308 19310 19279 19317 19318
+ 19130 3633
+ 3470 19320
+ 19146 3769
+ 3677 19322
= 19323 4674
= 19322 1
+ 3458 19102
+ 51 19326
+ 3470 19327
+ 3756 19203
+ 51 19329
+ 3677 19330
= 19331 1
+ 3470 19326
+ 51 19333
+ 3677 19329
+ 51 19335
= 19336 223
spec 4676 19102 4685
refl 19334
law 19339
subst 19337 19333 19302 19338 19340
spec 4692 19326 4693
subst 19332 19334 19303 19341 19342
+ 19129 3633
+ 3470 19344
+ 19145 3769
+ 3677 19346
= 19347 4674
= 19346 1
+ 3458 19101
+ 51 19350
+ 3476 19351
+ 3756 19202
+ 51 19353
+ 3683 19354
= 19355 1
+ 3476 19350
+ 51 19357
+ 3683 19353
+ 51 19359
= 19360 223
spec 4967 19101 4976
refl 19358
law 19363
subst 19361 19357 19326 19362 19364
spec 4983 19350 4984
subst 19356 19358 19327 19365 19366
+ 19128 3633
+ 3476 19368
+ 19144 3769
+ 3683 19370
= 19371 4965
= 19370 1
+ 3458 19100
+ 51 19374
+ 3476 19375
+ 3756 19201
+ 51 19377
+ 3683 19378
= 19379 1
+ 3476 19374
+ 51 19381
+ 3683 19377
+ 51 19383
= 19384 223
spec 4967 19100 4976
refl 19382
law 19387
subst 19385 19381 19350 19386 19388
spec 4983 19374 4984
subst 19380 19382 19351 19389 19390
+ 19127 3633
+ 3476 19392
+ 19143 3769
+ 3683 19394
= 19395 4965
= 19394 1
+ 3477 19097
+ 3477 19398
+ 3458 19399
+ 51 19400
+ 3480 19401
+ 3757 19198
+ 3757 19403
+ 3756 19404
+ 51 19405
+ 3686 19406
= 19407 1
+ 3480 19400
+ 51 19409
+ 3686 19405
+ 51 19411
= 19412 223
= 19411 1
+ 3480 19399
+ 3458 19415
+ 3686 19404
+ 3756 19417
= 19418 4107
= 19417 1
+ 3480 19398
+ 3477 19421
+ 3686 19403
+ 3757 19423
= 19424 5044
spec 5239 19097 5247
refl 19422
law 19427
subst 19425 19421 19099 19426 19428
spec 5239 19398 5247
subst 19420 19422 19100 19429 19430
refl 19416
law 19432
subst 19419 19415 19100 19431 19433
spec 5259 19399 5260
subst 19414 19416 19374 19434 19435
refl 19410
law 19437
subst 19413 19409 19374 19436 19438
spec 5268 19400 5269
subst 19408 19410 19375 19439 19440
+ 19126 3633
+ 3480 19442
+ 19142 3769
+ 3686 19444
= 19445 5237
= 19444 1
+ 3477 19096
+ 3477 19448
+ 3458 19449
+ 51 19450
+ 3483 19451
+ 3757 19197
+ 3757 19453
+ 3756 19454
+ 51 19455
+ 3689 19456
= 19457 1
+ 3483 19450
+ 51 19459
+ 3689 19455
+ 51 19461
= 19462 223
= 19461 1
+ 3483 19449
+ 3458 19465
+ 3689 19454
+ 3756 19467
= 19468 4107
= 19467 1
+ 3483 19448
+ 3477 19471
+ 3689 19453
+ 3757 19473
= 19474 5044
spec 5649 19096 5657
refl 19472
law 19477
subst 19475 19471 19398 19476 19478
spec 5649 19448 5657
subst 19470 19472 19399 19479 19480
refl 19466
law 19482
subst 19469 19465 19399 19481 19483
spec 5669 19449 5670
subst 19464 19466 19400 19484 19485
refl 19460
law 19487
subst 19463 19459 19400 19486 19488
spec 5678 19450 5679
subst 19458 19460 19401 19489 19490
+ 19125 3633
+ 3483 19492
+ 19141 3769
+ 3689 19494
= 19495 5647
= 19494 1
+ 3483 5881
+ 3689 5886
= 19499 1
+ 3483 5880
+ 51 19501
+ 3689 5885
+ 51 19503
= 19504 223
= 19503 1
+ 3483 5879
+ 3458 19507
+ 3689 5884
+ 3756 19509
= 19510 4107
= 19509 1
+ 3483 5878
+ 3477 19513
+ 3689 5883
+ 3757 19515
= 19516 5044
spec 5649 3495 5657
refl 19514
law 19519
subst 19517 19513 19448 19518 19520
spec 5649 5878 5657
subst 19512 19514 19449 19521 19522
refl 19508
law 19524
subst 19511 19507 19449 19523 19525
spec 5669 5879 5670
subst 19506 19508 19450 19526 19527
refl 19502
law 19529
subst 19505 19501 19450 19528 19530
spec 5678 5880 5679
subst 19500 19502 19451 19531 19532
+ 3483 5922
+ 3689 5924
= 19535 5647
refl 19534
law 19537
subst 19536 5922 5881 5979 19538
+ 19141 1
+ 3689 3779
= 19540 19541
spec 6029 3486 6030
spec 19542 3633 19543
subst 19497 19534 19498 19539 19544
subst 19497 19498 19451 19533 19545
refl 19493
law 19547
subst 19496 19492 19451 19546 19548
+ 19142 1
+ 3689 19540
= 19550 19551
spec 6029 19125 6030
spec 19552 3633 19553
subst 19447 19493 19452 19549 19554
subst 19447 19452 19401 19491 19555
refl 19443
law 19557
subst 19446 19442 19401 19556 19558
+ 19143 1
+ 3686 19550
= 19560 19561
spec 6124 19126 6125
spec 19562 3633 19563
subst 19397 19443 19402 19559 19564
subst 19397 19402 19375 19441 19565
refl 19393
law 19567
subst 19396 19392 19375 19566 19568
+ 19144 1
+ 3683 19560
= 19570 19571
spec 6179 19127 6180
spec 19572 3633 19573
subst 19373 19393 19376 19569 19574
subst 19373 19376 19351 19391 19575
refl 19369
law 19577
subst 19372 19368 19351 19576 19578
+ 19145 1
+ 3683 19570
= 19580 19581
spec 6179 19128 6180
spec 19582 3633 19583
subst 19349 19369 19352 19579 19584
subst 19349 19352 19327 19367 19585
refl 19345
law 19587
subst 19348 19344 19327 19586 19588
+ 19146 1
+ 3677 19580
= 19590 19591
spec 6274 19129 6275
spec 19592 3633 19593
subst 19325 19345 19328 19589 19594
subst 19325 19328 19303 19343 19595
refl 19321
law 19597
subst 19324 19320 19303 19596 19598
+ 19147 1
+ 3677 19590
= 19600 19601
spec 6274 19130 6275
spec 19602 3633 19603
subst 19301 19321 19304 19599 19604
subst 19301 19304 19279 19319 19605
refl 19297
law 19607
subst 19300 19296 19279 19606 19608
+ 19148 1
+ 3677 19600
= 19610 19611
spec 6274 19131 6275
spec 19612 3633 19613
subst 19277 19297 19280 19609 19614
subst 19277 19280 19255 19295 19615
refl 19273
law 19617
subst 19276 19272 19255 19616 19618
+ 19149 1
+ 3677 19610
= 19620 19621
spec 6274 19132 6275
spec 19622 3633 19623
subst 19253 19273 19256 19619 19624
subst 19253 19256 19231 19271 19625
refl 19249
law 19627
subst 19252 19248 19231 19626 19628
+ 19150 1
+ 3671 19620
= 19630 19631
spec 6449 19133 6450
spec 19632 3633 19633
subst 19229 19249 19232 19629 19634
subst 19229 19232 19195 19247 19635
refl 19225
law 19637
subst 19228 19224 19195 19636 19638
+ 19151 1
+ 3671 19630
= 19640 19641
spec 6449 19134 6450
spec 19642 3633 19643
subst 19193 19225 19196 19639 19644
subst 19193 19196 19185 19223 19645
refl 19189
law 19647
subst 19192 19188 19185 19646 19648
+ 19152 1
+ 3665 19640
= 19650 19651
spec 6544 19135 6545
spec 19652 3633 19653
subst 19184 19189 19186 19649 19654
subst 19184 19186 19176 19187 19655
refl 19180
law 19657
subst 19183 19179 19176 19656 19658
+ 19153 1
+ 3656 19650
= 19660 19661
spec 6599 19136 6600
spec 19662 3633 19663
subst 19175 19180 19177 19659 19664
subst 19175 19177 19167 19178 19665
refl 19171
law 19667
subst 19174 19170 19167 19666 19668
+ 19154 1
+ 3656 19660
= 19670 19671
spec 6599 19137 6600
spec 19672 3633 19673
subst 19166 19171 19168 19669 19674
subst 19166 19168 19158 19169 19675
refl 19162
law 19677
subst 19165 19161 19158 19676 19678
+ 19155 1
+ 3644 19670
= 19680 19681
spec 6694 19138 6695
spec 19682 3633 19683
subst 19157 19162 19159 19679 19684
subst 19157 19159 19114 19160 19685
+ 19139 3406
+ 19155 3563
= 19688 19680
refl 19687
law 19690
subst 19689 3406 3633 7540 19691
= 19122 7544
= 19121 1
* 1129 1129
* 1146 1146
= 19696 1
+ 3464 3470
+ 3448 19698
+ 3436 19699
+ 3464 19132
+ 3457 19701
+ 3448 19702
+ 19700 19703
+ 3671 3677
+ 3656 19705
+ 3644 19706
+ 3671 19148
+ 3665 19708
+ 3656 19709
+ 19707 19710
= 19711 1
+ 19699 19703
+ 3436 19713
+ 19706 19710
+ 3644 19715
= 19716 3829
= 19715 1
+ 19698 19703
+ 3448 19719
+ 19705 19710
+ 3656 19721
= 19722 3938
= 19721 1
+ 3457 19134
+ 3448 19725
+ 3464 19726
+ 3665 19150
+ 3656 19728
+ 3671 19729
= 19730 1
+ 3464 19725
+ 3448 19732
+ 3671 19728
+ 3656 19734
= 19735 3938
spec 9065 19134 9066
refl 19733
law 19738
subst 19736 19732 19136 19737 19739
spec 9097 19725 9098
subst 19731 19733 19137 19740 19741
+ 3470 19703
+ 3464 19743
+ 3677 19710
+ 3671 19745
= 19746 4287
= 19745 1
+ 3470 19702
+ 3448 19749
+ 3677 19709
+ 3656 19751
= 19752 3938
= 19751 1
+ 3470 19701
+ 3457 19755
+ 3677 19708
+ 3665 19757
= 19758 4026
spec 9496 19132 9497
refl 19756
law 19761
subst 19759 19755 19134 19760 19762
spec 9528 19701 9529
subst 19754 19756 19725 19763 19764
refl 19750
law 19766
subst 19753 19749 19725 19765 19767
spec 9560 19702 9561
subst 19748 19750 19726 19768 19769
refl 19744
law 19771
subst 19747 19743 19726 19770 19772
+ 19705 1
= 19774 9495
spec 6449 3470 6450
spec 19775 19703 19776
subst 19724 19744 19727 19773 19777
subst 19724 19727 19137 19742 19778
refl 19720
law 19780
subst 19723 19719 19137 19779 19781
+ 19706 1
+ 3656 19774
= 19783 19784
spec 6599 19698 6600
spec 19785 19703 19786
subst 19718 19720 19138 19782 19787
refl 19714
law 19789
subst 19717 19713 19138 19788 19790
+ 19707 1
+ 3644 19783
= 19792 19793
spec 6694 19699 6695
spec 19794 19703 19795
subst 19712 19714 19139 19791 19796
* 1089 1129
* 1128 1129
+ 19798 19799
* 1139 1146
* 1145 1146
+ 19801 19802
= 19803 1
+ 19700 19799
+ 19707 19802
= 19806 19792
= 19802 1
+ 3470 3476
+ 3457 19809
+ 3448 19810
+ 3470 19128
+ 3470 19812
+ 3464 19813
+ 19811 19814
+ 3677 3683
+ 3665 19816
+ 3656 19817
+ 3677 19144
+ 3677 19819
+ 3671 19820
+ 19818 19821
= 19822 1
+ 19810 19814
+ 3448 19824
+ 19817 19821
+ 3656 19826
= 19827 3938
= 19826 1
+ 19809 19814
+ 3457 19830
+ 19816 19821
+ 3665 19832
= 19833 4026
= 19832 1
+ 3464 19131
+ 3470 19836
spec 9496 19131 9497
+ 3476 19814
+ 3470 19839
+ 3683 19821
+ 3677 19841
= 19842 4674
= 19841 1
+ 3476 19813
+ 3464 19845
+ 3683 19820
+ 3671 19847
= 19848 4287
= 19847 1
+ 3476 19812
+ 3470 19851
+ 3683 19819
+ 3677 19853
= 19854 4674
spec 11167 19128 11168
refl 19852
law 19857
subst 19855 19851 19130 19856 19858
spec 11167 19812 11168
subst 19850 19852 19131 19859 19860
refl 19846
law 19862
subst 19849 19845 19131 19861 19863
spec 11219 19813 11220
subst 19844 19846 19836 19864 19865
refl 19840
law 19867
subst 19843 19839 19836 19866 19868
+ 19816 1
= 19870 11166
spec 6274 3476 6275
spec 19871 19814 19872
subst 19835 19840 19837 19869 19873
subst 19835 19837 19701 19838 19874
refl 19831
law 19876
subst 19834 19830 19701 19875 19877
+ 19817 1
+ 3665 19870
= 19879 19880
spec 6544 19809 6545
spec 19881 19814 19882
subst 19829 19831 19702 19878 19883
refl 19825
law 19885
subst 19828 19824 19702 19884 19886
+ 19818 1
+ 3656 19879
= 19888 19889
spec 6599 19810 6600
spec 19890 19814 19891
subst 19823 19825 19703 19887 19892
* 1093 1129
* 1127 1129
+ 19894 19895
* 1141 1146
* 1144 1146
+ 19897 19898
= 19899 1
+ 19811 19895
+ 19818 19898
= 19902 19888
= 19898 1
+ 3480 3483
+ 3470 19905
+ 3464 19906
+ 3476 19125
+ 3470 19908
+ 19907 19909
+ 3686 3689
+ 3677 19911
+ 3671 19912
+ 3683 19141
+ 3677 19914
+ 19913 19915
= 19916 1
+ 19906 19909
+ 3464 19918
+ 19912 19915
+ 3671 19920
= 19921 4287
= 19920 1
+ 19905 19909
+ 3470 19924
+ 19911 19915
+ 3677 19926
= 19927 4674
= 19926 1
+ 3476 19126
+ 3470 19930
+ 3480 19931
+ 3683 19142
+ 3677 19933
+ 3686 19934
= 19935 1
+ 3480 19930
+ 3470 19937
+ 3686 19933
+ 3677 19939
= 19940 4674
spec 12571 19126 12572
refl 19938
law 19943
subst 19941 19937 19128 19942 19944
spec 12602 19930 12603
subst 19936 19938 19812 19945 19946
+ 3483 19909
+ 3480 19948
+ 3689 19915
+ 3686 19950
= 19951 5237
= 19950 1
+ 3483 19908
+ 3470 19954
+ 3689 19914
+ 3677 19956
= 19957 4674
spec 12833 19125 12834
refl 19955
law 19960
subst 19958 19954 19930 19959 19961
spec 12865 19908 12866
subst 19953 19955 19931 19962 19963
refl 19949
law 19965
subst 19952 19948 19931 19964 19966
+ 19911 1
+ 3686 5647
= 19968 19969
spec 6124 3483 6125
spec 19970 19909 19971
subst 19929 19949 19932 19967 19972
subst 19929 19932 19812 19947 19973
refl 19925
law 19975
subst 19928 19924 19812 19974 19976
+ 19912 1
+ 3677 19968
= 19978 19979
spec 6274 19905 6275
spec 19980 19909 19981
subst 19923 19925 19813 19977 19982
refl 19919
law 19984
subst 19922 19918 19813 19983 19985
+ 19913 1
+ 3671 19978
= 19987 19988
spec 6449 19906 6450
spec 19989 19909 19990
subst 19917 19919 19814 19986 19991
* 1095 1129
* 1097 1129
+ 19993 19994
* 1142 1146
* 1143 1146
+ 19996 19997
= 19998 1
+ 19907 19994
+ 19913 19997
= 20001 19987
= 19997 1
* 1097 1128
+ 13428 20004
* 1143 1145
+ 13431 20006
= 20007 1
+ 3470 20004
+ 3677 20006
= 20010 4674
= 20006 1
* 1097 1127
+ 13450 20013
* 1143 1144
+ 13453 20015
= 20016 1
+ 3476 20013
+ 3683 20015
= 20019 4965
= 20015 1
+ 13472 13484
+ 13475 13487
= 20023 1
+ 3483 13484
+ 3689 13487
= 20026 5647
refl 20025
law 20028
subst 20027 13484 3486 13584 20029
= 20023 13588
refl 20022
law 20032
subst 20031 13472 3483 13811 20033
subst 20024 20025 19125 20030 20034
spec 13818 1097 13819
subst 20021 20022 19125 20035 20036
refl 20018
law 20038
subst 20020 20013 19125 20037 20039
+ 1 20015
= 20016 20041
refl 20014
law 20043
subst 20042 13450 3476 14041 20044
subst 20017 20018 19908 20040 20045
spec 14048 1127 14049
subst 20012 20014 19908 20046 20047
refl 20009
law 20049
subst 20011 20004 19908 20048 20050
+ 1 20006
= 20007 20052
refl 20005
law 20054
subst 20053 13428 3470 14238 20055
subst 20008 20009 19909 20051 20056
spec 14245 1128 14246
subst 20003 20005 19909 20057 20058
refl 20000
law 20060
subst 20002 19994 19909 20059 20061
+ 1 19997
= 19998 20063
= 19996 1
* 1095 1128
+ 15151 20066
* 1142 1145
+ 15154 20068
= 20069 1
+ 3464 20066
+ 3671 20068
= 20072 4287
= 20068 1
* 1095 1127
+ 15173 20075
* 1142 1144
+ 15176 20077
= 20078 1
+ 3470 20075
+ 3677 20077
= 20081 4674
= 20077 1
+ 15195 15207
+ 15198 15210
= 20085 1
+ 3480 15207
+ 3686 15210
= 20088 5237
refl 20087
law 20090
subst 20089 15207 3483 15264 20091
= 20085 15268
refl 20084
law 20094
subst 20093 15195 3480 15365 20095
subst 20086 20087 19905 20092 20096
spec 15372 1097 15373
subst 20083 20084 19905 20097 20098
refl 20080
law 20100
subst 20082 20075 19905 20099 20101
+ 1 20077
= 20078 20103
refl 20076
law 20105
subst 20104 15173 3470 15478 20106
subst 20079 20080 19906 20102 20107
spec 15485 1127 15486
subst 20074 20076 19906 20108 20109
refl 20071
law 20111
subst 20073 20066 19906 20110 20112
+ 1 20068
= 20069 20114
refl 20067
law 20116
subst 20115 15151 3464 15601 20117
subst 20070 20071 19907 20113 20118
spec 15608 1128 15609
subst 20065 20067 19907 20119 20120
refl 19995
law 20122
subst 20064 19993 19907 20121 20123
subst 19999 20000 19910 20062 20124
* 1144 1
+ 15259 13579
= 20126 20127
spec 15692 1097 15693
spec 20128 1129 20129
subst 19904 19995 19910 20125 20130
subst 19904 19910 19814 19992 20131
refl 19901
law 20133
subst 19903 19895 19814 20132 20134
+ 1 19898
= 19899 20136
= 19897 1
* 1093 1128
+ 16177 20139
* 1141 1145
+ 16180 20141
= 20142 1
+ 3448 20139
+ 3656 20141
= 20145 3938
= 20141 1
* 1093 1127
+ 16199 20148
* 1141 1144
+ 16202 20150
= 20151 1
+ 3457 20148
+ 3665 20150
= 20154 4026
= 20150 1
+ 16221 16233
+ 16224 16236
= 20158 1
+ 3470 16233
+ 3677 16236
= 20161 4674
refl 20160
law 20163
subst 20162 16233 3476 16254 20164
= 20158 16258
refl 20157
law 20167
subst 20166 16221 3470 16299 20168
subst 20159 20160 19809 20165 20169
spec 16306 1097 16307
subst 20156 20157 19809 20170 20171
refl 20153
law 20173
subst 20155 20148 19809 20172 20174
+ 1 20150
= 20151 20176
refl 20149
law 20178
subst 20177 16199 3457 16347 20179
subst 20152 20153 19810 20175 20180
spec 16354 1127 16355
subst 20147 20149 19810 20181 20182
refl 20144
law 20184
subst 20146 20139 19810 20183 20185
+ 1 20141
= 20142 20187
refl 20140
law 20189
subst 20188 16177 3448 16395 20190
subst 20143 20144 19811 20186 20191
spec 16402 1128 16403
subst 20138 20140 19811 20192 20193
refl 19896
law 20195
subst 20137 19894 19811 20194 20196
subst 19900 19901 19815 20135 20197
* 1145 1
+ 16249 20126
= 20199 20200
spec 16440 1127 16441
spec 20201 1129 20202
subst 19808 19896 19815 20198 20203
subst 19808 19815 19703 19893 20204
refl 19805
law 20206
subst 19807 19799 19703 20205 20207
+ 1 19802
= 19803 20209
= 19801 1
* 1089 1128
+ 16749 20212
* 1139 1145
+ 16752 20214
= 20215 1
+ 3436 20212
+ 3644 20214
= 20218 3829
= 20214 1
* 1089 1127
+ 16771 20221
* 1139 1144
+ 16774 20223
= 20224 1
+ 3448 20221
+ 3656 20223
= 20227 3938
= 20223 1
+ 16793 16805
+ 16796 16808
= 20231 1
+ 3464 16805
+ 3671 16808
= 20234 4287
refl 20233
law 20236
subst 20235 16805 3470 16826 20237
= 20231 16830
refl 20230
law 20240
subst 20239 16793 3464 16871 20241
subst 20232 20233 19698 20238 20242
spec 16878 1097 16879
subst 20229 20230 19698 20243 20244
refl 20226
law 20246
subst 20228 20221 19698 20245 20247
+ 1 20223
= 20224 20249
refl 20222
law 20251
subst 20250 16771 3448 16919 20252
subst 20225 20226 19699 20248 20253
spec 16926 1127 16927
subst 20220 20222 19699 20254 20255
refl 20217
law 20257
subst 20219 20212 19699 20256 20258
+ 1 20214
= 20215 20260
refl 20213
law 20262
subst 20261 16749 3436 16967 20263
subst 20216 20217 19700 20259 20264
spec 16974 1128 16975
subst 20211 20213 19700 20265 20266
refl 19800
law 20268
subst 20210 19798 19700 20267 20269
subst 19804 19805 19704 20208 20270
* 1146 1
+ 16821 20199
= 20272 20273
spec 17012 1128 17013
spec 20274 1129 20275
subst 19697 19800 19704 20271 20276
subst 19697 19704 19139 19797 20277
* 1129 19116
* 1146 19120
= 20280 20272
= 19120 1
* 305 1049
* 338 341
= 20284 1359
refl 20283
law 20286
subst 20285 1049 1113 1906 20287
= 19120 1910
add0 305
law 20290
refl 19116
law 20292
subst 20289 19115 305 20291 20293
subst 20282 20283 1311 20288 20294
subst 20282 1311 1129 1535 20295
refl 20279
law 20297
subst 20281 19116 1129 20296 20298
* 1 19120
= 19121 20300
refl 19117
law 20302
subst 20301 19116 1129 20296 20303
subst 19694 20279 19695 20299 20304
subst 19694 19695 19139 20278 20305
refl 19118
law 20307
subst 19693 19117 19139 20306 20308
subst 19124 19687 19140 19692 20309
subst 19124 19140 19114 19686 20310
subst 19123 19118 19114 20311 20308
+ 51 3493
+ 51 6747
* 20313 20314
+ 51 3764
+ 51 6751
* 20316 20317
= 20318 1
+ 3486 3493
+ 3483 20320
+ 3483 20321
+ 3480 20322
+ 3476 20323
+ 3476 20324
+ 3470 20325
+ 3470 20326
+ 3470 20327
+ 3470 20328
+ 3464 20329
+ 3464 20330
+ 3457 20331
+ 3448 20332
+ 3448 20333
+ 3436 20334
+ 20314 20335
+ 3692 3764
+ 3689 20337
+ 3689 20338
+ 3686 20339
+ 3683 20340
+ 3683 20341
+ 3677 20342
+ 3677 20343
+ 3677 20344
+ 3677 20345
+ 3671 20346
+ 3671 20347
+ 3665 20348
+ 3656 20349
+ 3656 20350
+ 3644 20351
+ 20317 20352
= 20353 1
+ 6747 20335
+ 51 20355
+ 6751 20352
+ 51 20357
= 20358 223
= 20357 1
+ 3457 19108
+ 3448 20361
+ 3448 20362
+ 3436 20363
+ 3458 20364
+ 3671 19208
+ 3665 20366
+ 3656 20367
+ 3656 20368
+ 3644 20369
+ 3756 20370
= 20371 1
+ 3458 20363
+ 3436 20373
+ 3756 20369
+ 3644 20375
= 20376 3829
= 20375 1
+ 3458 20362
+ 3448 20379
+ 3756 20368
+ 3656 20381
= 20382 3938
= 20381 1
+ 3458 20361
+ 3448 20385
+ 3756 20367
+ 3656 20387
= 20388 3938
+ 3756 4026
+ 3665 4107
= 20390 20391
* 17 969
* 17 20393
+ 20394 8
+ 20394 1
+ 5 20396
= 20395 20397
all 20398
spec 34 3458 464
spec 20399 3457 20400
spec 20392 19108 20401
refl 20386
law 20403
subst 20389 20385 19110 20402 20404
+ 3756 3938
+ 3656 4107
= 20406 20407
spec 20399 3448 20400
spec 20408 20361 20409
subst 20384 20386 19111 20405 20410
refl 20380
law 20412
subst 20383 20379 19111 20411 20413
spec 20408 20362 20409
subst 20378 20380 19112 20414 20415
refl 20374
law 20417
subst 20377 20373 19112 20416 20418
+ 3756 3829
+ 3644 4107
= 20420 20421
spec 20399 3436 20400
spec 20422 20363 20423
subst 20372 20374 19113 20419 20424
+ 6746 20335
+ 3458 20426
+ 6750 20352
+ 3756 20428
= 20429 4107
= 20428 1
+ 3476 19099
+ 3476 20432
+ 3470 20433
+ 3470 20434
+ 3470 20435
+ 3470 20436
+ 3464 20437
+ 3464 20438
+ 3457 20439
+ 3448 20440
+ 3448 20441
+ 3436 20442
+ 3477 20443
+ 3683 19200
+ 3683 20445
+ 3677 20446
+ 3677 20447
+ 3677 20448
+ 3677 20449
+ 3671 20450
+ 3671 20451
+ 3665 20452
+ 3656 20453
+ 3656 20454
+ 3644 20455
+ 3757 20456
= 20457 1
+ 3477 20442
+ 3436 20459
+ 3757 20455
+ 3644 20461
= 20462 3829
= 20461 1
+ 3477 20441
+ 3448 20465
+ 3757 20454
+ 3656 20467
= 20468 3938
= 20467 1
+ 3477 20440
+ 3448 20471
+ 3757 20453
+ 3656 20473
= 20474 3938
= 20473 1
+ 3477 20439
+ 3457 20477
+ 3757 20452
+ 3665 20479
= 20480 4026
= 20479 1
+ 3477 20438
+ 3464 20483
+ 3757 20451
+ 3671 20485
= 20486 4287
= 20485 1
+ 3477 20437
+ 3464 20489
+ 3757 20450
+ 3671 20491
= 20492 4287
= 20491 1
+ 3477 20436
+ 3470 20495
+ 3757 20449
+ 3677 20497
= 20498 4674
= 20497 1
+ 3477 20435
+ 3470 20501
+ 3757 20448
+ 3677 20503
= 20504 4674
= 20503 1
+ 3477 20434
+ 3470 20507
+ 3757 20447
+ 3677 20509
= 20510 4674
= 20509 1
+ 3477 20433
+ 3470 20513
+ 3757 20446
+ 3677 20515
= 20516 4674
= 20515 1
+ 3477 20432
+ 3476 20519
+ 3757 20445
+ 3683 20521
= 20522 4965
+ 3757 4965
+ 3683 5044
= 20524 20525
* 107 969
* 17 20527
+ 20528 8
+ 20528 1
+ 5 20530
= 20529 20531
all 20532
spec 34 3477 464
spec 20533 3476 20534
spec 20526 19099 20535
refl 20520
law 20537
subst 20523 20519 19101 20536 20538
spec 20526 20432 20535
subst 20518 20520 19102 20539 20540
refl 20514
law 20542
subst 20517 20513 19102 20541 20543
+ 3757 4674
+ 3677 5044
= 20545 20546
spec 20533 3470 20534
spec 20547 20433 20548
subst 20512 20514 19103 20544 20549
refl 20508
law 20551
subst 20511 20507 19103 20550 20552
spec 20547 20434 20548
subst 20506 20508 19104 20553 20554
refl 20502
law 20556
subst 20505 20501 19104 20555 20557
spec 20547 20435 20548
subst 20500 20502 19105 20558 20559
refl 20496
law 20561
subst 20499 20495 19105 20560 20562
spec 20547 20436 20548
subst 20494 20496 19106 20563 20564
refl 20490
law 20566
subst 20493 20489 19106 20565 20567
+ 3757 4287
+ 3671 5044
= 20569 20570
spec 20533 3464 20534
spec 20571 20437 20572
subst 20488 20490 19107 20568 20573
refl 20484
law 20575
subst 20487 20483 19107 20574 20576
spec 20571 20438 20572
subst 20482 20484 19108 20577 20578
refl 20478
law 20580
subst 20481 20477 19108 20579 20581
+ 3757 4026
+ 3665 5044
= 20583 20584
spec 20533 3457 20534
spec 20585 20439 20586
subst 20476 20478 20361 20582 20587
refl 20472
law 20589
subst 20475 20471 20361 20588 20590
+ 3757 3938
+ 3656 5044
= 20592 20593
spec 20533 3448 20534
spec 20594 20440 20595
subst 20470 20472 20362 20591 20596
refl 20466
law 20598
subst 20469 20465 20362 20597 20599
spec 20594 20441 20595
subst 20464 20466 20363 20600 20601
refl 20460
law 20603
subst 20463 20459 20363 20602 20604
+ 3757 3829
+ 3644 5044
= 20606 20607
spec 20533 3436 20534
spec 20608 20442 20609
subst 20458 20460 20364 20605 20610
+ 6745 20335
+ 3477 20612
+ 6749 20352
+ 3757 20614
= 20615 5044
= 20614 1
+ 3476 19098
+ 3476 20618
+ 3470 20619
+ 3470 20620
+ 3470 20621
+ 3470 20622
+ 3464 20623
+ 3464 20624
+ 3457 20625
+ 3448 20626
+ 3448 20627
+ 3436 20628
+ 3477 20629
+ 3683 19199
+ 3683 20631
+ 3677 20632
+ 3677 20633
+ 3677 20634
+ 3677 20635
+ 3671 20636
+ 3671 20637
+ 3665 20638
+ 3656 20639
+ 3656 20640
+ 3644 20641
+ 3757 20642
= 20643 1
+ 3477 20628
+ 3436 20645
+ 3757 20641
+ 3644 20647
= 20648 3829
= 20647 1
+ 3477 20627
+ 3448 20651
+ 3757 20640
+ 3656 20653
= 20654 3938
= 20653 1
+ 3477 20626
+ 3448 20657
+ 3757 20639
+ 3656 20659
= 20660 3938
= 20659 1
+ 3477 20625
+ 3457 20663
+ 3757 20638
+ 3665 20665
= 20666 4026
= 20665 1
+ 3477 20624
+ 3464 20669
+ 3757 20637
+ 3671 20671
= 20672 4287
= 20671 1
+ 3477 20623
+ 3464 20675
+ 3757 20636
+ 3671 20677
= 20678 4287
= 20677 1
+ 3477 20622
+ 3470 20681
+ 3757 20635
+ 3677 20683
= 20684 4674
= 20683 1
+ 3477 20621
+ 3470 20687
+ 3757 20634
+ 3677 20689
= 20690 4674
= 20689 1
+ 3477 20620
+ 3470 20693
+ 3757 20633
+ 3677 20695
= 20696 4674
= 20695 1
+ 3477 20619
+ 3470 20699
+ 3757 20632
+ 3677 20701
= 20702 4674
= 20701 1
+ 3477 20618
+ 3476 20705
+ 3757 20631
+ 3683 20707
= 20708 4965
spec 20526 19098 20535
refl 20706
law 20711
subst 20709 20705 20432 20710 20712
spec 20526 20618 20535
subst 20704 20706 20433 20713 20714
refl 20700
law 20716
subst 20703 20699 20433 20715 20717
spec 20547 20619 20548
subst 20698 20700 20434 20718 20719
refl 20694
law 20721
subst 20697 20693 20434 20720 20722
spec 20547 20620 20548
subst 20692 20694 20435 20723 20724
refl 20688
law 20726
subst 20691 20687 20435 20725 20727
spec 20547 20621 20548
subst 20686 20688 20436 20728 20729
refl 20682
law 20731
subst 20685 20681 20436 20730 20732
spec 20547 20622 20548
subst 20680 20682 20437 20733 20734
refl 20676
law 20736
subst 20679 20675 20437 20735 20737
spec 20571 20623 20572
subst 20674 20676 20438 20738 20739
refl 20670
law 20741
subst 20673 20669 20438 20740 20742
spec 20571 20624 20572
subst 20668 20670 20439 20743 20744
refl 20664
law 20746
subst 20667 20663 20439 20745 20747
spec 20585 20625 20586
subst 20662 20664 20440 20748 20749
refl 20658
law 20751
subst 20661 20657 20440 20750 20752
spec 20594 20626 20595
subst 20656 20658 20441 20753 20754
refl 20652
law 20756
subst 20655 20651 20441 20755 20757
spec 20594 20627 20595
subst 20650 20652 20442 20758 20759
refl 20646
law 20761
subst 20649 20645 20442 20760 20762
spec 20608 20628 20609
subst 20644 20646 20443 20763 20764
+ 3487 20335
+ 3477 20766
+ 3758 20352
+ 3757 20768
= 20769 5044
= 20768 1
+ 3487 20334
+ 3436 20772
+ 3758 20351
+ 3644 20774
= 20775 3829
= 20774 1
+ 3487 20333
+ 3448 20778
+ 3758 20350
+ 3656 20780
= 20781 3938
= 20780 1
+ 3487 20332
+ 3448 20784
+ 3758 20349
+ 3656 20786
= 20787 3938
= 20786 1
+ 3487 20331
+ 3457 20790
+ 3758 20348
+ 3665 20792
= 20793 4026
= 20792 1
+ 3487 20330
+ 3464 20796
+ 3758 20347
+ 3671 20798
= 20799 4287
= 20798 1
+ 3487 20329
+ 3464 20802
+ 3758 20346
+ 3671 20804
= 20805 4287
= 20804 1
+ 3487 20328
+ 3470 20808
+ 3758 20345
+ 3677 20810
= 20811 4674
= 20810 1
+ 3487 20327
+ 3470 20814
+ 3758 20344
+ 3677 20816
= 20817 4674
= 20816 1
+ 3487 20326
+ 3470 20820
+ 3758 20343
+ 3677 20822
= 20823 4674
= 20822 1
+ 3487 20325
+ 3470 20826
+ 3758 20342
+ 3677 20828
= 20829 4674
= 20828 1
+ 3487 20324
+ 3476 20832
+ 3758 20341
+ 3683 20834
= 20835 4965
= 20834 1
+ 3487 20323
+ 3476 20838
+ 3758 20340
+ 3683 20840
= 20841 4965
= 20840 1
+ 3487 20322
+ 3480 20844
+ 3758 20339
+ 3686 20846
= 20847 5237
= 20846 1
+ 3487 20321
+ 3483 20850
+ 3758 20338
+ 3689 20852
= 20853 5647
= 20852 1
+ 3487 20320
+ 3483 20856
+ 3758 20337
+ 3689 20858
= 20859 5647
+ 3758 3779
+ 3692 6782
= 20861 20862
* 107 20527
+ 20864 8
+ 20864 1
+ 5 20866
= 20865 20867
all 20868
spec 34 3487 464
spec 20869 3486 20870
spec 20863 3493 20871
refl 20857
law 20873
subst 20860 20856 3495 20872 20874
+ 3758 5647
+ 3689 6782
= 20876 20877
spec 20869 3483 20870
spec 20878 20320 20879
subst 20855 20857 19096 20875 20880
refl 20851
law 20882
subst 20854 20850 19096 20881 20883
spec 20878 20321 20879
subst 20849 20851 19097 20884 20885
refl 20845
law 20887
subst 20848 20844 19097 20886 20888
+ 3758 5237
+ 3686 6782
= 20890 20891
spec 20869 3480 20870
spec 20892 20322 20893
subst 20843 20845 19098 20889 20894
refl 20839
law 20896
subst 20842 20838 19098 20895 20897
+ 3758 4965
+ 3683 6782
= 20899 20900
spec 20869 3476 20870
spec 20901 20323 20902
subst 20837 20839 20618 20898 20903
refl 20833
law 20905
subst 20836 20832 20618 20904 20906
spec 20901 20324 20902
subst 20831 20833 20619 20907 20908
refl 20827
law 20910
subst 20830 20826 20619 20909 20911
+ 3758 4674
+ 3677 6782
= 20913 20914
spec 20869 3470 20870
spec 20915 20325 20916
subst 20825 20827 20620 20912 20917
refl 20821
law 20919
subst 20824 20820 20620 20918 20920
spec 20915 20326 20916
subst 20819 20821 20621 20921 20922
refl 20815
law 20924
subst 20818 20814 20621 20923 20925
spec 20915 20327 20916
subst 20813 20815 20622 20926 20927
refl 20809
law 20929
subst 20812 20808 20622 20928 20930
spec 20915 20328 20916
subst 20807 20809 20623 20931 20932
refl 20803
law 20934
subst 20806 20802 20623 20933 20935
+ 3758 4287
+ 3671 6782
= 20937 20938
spec 20869 3464 20870
spec 20939 20329 20940
subst 20801 20803 20624 20936 20941
refl 20797
law 20943
subst 20800 20796 20624 20942 20944
spec 20939 20330 20940
subst 20795 20797 20625 20945 20946
refl 20791
law 20948
subst 20794 20790 20625 20947 20949
+ 3758 4026
+ 3665 6782
= 20951 20952
spec 20869 3457 20870
spec 20953 20331 20954
subst 20789 20791 20626 20950 20955
refl 20785
law 20957
subst 20788 20784 20626 20956 20958
+ 3758 3938
+ 3656 6782
= 20960 20961
spec 20869 3448 20870
spec 20962 20332 20963
subst 20783 20785 20627 20959 20964
refl 20779
law 20966
subst 20782 20778 20627 20965 20967
spec 20962 20333 20963
subst 20777 20779 20628 20968 20969
refl 20773
law 20971
subst 20776 20772 20628 20970 20972
+ 3758 3829
+ 3644 6782
= 20974 20975
spec 20869 3436 20870
spec 20976 20334 20977
subst 20771 20773 20629 20973 20978
refl 20767
law 20980
subst 20770 20766 20629 20979 20981
+ 6749 1
+ 3757 6782
= 20983 20984
+ 20528 5
+ 20986 1
= 20987 20529
all 20988
spec 23 3477 464
spec 20989 3487 20990
spec 20985 20335 20991
subst 20617 20767 20630 20982 20992
subst 20617 20630 20443 20765 20993
refl 20613
law 20995
subst 20616 20612 20443 20994 20996
+ 6750 1
+ 3757 20983
= 20998 20999
spec 20989 6745 20990
spec 21000 20335 21001
subst 20431 20613 20444 20997 21002
subst 20431 20444 20364 20611 21003
refl 20427
law 21005
subst 20430 20426 20364 21004 21006
+ 6751 1
+ 3756 20998
= 21008 21009
+ 20394 5
+ 21011 1
= 21012 20395
all 21013
spec 23 3458 464
spec 21014 6746 21015
spec 21010 20335 21016
subst 20360 20427 20365 21007 21017
subst 20360 20365 19113 20425 21018
refl 20356
law 21020
subst 20359 20355 19113 21019 21021
+ 20317 1
+ 51 21008
= 21023 21024
spec 18078 6747 18079
spec 21025 20335 21026
subst 20354 20356 19114 21022 21027
* 51 20314
* 3493 20314
+ 21029 21030
* 51 20317
* 3764 20317
+ 21032 21033
= 21034 1
+ 20314 21030
+ 20317 21033
= 21037 21023
= 21033 1
+ 3480 3488
+ 3464 21040
+ 3464 21041
+ 3436 21042
+ 3486 3492
+ 3483 21044
+ 3483 21045
+ 3476 21046
+ 3476 21047
+ 3470 21048
+ 3470 21049
+ 3470 21050
+ 3470 21051
+ 3457 21052
+ 3448 21053
+ 3448 21054
+ 21043 21055
+ 3686 3759
+ 3671 21057
+ 3671 21058
+ 3644 21059
+ 3692 3763
+ 3689 21061
+ 3689 21062
+ 3683 21063
+ 3683 21064
+ 3677 21065
+ 3677 21066
+ 3677 21067
+ 3677 21068
+ 3665 21069
+ 3656 21070
+ 3656 21071
+ 21060 21072
= 21073 1
+ 21042 21055
+ 3436 21075
+ 21059 21072
+ 3644 21077
= 21078 3829
= 21077 1
+ 3457 20330
+ 3448 21081
+ 3448 21082
+ 3464 21083
+ 3665 20347
+ 3656 21085
+ 3656 21086
+ 3671 21087
= 21088 1
+ 3464 21082
+ 3448 21090
+ 3671 21086
+ 3656 21092
= 21093 3938
= 21092 1
+ 3464 21081
+ 3448 21096
+ 3671 21085
+ 3656 21098
= 21099 3938
spec 9065 20330 9066
refl 21097
law 21102
subst 21100 21096 20332 21101 21103
spec 9097 21081 9098
subst 21095 21097 20333 21104 21105
refl 21091
law 21107
subst 21094 21090 20333 21106 21108
spec 9097 21082 9098
subst 21089 21091 20334 21109 21110
+ 21041 21055
+ 3464 21112
+ 21058 21072
+ 3671 21114
= 21115 4287
= 21114 1
+ 3457 20329
+ 3448 21118
+ 3448 21119
+ 3464 21120
+ 3665 20346
+ 3656 21122
+ 3656 21123
+ 3671 21124
= 21125 1
+ 3464 21119
+ 3448 21127
+ 3671 21123
+ 3656 21129
= 21130 3938
= 21129 1
+ 3464 21118
+ 3448 21133
+ 3671 21122
+ 3656 21135
= 21136 3938
spec 9065 20329 9066
refl 21134
law 21139
subst 21137 21133 21081 21138 21140
spec 9097 21118 9098
subst 21132 21134 21082 21141 21142
refl 21128
law 21144
subst 21131 21127 21082 21143 21145
spec 9097 21119 9098
subst 21126 21128 21083 21146 21147
+ 21040 21055
+ 3464 21149
+ 21057 21072
+ 3671 21151
= 21152 4287
= 21151 1
+ 3476 20322
+ 3476 21155
+ 3470 21156
+ 3470 21157
+ 3470 21158
+ 3470 21159
+ 3457 21160
+ 3448 21161
+ 3448 21162
+ 3480 21163
+ 3683 20339
+ 3683 21165
+ 3677 21166
+ 3677 21167
+ 3677 21168
+ 3677 21169
+ 3665 21170
+ 3656 21171
+ 3656 21172
+ 3686 21173
= 21174 1
+ 3480 21162
+ 3448 21176
+ 3686 21172
+ 3656 21178
= 21179 3938
= 21178 1
+ 3480 21161
+ 3448 21182
+ 3686 21171
+ 3656 21184
= 21185 3938
= 21184 1
+ 3480 21160
+ 3457 21188
+ 3686 21170
+ 3665 21190
= 21191 4026
= 21190 1
+ 3480 21159
+ 3470 21194
+ 3686 21169
+ 3677 21196
= 21197 4674
= 21196 1
+ 3480 21158
+ 3470 21200
+ 3686 21168
+ 3677 21202
= 21203 4674
= 21202 1
+ 3480 21157
+ 3470 21206
+ 3686 21167
+ 3677 21208
= 21209 4674
= 21208 1
+ 3480 21156
+ 3470 21212
+ 3686 21166
+ 3677 21214
= 21215 4674
= 21214 1
+ 3480 21155
+ 3476 21218
+ 3686 21165
+ 3683 21220
= 21221 4965
spec 12571 20322 12572
refl 21219
law 21224
subst 21222 21218 20324 21223 21225
spec 12571 21155 12572
subst 21217 21219 20325 21226 21227
refl 21213
law 21229
subst 21216 21212 20325 21228 21230
spec 12602 21156 12603
subst 21211 21213 20326 21231 21232
refl 21207
law 21234
subst 21210 21206 20326 21233 21235
spec 12602 21157 12603
subst 21205 21207 20327 21236 21237
refl 21201
law 21239
subst 21204 21200 20327 21238 21240
spec 12602 21158 12603
subst 21199 21201 20328 21241 21242
refl 21195
law 21244
subst 21198 21194 20328 21243 21245
spec 12602 21159 12603
subst 21193 21195 20329 21246 21247
refl 21189
law 21249
subst 21192 21188 20329 21248 21250
+ 3686 4026
+ 3665 5237
= 21252 21253
spec 5245 3457 5246
spec 21254 21160 21255
subst 21187 21189 21118 21251 21256
refl 21183
law 21258
subst 21186 21182 21118 21257 21259
+ 3686 3938
+ 3656 5237
= 21261 21262
spec 5245 3448 5246
spec 21263 21161 21264
subst 21181 21183 21119 21260 21265
refl 21177
law 21267
subst 21180 21176 21119 21266 21268
spec 21263 21162 21264
subst 21175 21177 21120 21269 21270
+ 3488 21055
+ 3480 21272
+ 3759 21072
+ 3686 21274
= 21275 5237
= 21274 1
+ 3488 21054
+ 3448 21278
+ 3759 21071
+ 3656 21280
= 21281 3938
= 21280 1
+ 3488 21053
+ 3448 21284
+ 3759 21070
+ 3656 21286
= 21287 3938
= 21286 1
+ 3488 21052
+ 3457 21290
+ 3759 21069
+ 3665 21292
= 21293 4026
= 21292 1
+ 3488 21051
+ 3470 21296
+ 3759 21068
+ 3677 21298
= 21299 4674
= 21298 1
+ 3488 21050
+ 3470 21302
+ 3759 21067
+ 3677 21304
= 21305 4674
= 21304 1
+ 3488 21049
+ 3470 21308
+ 3759 21066
+ 3677 21310
= 21311 4674
= 21310 1
+ 3488 21048
+ 3470 21314
+ 3759 21065
+ 3677 21316
= 21317 4674
= 21316 1
+ 3488 21047
+ 3476 21320
+ 3759 21064
+ 3683 21322
= 21323 4965
= 21322 1
+ 3488 21046
+ 3476 21326
+ 3759 21063
+ 3683 21328
= 21329 4965
= 21328 1
+ 3488 21045
+ 3483 21332
+ 3759 21062
+ 3689 21334
= 21335 5647
= 21334 1
+ 3488 21044
+ 3483 21338
+ 3759 21061
+ 3689 21340
= 21341 5647
+ 3759 3779
+ 3692 6784
= 21343 21344
spec 6792 3486 6793
spec 21345 3492 21346
refl 21339
law 21348
subst 21342 21338 20320 21347 21349
+ 3759 5647
+ 3689 6784
= 21351 21352
spec 6792 3483 6793
spec 21353 21044 21354
subst 21337 21339 20321 21350 21355
refl 21333
law 21357
subst 21336 21332 20321 21356 21358
spec 21353 21045 21354
subst 21331 21333 20322 21359 21360
refl 21327
law 21362
subst 21330 21326 20322 21361 21363
+ 3759 4965
+ 3683 6784
= 21365 21366
spec 6792 3476 6793
spec 21367 21046 21368
subst 21325 21327 21155 21364 21369
refl 21321
law 21371
subst 21324 21320 21155 21370 21372
spec 21367 21047 21368
subst 21319 21321 21156 21373 21374
refl 21315
law 21376
subst 21318 21314 21156 21375 21377
+ 3759 4674
+ 3677 6784
= 21379 21380
spec 6792 3470 6793
spec 21381 21048 21382
subst 21313 21315 21157 21378 21383
refl 21309
law 21385
subst 21312 21308 21157 21384 21386
spec 21381 21049 21382
subst 21307 21309 21158 21387 21388
refl 21303
law 21390
subst 21306 21302 21158 21389 21391
spec 21381 21050 21382
subst 21301 21303 21159 21392 21393
refl 21297
law 21395
subst 21300 21296 21159 21394 21396
spec 21381 21051 21382
subst 21295 21297 21160 21397 21398
refl 21291
law 21400
subst 21294 21290 21160 21399 21401
+ 3759 4026
+ 3665 6784
= 21403 21404
spec 6792 3457 6793
spec 21405 21052 21406
subst 21289 21291 21161 21402 21407
refl 21285
law 21409
subst 21288 21284 21161 21408 21410
+ 3759 3938
+ 3656 6784
= 21412 21413
spec 6792 3448 6793
spec 21414 21053 21415
subst 21283 21285 21162 21411 21416
refl 21279
law 21418
subst 21282 21278 21162 21417 21419
spec 21414 21054 21415
subst 21277 21279 21163 21420 21421
refl 21273
law 21423
subst 21276 21272 21163 21422 21424
+ 21057 1
+ 3686 6784
= 21426 21427
spec 6124 3488 6125
spec 21428 21055 21429
subst 21154 21273 21164 21425 21430
subst 21154 21164 21120 21271 21431
refl 21150
law 21433
subst 21153 21149 21120 21432 21434
+ 21058 1
+ 3671 21426
= 21436 21437
spec 6449 21040 6450
spec 21438 21055 21439
subst 21117 21150 21121 21435 21440
subst 21117 21121 21083 21148 21441
refl 21113
law 21443
subst 21116 21112 21083 21442 21444
+ 21059 1
+ 3671 21436
= 21446 21447
spec 6449 21041 6450
spec 21448 21055 21449
subst 21080 21113 21084 21445 21450
subst 21080 21084 20334 21111 21451
refl 21076
law 21453
subst 21079 21075 20334 21452 21454
+ 21060 1
+ 3644 21446
= 21456 21457
spec 6694 21042 6695
spec 21458 21055 21459
subst 21074 21076 20335 21455 21460
* 3488 20314
* 3492 20314
+ 21462 21463
* 3759 20317
* 3763 20317
+ 21465 21466
= 21467 1
+ 21043 21463
+ 21060 21466
= 21470 21456
= 21466 1
+ 3483 3489
+ 3470 21473
+ 3470 21474
+ 3448 21475
+ 3486 3491
+ 3483 21477
+ 3476 21478
+ 3476 21479
+ 3470 21480
+ 3470 21481
+ 3457 21482
+ 3448 21483
+ 21476 21484
+ 3689 3760
+ 3677 21486
+ 3677 21487
+ 3656 21488
+ 3692 3762
+ 3689 21490
+ 3683 21491
+ 3683 21492
+ 3677 21493
+ 3677 21494
+ 3665 21495
+ 3656 21496
+ 21489 21497
= 21498 1
+ 21475 21484
+ 3448 21500
+ 21488 21497
+ 3656 21502
= 21503 3938
= 21502 1
+ 3457 21051
+ 3448 21506
+ 3470 21507
+ 3665 21068
+ 3656 21509
+ 3677 21510
= 21511 1
+ 3470 21506
+ 3448 21513
+ 3677 21509
+ 3656 21515
= 21516 3938
spec 9528 21051 9529
refl 21514
law 21519
subst 21517 21513 21053 21518 21520
spec 9560 21506 9561
subst 21512 21514 21054 21521 21522
+ 21474 21484
+ 3470 21524
+ 21487 21497
+ 3677 21526
= 21527 4674
= 21526 1
+ 3457 21050
+ 3448 21530
+ 3470 21531
+ 3665 21067
+ 3656 21533
+ 3677 21534
= 21535 1
+ 3470 21530
+ 3448 21537
+ 3677 21533
+ 3656 21539
= 21540 3938
spec 9528 21050 9529
refl 21538
law 21543
subst 21541 21537 21506 21542 21544
spec 9560 21530 9561
subst 21536 21538 21507 21545 21546
+ 21473 21484
+ 3470 21548
+ 21486 21497
+ 3677 21550
= 21551 4674
= 21550 1
+ 3476 21045
+ 3476 21554
+ 3470 21555
+ 3470 21556
+ 3457 21557
+ 3448 21558
+ 3483 21559
+ 3683 21062
+ 3683 21561
+ 3677 21562
+ 3677 21563
+ 3665 21564
+ 3656 21565
+ 3689 21566
= 21567 1
+ 3483 21558
+ 3448 21569
+ 3689 21565
+ 3656 21571
= 21572 3938
= 21571 1
+ 3483 21557
+ 3457 21575
+ 3689 21564
+ 3665 21577
= 21578 4026
= 21577 1
+ 3483 21556
+ 3470 21581
+ 3689 21563
+ 3677 21583
= 21584 4674
= 21583 1
+ 3483 21555
+ 3470 21587
+ 3689 21562
+ 3677 21589
= 21590 4674
= 21589 1
+ 3483 21554
+ 3476 21593
+ 3689 21561
+ 3683 21595
= 21596 4965
spec 12833 21045 12834
refl 21594
law 21599
subst 21597 21593 21047 21598 21600
spec 12833 21554 12834
subst 21592 21594 21048 21601 21602
refl 21588
law 21604
subst 21591 21587 21048 21603 21605
spec 12865 21555 12866
subst 21586 21588 21049 21606 21607
refl 21582
law 21609
subst 21585 21581 21049 21608 21610
spec 12865 21556 12866
subst 21580 21582 21050 21611 21612
refl 21576
law 21614
subst 21579 21575 21050 21613 21615
+ 3689 4026
+ 3665 5647
= 21617 21618
spec 5655 3457 5656
spec 21619 21557 21620
subst 21574 21576 21530 21616 21621
refl 21570
law 21623
subst 21573 21569 21530 21622 21624
+ 3689 3938
+ 3656 5647
= 21626 21627
spec 5655 3448 5656
spec 21628 21558 21629
subst 21568 21570 21531 21625 21630
+ 3489 21484
+ 3483 21632
+ 3760 21497
+ 3689 21634
= 21635 5647
= 21634 1
+ 3489 21483
+ 3448 21638
+ 3760 21496
+ 3656 21640
= 21641 3938
= 21640 1
+ 3489 21482
+ 3457 21644
+ 3760 21495
+ 3665 21646
= 21647 4026
= 21646 1
+ 3489 21481
+ 3470 21650
+ 3760 21494
+ 3677 21652
= 21653 4674
= 21652 1
+ 3489 21480
+ 3470 21656
+ 3760 21493
+ 3677 21658
= 21659 4674
= 21658 1
+ 3489 21479
+ 3476 21662
+ 3760 21492
+ 3683 21664
= 21665 4965
= 21664 1
+ 3489 21478
+ 3476 21668
+ 3760 21491
+ 3683 21670
= 21671 4965
= 21670 1
+ 3489 21477
+ 3483 21674
+ 3760 21490
+ 3689 21676
= 21677 5647
+ 3760 3779
+ 3692 6854
= 21679 21680
spec 6862 3486 6863
spec 21681 3491 21682
refl 21675
law 21684
subst 21678 21674 21044 21683 21685
+ 3760 5647
+ 3689 6854
= 21687 21688
spec 6862 3483 6863
spec 21689 21477 21690
subst 21673 21675 21045 21686 21691
refl 21669
law 21693
subst 21672 21668 21045 21692 21694
+ 3760 4965
+ 3683 6854
= 21696 21697
spec 6862 3476 6863
spec 21698 21478 21699
subst 21667 21669 21554 21695 21700
refl 21663
law 21702
subst 21666 21662 21554 21701 21703
spec 21698 21479 21699
subst 21661 21663 21555 21704 21705
refl 21657
law 21707
subst 21660 21656 21555 21706 21708
+ 3760 4674
+ 3677 6854
= 21710 21711
spec 6862 3470 6863
spec 21712 21480 21713
subst 21655 21657 21556 21709 21714
refl 21651
law 21716
subst 21654 21650 21556 21715 21717
spec 21712 21481 21713
subst 21649 21651 21557 21718 21719
refl 21645
law 21721
subst 21648 21644 21557 21720 21722
+ 3760 4026
+ 3665 6854
= 21724 21725
spec 6862 3457 6863
spec 21726 21482 21727
subst 21643 21645 21558 21723 21728
refl 21639
law 21730
subst 21642 21638 21558 21729 21731
+ 3760 3938
+ 3656 6854
= 21733 21734
spec 6862 3448 6863
spec 21735 21483 21736
subst 21637 21639 21559 21732 21737
refl 21633
law 21739
subst 21636 21632 21559 21738 21740
+ 21486 1
= 21742 21688
spec 6029 3489 6030
spec 21743 21484 21744
subst 21553 21633 21560 21741 21745
subst 21553 21560 21531 21631 21746
refl 21549
law 21748
subst 21552 21548 21531 21747 21749
+ 21487 1
+ 3677 21742
= 21751 21752
spec 6274 21473 6275
spec 21753 21484 21754
subst 21529 21549 21532 21750 21755
subst 21529 21532 21507 21547 21756
refl 21525
law 21758
subst 21528 21524 21507 21757 21759
+ 21488 1
+ 3677 21751
= 21761 21762
spec 6274 21474 6275
spec 21763 21484 21764
subst 21505 21525 21508 21760 21765
subst 21505 21508 21054 21523 21766
refl 21501
law 21768
subst 21504 21500 21054 21767 21769
+ 21489 1
+ 3656 21761
= 21771 21772
spec 6599 21475 6600
spec 21773 21484 21774
subst 21499 21501 21055 21770 21775
* 3489 20314
* 3491 20314
+ 21777 21778
* 3760 20317
* 3762 20317
+ 21780 21781
= 21782 1
+ 21476 21778
+ 21489 21781
= 21785 21771
= 21781 1
+ 3486 3490
+ 3476 21788
+ 3476 21789
+ 3457 21790
+ 21476 21791
+ 3692 3761
+ 3683 21793
+ 3683 21794
+ 3665 21795
+ 21489 21796
= 21797 1
+ 21475 21791
+ 3448 21799
+ 21488 21796
+ 3656 21801
= 21802 3938
= 21801 1
+ 3457 21481
+ 3470 21805
spec 9528 21481 9529
+ 21474 21791
+ 3470 21808
+ 21487 21796
+ 3677 21810
= 21811 4674
= 21810 1
+ 3457 21480
+ 3470 21814
spec 9528 21480 9529
+ 21473 21791
+ 3470 21817
+ 21486 21796
+ 3677 21819
= 21820 4674
= 21819 1
+ 3476 21477
+ 3476 21823
+ 3457 21824
+ 3483 21825
+ 3683 21490
+ 3683 21827
+ 3665 21828
+ 3689 21829
= 21830 1
+ 3483 21824
+ 3457 21832
+ 3689 21828
+ 3665 21834
= 21835 4026
= 21834 1
+ 3483 21823
+ 3476 21838
+ 3689 21827
+ 3683 21840
= 21841 4965
spec 12833 21477 12834
refl 21839
law 21844
subst 21842 21838 21479 21843 21845
spec 12833 21823 12834
subst 21837 21839 21480 21846 21847
refl 21833
law 21849
subst 21836 21832 21480 21848 21850
spec 21619 21824 21620
subst 21831 21833 21814 21851 21852
+ 3489 21791
+ 3483 21854
+ 3760 21796
+ 3689 21856
= 21857 5647
= 21856 1
+ 3489 21790
+ 3457 21860
+ 3760 21795
+ 3665 21862
= 21863 4026
= 21862 1
+ 3489 21789
+ 3476 21866
+ 3760 21794
+ 3683 21868
= 21869 4965
= 21868 1
+ 3489 21788
+ 3476 21872
+ 3760 21793
+ 3683 21874
= 21875 4965
spec 21681 3490 21682
refl 21873
law 21878
subst 21876 21872 21477 21877 21879
spec 21698 21788 21699
subst 21871 21873 21823 21880 21881
refl 21867
law 21883
subst 21870 21866 21823 21882 21884
spec 21698 21789 21699
subst 21865 21867 21824 21885 21886
refl 21861
law 21888
subst 21864 21860 21824 21887 21889
spec 21726 21790 21727
subst 21859 21861 21825 21890 21891
refl 21855
law 21893
subst 21858 21854 21825 21892 21894
spec 21743 21791 21744
subst 21822 21855 21826 21895 21896
subst 21822 21826 21814 21853 21897
refl 21818
law 21899
subst 21821 21817 21814 21898 21900
spec 21753 21791 21754
subst 21813 21818 21815 21901 21902
subst 21813 21815 21805 21816 21903
refl 21809
law 21905
subst 21812 21808 21805 21904 21906
spec 21763 21791 21764
subst 21804 21809 21806 21907 21908
subst 21804 21806 21483 21807 21909
refl 21800
law 21911
subst 21803 21799 21483 21910 21912
spec 21773 21791 21774
subst 21798 21800 21484 21913 21914
* 3490 20314
+ 21777 21916
* 3761 20317
+ 21780 21918
= 21919 1
+ 21476 21916
+ 21489 21918
= 21922 21771
= 21918 1
+ 3476 3486
+ 3476 21925
+ 3457 21926
+ 3490 21927
+ 3683 3692
+ 3683 21929
+ 3665 21930
+ 3761 21931
= 21932 1
+ 3490 21926
+ 3457 21934
+ 3761 21930
+ 3665 21936
= 21937 4026
= 21936 1
+ 3490 21925
+ 3476 21940
+ 3761 21929
+ 3683 21942
= 21943 4965
= 21942 1
+ 3490 3486
+ 3476 21946
+ 3761 3692
+ 3683 21948
= 21949 4965
spec 6964 3486 6965
refl 21947
law 21952
subst 21950 21946 21788 21951 21953
+ 3761 4965
+ 3683 6962
= 21955 21956
spec 6978 3476 6979
spec 21957 3486 21958
subst 21945 21947 21789 21954 21959
refl 21941
law 21961
subst 21944 21940 21789 21960 21962
spec 21957 21925 21958
subst 21939 21941 21790 21963 21964
refl 21935
law 21966
subst 21938 21934 21790 21965 21967
+ 3761 4026
+ 3665 6962
= 21969 21970
spec 6978 3457 6979
spec 21971 21926 21972
subst 21933 21935 21791 21968 21973
* 3490 51
* 3490 6747
+ 21975 21976
* 3761 51
* 3761 6751
+ 21978 21979
= 21980 1
+ 3490 21976
+ 3761 21979
= 21983 6962
= 21979 1
* 3490 3458
* 3490 6746
+ 21986 21987
* 3761 3756
* 3761 6750
+ 21989 21990
= 21991 1
+ 3457 21987
+ 3665 21990
= 21994 4026
= 21990 1
* 3490 3477
* 3490 6745
+ 21997 21998
* 3761 3757
* 3761 6749
+ 22000 22001
= 22002 1
+ 3476 21998
+ 3683 22001
= 22005 4965
= 22001 1
* 3490 3487
+ 21997 22008
* 3761 3758
+ 22000 22010
= 22011 1
+ 3476 22008
+ 3683 22010
= 22014 4965
= 22010 1
* 5 13500
* 247 22017
* 17 13502
* 260 22019
= 22020 1
* 5 13501
* 17 13503
= 22023 70
refl 22022
law 22025
subst 22024 13501 3475 13526 22026
* 1110 13500
spec 13508 13500 13509
* 379 13500
* 378 13502
* 1 13502
= 22031 22032
refl 22030
law 22034
subst 22033 379 1110 1814 22035
= 1 22031
spec 13521 13500 13522
subst 22037 22030 22018 22038 22035
subst 22021 22030 22028 22036 22039
subst 22021 22028 22022 22029 22040
subst 22021 22022 3486 22027 22041
* 1092 3487
* 247 22043
* 1140 3758
* 260 22045
= 22046 500
= 22045 1
* 5 3432
* 5 22049
* 247 22050
* 17 3640
* 17 22052
* 260 22053
= 22054 1
* 247 22049
* 5 22056
* 260 22052
* 17 22058
= 22059 70
= 22058 1
* 1110 3432
spec 13508 3432 13509
* 379 3432
* 378 3640
= 22065 13726
refl 22064
law 22067
subst 22066 379 1110 1814 22068
= 1 22065
spec 13521 3432 13522
subst 22070 22064 22056 22071 22068
subst 22061 22064 22062 22069 22072
subst 22061 22062 13500 22063 22073
refl 22057
law 22075
subst 22060 22056 13500 22074 22076
* 1110 22049
spec 13508 22049 13509
* 379 22049
* 378 22052
* 1 22052
= 22081 22082
refl 22080
law 22084
subst 22083 379 1110 1814 22085
= 1 22081
spec 13521 22049 13522
subst 22087 22080 22051 22088 22085
subst 22055 22080 22078 22086 22089
subst 22055 22078 22057 22079 22090
subst 22055 22057 22017 22077 22091
* 305 3487
* 247 22093
* 338 3758
* 260 22095
= 22096 500
= 22095 1
* 305 1367
* 5 22099
* 338 1369
* 17 22101
= 22102 70
= 22101 1
* 1367 305
spec 1372 305 1378
* 711 305
* 1381 338
= 22108 1360
refl 22107
law 22110
subst 22109 711 1367 1384 22111
= 1 22108
spec 1391 305 1398
subst 22113 22107 22099 22114 22111
subst 22104 22107 22105 22112 22115
subst 22104 22105 22049 22106 22116
refl 22100
law 22118
subst 22103 22099 22049 22117 22119
* 1367 1367
spec 1372 1367 1378
* 711 1367
* 1381 1369
* 1 1369
= 22124 22125
refl 22123
law 22127
subst 22126 711 1367 1384 22128
= 1 22124
spec 1391 1367 1398
subst 22130 22123 22093 22131 22128
subst 22098 22123 22121 22129 22132
subst 22098 22121 22100 22122 22133
subst 22098 22100 22050 22120 22134
refl 22094
law 22136
subst 22097 22093 22050 22135 22137
spec 7332 3487 7338
subst 22048 22094 22051 22138 22139
subst 22048 22051 22017 22092 22140
refl 22044
law 22142
subst 22047 22043 22017 22141 22143
* 3761 1
* 260 7330
= 22145 22146
spec 7336 1092 7337
spec 22147 3487 22148
subst 22016 22044 22018 22144 22149
subst 22016 22018 3486 22042 22150
refl 22013
law 22152
subst 22015 22008 3486 22151 22153
+ 1 22010
= 22011 22155
= 22000 1
* 1 13500
* 247 22158
* 5 13502
* 260 22160
= 22161 1
* 1 13501
* 5 13503
= 22164 59
refl 22163
law 22166
subst 22165 13501 3475 13526 22167
* 1108 13500
spec 13989 13500 13990
* 996 13500
* 383 13502
= 22172 22032
refl 22171
law 22174
subst 22173 996 1108 1820 22175
= 1 22172
spec 7374 13500 13999
subst 22177 22171 22159 22178 22175
subst 22162 22171 22169 22176 22179
subst 22162 22169 22163 22170 22180
subst 22162 22163 3476 22168 22181
* 1092 3477
* 247 22183
* 1140 3757
* 260 22185
= 22186 500
= 22185 1
* 1 22049
* 247 22189
* 5 22052
* 260 22191
= 22192 1
* 1 22056
* 5 22058
= 22195 59
refl 22194
law 22197
subst 22196 22056 13500 22074 22198
* 1108 22049
spec 13989 22049 13990
* 996 22049
* 383 22052
= 22203 22082
refl 22202
law 22205
subst 22204 996 1108 1820 22206
= 1 22203
spec 7374 22049 13999
subst 22208 22202 22190 22209 22206
subst 22193 22202 22200 22207 22210
subst 22193 22200 22194 22201 22211
subst 22193 22194 22158 22199 22212
* 305 3477
* 247 22214
* 338 3757
* 260 22216
= 22217 500
= 22216 1
* 1 22099
* 5 22101
= 22221 59
refl 22220
law 22223
subst 22222 22099 22049 22117 22224
* 1460 1367
spec 1465 1367 1467
* 1469 1367
* 1471 1369
= 22229 22125
refl 22228
law 22231
subst 22230 1469 1460 1474 22232
= 1 22229
spec 1481 1367 1482
subst 22234 22228 22214 22235 22232
subst 22219 22228 22226 22233 22236
subst 22219 22226 22220 22227 22237
subst 22219 22220 22189 22225 22238
refl 22215
law 22240
subst 22218 22214 22189 22239 22241
spec 7332 3477 7338
subst 22188 22215 22190 22242 22243
subst 22188 22190 22158 22213 22244
refl 22184
law 22246
subst 22187 22183 22158 22245 22247
spec 22147 3477 22148
subst 22157 22184 22159 22248 22249
subst 22157 22159 3476 22182 22250
refl 22009
law 22252
subst 22156 21997 3476 22251 22253
subst 22012 22013 21925 22154 22254
* 3761 5044
+ 22000 22145
= 22256 22257
* 6973 8
* 6973 5
* 6973 1
+ 22260 22261
= 22259 22262
all 22263
spec 74 3490 464
spec 22264 3477 22265
spec 22258 3487 22266
subst 22007 22009 21925 22255 22267
refl 22004
law 22269
subst 22006 21998 21925 22268 22270
+ 1 22001
= 22002 22272
refl 21999
law 22274
subst 22273 21997 3476 22251 22275
subst 22003 22004 21926 22271 22276
spec 22258 6745 22266
subst 21996 21999 21926 22277 22278
refl 21993
law 22280
subst 21995 21987 21926 22279 22281
+ 1 21990
= 21991 22283
= 21989 1
* 1 13981
* 247 22286
* 5 13983
* 260 22288
= 22289 1
* 1 13982
* 5 13984
= 22292 59
refl 22291
law 22294
subst 22293 13982 3456 14003 22295
* 1108 13981
spec 13989 13981 13990
* 996 13981
* 383 13983
* 1 13983
= 22300 22301
refl 22299
law 22303
subst 22302 996 1108 1820 22304
= 1 22300
spec 7374 13981 13999
subst 22306 22299 22287 22307 22304
subst 22290 22299 22297 22305 22308
subst 22290 22297 22291 22298 22309
subst 22290 22291 3457 22296 22310
* 1092 3458
* 247 22312
* 1140 3756
* 260 22314
= 22315 500
= 22314 1
* 1 14716
* 247 22318
* 5 3640
* 5 22320
* 260 22321
= 22322 1
* 247 14716
* 1 22324
* 260 22320
* 5 22326
= 22327 59
= 22326 1
* 1108 3432
spec 13989 3432 13990
* 996 3432
* 383 3640
= 22333 13726
refl 22332
law 22335
subst 22334 996 1108 1820 22336
= 1 22333
spec 7374 3432 13999
subst 22338 22332 22324 22339 22336
subst 22329 22332 22330 22337 22340
subst 22329 22330 13981 22331 22341
refl 22325
law 22343
subst 22328 22324 13981 22342 22344
* 1108 14716
spec 13989 14716 13990
* 996 14716
* 383 22320
* 1 22320
= 22349 22350
refl 22348
law 22352
subst 22351 996 1108 1820 22353
= 1 22349
spec 7374 14716 13999
subst 22355 22348 22319 22356 22353
subst 22323 22348 22346 22354 22357
subst 22323 22346 22325 22347 22358
subst 22323 22325 22286 22345 22359
* 305 3458
* 247 22361
* 338 3756
* 260 22363
= 22364 500
= 22363 1
* 305 1460
* 1 22367
* 338 1462
* 5 22369
= 22370 59
= 22369 1
* 1460 305
spec 1465 305 1467
* 1469 305
* 1471 338
= 22376 1360
refl 22375
law 22378
subst 22377 1469 1460 1474 22379
= 1 22376
spec 1481 305 1482
subst 22381 22375 22367 22382 22379
subst 22372 22375 22373 22380 22383
subst 22372 22373 14716 22374 22384
refl 22368
law 22386
subst 22371 22367 14716 22385 22387
* 1460 1460
spec 1465 1460 1467
* 1469 1460
* 1471 1462
* 1 1462
= 22392 22393
refl 22391
law 22395
subst 22394 1469 1460 1474 22396
= 1 22392
spec 1481 1460 1482
subst 22398 22391 22361 22399 22396
subst 22366 22391 22389 22397 22400
subst 22366 22389 22368 22390 22401
subst 22366 22368 22318 22388 22402
refl 22362
law 22404
subst 22365 22361 22318 22403 22405
spec 7332 3458 7338
subst 22317 22362 22319 22406 22407
subst 22317 22319 22286 22360 22408
refl 22313
law 22410
subst 22316 22312 22286 22409 22411
spec 22147 3458 22148
subst 22285 22313 22287 22412 22413
subst 22285 22287 3457 22311 22414
refl 21988
law 22416
subst 22284 21986 3457 22415 22417
subst 21992 21993 21927 22282 22418
* 3761 4107
+ 21989 22145
= 22420 22421
spec 22264 3458 22265
spec 22422 6746 22423
subst 21985 21988 21927 22419 22424
refl 21982
law 22426
subst 21984 21976 21927 22425 22427
+ 1 21979
= 21980 22429
spec 53 3490 464
refl 21977
law 22432
subst 22430 21975 3490 22431 22433
subst 21981 21982 21928 22428 22434
* 3761 223
+ 21978 22145
= 22436 22437
spec 22264 51 22265
spec 22438 6747 22439
subst 21924 21977 21928 22435 22440
subst 21924 21928 21791 21974 22441
refl 21921
law 22443
subst 21923 21916 21791 22442 22444
+ 1 21918
= 21919 22446
= 21780 1
+ 3470 3483
+ 3470 22449
+ 3448 22450
+ 3489 22451
+ 3677 3689
+ 3677 22453
+ 3656 22454
+ 3760 22455
= 22456 1
+ 3489 22450
+ 3448 22458
+ 3760 22454
+ 3656 22460
= 22461 3938
= 22460 1
+ 3489 22449
+ 3470 22464
+ 3760 22453
+ 3677 22466
= 22467 4674
= 22466 1
+ 3489 3483
+ 3470 22470
+ 3760 3689
+ 3677 22472
= 22473 4674
+ 1 3760
= 6854 22475
spec 15 3489 464
spec 22476 3483 22477
refl 22471
law 22479
subst 22474 22470 21473 22478 22480
spec 21712 3483 21713
subst 22469 22471 21474 22481 22482
refl 22465
law 22484
subst 22468 22464 21474 22483 22485
spec 21712 22449 21713
subst 22463 22465 21475 22486 22487
refl 22459
law 22489
subst 22462 22458 21475 22488 22490
spec 21735 22450 21736
subst 22457 22459 21476 22491 22492
* 3489 51
* 3489 6747
+ 22494 22495
* 3760 51
* 3760 6751
+ 22497 22498
= 22499 1
+ 3489 22495
+ 3760 22498
= 22502 6854
= 22498 1
* 3489 3458
* 3489 6746
+ 22505 22506
* 3760 3756
* 3760 6750
+ 22508 22509
= 22510 1
+ 3448 22506
+ 3656 22509
= 22513 3938
= 22509 1
* 3489 3477
* 3489 6745
+ 22516 22517
* 3760 3757
* 3760 6749
+ 22519 22520
= 22521 1
+ 3470 22517
+ 3677 22520
= 22524 4674
= 22520 1
* 3489 3487
+ 22516 22527
* 3760 3758
+ 22519 22529
= 22530 1
+ 3470 22527
+ 3677 22529
= 22533 4674
= 22529 1
* 122 22017
* 247 22019
= 22537 1
* 5 15223
* 17 15224
= 22540 70
refl 22539
law 22542
subst 22541 15223 3469 15246 22543
* 1109 13500
spec 15229 13500 15230
* 995 13500
* 382 13502
= 22548 22032
refl 22547
law 22550
subst 22549 995 1109 1850 22551
= 1 22548
spec 15241 13500 15242
subst 22553 22547 22536 22554 22551
subst 22538 22547 22545 22552 22555
subst 22538 22545 22539 22546 22556
subst 22538 22539 3483 22544 22557
* 122 22043
* 247 22045
= 22560 996
refl 22559
law 22562
subst 22561 22043 22017 22141 22563
* 3760 1
* 247 7330
= 22565 22566
spec 7375 1092 7376
spec 22567 3487 22568
subst 22535 22559 22536 22564 22569
subst 22535 22536 3483 22558 22570
refl 22532
law 22572
subst 22534 22527 3483 22571 22573
+ 1 22529
= 22530 22575
= 22519 1
* 122 22158
* 247 22160
= 22579 1
* 1 15223
* 5 15224
= 22582 59
refl 22581
law 22584
subst 22583 15223 3469 15246 22585
* 548 13500
spec 15446 13500 15447
* 900 13500
* 379 13502
= 22590 22032
refl 22589
law 22592
subst 22591 900 548 1856 22593
= 1 22590
spec 15458 13500 15459
subst 22595 22589 22578 22596 22593
subst 22580 22589 22587 22594 22597
subst 22580 22587 22581 22588 22598
subst 22580 22581 3470 22586 22599
* 122 22183
* 247 22185
= 22602 996
refl 22601
law 22604
subst 22603 22183 22158 22245 22605
spec 22567 3477 22568
subst 22577 22601 22578 22606 22607
subst 22577 22578 3470 22600 22608
refl 22528
law 22610
subst 22576 22516 3470 22609 22611
subst 22531 22532 22449 22574 22612
* 3760 5044
+ 22519 22565
= 22614 22615
* 6857 8
* 6857 5
* 6857 1
+ 22618 22619
= 22617 22620
all 22621
spec 74 3489 464
spec 22622 3477 22623
spec 22616 3487 22624
subst 22526 22528 22449 22613 22625
refl 22523
law 22627
subst 22525 22517 22449 22626 22628
+ 1 22520
= 22521 22630
refl 22518
law 22632
subst 22631 22516 3470 22609 22633
subst 22522 22523 22450 22629 22634
spec 22616 6745 22624
subst 22515 22518 22450 22635 22636
refl 22512
law 22638
subst 22514 22506 22450 22637 22639
+ 1 22509
= 22510 22641
= 22508 1
* 122 22286
* 247 22288
= 22645 1
* 1 15440
* 5 15441
= 22648 59
refl 22647
law 22650
subst 22649 15440 3447 15463 22651
* 548 13981
spec 15446 13981 15447
* 900 13981
* 379 13983
= 22656 22301
refl 22655
law 22658
subst 22657 900 548 1856 22659
= 1 22656
spec 15458 13981 15459
subst 22661 22655 22644 22662 22659
subst 22646 22655 22653 22660 22663
subst 22646 22653 22647 22654 22664
subst 22646 22647 3448 22652 22665
* 122 22312
* 247 22314
= 22668 996
refl 22667
law 22670
subst 22669 22312 22286 22409 22671
spec 22567 3458 22568
subst 22643 22667 22644 22672 22673
subst 22643 22644 3448 22666 22674
refl 22507
law 22676
subst 22642 22505 3448 22675 22677
subst 22511 22512 22451 22640 22678
* 3760 4107
+ 22508 22565
= 22680 22681
spec 22622 3458 22623
spec 22682 6746 22683
subst 22504 22507 22451 22679 22684
refl 22501
law 22686
subst 22503 22495 22451 22685 22687
+ 1 22498
= 22499 22689
spec 53 3489 464
refl 22496
law 22692
subst 22690 22494 3489 22691 22693
subst 22500 22501 22452 22688 22694
* 3760 223
+ 22497 22565
= 22696 22697
spec 22622 51 22623
spec 22698 6747 22699
subst 22448 22496 22452 22695 22700
subst 22448 22452 21476 22493 22701
refl 21917
law 22703
subst 22447 21777 21476 22702 22704
subst 21920 21921 21792 22445 22705
* 3762 1
+ 22565 22145
= 22707 22708
* 7003 1
+ 22619 59
= 22710 22711
all 22712
spec 80 3489 464
spec 22713 3490 22714
spec 22709 20314 22715
subst 21787 21917 21792 22706 22716
subst 21787 21792 21484 21915 22717
refl 21784
law 22719
subst 21786 21778 21484 22718 22720
+ 1 21781
= 21782 22722
refl 21779
law 22724
subst 22723 21777 21476 22702 22725
subst 21783 21784 21485 22721 22726
* 3763 1
+ 22565 22707
= 22728 22729
spec 22713 3491 22714
spec 22730 20314 22731
subst 21472 21779 21485 22727 22732
subst 21472 21485 21055 21776 22733
refl 21469
law 22735
subst 21471 21463 21055 22734 22736
+ 1 21466
= 21467 22738
= 21465 1
+ 3464 3480
+ 3464 22741
+ 3436 22742
+ 3488 22743
+ 3671 3686
+ 3671 22745
+ 3644 22746
+ 3759 22747
= 22748 1
+ 3488 22742
+ 3436 22750
+ 3759 22746
+ 3644 22752
= 22753 3829
= 22752 1
+ 3488 22741
+ 3464 22756
+ 3759 22745
+ 3671 22758
= 22759 4287
= 22758 1
+ 3488 3480
+ 3464 22762
+ 3759 3686
+ 3671 22764
= 22765 4287
+ 1 3759
= 6784 22767
spec 15 3488 464
spec 22768 3480 22769
refl 22763
law 22771
subst 22766 22762 21040 22770 22772
+ 3759 4287
+ 3671 6784
= 22774 22775
spec 6792 3464 6793
spec 22776 3480 22777
subst 22761 22763 21041 22773 22778
refl 22757
law 22780
subst 22760 22756 21041 22779 22781
spec 22776 22741 22777
subst 22755 22757 21042 22782 22783
refl 22751
law 22785
subst 22754 22750 21042 22784 22786
+ 3759 3829
+ 3644 6784
= 22788 22789
spec 6792 3436 6793
spec 22790 22742 22791
subst 22749 22751 21043 22787 22792
* 3488 51
* 3488 6747
+ 22794 22795
* 3759 51
* 3759 6751
+ 22797 22798
= 22799 1
+ 3488 22795
+ 3759 22798
= 22802 6784
= 22798 1
* 3488 3458
* 3488 6746
+ 22805 22806
* 3759 3756
* 3759 6750
+ 22808 22809
= 22810 1
+ 3436 22806
+ 3644 22809
= 22813 3829
= 22809 1
* 3488 3477
* 3488 6745
+ 22816 22817
* 3759 3757
* 3759 6749
+ 22819 22820
= 22821 1
+ 3464 22817
+ 3671 22820
= 22824 4287
= 22820 1
* 3488 3487
+ 22816 22827
* 3759 3758
+ 22819 22829
= 22830 1
+ 3464 22827
+ 3671 22829
= 22833 4287
= 22829 1
* 5 13707
* 122 22836
* 17 13709
* 247 22838
= 22839 1
* 5 15336
* 17 15337
= 22842 70
refl 22841
law 22844
subst 22843 15336 3463 15351 22845
* 1109 13707
spec 15229 13707 15230
* 995 13707
* 382 13709
* 1 13709
= 22850 22851
refl 22849
law 22853
subst 22852 995 1109 1850 22854
= 1 22850
spec 15241 13707 15242
subst 22856 22849 22837 22857 22854
subst 22840 22849 22847 22855 22858
subst 22840 22847 22841 22848 22859
subst 22840 22841 3480 22846 22860
* 1088 3487
* 122 22862
* 1138 3758
* 247 22864
= 22865 996
= 22864 1
* 122 22050
* 247 22053
= 22869 1
* 122 22049
* 5 22871
* 247 22052
* 17 22873
= 22874 70
= 22873 1
* 1109 3432
spec 15229 3432 15230
* 995 3432
* 382 3640
= 22880 13726
refl 22879
law 22882
subst 22881 995 1109 1850 22883
= 1 22880
spec 15241 3432 15242
subst 22885 22879 22871 22886 22883
subst 22876 22879 22877 22884 22887
subst 22876 22877 13707 22878 22888
refl 22872
law 22890
subst 22875 22871 13707 22889 22891
* 1109 22049
spec 15229 22049 15230
* 995 22049
* 382 22052
= 22896 22082
refl 22895
law 22898
subst 22897 995 1109 1850 22899
= 1 22896
spec 15241 22049 15242
subst 22901 22895 22868 22902 22899
subst 22870 22895 22893 22900 22903
subst 22870 22893 22872 22894 22904
subst 22870 22872 22836 22892 22905
* 122 22093
* 247 22095
= 22908 996
refl 22907
law 22910
subst 22909 22093 22050 22135 22911
spec 7371 3487 7377
subst 22867 22907 22868 22912 22913
subst 22867 22868 22836 22906 22914
refl 22863
law 22916
subst 22866 22862 22836 22915 22917
* 3759 1
* 247 7369
= 22919 22920
spec 7375 1088 7376
spec 22921 3487 22922
subst 22835 22863 22837 22918 22923
subst 22835 22837 3480 22861 22924
refl 22832
law 22926
subst 22834 22827 3480 22925 22927
+ 1 22829
= 22830 22929
= 22819 1
* 1 13707
* 122 22932
* 5 13709
* 247 22934
= 22935 1
* 1 15336
* 5 15337
= 22938 59
refl 22937
law 22940
subst 22939 15336 3463 15351 22941
* 548 13707
spec 15446 13707 15447
* 900 13707
* 379 13709
= 22946 22851
refl 22945
law 22948
subst 22947 900 548 1856 22949
= 1 22946
spec 15458 13707 15459
subst 22951 22945 22933 22952 22949
subst 22936 22945 22943 22950 22953
subst 22936 22943 22937 22944 22954
subst 22936 22937 3464 22942 22955
* 1088 3477
* 122 22957
* 1138 3757
* 247 22959
= 22960 996
= 22959 1
* 122 22189
* 247 22191
= 22964 1
* 1 22871
* 5 22873
= 22967 59
refl 22966
law 22969
subst 22968 22871 13707 22889 22970
* 548 22049
spec 15446 22049 15447
* 900 22049
* 379 22052
= 22975 22082
refl 22974
law 22977
subst 22976 900 548 1856 22978
= 1 22975
spec 15458 22049 15459
subst 22980 22974 22963 22981 22978
subst 22965 22974 22972 22979 22982
subst 22965 22972 22966 22973 22983
subst 22965 22966 22932 22971 22984
* 122 22214
* 247 22216
= 22987 996
refl 22986
law 22989
subst 22988 22214 22189 22239 22990
spec 7371 3477 7377
subst 22962 22986 22963 22991 22992
subst 22962 22963 22932 22985 22993
refl 22958
law 22995
subst 22961 22957 22932 22994 22996
spec 22921 3477 22922
subst 22931 22958 22933 22997 22998
subst 22931 22933 3464 22956 22999
refl 22828
law 23001
subst 22930 22816 3464 23000 23002
subst 22831 22832 22741 22928 23003
* 3759 5044
+ 22819 22919
= 23005 23006
* 6787 8
* 6787 5
* 6787 1
+ 23009 23010
= 23008 23011
all 23012
spec 74 3488 464
spec 23013 3477 23014
spec 23007 3487 23015
subst 22826 22828 22741 23004 23016
refl 22823
law 23018
subst 22825 22817 22741 23017 23019
+ 1 22820
= 22821 23021
refl 22818
law 23023
subst 23022 22816 3464 23000 23024
subst 22822 22823 22742 23020 23025
spec 23007 6745 23015
subst 22815 22818 22742 23026 23027
refl 22812
law 23029
subst 22814 22806 22742 23028 23030
+ 1 22809
= 22810 23032
= 22808 1
* 1 14176
* 122 23035
* 5 14178
* 247 23037
= 23038 1
* 1 15571
* 5 15572
= 23041 59
refl 23040
law 23043
subst 23042 15571 3435 15586 23044
* 548 14176
spec 15446 14176 15447
* 900 14176
* 379 14178
* 1 14178
= 23049 23050
refl 23048
law 23052
subst 23051 900 548 1856 23053
= 1 23049
spec 15458 14176 15459
subst 23055 23048 23036 23056 23053
subst 23039 23048 23046 23054 23057
subst 23039 23046 23040 23047 23058
subst 23039 23040 3436 23045 23059
* 1088 3458
* 122 23061
* 1138 3756
* 247 23063
= 23064 996
= 23063 1
* 122 22318
* 247 22321
= 23068 1
* 122 14716
* 1 23070
* 247 22320
* 5 23072
= 23073 59
= 23072 1
* 548 3432
spec 15446 3432 15447
* 900 3432
* 379 3640
= 23079 13726
refl 23078
law 23081
subst 23080 900 548 1856 23082
= 1 23079
spec 15458 3432 15459
subst 23084 23078 23070 23085 23082
subst 23075 23078 23076 23083 23086
subst 23075 23076 14176 23077 23087
refl 23071
law 23089
subst 23074 23070 14176 23088 23090
* 548 14716
spec 15446 14716 15447
* 900 14716
* 379 22320
= 23095 22350
refl 23094
law 23097
subst 23096 900 548 1856 23098
= 1 23095
spec 15458 14716 15459
subst 23100 23094 23067 23101 23098
subst 23069 23094 23092 23099 23102
subst 23069 23092 23071 23093 23103
subst 23069 23071 23035 23091 23104
* 122 22361
* 247 22363
= 23107 996
refl 23106
law 23109
subst 23108 22361 22318 22403 23110
spec 7371 3458 7377
subst 23066 23106 23067 23111 23112
subst 23066 23067 23035 23105 23113
refl 23062
law 23115
subst 23065 23061 23035 23114 23116
spec 22921 3458 22922
subst 23034 23062 23036 23117 23118
subst 23034 23036 3436 23060 23119
refl 22807
law 23121
subst 23033 22805 3436 23120 23122
subst 22811 22812 22743 23031 23123
* 3759 4107
+ 22808 22919
= 23125 23126
spec 23013 3458 23014
spec 23127 6746 23128
subst 22804 22807 22743 23124 23129
refl 22801
law 23131
subst 22803 22795 22743 23130 23132
+ 1 22798
= 22799 23134
spec 53 3488 464
refl 22796
law 23137
subst 23135 22794 3488 23136 23138
subst 22800 22801 22744 23133 23139
* 3759 223
+ 22797 22919
= 23141 23142
spec 23013 51 23014
spec 23143 6747 23144
subst 22740 22796 22744 23140 23145
subst 22740 22744 21043 22793 23146
refl 21464
law 23148
subst 22739 21462 21043 23147 23149
subst 21468 21469 21056 22737 23150
* 3764 1
+ 22919 22728
= 23152 23153
* 7028 1
+ 23010 59
= 23155 23156
all 23157
spec 80 3488 464
spec 23158 3492 23159
spec 23154 20314 23160
subst 21039 21464 21056 23151 23161
subst 21039 21056 20335 21461 23162
refl 21036
law 23164
subst 21038 21030 20335 23163 23165
+ 1 21033
= 21034 23167
= 21032 1
* 51 51
* 51 6747
+ 23170 23171
* 51 6751
+ 23170 23173
= 23174 1
+ 51 23171
+ 51 23173
= 23177 223
= 23173 1
* 51 3458
* 51 6746
+ 23180 23181
* 51 3756
* 51 6750
+ 23183 23184
= 23185 1
+ 3458 23181
+ 3756 23184
= 23188 4107
= 23184 1
* 51 3477
* 51 6745
+ 23191 23192
* 51 3757
* 51 6749
+ 23194 23195
= 23196 1
+ 3477 23192
+ 3757 23195
= 23199 5044
= 23195 1
* 51 3487
+ 23191 23202
* 51 3758
+ 23194 23204
= 23205 1
+ 3477 23202
+ 3757 23204
= 23208 5044
spec 56 3487 464
refl 23207
law 23211
subst 23209 23202 3487 23210 23212
+ 1 23204
= 23205 23214
spec 56 3477 464
refl 23203
law 23217
subst 23215 23191 3477 23216 23218
subst 23206 23207 6745 23213 23219
* 51 5044
+ 23194 55
= 23221 23222
* 51 8
* 51 5
+ 23225 55
= 23224 23226
all 23227
spec 74 51 464
spec 23228 3477 23229
spec 23223 3487 23230
subst 23201 23203 6745 23220 23231
refl 23198
law 23233
subst 23200 23192 6745 23232 23234
+ 1 23195
= 23196 23236
refl 23193
law 23238
subst 23237 23191 3477 23216 23239
subst 23197 23198 6746 23235 23240
spec 23223 6745 23230
subst 23190 23193 6746 23241 23242
refl 23187
law 23244
subst 23189 23181 6746 23243 23245
+ 1 23184
= 23185 23247
spec 56 3458 464
refl 23182
law 23250
subst 23248 23180 3458 23249 23251
subst 23186 23187 6747 23246 23252
* 51 4107
+ 23183 55
= 23254 23255
spec 23228 3458 23229
spec 23256 6746 23257
subst 23179 23182 6747 23253 23258
refl 23176
law 23260
subst 23178 23171 6747 23259 23261
+ 1 23173
= 23174 23263
spec 56 51 464
refl 23172
law 23266
subst 23264 23170 51 23265 23267
subst 23175 23176 20314 23262 23268
* 51 223
+ 23170 55
= 23270 23271
spec 23228 51 23229
spec 23272 6747 23273
subst 23169 23172 20314 23269 23274
refl 21031
law 23276
subst 23168 21029 20314 23275 23277
subst 21035 21036 20336 23166 23278
* 20316 1
+ 55 23152
= 23280 23281
* 18074 1
+ 55 59
= 23283 23284
all 23285
spec 80 51 464
spec 23286 3493 23287
spec 23282 20314 23288
subst 20319 21031 20336 23279 23289
subst 20319 20336 19114 21028 23290
* 20313 324
* 20316 19085
= 23293 23280
= 19085 223
refl 324
law 23296
subst 23295 323 6747 7271 23297
refl 23292
law 23299
subst 23294 324 20314 23298 23300
* 1 19085
= 19086 23302
= 2430 223
refl 319
law 23305
subst 23304 318 3493 7532 23306
refl 19084
law 23308
subst 23303 319 20313 23307 23309
subst 19095 23292 20315 23301 23310
subst 19095 20315 19114 23291 23311
subst 19095 19114 19118 20312 23312
subst 19090 0 306 19094 23313
* 2430 1
= 19082 23315
refl 19081
law 23317
subst 23316 253 324 464 23318
subst 19083 19084 3407 23314 23319
* 1 2432
= 19079 23321
refl 19078
law 23323
subst 23322 313 319 464 23324
subst 19080 19081 3407 23320 23325
* 17 7286
* 17 23327
* 260 309
* 17 23329
* 17 23330
* 309 309
* 17 23332
* 17 23333
* 107 7286
* 17 23335
* 107 23329
* 17 23337
* 107 23332
* 17 23339
* 107 23335
* 107 23337
* 107 23339
+ 23342 23343
+ 23342 23344
+ 23341 23345
+ 23340 23346
+ 23340 23347
+ 23338 23348
+ 23338 23349
+ 23338 23350
+ 23338 23351
+ 23336 23352
+ 23336 23353
+ 23334 23354
+ 23331 23355
+ 23331 23356
+ 23328 23357
= 1 19079
+ 23329 23332
+ 23329 23360
+ 7286 23361
* 17 107
* 107 107
+ 23363 23364
+ 23363 23365
+ 295 23366
* 23362 23367
* 309 306
+ 23369 3422
+ 23369 23370
+ 23332 23371
* 107 122
+ 23373 7278
+ 23373 23374
+ 23364 23375
* 23372 23376
= 23377 1
+ 23336 23341
+ 23336 23379
+ 23328 23380
+ 23340 23345
+ 23340 23382
+ 23338 23383
+ 23338 23384
+ 23338 23385
+ 23338 23386
+ 23334 23387
+ 23331 23388
+ 23331 23389
+ 23381 23390
* 122 23332
* 107 23392
* 122 23392
+ 23393 23394
+ 23393 23395
+ 23343 23396
* 107 23369
* 107 23398
* 107 3422
* 107 23400
* 122 23369
* 107 23402
* 107 3423
* 122 23402
+ 23405 3424
+ 23405 23406
+ 23404 23407
+ 23404 23408
+ 23403 23409
+ 23403 23410
+ 23403 23411
+ 23403 23412
+ 23401 23413
+ 23399 23414
+ 23399 23415
+ 23397 23416
= 23417 1
+ 23380 23390
+ 23328 23419
+ 23396 23416
+ 23343 23421
+ 23343 1
= 23422 23423
= 23421 1
+ 23334 23353
+ 23331 23426
+ 23331 23427
+ 23336 23428
+ 23394 23407
+ 23404 23430
+ 23404 23431
+ 23403 23432
+ 23403 23433
+ 23403 23434
+ 23403 23435
+ 23393 23436
+ 23401 23437
+ 23399 23438
+ 23399 23439
+ 23393 23440
= 23441 1
+ 23336 23427
+ 23331 23443
+ 23393 23439
+ 23399 23445
+ 23399 1
= 23446 23447
= 23445 1
+ 23336 23426
+ 23331 23450
+ 23393 23438
+ 23399 23452
= 23453 23447
+ 23401 1
+ 23393 23455
+ 23393 1
+ 23401 23457
= 23456 23458
+ 3438 8
+ 3438 1
+ 5 23461
= 23460 23462
all 23463
spec 34 23336 464
spec 23464 23334 23465
spec 23459 23353 23466
refl 23451
law 23468
subst 23454 23450 23355 23467 23469
+ 23393 23447
+ 23399 23457
= 23471 23472
spec 23464 23331 23465
spec 23473 23426 23474
subst 23449 23451 23356 23470 23475
refl 23444
law 23477
subst 23448 23443 23356 23476 23478
spec 23473 23427 23474
subst 23442 23444 23357 23479 23480
+ 23379 23390
+ 23336 23482
+ 23395 23416
+ 23393 23484
= 23485 23457
= 23484 1
+ 23334 23352
+ 23331 23488
+ 23331 23489
+ 23336 23490
+ 23401 23436
+ 23399 23492
+ 23399 23493
+ 23393 23494
= 23495 1
+ 23336 23489
+ 23331 23497
+ 23393 23493
+ 23399 23499
= 23500 23447
= 23499 1
+ 23336 23488
+ 23331 23503
+ 23393 23492
+ 23399 23505
= 23506 23447
spec 23459 23352 23466
refl 23504
law 23509
subst 23507 23503 23426 23508 23510
spec 23473 23488 23474
subst 23502 23504 23427 23511 23512
refl 23498
law 23514
subst 23501 23497 23427 23513 23515
spec 23473 23489 23474
subst 23496 23498 23428 23516 23517
+ 23341 23390
+ 23336 23519
+ 23394 23416
+ 23393 23521
= 23522 23457
= 23521 1
+ 23341 23389
+ 23331 23525
+ 23394 23415
+ 23399 23527
= 23528 23447
= 23527 1
+ 23341 23388
+ 23331 23531
+ 23394 23414
+ 23399 23533
= 23534 23447
= 23533 1
+ 23341 23387
+ 23334 23537
+ 23394 23413
+ 23401 23539
= 23540 23455
= 23539 1
+ 23341 23386
+ 23338 23543
+ 23394 23412
+ 23403 23545
+ 23403 1
= 23546 23547
= 23545 1
+ 23341 23385
+ 23338 23550
+ 23394 23411
+ 23403 23552
= 23553 23547
= 23552 1
+ 23341 23384
+ 23338 23556
+ 23394 23410
+ 23403 23558
= 23559 23547
= 23558 1
+ 23341 23383
+ 23338 23562
+ 23394 23409
+ 23403 23564
= 23565 23547
= 23564 1
+ 23341 23382
+ 23340 23568
+ 23394 23408
+ 23404 23570
+ 23404 1
= 23571 23572
+ 23394 23572
+ 23394 1
+ 23404 23575
= 23574 23576
+ 3449 8
+ 3449 1
+ 5 23579
= 23578 23580
all 23581
spec 34 23341 464
spec 23582 23340 23583
spec 23577 23345 23584
refl 23569
law 23586
subst 23573 23568 23347 23585 23587
spec 23577 23382 23584
subst 23567 23569 23348 23588 23589
refl 23563
law 23591
subst 23566 23562 23348 23590 23592
+ 23394 23547
+ 23403 23575
= 23594 23595
spec 23582 23338 23583
spec 23596 23383 23597
subst 23561 23563 23349 23593 23598
refl 23557
law 23600
subst 23560 23556 23349 23599 23601
spec 23596 23384 23597
subst 23555 23557 23350 23602 23603
refl 23551
law 23605
subst 23554 23550 23350 23604 23606
spec 23596 23385 23597
subst 23549 23551 23351 23607 23608
refl 23544
law 23610
subst 23548 23543 23351 23609 23611
spec 23596 23386 23597
subst 23542 23544 23352 23612 23613
refl 23538
law 23615
subst 23541 23537 23352 23614 23616
+ 23394 23455
+ 23401 23575
= 23618 23619
spec 23582 23334 23583
spec 23620 23387 23621
subst 23536 23538 23488 23617 23622
refl 23532
law 23624
subst 23535 23531 23488 23623 23625
+ 23394 23447
+ 23399 23575
= 23627 23628
spec 23582 23331 23583
spec 23629 23388 23630
subst 23530 23532 23489 23626 23631
refl 23526
law 23633
subst 23529 23525 23489 23632 23634
spec 23629 23389 23630
subst 23524 23526 23490 23635 23636
refl 23520
law 23638
subst 23523 23519 23490 23637 23639
+ 23395 1
+ 23393 23575
= 23641 23642
+ 3438 5
+ 23644 1
= 23645 23460
all 23646
spec 23 23336 464
spec 23647 23341 23648
spec 23643 23390 23649
subst 23487 23520 23491 23640 23650
subst 23487 23491 23428 23518 23651
refl 23483
law 23653
subst 23486 23482 23428 23652 23654
+ 23396 1
+ 23393 23641
= 23656 23657
spec 23647 23379 23648
spec 23658 23390 23659
subst 23425 23483 23429 23655 23660
subst 23425 23429 23357 23481 23661
refl 23420
law 23663
subst 23424 23419 23357 23662 23664
+ 23397 1
+ 23343 23656
= 23666 23667
+ 3424 5
+ 23669 1
+ 3424 8
= 23670 23671
all 23672
spec 23 23328 464
spec 23673 23380 23674
spec 23668 23390 23675
subst 23418 23420 23358 23665 23676
* 7286 23367
* 23361 23367
+ 23678 23679
* 23332 23376
* 23371 23376
+ 23681 23682
= 23683 1
+ 23381 23679
+ 23397 23682
= 23686 23666
= 23682 1
+ 23338 23342
+ 23338 23689
+ 23331 23690
+ 23340 23344
+ 23340 23692
+ 23338 23693
+ 23338 23694
+ 23334 23695
+ 23331 23696
+ 23691 23697
+ 23403 23405
+ 23403 23699
+ 23399 23700
+ 23404 23406
+ 23404 23702
+ 23403 23703
+ 23403 23704
+ 23401 23705
+ 23399 23706
+ 23701 23707
= 23708 1
+ 23690 23697
+ 23331 23710
+ 23700 23707
+ 23399 23712
= 23713 23447
= 23712 1
+ 23334 23386
+ 23331 23716
+ 23338 23717
+ 23401 23412
+ 23399 23719
+ 23403 23720
= 23721 1
+ 23338 23716
+ 23331 23723
+ 23403 23719
+ 23399 23725
= 23726 23447
+ 23403 23455
+ 23401 23547
= 23728 23729
+ 3442 8
+ 3442 1
+ 5 23732
= 23731 23733
all 23734
spec 34 23338 464
spec 23735 23334 23736
spec 23730 23386 23737
refl 23724
law 23739
subst 23727 23723 23388 23738 23740
+ 23403 23447
+ 23399 23547
= 23742 23743
spec 23735 23331 23736
spec 23744 23716 23745
subst 23722 23724 23389 23741 23746
+ 23689 23697
+ 23338 23748
+ 23699 23707
+ 23403 23750
= 23751 23547
= 23750 1
+ 23334 23385
+ 23331 23754
+ 23338 23755
+ 23401 23411
+ 23399 23757
+ 23403 23758
= 23759 1
+ 23338 23754
+ 23331 23761
+ 23403 23757
+ 23399 23763
= 23764 23447
spec 23730 23385 23737
refl 23762
law 23767
subst 23765 23761 23716 23766 23768
spec 23744 23754 23745
subst 23760 23762 23717 23769 23770
+ 23342 23697
+ 23338 23772
+ 23405 23707
+ 23403 23774
= 23775 23547
= 23774 1
+ 23342 23696
+ 23331 23778
+ 23405 23706
+ 23399 23780
= 23781 23447
= 23780 1
+ 23342 23695
+ 23334 23784
+ 23405 23705
+ 23401 23786
= 23787 23455
= 23786 1
+ 23342 23694
+ 23338 23790
+ 23405 23704
+ 23403 23792
= 23793 23547
= 23792 1
+ 23342 23693
+ 23338 23796
+ 23405 23703
+ 23403 23798
= 23799 23547
= 23798 1
+ 23342 23692
+ 23340 23802
+ 23405 23702
+ 23404 23804
= 23805 23572
+ 23405 23572
+ 23405 1
+ 23404 23808
= 23807 23809
+ 3452 8
+ 3452 1
+ 5 23812
= 23811 23813
all 23814
spec 34 23342 464
spec 23815 23340 23816
spec 23810 23344 23817
refl 23803
law 23819
subst 23806 23802 23382 23818 23820
spec 23810 23692 23817
subst 23801 23803 23383 23821 23822
refl 23797
law 23824
subst 23800 23796 23383 23823 23825
+ 23405 23547
+ 23403 23808
= 23827 23828
spec 23815 23338 23816
spec 23829 23693 23830
subst 23795 23797 23384 23826 23831
refl 23791
law 23833
subst 23794 23790 23384 23832 23834
spec 23829 23694 23830
subst 23789 23791 23385 23835 23836
refl 23785
law 23838
subst 23788 23784 23385 23837 23839
+ 23405 23455
+ 23401 23808
= 23841 23842
spec 23815 23334 23816
spec 23843 23695 23844
subst 23783 23785 23754 23840 23845
refl 23779
law 23847
subst 23782 23778 23754 23846 23848
+ 23405 23447
+ 23399 23808
= 23850 23851
spec 23815 23331 23816
spec 23852 23696 23853
subst 23777 23779 23755 23849 23854
refl 23773
law 23856
subst 23776 23772 23755 23855 23857
+ 23699 1
= 23859 23828
+ 3442 5
+ 23861 1
= 23862 23731
all 23863
spec 23 23338 464
spec 23864 23342 23865
spec 23860 23697 23866
subst 23753 23773 23756 23858 23867
subst 23753 23756 23717 23771 23868
refl 23749
law 23870
subst 23752 23748 23717 23869 23871
+ 23700 1
+ 23403 23859
= 23873 23874
spec 23864 23689 23865
spec 23875 23697 23876
subst 23715 23749 23718 23872 23877
subst 23715 23718 23389 23747 23878
refl 23711
law 23880
subst 23714 23710 23389 23879 23881
+ 23701 1
+ 23399 23873
= 23883 23884
+ 3429 5
+ 23886 1
+ 3429 8
= 23887 23888
all 23889
spec 23 23331 464
spec 23890 23690 23891
spec 23885 23697 23892
subst 23709 23711 23390 23882 23893
* 23329 23367
* 23360 23367
+ 23895 23896
* 23369 23376
* 23370 23376
+ 23898 23899
= 23900 1
+ 23691 23896
+ 23701 23899
= 23903 23883
= 23899 1
+ 23340 23343
+ 23340 23906
+ 23334 23907
+ 23691 23908
+ 23404 3424
+ 23404 23910
+ 23401 23911
+ 23701 23912
= 23913 1
+ 23690 23908
+ 23331 23915
+ 23700 23912
+ 23399 23917
= 23918 23447
= 23917 1
+ 23334 23694
+ 23338 23921
spec 23730 23694 23737
+ 23689 23908
+ 23338 23924
+ 23699 23912
+ 23403 23926
= 23927 23547
= 23926 1
+ 23334 23693
+ 23338 23930
spec 23730 23693 23737
+ 23342 23908
+ 23338 23933
+ 23405 23912
+ 23403 23935
= 23936 23547
= 23935 1
+ 23342 23907
+ 23334 23939
+ 23405 23911
+ 23401 23941
= 23942 23455
= 23941 1
+ 23342 23906
+ 23340 23945
+ 23405 23910
+ 23404 23947
= 23948 23572
spec 23810 23343 23817
refl 23946
law 23951
subst 23949 23945 23692 23950 23952
spec 23810 23906 23817
subst 23944 23946 23693 23953 23954
refl 23940
law 23956
subst 23943 23939 23693 23955 23957
spec 23843 23907 23844
subst 23938 23940 23930 23958 23959
refl 23934
law 23961
subst 23937 23933 23930 23960 23962
spec 23860 23908 23866
subst 23929 23934 23931 23963 23964
subst 23929 23931 23921 23932 23965
refl 23925
law 23967
subst 23928 23924 23921 23966 23968
spec 23875 23908 23876
subst 23920 23925 23922 23969 23970
subst 23920 23922 23696 23923 23971
refl 23916
law 23973
subst 23919 23915 23696 23972 23974
spec 23885 23908 23892
subst 23914 23916 23697 23975 23976
* 23332 23367
+ 23895 23978
* 3422 23376
+ 23898 23980
= 23981 1
+ 23691 23978
+ 23701 23980
= 23984 23883
= 23980 1
* 23332 295
* 23332 23366
+ 23987 23988
* 3422 23364
* 3422 23375
+ 23990 23991
= 23992 1
+ 23334 23988
+ 23401 23991
= 23995 23455
= 23991 1
* 23332 23363
* 23332 23365
+ 23998 23999
* 3422 23373
* 3422 23374
+ 24001 24002
= 24003 1
+ 23340 23999
+ 23404 24002
= 24006 23572
= 24002 1
* 23332 23364
+ 23998 24009
* 3422 7278
+ 24001 24011
= 24012 1
+ 23340 24009
+ 23404 24011
= 24015 23572
= 24011 1
* 107 2836
* 309 24018
* 122 1086
* 306 24020
= 24021 1
* 309 2836
* 107 24023
* 122 14749
= 24025 900
= 14749 1
* 2836 309
* 1086 1
* 122 566
= 24029 24030
all 15458
spec 86 107 464
spec 24032 309 24033
spec 24031 309 24034
* 391 309
= 14756 854
refl 24036
law 24038
subst 24037 391 2836 2923 24039
= 1 14756
* 390 1
* 306 900
= 24042 24043
all 1680
spec 86 309 464
spec 24045 107 24046
spec 24044 309 24047
subst 24041 24036 24023 24048 24039
subst 24027 24036 24028 24040 24049
subst 24027 24028 23339 24035 24050
refl 24024
law 24052
subst 24026 24023 23339 24051 24053
* 2836 2836
spec 24031 2836 24034
* 391 2836
* 390 1086
= 24058 1087
refl 24057
law 24060
subst 24059 391 2836 2923 24061
= 1 24058
spec 24044 2836 24047
subst 24063 24057 24019 24064 24061
subst 24022 24057 24055 24062 24065
subst 24022 24055 24024 24056 24066
subst 24022 24024 23343 24054 24067
* 309 23364
* 309 24069
* 306 7278
* 306 24071
= 24072 566
= 24071 1
* 107 391
* 122 390
= 24076 900
refl 24075
law 24078
subst 24077 391 2836 2923 24079
* 2836 107
spec 24031 107 24034
* 391 107
* 390 122
= 24084 548
refl 24083
law 24086
subst 24085 391 2836 2923 24087
= 1 24084
spec 24044 107 24047
subst 24089 24083 24069 24090 24087
subst 24074 24083 24081 24088 24091
subst 24074 24081 24075 24082 24092
subst 24074 24075 24018 24080 24093
refl 24070
law 24095
subst 24073 24069 24018 24094 24096
* 3422 1
* 306 566
= 24098 24099
spec 24045 309 24046
spec 24100 23364 24101
subst 24017 24070 24019 24097 24102
subst 24017 24019 23343 24068 24103
refl 24014
law 24105
subst 24016 24009 23343 24104 24106
+ 1 24011
= 24012 24108
= 24001 1
* 17 2836
* 309 24111
* 107 1086
* 306 24113
= 24114 1
* 17 24023
* 107 14749
= 24117 7225
refl 24116
law 24119
subst 24118 24023 23339 24051 24120
* 17 309
* 24122 2836
* 107 306
* 24124 1
* 107 566
= 24125 24126
* 995 1
* 122 59
= 24128 24129
all 24130
spec 86 17 464
spec 24131 309 24132
spec 24127 2836 24133
* 426 2836
* 376 1086
= 24136 1087
spec 855 17 856
refl 24135
law 24139
subst 24137 426 24122 24138 24140
= 1 24136
* 376 1
* 306 7225
= 24143 24144
spec 24045 17 24046
spec 24145 2836 24146
subst 24142 24135 24112 24147 24140
subst 24115 24135 24123 24141 24148
subst 24115 24123 24116 24134 24149
subst 24115 24116 23340 24121 24150
* 309 23363
* 309 24152
* 306 23373
* 306 24154
= 24155 566
= 24154 1
* 17 391
* 107 390
= 24159 7225
refl 24158
law 24161
subst 24160 391 2836 2923 24162
* 24122 107
spec 24127 107 24133
* 426 107
* 376 122
= 24167 548
refl 24166
law 24169
subst 24168 426 24122 24138 24170
= 1 24167
spec 24145 107 24146
subst 24172 24166 24152 24173 24170
subst 24157 24166 24164 24171 24174
subst 24157 24164 24158 24165 24175
subst 24157 24158 24111 24163 24176
refl 24153
law 24178
subst 24156 24152 24111 24177 24179
spec 24100 23363 24101
subst 24110 24153 24112 24180 24181
subst 24110 24112 23340 24151 24182
refl 24010
law 24184
subst 24109 23998 23340 24183 24185
subst 24013 24014 23906 24107 24186
+ 23373 1
* 3422 24188
+ 24001 24098
= 24189 24190
* 3432 8
* 3432 5
* 3432 1
+ 24193 24194
= 24192 24195
all 24196
spec 74 23332 464
spec 24197 23363 24198
spec 24191 23364 24199
subst 24008 24010 23906 24187 24200
refl 24005
law 24202
subst 24007 23999 23906 24201 24203
+ 1 24002
= 24003 24205
refl 24000
law 24207
subst 24206 23998 23340 24183 24208
subst 24004 24005 23907 24204 24209
spec 24191 23365 24199
subst 23997 24000 23907 24210 24211
refl 23994
law 24213
subst 23996 23988 23907 24212 24214
+ 1 23991
= 23992 24216
= 23990 1
* 17 24122
* 309 24219
* 107 24124
* 306 24221
= 24222 1
* 309 24122
* 17 24224
* 306 24124
* 107 24226
= 24227 7225
= 24226 1
* 24122 309
spec 24127 309 24133
* 426 309
* 376 306
= 24233 854
refl 24232
law 24235
subst 24234 426 24122 24138 24236
= 1 24233
spec 24145 309 24146
subst 24238 24232 24224 24239 24236
subst 24229 24232 24230 24237 24240
subst 24229 24230 23333 24231 24241
refl 24225
law 24243
subst 24228 24224 23333 24242 24244
* 24122 24122
spec 24127 24122 24133
* 426 24122
* 376 24124
* 1 24124
= 24249 24250
refl 24248
law 24252
subst 24251 426 24122 24138 24253
= 1 24249
spec 24145 24122 24146
subst 24255 24248 24220 24256 24253
subst 24223 24248 24246 24254 24257
subst 24223 24246 24225 24247 24258
subst 24223 24225 23334 24245 24259
* 309 295
* 309 24261
* 306 23364
* 306 24263
= 24264 566
= 24263 1
* 17 426
* 107 376
= 24268 7225
refl 24267
law 24270
subst 24269 426 24122 24138 24271
* 24122 17
spec 24127 17 24133
* 426 17
* 376 107
= 24276 786
refl 24275
law 24278
subst 24277 426 24122 24138 24279
= 1 24276
spec 24145 17 24146
subst 24281 24275 24261 24282 24279
subst 24266 24275 24273 24280 24283
subst 24266 24273 24267 24274 24284
subst 24266 24267 24219 24272 24285
refl 24262
law 24287
subst 24265 24261 24219 24286 24288
spec 24100 295 24101
subst 24218 24262 24220 24289 24290
subst 24218 24220 23334 24260 24291
refl 23989
law 24293
subst 24217 23987 23334 24292 24294
subst 23993 23994 23908 24215 24295
+ 23364 1
* 3422 24297
+ 23990 24098
= 24298 24299
spec 24197 295 24198
spec 24300 23366 24301
subst 23986 23989 23908 24296 24302
refl 23983
law 24304
subst 23985 23978 23908 24303 24305
+ 1 23980
= 23981 24307
= 23898 1
* 23329 295
* 23329 23366
+ 24310 24311
* 23369 23364
* 23369 23375
+ 24313 24314
= 24315 1
+ 23331 24311
+ 23399 24314
= 24318 23447
= 24314 1
* 23329 23363
* 23329 23365
+ 24321 24322
* 23369 23373
* 23369 23374
+ 24324 24325
= 24326 1
+ 23338 24322
+ 23403 24325
= 24329 23547
= 24325 1
* 23329 23364
+ 24321 24332
* 23369 7278
+ 24324 24334
= 24335 1
+ 23338 24332
+ 23403 24334
= 24338 23547
= 24334 1
* 260 24018
* 309 24020
= 24342 1
* 260 2836
* 107 24344
* 309 1086
* 122 24346
= 24347 900
= 24346 1
* 1773 309
* 122 309
* 24351 1
* 122 523
= 24352 24353
spec 24032 260 24033
spec 24354 309 24355
* 429 309
* 375 306
= 24358 854
* 1 309
= 523 24360
spec 66 260 464
spec 24361 107 24362
refl 24357
law 24364
subst 24359 429 1773 24363 24365
= 1 24358
* 375 1
* 309 900
= 24368 24369
* 427 1
* 306 59
= 24371 24372
all 24373
spec 86 260 464
spec 24374 107 24375
spec 24370 309 24376
subst 24367 24357 24344 24377 24365
subst 24349 24357 24350 24366 24378
subst 24349 24350 23337 24356 24379
refl 24345
law 24381
subst 24348 24344 23337 24380 24382
* 1773 2836
spec 24354 2836 24355
* 429 2836
* 375 1086
= 24387 1087
refl 24386
law 24389
subst 24388 429 1773 24363 24390
= 1 24387
spec 24370 2836 24376
subst 24392 24386 24341 24393 24390
subst 24343 24386 24384 24391 24394
subst 24343 24384 24345 24385 24395
subst 24343 24345 23342 24383 24396
* 260 24069
* 309 24071
= 24399 523
refl 24398
law 24401
subst 24400 24069 24018 24094 24402
* 23369 1
* 309 566
= 24404 24405
spec 24374 309 24375
spec 24406 23364 24407
subst 24340 24398 24341 24403 24408
subst 24340 24341 23342 24397 24409
refl 24337
law 24411
subst 24339 24332 23342 24410 24412
+ 1 24334
= 24335 24414
= 24324 1
* 260 24111
* 309 24113
= 24418 1
* 17 24344
* 107 24346
= 24421 7225
refl 24420
law 24423
subst 24422 24344 23337 24380 24424
* 1118 2836
* 2836 1
* 107 523
= 24427 24428
spec 24131 260 24132
spec 24429 2836 24430
* 378 2836
* 391 1086
= 24433 1087
spec 24361 17 24362
refl 24432
law 24436
subst 24434 378 1118 24435 24437
= 1 24433
* 391 1
* 309 7225
= 24440 24441
spec 24374 17 24375
spec 24442 2836 24443
subst 24439 24432 24417 24444 24437
subst 24419 24432 24426 24438 24445
subst 24419 24426 24420 24431 24446
subst 24419 24420 23338 24425 24447
* 260 24152
* 309 24154
= 24450 523
refl 24449
law 24452
subst 24451 24152 24111 24177 24453
spec 24406 23363 24407
subst 24416 24449 24417 24454 24455
subst 24416 24417 23338 24448 24456
refl 24333
law 24458
subst 24415 24321 23338 24457 24459
subst 24336 24337 23689 24413 24460
* 23369 24188
+ 24324 24404
= 24462 24463
* 3427 8
* 3427 5
* 3427 1
+ 24466 24467
= 24465 24468
all 24469
spec 74 23329 464
spec 24470 23363 24471
spec 24464 23364 24472
subst 24331 24333 23689 24461 24473
refl 24328
law 24475
subst 24330 24322 23689 24474 24476
+ 1 24325
= 24326 24478
refl 24323
law 24480
subst 24479 24321 23338 24457 24481
subst 24327 24328 23690 24477 24482
spec 24464 23365 24472
subst 24320 24323 23690 24483 24484
refl 24317
law 24486
subst 24319 24311 23690 24485 24487
+ 1 24314
= 24315 24489
= 24313 1
* 260 24219
* 309 24221
= 24493 1
* 260 24122
* 17 24495
* 309 24124
* 107 24497
= 24498 7225
= 24497 1
* 1118 309
spec 24429 309 24430
* 378 309
* 391 306
= 24504 854
refl 24503
law 24506
subst 24505 378 1118 24435 24507
= 1 24504
spec 24442 309 24443
subst 24509 24503 24495 24510 24507
subst 24500 24503 24501 24508 24511
subst 24500 24501 23330 24502 24512
refl 24496
law 24514
subst 24499 24495 23330 24513 24515
* 1118 24122
spec 24429 24122 24430
* 378 24122
* 391 24124
= 24520 24250
refl 24519
law 24522
subst 24521 378 1118 24435 24523
= 1 24520
spec 24442 24122 24443
subst 24525 24519 24492 24526 24523
subst 24494 24519 24517 24524 24527
subst 24494 24517 24496 24518 24528
subst 24494 24496 23331 24516 24529
* 260 24261
* 309 24263
= 24532 523
refl 24531
law 24534
subst 24533 24261 24219 24286 24535
spec 24406 295 24407
subst 24491 24531 24492 24536 24537
subst 24491 24492 23331 24530 24538
refl 24312
law 24540
subst 24490 24310 23331 24539 24541
subst 24316 24317 23691 24488 24542
* 23369 24297
+ 24313 24404
= 24544 24545
spec 24470 295 24471
spec 24546 23366 24547
subst 24309 24312 23691 24543 24548
refl 23979
law 24550
subst 24308 23895 23691 24549 24551
subst 23982 23983 23909 24306 24552
* 23370 1
+ 24404 24098
= 24554 24555
+ 3427 5
* 24557 1
+ 24467 59
= 24558 24559
all 24560
spec 80 23329 464
spec 24561 23332 24562
spec 24556 23367 24563
subst 23905 23979 23909 24553 24564
subst 23905 23909 23697 23977 24565
refl 23902
law 24567
subst 23904 23896 23697 24566 24568
+ 1 23899
= 23900 24570
refl 23897
law 24572
subst 24571 23895 23691 24549 24573
subst 23901 23902 23698 24569 24574
* 23371 1
+ 24404 24554
= 24576 24577
spec 24561 23360 24562
spec 24578 23367 24579
subst 23688 23897 23698 24575 24580
subst 23688 23698 23390 23894 24581
refl 23685
law 24583
subst 23687 23679 23390 24582 24584
+ 1 23682
= 23683 24586
= 23681 1
* 7286 295
* 7286 23366
+ 24589 24590
* 23332 23375
+ 24009 24592
= 24593 1
+ 23328 24590
+ 23343 24592
= 24596 23423
= 24592 1
* 7286 23363
* 7286 23365
+ 24599 24600
* 23332 23373
* 23332 23374
+ 24602 24603
= 24604 1
+ 23336 24600
+ 23393 24603
= 24607 23457
= 24603 1
* 7286 23364
+ 24599 24610
* 23332 7278
+ 24602 24612
= 24613 1
+ 23336 24610
+ 23393 24612
= 24616 23457
= 24612 1
* 107 1773
* 260 24619
* 122 24351
* 309 24621
= 24622 1
* 260 1773
* 107 24624
* 309 24351
* 122 24626
= 24627 900
= 24626 1
* 1773 260
spec 24354 260 24355
* 429 260
* 375 309
= 24633 24360
refl 24632
law 24635
subst 24634 429 1773 24363 24636
= 1 24633
spec 24370 260 24376
subst 24638 24632 24624 24639 24636
subst 24629 24632 24630 24637 24640
subst 24629 24630 23335 24631 24641
refl 24625
law 24643
subst 24628 24624 23335 24642 24644
* 1773 1773
spec 24354 1773 24355
* 429 1773
* 375 24351
* 1 24351
= 24649 24650
refl 24648
law 24652
subst 24651 429 1773 24363 24653
= 1 24649
spec 24370 1773 24376
subst 24655 24648 24620 24656 24653
subst 24623 24648 24646 24654 24657
subst 24623 24646 24625 24647 24658
subst 24623 24625 23341 24645 24659
* 260 23364
* 260 24661
* 309 7278
* 309 24663
= 24664 523
= 24663 1
* 107 429
* 122 375
= 24668 900
refl 24667
law 24670
subst 24669 429 1773 24363 24671
* 1773 107
spec 24354 107 24355
* 429 107
* 375 122
= 24676 548
refl 24675
law 24678
subst 24677 429 1773 24363 24679
= 1 24676
spec 24370 107 24376
subst 24681 24675 24661 24682 24679
subst 24666 24675 24673 24680 24683
subst 24666 24673 24667 24674 24684
subst 24666 24667 24619 24672 24685
refl 24662
law 24687
subst 24665 24661 24619 24686 24688
* 23332 1
* 309 523
= 24690 24691
spec 24374 260 24375
spec 24692 23364 24693
subst 24618 24662 24620 24689 24694
subst 24618 24620 23341 24660 24695
refl 24615
law 24697
subst 24617 24610 23341 24696 24698
+ 1 24612
= 24613 24700
= 24602 1
* 17 1773
* 260 24703
* 107 24351
* 309 24705
= 24706 1
* 17 24624
* 107 24626
= 24709 7225
refl 24708
law 24711
subst 24710 24624 23335 24642 24712
* 1118 1773
spec 24429 1773 24430
* 378 1773
* 391 24351
= 24717 24650
refl 24716
law 24719
subst 24718 378 1118 24435 24720
= 1 24717
spec 24442 1773 24443
subst 24722 24716 24704 24723 24720
subst 24707 24716 24714 24721 24724
subst 24707 24714 24708 24715 24725
subst 24707 24708 23336 24713 24726
* 260 23363
* 260 24728
* 309 23373
* 309 24730
= 24731 523
= 24730 1
* 17 429
* 107 375
= 24735 7225
refl 24734
law 24737
subst 24736 429 1773 24363 24738
* 1118 107
spec 24429 107 24430
* 378 107
* 391 122
= 24743 548
refl 24742
law 24745
subst 24744 378 1118 24435 24746
= 1 24743
spec 24442 107 24443
subst 24748 24742 24728 24749 24746
subst 24733 24742 24740 24747 24750
subst 24733 24740 24734 24741 24751
subst 24733 24734 24703 24739 24752
refl 24729
law 24754
subst 24732 24728 24703 24753 24755
spec 24692 23363 24693
subst 24702 24729 24704 24756 24757
subst 24702 24704 23336 24727 24758
refl 24611
law 24760
subst 24701 24599 23336 24759 24761
subst 24614 24615 23379 24699 24762
* 23332 24188
+ 24602 24690
= 24764 24765
* 3422 8
* 3422 5
+ 24768 24098
= 24767 24769
all 24770
spec 74 7286 464
spec 24771 23363 24772
spec 24766 23364 24773
subst 24609 24611 23379 24763 24774
refl 24606
law 24776
subst 24608 24600 23379 24775 24777
+ 1 24603
= 24604 24779
refl 24601
law 24781
subst 24780 24599 23336 24759 24782
subst 24605 24606 23380 24778 24783
spec 24766 23365 24773
subst 24598 24601 23380 24784 24785
refl 24595
law 24787
subst 24597 24590 23380 24786 24788
+ 1 24592
= 24593 24790
= 24009 1
* 17 1118
* 260 24793
= 24019 1
* 260 1118
* 17 24796
= 24024 7225
= 24023 1
* 1118 260
spec 24429 260 24430
* 378 260
= 24036 24360
refl 24802
law 24804
subst 24803 378 1118 24435 24805
= 1 24036
spec 24442 260 24443
subst 24807 24802 24796 24808 24805
subst 24799 24802 24800 24806 24809
subst 24799 24800 23327 24801 24810
refl 24797
law 24812
subst 24798 24796 23327 24811 24813
* 1118 1118
spec 24429 1118 24430
* 378 1118
* 1 2836
= 24057 24818
refl 24817
law 24820
subst 24819 378 1118 24435 24821
= 1 24057
spec 24442 1118 24443
subst 24823 24817 24794 24824 24821
subst 24795 24817 24815 24822 24825
subst 24795 24815 24797 24816 24826
subst 24795 24797 23328 24814 24827
* 260 295
* 260 24829
= 24070 523
= 24069 1
* 17 378
= 24075 7225
refl 24833
law 24835
subst 24834 378 1118 24435 24836
* 1118 17
spec 24429 17 24430
* 378 17
= 24083 786
refl 24840
law 24842
subst 24841 378 1118 24435 24843
= 1 24083
spec 24442 17 24443
subst 24845 24840 24829 24846 24843
subst 24832 24840 24838 24844 24847
subst 24832 24838 24833 24839 24848
subst 24832 24833 24793 24837 24849
refl 24830
law 24851
subst 24831 24829 24793 24850 24852
spec 24692 295 24693
subst 24792 24830 24794 24853 24854
subst 24792 24794 23328 24828 24855
refl 24591
law 24857
subst 24791 24589 23328 24856 24858
subst 24594 24595 23381 24789 24859
* 23332 24297
+ 24009 24690
= 24861 24862
spec 24771 295 24772
spec 24863 23366 24864
subst 24588 24591 23381 24860 24865
refl 23680
law 24867
subst 24587 23678 23381 24866 24868
subst 23684 23685 23391 24585 24869
* 23372 1
+ 24690 24576
= 24871 24872
+ 3422 5
* 24874 1
+ 24098 59
= 24875 24876
all 24877
spec 80 7286 464
spec 24878 23361 24879
spec 24873 23367 24880
subst 23378 23680 23391 24870 24881
subst 23378 23391 23358 23677 24882
* 23362 253
* 23372 2432
= 24885 24871
= 2432 1
+ 17 107
* 24888 24888
+ 107 122
* 24890 24890
= 24891 1
+ 295 23363
+ 24893 23365
+ 23364 23373
+ 24895 1
+ 23364 24188
= 24896 24897
+ 7278 5
+ 24899 1
+ 7278 8
= 24900 24901
all 24902
spec 23 295 464
spec 24903 23363 24904
spec 24898 23365 24905
* 17 24888
* 107 24888
+ 24907 24908
* 107 24890
* 122 24890
+ 24910 24911
= 24912 1
+ 24893 24908
+ 24895 24911
= 24915 24896
= 24911 1
+ 250 23364
+ 525 7278
+ 1 7278
= 24919 24920
= 900 548
spec 66 107 464
spec 24922 17 24923
refl 24918
law 24925
subst 24921 250 23363 24924 24926
* 122 108
+ 525 900
= 24928 24929
all 1863
spec 74 107 464
spec 24931 17 24932
spec 24930 107 24933
subst 24917 24918 23365 24927 24934
refl 24914
law 24936
subst 24916 24908 23365 24935 24937
+ 1 24911
= 24912 24939
* 107 108
+ 23364 7225
= 24941 24942
* 122 8
+ 995 900
= 24944 24945
all 24946
spec 74 17 464
spec 24947 17 24948
spec 24943 107 24949
refl 24909
law 24951
subst 24940 24907 24893 24950 24952
subst 24913 24914 24894 24938 24953
* 24890 1
+ 7225 900
= 24955 24956
+ 122 5
* 24958 1
+ 900 59
= 24959 24960
all 24961
spec 80 17 464
spec 24962 107 24963
spec 24957 24888 24964
subst 24892 24909 24894 24954 24965
subst 24892 24894 23367 24906 24966
* 24888 252
* 24890 346
= 24969 24955
+ 1 122
= 123 24971
spec 15 107 464
spec 24972 17 24973
refl 24968
law 24975
subst 24970 252 24888 24974 24976
* 1 346
= 2432 24978
refl 253
law 24980
subst 24979 252 24888 24974 24981
subst 24887 24968 24889 24977 24982
subst 24887 24889 23367 24967 24983
refl 24884
law 24985
subst 24886 253 23367 24984 24986
= 2425 1
+ 260 309
* 24989 24989
+ 309 306
* 24991 24991
= 24992 1
+ 7286 23329
+ 24994 23360
+ 23332 23369
+ 24996 1
+ 23369 1
+ 23332 24998
= 24997 24999
+ 24874 1
+ 3422 8
= 25001 25002
all 25003
spec 23 7286 464
spec 25004 23329 25005
spec 25000 23360 25006
* 260 24989
* 309 24989
+ 25008 25009
* 309 24991
* 306 24991
+ 25011 25012
= 25013 1
+ 24994 25009
+ 24996 25012
= 25016 24997
= 25012 1
+ 310 23332
+ 2421 3422
+ 1 3422
= 25020 25021
spec 855 260 856
refl 25019
law 25024
subst 25022 310 23329 25023 25025
+ 309 1
* 306 25027
+ 2421 566
= 25028 25029
* 305 8
+ 711 1469
= 25031 25032
all 25033
spec 74 309 464
spec 25034 260 25035
spec 25030 309 25036
subst 25018 25019 23360 25026 25037
refl 25015
law 25039
subst 25017 25009 23360 25038 25040
+ 1 25012
= 25013 25042
* 309 25027
+ 23332 523
= 25044 25045
* 306 8
+ 427 566
= 25047 25048
all 25049
spec 74 260 464
spec 25050 260 25051
spec 25046 309 25052
refl 25010
law 25054
subst 25043 25008 24994 25053 25055
subst 25014 25015 24995 25041 25056
* 24991 1
+ 523 566
= 25058 25059
+ 306 5
* 25061 1
+ 566 59
= 25062 25063
all 25064
spec 80 260 464
spec 25065 309 25066
spec 25060 24989 25067
subst 24993 25010 24995 25057 25068
subst 24993 24995 23362 25007 25069
* 24989 312
* 24991 345
= 25072 25058
+ 1 306
= 2820 25074
spec 15 309 464
spec 25075 260 25076
refl 25071
law 25078
subst 25073 312 24989 25077 25079
* 1 345
= 2425 25081
refl 313
law 25083
subst 25082 312 24989 25077 25084
subst 24988 25071 24990 25080 25085
subst 24988 24990 23362 25070 25086
subst 23322 313 23362 25087 23324
subst 19080 24884 23368 24987 25088
subst 19080 23368 23358 24883 25089
subst 23359 19078 23358 25090 23324
+ 1773 2836
+ 24122 25092
+ 1118 25093
* 25094 25094
+ 24351 1086
+ 24124 25096
+ 2836 25097
* 25098 25098
= 25099 1
+ 23336 23338
+ 23331 25101
+ 23328 25102
+ 23336 23351
+ 23334 25104
+ 23331 25105
+ 25103 25106
+ 23393 23403
+ 23399 25108
+ 23343 25109
+ 23393 23435
+ 23401 25111
+ 23399 25112
+ 25110 25113
= 25114 1
+ 25102 25106
+ 23328 25116
+ 25109 25113
+ 23343 25118
= 25119 23423
= 25118 1
+ 25101 25106
+ 23331 25122
+ 25108 25113
+ 23399 25124
= 25125 23447
= 25124 1
+ 23338 25106
+ 23336 25128
+ 23403 25113
+ 23393 25130
= 25131 23457
= 25130 1
+ 23338 25105
+ 23331 25134
+ 23403 25112
+ 23399 25136
= 25137 23447
= 25136 1
+ 23338 25104
+ 23334 25140
+ 23403 25111
+ 23401 25142
= 25143 23455
+ 23403 23457
+ 23393 23547
= 25145 25146
spec 23735 23336 23736
spec 25147 23351 25148
refl 25141
law 25150
subst 25144 25140 23353 25149 25151
spec 23730 25104 23737
subst 25139 25141 23426 25152 25153
refl 25135
law 25155
subst 25138 25134 23426 25154 25156
spec 23744 25105 23745
subst 25133 25135 23427 25157 25158
refl 25129
law 25160
subst 25132 25128 23427 25159 25161
+ 25108 1
= 25163 25146
spec 23647 23338 23648
spec 25164 25106 25165
subst 25127 25129 23443 25162 25166
subst 25127 23443 23356 23476 25167
refl 25123
law 25169
subst 25126 25122 23356 25168 25170
+ 25109 1
+ 23399 25163
= 25172 25173
spec 23890 25101 23891
spec 25174 25106 25175
subst 25121 25123 23357 25171 25176
refl 25117
law 25178
subst 25120 25116 23357 25177 25179
+ 25110 1
+ 23343 25172
= 25181 25182
spec 23673 25102 23674
spec 25183 25106 25184
subst 25115 25117 23358 25180 25185
* 1118 25094
* 25093 25094
+ 25187 25188
* 2836 25098
* 25097 25098
+ 25190 25191
= 25192 1
+ 25103 25188
+ 25110 25191
= 25195 25181
= 25191 1
+ 23338 23340
+ 23334 25198
+ 23331 25199
+ 23338 23347
+ 23338 25201
+ 23336 25202
+ 25200 25203
+ 23403 23404
+ 23401 25205
+ 23399 25206
+ 23403 23431
+ 23403 25208
+ 23393 25209
+ 25207 25210
= 25211 1
+ 25199 25203
+ 23331 25213
+ 25206 25210
+ 23399 25215
= 25216 23447
= 25215 1
+ 25198 25203
+ 23334 25219
+ 25205 25210
+ 23401 25221
= 25222 23455
= 25221 1
+ 23336 23350
+ 23338 25225
spec 25147 23350 25148
+ 23340 25203
+ 23338 25228
+ 23404 25210
+ 23403 25230
= 25231 23547
= 25230 1
+ 23340 25202
+ 23336 25234
+ 23404 25209
+ 23393 25236
= 25237 23457
= 25236 1
+ 23340 25201
+ 23338 25240
+ 23404 25208
+ 23403 25242
= 25243 23547
+ 23404 23547
+ 23403 23572
= 25245 25246
+ 3446 8
+ 3446 1
+ 5 25249
= 25248 25250
all 25251
spec 34 23340 464
spec 25252 23338 25253
spec 25247 23347 25254
refl 25241
law 25256
subst 25244 25240 23349 25255 25257
spec 25247 25201 25254
subst 25239 25241 23350 25258 25259
refl 25235
law 25261
subst 25238 25234 23350 25260 25262
+ 23404 23457
+ 23393 23572
= 25264 25265
spec 25252 23336 25253
spec 25266 25202 25267
subst 25233 25235 25225 25263 25268
refl 25229
law 25270
subst 25232 25228 25225 25269 25271
+ 25205 1
= 25273 25246
spec 23864 23340 23865
spec 25274 25203 25275
subst 25224 25229 25226 25272 25276
subst 25224 25226 25104 25227 25277
refl 25220
law 25279
subst 25223 25219 25104 25278 25280
+ 25206 1
+ 23401 25273
= 25282 25283
+ 3434 5
+ 25285 1
+ 3434 8
= 25286 25287
all 25288
spec 23 23334 464
spec 25289 25198 25290
spec 25284 25203 25291
subst 25218 25220 25105 25281 25292
refl 25214
law 25294
subst 25217 25213 25105 25293 25295
+ 25207 1
+ 23399 25282
= 25297 25298
spec 23890 25199 23891
spec 25299 25203 25300
subst 25212 25214 25106 25296 25301
* 24122 25094
* 25092 25094
+ 25303 25304
* 24124 25098
* 25096 25098
+ 25306 25307
= 25308 1
+ 25200 25304
+ 25207 25307
= 25311 25297
= 25307 1
+ 23341 23342
+ 23338 25314
+ 23336 25315
+ 23338 23692
+ 25316 25317
+ 23394 23405
+ 23403 25319
+ 23393 25320
+ 23403 23702
+ 25321 25322
= 25323 1
+ 25315 25317
+ 23336 25325
+ 25320 25322
+ 23393 25327
= 25328 23457
= 25327 1
+ 25314 25317
+ 23338 25331
+ 25319 25322
+ 23403 25333
= 25334 23547
= 25333 1
+ 23338 23382
+ 23341 25337
+ 23403 23408
+ 23394 25339
= 25340 1
+ 23338 23568
+ 23403 23570
= 25343 23547
refl 25342
law 25345
subst 25344 23568 23347 23585 25346
spec 23596 23382 23597
subst 25341 25342 25201 25347 25348
+ 23342 25317
+ 23341 25350
+ 23405 25322
+ 23394 25352
= 25353 23575
= 25352 1
+ 23338 23802
+ 23403 23804
= 25357 23547
refl 25356
law 25359
subst 25358 23802 23382 23818 25360
spec 23829 23692 23830
subst 25355 25356 25337 25361 25362
refl 25351
law 25364
subst 25354 25350 25337 25363 25365
+ 25319 1
+ 23394 23808
= 25367 25368
+ 3449 5
+ 25370 1
= 25371 23578
all 25372
spec 23 23341 464
spec 25373 23342 25374
spec 25369 25317 25375
subst 25336 25351 25338 25366 25376
subst 25336 25338 25201 25349 25377
refl 25332
law 25379
subst 25335 25331 25201 25378 25380
+ 25320 1
+ 23403 25367
= 25382 25383
spec 23864 25314 23865
spec 25384 25317 25385
subst 25330 25332 25202 25381 25386
refl 25326
law 25388
subst 25329 25325 25202 25387 25389
+ 25321 1
+ 23393 25382
= 25391 25392
spec 23647 25315 23648
spec 25393 25317 25394
subst 25324 25326 25203 25390 25395
* 1773 25094
* 2836 25094
+ 25397 25398
* 24351 25098
* 1086 25098
+ 25400 25401
= 25402 1
+ 25316 25398
+ 25321 25401
= 25405 25391
= 25401 1
* 2836 1118
* 2836 25093
+ 25408 25409
* 1086 2836
* 1086 25097
+ 25411 25412
= 25413 1
+ 23338 25409
+ 23403 25412
= 25416 23547
= 25412 1
* 2836 24122
* 2836 25092
+ 25419 25420
* 1086 24124
* 1086 25096
+ 25422 25423
= 25424 1
+ 23340 25420
+ 23404 25423
= 25427 23572
= 25423 1
* 2836 1773
+ 25430 24055
* 1086 24351
* 1086 1086
+ 25432 25433
= 25434 1
+ 23342 24055
+ 23405 25433
= 25437 23808
= 25433 1
subst 25439 24024 23343 24054 24056
refl 25436
law 25441
subst 25438 24055 23343 25440 25442
+ 1 25433
= 25434 25444
= 25432 1
* 309 1773
* 107 25447
* 306 24351
* 122 25449
= 25450 900
= 25449 1
* 107 310
* 122 2421
= 25454 900
refl 25453
law 25456
subst 25455 310 23329 25023 25457
* 2836 260
spec 24031 260 24034
* 391 260
* 390 309
= 25462 24360
refl 25461
law 25464
subst 25463 391 2836 2923 25465
= 1 25462
spec 24044 260 24047
subst 25467 25461 25447 25468 25465
subst 25452 25461 25459 25466 25469
subst 25452 25459 25453 25460 25470
subst 25452 25453 23337 25458 25471
refl 25448
law 25473
subst 25451 25447 23337 25472 25474
spec 24031 1773 24034
subst 25446 25448 23342 25475 25476
refl 25431
law 25478
subst 25445 25430 23342 25477 25479
subst 25435 25436 23344 25443 25480
+ 24351 1
* 1086 25482
+ 25432 24029
= 25483 25484
* 1092 8
* 1092 5
+ 25487 14631
= 25486 25488
all 25489
spec 74 2836 464
spec 25490 1773 25491
spec 25485 2836 25492
subst 25429 25431 23344 25481 25493
refl 25426
law 25495
subst 25428 25420 23344 25494 25496
+ 1 25423
= 25424 25498
= 25422 1
* 107 23333
* 122 23400
= 25502 1
* 23363 23332
* 23373 1
* 107 900
= 25505 25506
spec 24131 107 24132
spec 25507 23332 25508
* 250 23332
* 525 3422
* 1 3422
= 25511 25512
refl 25510
law 25514
subst 25513 250 23363 24924 25515
= 1 25511
* 525 1
* 122 7225
= 25518 25519
spec 24032 17 24033
spec 25520 23332 25521
subst 25517 25510 25501 25522 25515
subst 25503 25510 25504 25516 25523
subst 25503 25504 23340 25509 25524
* 107 24224
* 122 24226
= 25527 900
refl 25526
law 25529
subst 25528 24224 23333 24242 25530
spec 24031 24122 24034
subst 25500 25526 25501 25531 25532
subst 25500 25501 23340 25525 25533
refl 25421
law 25535
subst 25499 25419 23340 25534 25536
subst 25425 25426 23692 25497 25537
+ 24124 1
* 1086 25539
+ 25422 24029
= 25540 25541
spec 25490 24122 25491
spec 25542 25092 25543
subst 25418 25421 23692 25538 25544
refl 25415
law 25546
subst 25417 25409 23692 25545 25547
+ 1 25412
= 25413 25549
= 25411 1
* 107 23330
* 122 23398
= 25553 1
* 23363 23329
spec 25507 23329 25508
* 250 23329
* 525 23369
* 1 23369
= 25558 25559
refl 25557
law 25561
subst 25560 250 23363 24924 25562
= 1 25558
spec 25520 23329 25521
subst 25564 25557 25552 25565 25562
subst 25554 25557 25555 25563 25566
subst 25554 25555 23338 25556 25567
* 309 1118
* 107 25569
* 306 2836
* 122 25571
= 25572 900
= 25571 1
* 17 310
* 107 2421
= 25576 7225
refl 25575
law 25578
subst 25577 310 23329 25023 25579
* 24122 260
spec 24127 260 24133
* 426 260
* 376 309
= 25584 24360
refl 25583
law 25586
subst 25585 426 24122 24138 25587
= 1 25584
spec 24145 260 24146
subst 25589 25583 25569 25590 25587
subst 25574 25583 25581 25588 25591
subst 25574 25581 25575 25582 25592
subst 25574 25575 23330 25580 25593
refl 25570
law 25595
subst 25573 25569 23330 25594 25596
spec 24031 1118 24034
subst 25551 25570 25552 25597 25598
subst 25551 25552 23338 25568 25599
refl 25410
law 25601
subst 25550 25408 23338 25600 25602
subst 25414 25415 25317 25548 25603
+ 2836 1
* 1086 25605
+ 25411 24029
= 25606 25607
spec 25490 1118 25491
spec 25608 25093 25609
subst 25407 25410 25317 25604 25610
refl 25404
law 25612
subst 25406 25398 25317 25611 25613
+ 1 25401
= 25402 25615
= 25400 1
* 1773 1118
* 1773 25093
+ 25618 25619
* 24351 2836
* 24351 25097
+ 25621 25622
= 25623 1
+ 23336 25619
+ 23393 25622
= 25626 23457
= 25622 1
* 1773 24122
* 1773 25092
+ 25629 25630
* 24351 24124
* 24351 25096
+ 25632 25633
= 25634 1
+ 23338 25630
+ 23403 25633
= 25637 23547
= 25633 1
+ 24646 24384
* 24351 24351
* 24351 1086
+ 25641 25642
= 25643 1
+ 23341 24384
+ 23394 25642
= 25646 23575
= 25642 1
subst 25648 24345 23342 24383 24385
refl 25645
law 25650
subst 25647 24384 23342 25649 25651
+ 1 25642
= 25643 25653
= 25641 1
subst 25655 24625 23341 24645 24647
refl 25640
law 25657
subst 25654 24646 23341 25656 25658
subst 25644 25645 25314 25652 25659
* 24351 25482
+ 25641 24352
= 25661 25662
* 1090 8
* 1090 5
* 1090 1
+ 25665 25666
= 25664 25667
all 25668
spec 74 1773 464
spec 25669 1773 25670
spec 25663 2836 25671
subst 25639 25640 25314 25660 25672
refl 25636
law 25674
subst 25638 25630 25314 25673 25675
+ 1 25633
= 25634 25677
= 25632 1
* 107 24495
* 122 24497
= 25681 900
refl 25680
law 25683
subst 25682 24495 23330 24513 25684
spec 24354 24122 24355
subst 25679 25680 25552 25685 25686
subst 25679 25552 23338 25568 25687
refl 25631
law 25689
subst 25678 25629 23338 25688 25690
subst 25635 25636 25315 25676 25691
* 24351 25539
+ 25632 24352
= 25693 25694
spec 25669 24122 25670
spec 25695 25092 25696
subst 25628 25631 25315 25692 25697
refl 25625
law 25699
subst 25627 25619 25315 25698 25700
+ 1 25622
= 25623 25702
= 25621 1
* 107 23327
* 122 23339
= 25706 1
* 23363 7286
spec 25507 7286 25508
* 250 7286
* 525 23332
* 1 23332
= 25711 25712
refl 25710
law 25714
subst 25713 250 23363 24924 25715
= 1 25711
spec 25520 7286 25521
subst 25717 25710 25705 25718 25715
subst 25707 25710 25708 25716 25719
subst 25707 25708 23336 25709 25720
* 107 24796
* 122 24023
= 25723 900
refl 25722
law 25725
subst 25724 24796 23327 24811 25726
spec 24354 1118 24355
subst 25704 25722 25705 25727 25728
subst 25704 25705 23336 25721 25729
refl 25620
law 25731
subst 25703 25618 23336 25730 25732
subst 25624 25625 25316 25701 25733
* 24351 25605
+ 25621 24352
= 25735 25736
spec 25669 1118 25670
spec 25737 25093 25738
subst 25617 25620 25316 25734 25739
refl 25399
law 25741
subst 25616 25397 25316 25740 25742
subst 25403 25404 25318 25614 25743
* 25096 1
+ 24352 24029
= 25745 25746
+ 1090 5
* 25748 1
+ 25666 59
= 25749 25750
all 25751
spec 80 1773 464
spec 25752 2836 25753
spec 25747 25094 25754
subst 25313 25399 25318 25744 25755
subst 25313 25318 25203 25396 25756
refl 25310
law 25758
subst 25312 25304 25203 25757 25759
+ 1 25307
= 25308 25761
= 25306 1
* 24122 1118
* 24122 25093
+ 25764 25765
* 24124 2836
* 24124 25097
+ 25767 25768
= 25769 1
+ 23331 25765
+ 23399 25768
= 25772 23447
= 25768 1
* 24122 25092
+ 24246 25775
* 24124 24124
* 24124 25096
+ 25777 25778
= 25779 1
+ 23334 25775
+ 23401 25778
= 25782 23455
= 25778 1
* 24122 1773
+ 25785 24123
* 24124 24351
* 24124 1086
+ 25787 25788
= 25789 1
+ 23338 24123
+ 23403 25788
= 25792 23547
= 25788 1
subst 25794 24116 23340 24121 24134
refl 25791
law 25796
subst 25793 24123 23340 25795 25797
+ 1 25788
= 25789 25799
= 25787 1
* 17 25447
* 107 25449
= 25803 7225
refl 25802
law 25805
subst 25804 25447 23337 25472 25806
spec 24127 1773 24133
subst 25801 25802 23338 25807 25808
refl 25786
law 25810
subst 25800 25785 23338 25809 25811
subst 25790 25791 25198 25798 25812
* 24124 25482
+ 25787 24125
= 25814 25815
* 1088 8
* 1088 5
* 1088 1
+ 25818 25819
= 25817 25820
all 25821
spec 74 24122 464
spec 25822 1773 25823
spec 25816 2836 25824
subst 25784 25786 25198 25813 25825
refl 25781
law 25827
subst 25783 25775 25198 25826 25828
+ 1 25778
= 25779 25830
= 25777 1
subst 25832 24225 23334 24245 24247
refl 25776
law 25834
subst 25831 24246 23334 25833 25835
subst 25780 25781 25199 25829 25836
* 24124 25539
+ 25777 24125
= 25838 25839
spec 25822 24122 25823
spec 25840 25092 25841
subst 25774 25776 25199 25837 25842
refl 25771
law 25844
subst 25773 25765 25199 25843 25845
+ 1 25768
= 25769 25847
= 25767 1
* 17 25569
* 107 25571
= 25851 7225
refl 25850
law 25853
subst 25852 25569 23330 25594 25854
spec 24127 1118 24133
subst 25849 25850 23331 25855 25856
refl 25766
law 25858
subst 25848 25764 23331 25857 25859
subst 25770 25771 25200 25846 25860
* 24124 25605
+ 25767 24125
= 25862 25863
spec 25822 1118 25823
spec 25864 25093 25865
subst 25763 25766 25200 25861 25866
refl 25305
law 25868
subst 25762 25303 25200 25867 25869
subst 25309 25310 25204 25760 25870
* 25097 1
+ 24125 25745
= 25872 25873
+ 1088 5
* 25875 1
+ 25819 59
= 25876 25877
all 25878
spec 80 24122 464
spec 25879 25092 25880
spec 25874 25094 25881
subst 25197 25305 25204 25871 25882
subst 25197 25204 25106 25302 25883
refl 25194
law 25885
subst 25196 25188 25106 25884 25886
+ 1 25191
= 25192 25888
= 25190 1
* 1118 25093
+ 24815 25891
* 2836 25097
+ 24055 25893
= 25894 1
+ 23328 25891
+ 23343 25893
= 25897 23423
= 25893 1
* 1118 25092
+ 24517 25900
* 2836 24124
* 2836 25096
+ 25902 25903
= 25904 1
+ 23331 25900
+ 23399 25903
= 25907 23447
= 25903 1
+ 24714 24426
* 2836 24351
* 2836 1086
+ 25911 25912
= 25913 1
+ 23336 24426
+ 23393 25912
= 25916 23457
= 25912 1
subst 25918 24420 23338 24425 24431
refl 25915
law 25920
subst 25917 24426 23338 25919 25921
+ 1 25912
= 25913 25923
= 25911 1
subst 25925 24708 23336 24713 24715
refl 25910
law 25927
subst 25924 24714 23336 25926 25928
subst 25914 25915 25101 25922 25929
* 2836 25482
+ 25911 24427
= 25931 25932
* 1086 8
* 1086 5
+ 25935 24029
= 25934 25936
all 25937
spec 74 1118 464
spec 25938 1773 25939
spec 25933 2836 25940
subst 25909 25910 25101 25930 25941
refl 25906
law 25943
subst 25908 25900 25101 25942 25944
+ 1 25903
= 25904 25946
= 25902 1
subst 25948 24496 23331 24516 24518
refl 25901
law 25950
subst 25947 24517 23331 25949 25951
subst 25905 25906 25102 25945 25952
* 2836 25539
+ 25902 24427
= 25954 25955
spec 25938 24122 25939
spec 25956 25092 25957
subst 25899 25901 25102 25953 25958
refl 25896
law 25960
subst 25898 25891 25102 25959 25961
+ 1 25893
= 25894 25963
= 24055 1
subst 25965 24797 23328 24814 24816
refl 25892
law 25967
subst 25964 24815 23328 25966 25968
subst 25895 25896 25103 25962 25969
* 2836 25605
+ 24055 24427
= 25971 25972
spec 25938 1118 25939
spec 25973 25093 25974
subst 25890 25892 25103 25970 25975
refl 25189
law 25977
subst 25889 25187 25103 25976 25978
subst 25193 25194 25107 25887 25979
* 25098 1
+ 24427 25872
= 25981 25982
+ 1086 5
* 25984 1
+ 24029 59
= 25985 25986
all 25987
spec 80 1118 464
spec 25988 25093 25989
spec 25983 25094 25990
subst 25100 25189 25107 25980 25991
subst 25100 25107 23358 25186 25992
* 25094 1022
* 25098 347
= 25995 25981
* 24989 24888
* 24991 24890
= 25998 1
+ 1118 1773
+ 24122 2836
+ 26000 26001
+ 2836 24351
+ 24124 1086
+ 26003 26004
= 26005 1
+ 1773 26001
+ 1118 26007
+ 24351 26004
+ 2836 26009
= 26010 25605
+ 24351 25539
+ 24124 25482
= 26012 26013
+ 1090 8
+ 1090 1
+ 5 26016
= 26015 26017
all 26018
spec 34 1773 464
spec 26019 24122 26020
spec 26014 2836 26021
refl 26008
law 26023
subst 26011 26007 25093 26022 26024
+ 26003 1
+ 2836 25482
= 26026 26027
+ 25984 1
+ 1086 8
= 26029 26030
all 26031
spec 23 1118 464
spec 26032 1773 26033
spec 26028 26001 26034
subst 26006 26008 25094 26025 26035
* 260 24888
* 309 24888
+ 26037 26038
* 309 24890
* 306 24890
+ 26040 26041
= 26042 1
+ 26000 26038
+ 26003 26041
= 26045 26026
= 26041 1
+ 426 391
+ 376 390
= 26049 1
+ 24122 391
+ 24124 390
= 26052 25539
refl 26051
law 26054
subst 26053 391 2836 2923 26055
+ 1 390
= 26049 26057
refl 26048
law 26059
subst 26058 426 24122 24138 26060
subst 26050 26051 26001 26056 26061
* 306 108
+ 376 566
= 26063 26064
spec 25034 17 25035
spec 26065 107 26066
subst 26047 26048 26001 26062 26067
refl 26044
law 26069
subst 26046 26038 26001 26068 26070
+ 1 26041
= 26042 26072
= 26040 1
+ 378 429
+ 391 375
= 26076 1
+ 1118 429
+ 2836 375
= 26079 25605
refl 26078
law 26081
subst 26080 429 1773 24363 26082
+ 1 375
= 26076 26084
refl 26075
law 26086
subst 26085 378 1118 24435 26087
subst 26077 26078 26000 26083 26088
* 309 108
+ 391 523
= 26090 26091
spec 25050 17 25051
spec 26092 107 26093
subst 26074 26075 26000 26089 26094
refl 26039
law 26096
subst 26073 26037 26000 26095 26097
subst 26043 26044 26002 26071 26098
spec 25060 24888 25067
subst 25999 26039 26002 26099 26100
subst 25999 26002 25094 26036 26101
* 24989 252
* 24991 346
= 26104 25058
refl 26103
law 26106
subst 26105 252 24888 24974 26107
= 347 24978
subst 26109 312 24989 25077 3178
subst 3173 26103 25997 26108 26110
subst 3173 25997 25094 26102 26111
refl 25994
law 26113
subst 25996 1022 25094 26112 26114
* 1 347
= 3384 26116
subst 26117 1022 25094 26112 3420
subst 19077 25994 25095 26115 26118
subst 19077 25095 23358 25993 26119
subst 19077 23358 19078 25091 26120
subst 19077 19078 3407 23326 26121
mp 3408 19076 26122
intro 26123
* 1 3413
+ 2432 26125
= 2432 26126
* 0 254
+ 253 26128
* 0 3413
+ 2432 26130
= 1 26131
= 26131 1
+ 23367 0
add0 23367
law 26135
+ 23367 26128
+ 23376 26130
+ 23376 1
= 26138 26139
= 26130 1
* 0 7044
spec 49 7044 464
= 26130 48
refl 26128
law 26145
subst 26144 254 7044 7267 26146
subst 26141 26142 0 26143 26147
refl 26137
law 26149
subst 26140 26128 0 26148 26150
+ 1 26130
= 26131 26152
refl 26129
law 26154
subst 26153 253 23367 24984 26155
subst 26133 26137 26134 26151 26156
subst 26133 26134 23367 26136 26157
subst 26132 26129 23367 26158 26155
subst 24887 23367 26129 26159 24984
subst 26127 0 306 19094 26160
subst 24887 322 324 464 26161
mp 3402 26124 26162
intro 26163
* 1 2426
+ 2425 26165
= 2425 26166
* 0 315
+ 313 26168
* 0 2426
+ 2425 26170
= 1 26171
= 26171 1
+ 23362 0
add0 23362
law 26175
+ 23362 26168
+ 23372 26170
+ 23372 1
= 26178 26179
= 26170 1
* 0 7283
spec 49 7283 464
= 26170 48
refl 26168
law 26185
subst 26184 315 7283 7528 26186
subst 26181 26182 0 26183 26187
refl 26177
law 26189
subst 26180 26168 0 26188 26190
+ 1 26170
= 26171 26192
refl 26169
law 26194
subst 26193 313 23362 25087 26195
subst 26173 26177 26174 26191 26196
subst 26173 26174 23362 26176 26197
subst 26172 26169 23362 26198 26195
subst 24988 23362 26169 26199 25087
subst 26167 0 306 19094 26200
subst 24988 317 319 464 26201
mp 3401 26164 26202
mp 3388 3400 26203
mp 351 464 26204
intro 26205
mp 3030 3380 26206
intro 26207
dne 26208
intro 26209
intro 26210
intro 26211
intro 26212
intro 26213
intro 26214
intro 26215
intro 26216
intro 26217
gen 26218
gen 26219
gen 26220
gen 26221
gen 26222
gen 26223
gen 26224
gen 26225
gen 26226
gen 26227
mp 370 3028 26228
intro 26229
imp 190 89
spec 293 1 464
spec 292 5 26232
= 297 295
imp 26234 89
all 26235
imp 26236 89
spec 167 240 464
= 7180 295
imp 26239 89
all 26240
imp 26241 89
s 23364
+ 26243 1
= 26244 295
imp 26245 89
all 26246
imp 26247 89
+ 295 1
= 26249 5
imp 26250 89
all 26251
imp 26252 89
= 26244 5
imp 26254 89
all 26255
imp 26256 89
imp 26253 26257
imp 26248 26258
s 7278
+ 26260 1
= 26261 17
imp 26262 89
all 26263
imp 26264 89
= 26261 5
imp 26266 89
all 26267
imp 26268 89
imp 103 26269
imp 26265 26270
all 26271
s 240
spec 120 26273 464
spec 26272 7041 26274
spec 26259 240 26275
mp 301 26276 464
= 25 107
imp 26278 89
all 26279
imp 26280 89
= 26249 143
imp 26282 89
all 26283
imp 26284 89
imp 103 26285
imp 26281 26286
= 108 122
imp 26288 89
all 26289
imp 26290 89
+ 250 1
= 26292 995
imp 26293 89
all 26294
imp 26295 89
imp 103 26296
imp 26291 26297
all 26298
spec 152 1 464
spec 151 5 26300
spec 26299 1 26301
spec 26287 5 26302
mp 190 26303 464
mp 190 26304 464
mp 26242 26277 26305
mp 26237 26238 26306
intro 26307
mp 26231 26233 26308
intro 26309
gen 26310
gen 26311
mp 304 26230 26312
intro 26313
imp 573 89
spec 196 1 464
spec 195 5 26316
imp 116 89
= 8 107
imp 26319 89
all 26320
imp 26321 89
imp 26318 26322
spec 192 5 464
spec 26323 1 26324
mp 186 26325 464
mp 190 26317 26326
= 17 1
imp 26328 116
spec 105 5 464
spec 26329 1 26330
subst 573 1 5 464 575
mp 99 26331 26332
mp 103 464 26333
intro 26334
mp 26315 26327 26335
intro 26336
gen 26337
gen 26338
mp 294 26314 26339
intro 26340
= 25 18
imp 26342 89
all 26343
imp 26344 89
= 223 107
imp 26346 89
all 26347
imp 26348 89
imp 116 231
imp 26349 26350
spec 676 5 678
spec 26351 8 26352
mp 227 26353 766
= 8 8
spec 26343 1 464
refl 8
law 26357
mp 26355 26356 26358
intro 26359
mp 26345 26354 26360
intro 26361
gen 26362
gen 26363
mp 291 26341 26364
intro 26365
= 247 0
= 256 51
= 223 2432
imp 26369 89
all 26370
imp 26371 89
= 223 3413
imp 26373 89
all 26374
imp 26375 89
= 223 247
imp 26377 89
all 26378
imp 26379 89
* 247 3413
= 223 26381
imp 26382 89
all 26383
imp 26384 89
s 51
+ 26386 1
= 26387 51
imp 26388 89
all 26389
imp 26390 89
spec 167 51 464
= 26387 26386
imp 26393 89
all 26394
imp 26395 89
= 26387 5
imp 26397 89
all 26398
imp 26399 89
imp 26400 26400
imp 26396 26401
= 26387 17
imp 26403 89
all 26404
imp 26405 89
imp 103 26400
imp 26406 26407
all 26408
spec 120 26386 464
spec 26409 26386 26410
spec 26402 51 26411
spec 92 26386 464
mp 26396 26412 26413
+ 51 51
+ 26415 1
= 26416 51
imp 26417 89
all 26418
imp 26419 89
= 26387 26415
imp 26421 89
all 26422
imp 26423 89
= 26416 5
imp 26425 89
all 26426
imp 26427 89
imp 26428 26400
imp 26424 26429
spec 26409 26415 26410
spec 26430 51 26431
= 26386 26415
= 26386 1
imp 26434 26400
spec 105 26386 464
spec 26435 26415 26436
= 1 26415
= 26415 1
+ 51 0
s 26440
= 26441 179
add0 51
law 26443
refl 26441
law 26445
subst 26442 26440 51 26444 26446
addS 51 0
law 26448
subst 26439 26441 26386 26447 26449
refl 26415
law 26451
subst 26438 26415 26386 26450 26452
mp 26433 26437 26453
mp 26424 26432 26454
+ 2432 26381
+ 26456 1
= 26457 51
imp 26458 89
all 26459
imp 26460 89
= 26416 26456
imp 26462 89
all 26463
imp 26464 89
* 260 253
+ 315 26466
= 26416 26467
imp 26468 89
all 26469
imp 26470 89
+ 26467 1
= 26472 5
imp 26473 89
all 26474
imp 26475 89
imp 26476 26428
imp 26471 26477
= 26416 17
imp 26479 89
all 26480
imp 26481 89
imp 103 26428
imp 26482 26483
all 26484
spec 120 26415 464
spec 26485 256 26486
spec 26478 51 26487
= 223 315
imp 26489 89
all 26490
imp 26491 89
+ 315 5
= 26416 26493
imp 26494 89
all 26495
imp 26496 89
imp 231 26497
imp 26492 26498
= 223 2426
imp 26500 89
all 26501
imp 26502 89
+ 51 17
+ 26504 1
+ 2426 5
= 26505 26506
imp 26507 89
all 26508
imp 26509 89
imp 103 26510
imp 26503 26511
all 26512
= 26505 130
imp 26514 89
all 26515
imp 26516 89
imp 103 26517
imp 26349 26518
all 26519
all 26520
spec 139 51 464
spec 26521 253 26522
spec 26513 51 26523
spec 26499 255 26524
mp 26372 26525 464
mp 26385 26526 464
mp 26465 26488 26527
= 26456 1
imp 26529 26476
spec 105 256 464
spec 26530 51 26531
mp 26368 26532 464
mp 26461 26528 26533
mp 26420 26455 26534
mp 26391 26414 26535
mp 26391 26392 26536
intro 26537
dne 26538
intro 26539
= 223 260
imp 26541 89
all 26542
imp 26543 89
= 223 383
imp 26545 89
all 26546
imp 26547 89
imp 231 26548
imp 26544 26549
spec 238 122 464
spec 26550 254 26551
mp 26380 26552 464
mp 26376 26553 464
mp 26385 26540 26554
intro 26555
= 223 261
imp 26557 89
all 26558
imp 26559 89
= 327 5
imp 26561 89
all 26562
imp 26563 89
imp 26564 231
imp 723 26565
spec 676 420 678
spec 26566 122 26567
= 2 260
imp 26569 89
all 26570
imp 26571 89
spec 746 247 747
spec 97 247 464
mp 26572 26573 26574
mp 26560 26568 26575
mp 266 26576 464
mp 26380 26556 26577
intro 26578
imp 198 89
spec 245 8 464
mp 26580 26581 464
mp 26376 26579 26582
intro 26583
spec 245 252 464
mp 268 26585 464
mp 26372 26584 26586
intro 26587
dne 26588
intro 26589
+ 51 26125
= 26591 51
= 1 260
refl 247
law 26594
subst 26593 247 0 464 26595
+ 51 26130
= 26597 1
= 26597 223
+ 51 26128
refl 26600
law 26601
subst 26599 26128 0 26148 26602
subst 26598 26440 51 26444 26603
subst 26592 0 247 26596 26604
subst 26529 258 51 26605 464
mp 26368 26590 26606
intro 26607
imp 26564 472
imp 914 26609
spec 221 247 464
spec 26610 122 26611
mp 249 26612 464
mp 266 26613 464
mp 26367 26608 26614
intro 26615
intro 26616
intro 26617
intro 26618
intro 26619
intro 26620
gen 26621
gen 26622
gen 26623
gen 26624
gen 26625
gen 26626
mp 280 26366 26627
intro 26628
spec 238 1 464
spec 237 1 26630
spec 3356 1 3357
mp 97 26632 763
subst 177 0 1 464 3362
mp 177 464 26634
intro 26635
mp 3011 26633 26636
mp 231 26631 26637
mp 231 26638 26637
intro 26639
gen 26640
mp 246 26629 26641
intro 26642
+ 23170 1
= 26644 69
imp 26645 89
all 26646
imp 26647 89
= 223 23170
imp 26649 89
all 26650
imp 26651 89
= 26644 5
imp 26653 89
all 26654
imp 26655 89
imp 26656 231
imp 26652 26657
spec 676 23170 678
spec 26658 59 26659
= 51 23170
= 51 1
imp 26662 231
spec 105 51 464
spec 26663 23170 26664
= 1 23170
refl 23170
law 26667
subst 26666 23170 51 23265 26668
mp 26661 26665 26669
mp 26652 26660 26670
= 26644 143
imp 26672 89
all 26673
imp 26674 89
imp 231 26675
imp 26349 26676
= 223 122
imp 26678 89
all 26679
imp 26680 89
* 51 17
+ 26682 1
= 26683 995
imp 26684 89
all 26685
imp 26686 89
imp 103 26687
imp 26681 26688
all 26689
= 26683 143
imp 26691 89
all 26692
imp 26693 89
imp 103 26694
imp 26349 26695
all 26696
all 26697
spec 152 51 464
spec 26698 5 26699
spec 26690 51 26700
spec 26677 1 26701
mp 227 26702 464
mp 231 26703 464
mp 26648 26671 26704
intro 26705
intro 26706
gen 26707
gen 26708
mp 239 26643 26709
intro 26710
imp 178 474
imp 887 26712
spec 217 5 464
spec 26713 1 26714
mp 213 26715 464
spec 3012 1 3013
= 223 332
imp 26718 89
all 26719
imp 26720 89
= 333 5
imp 26722 89
all 26723
imp 26724 89
imp 26725 231
imp 26721 26726
spec 676 6 678
spec 26727 1 26728
= 2 17
imp 26730 89
all 26731
imp 26732 89
spec 746 5 747
spec 97 5 464
mp 26733 26734 26735
mp 757 26729 26736
mp 172 26737 464
mp 231 26717 26738
mp 3010 26739 576
intro 26740
mp 178 26716 26741
intro 26742
intro 26743
gen 26744
gen 26745
mp 222 26711 26746
intro 26747
spec 184 1 464
mp 178 26749 464
* 0 179
= 202 26751
* 107 179
= 26753 26751
= 107 0
imp 26754 26755
* 122 179
= 26757 203
= 122 5
imp 26758 26759
all 26760
spec 211 17 464
spec 26761 0 26762
spec 26756 1 26763
mp 26752 26764 464
intro 26765
* 107 6
= 26767 1
= 250 1
* 0 6
= 1 26770
spec 49 179 464
refl 26751
law 26773
subst 26771 26751 0 26772 26774
subst 26769 0 26751 26775 464
= 26767 7225
subst 3016 5 179 464 3018
refl 202
law 26779
subst 26777 179 5 26778 26780
subst 26768 69 26751 26776 26781
mp 26752 26766 26782
mp 474 464 26783
intro 26784
gen 26785
mp 182 26750 26786
intro 26787
dne 26788
intro 26789
intro 26790
gen 26791
gen 26792
mp 218 26748 26793
intro 26794
imp 112 89
= 203 202
= 202 26753
= 17 107
imp 26798 26799
imp 26291 26800
= 123 17
imp 26802 89
all 26803
imp 26804 89
= 26753 203
= 107 5
imp 26806 26807
imp 26805 26808
all 26809
spec 208 5 464
spec 26810 17 26811
spec 26801 1 26812
= 123 5
imp 26814 89
all 26815
imp 26816 89
imp 26817 89
= 8 122
imp 26819 89
all 26820
imp 26821 89
imp 26818 26822
spec 192 17 464
spec 26823 5 26824
mp 26796 26825 464
mp 26281 26813 26826
= 1 26767
subst 26828 202 203 464 26780
mp 26797 26827 26829
subst 3016 5 17 26830 3018
mp 37 464 26831
intro 26832
= 26753 202
= 107 17
imp 26834 26835
imp 127 26836
= 7492 17
imp 26838 89
all 26839
imp 26840 89
imp 26841 26760
all 26842
spec 208 17 464
spec 26843 5 26844
spec 26837 1 26845
mp 112 26846 464
mp 204 26847 464
mp 37 464 26848
intro 26849
mp 26796 26833 26850
intro 26851
dne 26852
intro 26853
gen 26854
gen 26855
gen 26856
mp 212 26795 26857
intro 26858
* 1 6
= 26860 0
= 122 1
= 122 123
= 1 2832
refl 2937
law 26865
subst 26864 2937 107 2944 26866
subst 26863 0 1 576 26867
subst 26862 108 17 464 26868
intro 26869
+ 64 1
= 26871 0
= 7132 0
imp 26873 177
spec 200 64 464
spec 26874 1 26875
+ 2998 5
= 26877 1
* 5 154
= 1 26879
mulS 1 5
law 26881
refl 26860
law 26883
subst 26880 26860 26871 26882 26884
subst 26878 26860 0 464 26885
mp 26872 26876 26886
mp 177 26870 26887
intro 26888
+ 26767 26860
+ 26767 0
= 26890 26891
+ 1 26879
+ 1 0
= 26893 26894
= 26879 0
imp 26895 26896
* 17 332
+ 1 26898
= 26899 13
= 26898 5
imp 26900 26901
all 26902
spec 46 26860 464
spec 26903 0 26904
spec 26897 26767 26905
* 122 154
+ 26907 26879
= 26908 1
* 108 6
* 24958 154
= 26911 1
* 17 6
* 107 154
= 26914 1
+ 26907 0
= 1 26916
add0 26767
law 26918
refl 26891
law 26920
subst 26917 26891 26767 26919 26921
= 1 26907
refl 26767
law 26924
subst 26923 26767 26913 464 26925
subst 26915 26767 26891 26922 26926
* 1 154
= 26911 26928
refl 26910
law 26930
subst 26929 108 17 464 26931
subst 26912 26913 26891 26927 26932
* 5 107
+ 26934 107
+ 64 26935
+ 1 26936
= 1 26911
+ 1 107
* 26939 18074
+ 5 122
* 26941 26504
= 26942 1
+ 1 64
+ 26944 26935
+ 5 2998
+ 26946 1
+ 5 7132
= 26947 26948
spec 23 1 464
spec 22 64 26950
spec 26949 26935 26951
* 1 18074
* 107 18074
+ 26953 26954
* 5 26504
* 122 26504
+ 26956 26957
= 26958 1
+ 26944 26954
+ 26946 26957
= 26961 26947
= 26957 1
+ 107 26934
spec 24972 26934 24973
* 107 51
+ 26966 143
* 122 51
+ 26968 141
= 26969 1
+ 107 143
+ 122 141
= 26972 123
spec 24922 5 24923
refl 26971
law 26975
subst 26973 143 26934 26974 26976
+ 1 141
= 26969 26978
spec 53 107 464
refl 26967
law 26981
subst 26979 26966 107 26980 26982
subst 26970 26971 26964 26977 26983
* 122 223
+ 26968 900
= 26985 26986
spec 24931 51 24932
spec 26987 5 26988
subst 26963 26967 26964 26984 26989
subst 26963 26964 26935 26965 26990
refl 26960
law 26992
subst 26962 26954 26935 26991 26993
+ 1 26957
= 26958 26995
= 26956 1
+ 52 64
* 5 51
+ 26999 2998
+ 1 2998
= 27000 27001
spec 53 1 464
refl 26998
law 27004
subst 27002 52 1 27003 27005
* 5 223
+ 26999 59
= 27007 27008
spec 73 51 7241
spec 27009 5 27010
subst 26997 26998 26944 27006 27011
refl 26955
law 27013
subst 26996 26953 26944 27012 27014
subst 26959 26960 26945 26994 27015
* 26941 1
+ 59 900
= 27017 27018
spec 79 107 7251
spec 27019 18074 27020
subst 26943 26955 26945 27016 27021
subst 26943 26945 26937 26952 27022
* 26939 6
* 26941 154
= 27025 27017
= 154 1
+ 5 51
spec 1889 51 1890
+ 17 51
= 1 27030
= 27030 1
+ 5 0
s 27033
+ 17 0
s 27035
= 27036 179
add0 5
law 27038
refl 27034
law 27040
subst 27037 27033 5 27039 27041
addS 5 0
law 27043
subst 27032 27034 6 27042 27044
refl 27028
law 27046
subst 27031 27028 6 27045 27047
subst 27027 27028 18074 27029 27048
refl 27024
law 27050
subst 27026 6 18074 27049 27051
spec 24972 1 24973
subst 26929 108 26939 27053 26931
subst 26912 27024 26940 27052 27054
subst 26912 26940 26937 27023 27055
subst 26938 26910 26937 27056 26931
+ 26935 26944
* 17 122
+ 27059 122
+ 27060 26946
= 27061 1
+ 64 107
+ 1 27063
+ 26934 27064
+ 2998 122
+ 5 27066
+ 27059 27067
= 27068 1
+ 26934 27063
+ 1 27070
+ 27059 27066
+ 5 27072
= 27073 8
+ 27059 7132
+ 27059 1
+ 2998 27076
= 27075 27077
+ 799 8
+ 799 1
+ 5 27080
= 27079 27081
all 27082
spec 34 26934 464
spec 27083 64 27084
spec 27078 107 27085
refl 27071
law 27087
subst 27074 27070 26936 27086 27088
+ 27059 8
+ 5 27076
= 27090 27091
spec 27083 1 27084
spec 27092 27063 27093
subst 27069 27071 26937 27089 27094
+ 107 26944
+ 26934 27096
+ 122 26946
+ 27059 27098
= 27099 27076
= 27098 1
+ 107 64
+ 1 27102
+ 122 2998
+ 5 27104
= 27105 8
spec 24972 64 24973
refl 27103
law 27108
subst 27106 27102 27063 27107 27109
+ 122 8
+ 5 123
= 27111 27112
+ 247 8
+ 5 7492
= 27114 27115
all 27116
spec 34 107 464
spec 27117 1 27118
spec 27113 64 27119
subst 27101 27103 27064 27110 27120
refl 27097
law 27122
subst 27100 27096 27064 27121 27123
+ 27060 1
+ 27059 123
= 27125 27126
+ 799 5
+ 27128 1
= 27129 27079
all 27130
spec 23 26934 464
spec 27131 107 27132
spec 27127 26944 27133
subst 27062 27097 27065 27124 27134
subst 27062 27065 26937 27095 27135
+ 26935 26860
+ 27060 26879
= 27138 27125
= 26879 1
= 26879 59
subst 27141 6 18074 27049 26884
subst 27140 26953 26944 27012 27142
refl 27137
law 27144
subst 27139 26860 26944 27143 27145
= 26908 26893
= 26907 1
= 26907 900
subst 27149 6 18074 27049 26925
subst 27148 26954 26935 26991 27150
refl 26890
law 27152
subst 27147 26767 26935 27151 27153
subst 26909 27137 27058 27146 27154
subst 26909 27058 26937 27136 27155
subst 26909 26937 26910 27057 27156
subst 26909 26910 26891 26933 27157
mp 26892 26906 27158
mp 26861 26889 27159
mp 26835 464 27160
intro 27161
gen 27162
mp 111 464 27163
intro 27164
dne 27165
intro 27166
intro 27167
gen 27168
gen 27169
gen 27170
mp 209 26859 27171
intro 27172
+ 5 179
= 27174 0
= 179 0
imp 27175 27176
imp 199 27177
all 27178
= 26894 0
= 0 0
imp 27180 27181
ind 199
intro 3362
mp 27182 27183 27184
= 9 0
nz 8
law 27187
s 18
= 27189 1
+ 17 6
= 1 27191
addS 5 1
law 27193
refl 27174
law 27195
subst 27192 27174 9 27194 27196
subst 27190 27174 0 464 27197
mp 27186 27188 27198
intro 27199
dne 27200
intro 27201
intro 27202
gen 27203
mp 27179 27185 27204
gen 27205
mp 201 27173 27206
intro 27207
= 333 17
imp 27209 89
all 27210
imp 27211 89
= 2444 107
imp 27213 89
all 27214
imp 27215 89
spec 27214 1 464
+ 2443 5
= 27218 1
= 1 128
refl 130
law 27221
subst 27220 130 17 464 27222
subst 562 17 130 27223 564
= 27218 123
+ 51 26939
+ 107 179
+ 122 6
= 1 27228
= 27228 1
+ 107 223
+ 122 18074
= 27232 1
+ 51 108
+ 51 24958
= 27235 223
refl 27234
law 27237
subst 27236 108 26939 27053 27238
+ 122 223
+ 51 123
= 27240 27241
spec 27117 51 27118
spec 27242 1 27243
subst 27233 27234 27226 27239 27244
= 27228 123
= 6 1
+ 1 51
spec 15 1 464
spec 14 51 27249
= 1 27028
= 27028 1
s 26894
= 27034 179
add0 1
law 27255
refl 27253
law 27257
subst 27254 26894 1 27256 27258
addS 1 0
law 27260
subst 27252 27253 179 27259 27261
refl 27248
law 27263
subst 27251 27248 179 27262 27264
subst 27247 27248 223 27250 27265
refl 27227
law 27267
subst 27246 179 223 27266 27268
subst 27230 27231 27226 27245 27269
subst 27229 27227 27226 27270 27268
+ 51 107
+ 27272 1
+ 51 122
+ 27274 5
= 27275 1
+ 27274 1
= 27277 27241
spec 18078 107 18079
spec 27278 1 27279
subst 27276 27234 27226 27239 27280
= 27218 13
= 2443 1
+ 107 51
spec 24972 51 24973
+ 122 51
= 1 27286
= 27286 1
s 2937
s 2832
= 27290 179
refl 27289
law 27292
subst 27291 2937 107 2944 27293
addS 107 0
law 27295
subst 27288 27289 332 27294 27296
refl 27284
law 27298
subst 27287 27284 332 27297 27299
subst 27283 27284 27272 27285 27300
refl 333
law 27302
subst 27282 332 27272 27301 27303
subst 27219 27273 27226 27281 27304
subst 27219 27226 27227 27271 27305
subst 27225 179 5 26778 27306
subst 27219 130 17 27224 27307
mp 27209 27217 27308
intro 27309
mp 27216 464 27310
intro 27311
gen 27312
mp 182 26750 27313
intro 27314
dne 27315
mp 27212 464 27316
intro 27317
= 107 1
= 107 108
= 1 2937
add0 17
law 27322
refl 27035
law 27324
subst 27321 27035 17 27323 27325
subst 27320 0 1 576 27326
subst 27319 25 5 464 27327
mp 37 464 27328
intro 27329
dne 27330
mp 27212 464 27331
intro 27332
mp 178 27318 27333
intro 27334
dne 27335
mp 27212 464 27336
intro 27337
gen 27338
mp 102 464 27339
intro 27340
dne 27341
intro 27342
intro 27343
gen 27344
gen 27345
mp 197 27208 27346
intro 27347
imp 172 89
= 8 154
imp 27350 89
all 27351
imp 27352 89
imp 27349 27353
all 27354
imp 192 27355
all 27356
imp 97 89
all 26580
imp 27359 89
imp 27358 27360
all 27361
ind 192
mp 97 464 763
intro 27364
dne 27365
intro 27366
gen 27367
mp 27362 27363 27368
= 25 332
imp 27370 89
all 27371
imp 27372 89
= 8 2443
imp 27374 89
all 27375
imp 27376 89
spec 161 1 464
spec 160 17 27378
spec 26823 1 464
= 2444 5
imp 27381 89
all 27382
imp 27383 89
= 2444 6
imp 27385 89
all 27386
imp 27387 89
imp 26817 27388
spec 161 17 464
spec 27389 1 27390
mp 116 27391 464
subst 27384 179 5 26778 27392
mp 27212 464 27393
intro 27394
mp 26318 27380 27395
mp 26322 27379 27396
subst 27377 179 5 26778 27397
mp 27373 464 27398
intro 27399
gen 27400
mp 182 26750 27401
intro 27402
dne 27403
mp 27353 464 27404
intro 27405
= 8 332
imp 27407 89
all 27408
imp 27409 89
spec 97 6 464
subst 27410 0 1 576 27411
mp 27353 464 27412
intro 27413
mp 178 27406 27414
intro 27415
dne 27416
intro 27417
gen 27418
intro 27419
gen 27420
mp 27357 27369 27421
mp 193 27348 27422
intro 27423
imp 27176 89
= 6 179
imp 27426 89
all 27427
imp 27428 89
imp 27425 27429
imp 184 27430
all 27431
imp 27181 89
= 0 179
imp 27434 89
all 27435
imp 27436 89
imp 27433 27437
ind 184
mp 27181 464 3362
intro 27440
dne 27441
intro 27442
mp 27438 27439 27443
= 179 179
spec 27427 1 464
refl 179
law 27447
mp 27445 27446 27448
intro 27449
intro 27450
intro 27451
gen 27452
mp 27432 27444 27453
mp 185 27424 27454
intro 27455
= 155 17
imp 27457 89
all 27458
imp 27459 89
spec 167 5 464
imp 103 26725
imp 27212 27462
= 2444 17
imp 27464 89
all 27465
imp 27466 89
imp 103 27384
imp 27467 27468
all 27469
spec 120 6 464
spec 27470 1 27471
spec 27463 5 27472
mp 172 27473 464
spec 105 1 464
spec 104 5 27475
subst 3016 5 1 464 3018
mp 573 27476 27477
mp 190 27474 27478
mp 27460 27461 27479
intro 27480
intro 27481
gen 27482
gen 27483
mp 176 27456 27484
intro 27485
nz 1
law 27487
= 27174 27033
+ 1 6
= 27490 26894
= 6 0
imp 27491 27492
+ 1 154
= 27494 13
= 154 5
imp 27495 27496
all 27497
spec 46 179 464
spec 27498 0 27499
spec 27493 5 27500
= 27191 1
+ 154 5
= 27503 1
= 1 27035
refl 27033
law 27506
subst 27505 27033 5 27039 27507
subst 27504 5 27033 27508 464
+ 51 13
= 1 27503
+ 26504 5
= 27512 1
+ 51 18
= 27514 223
refl 18076
law 27516
subst 27515 8 13 1891 27517
+ 51 25
= 26505 27519
spec 18078 5 18079
spec 27520 1 27521
subst 27513 18076 27510 27518 27522
= 27503 13
refl 7
law 27525
subst 27524 6 18074 27049 27526
subst 27504 18075 27510 27523 27527
subst 27511 7 27510 27528 27526
+ 5 223
+ 17 18074
= 27531 1
+ 17 223
= 27533 27519
+ 107 8
+ 5 108
= 27535 27536
all 27537
spec 34 5 464
spec 27538 51 27539
spec 27534 1 27540
subst 27532 18076 27510 27518 27541
= 27191 25
subst 27543 179 223 27266 27196
subst 27502 27530 27510 27542 27544
subst 27502 27510 7 27529 27545
subst 27502 7 27033 27509 27546
mp 27489 27501 27547
mp 27176 27488 27548
mp 89 464 27549
intro 27550
gen 27551
mp 165 464 27552
intro 27553
dne 27554
intro 27555
gen 27556
mp 168 27486 27557
intro 27558
= 333 154
imp 27560 89
all 27561
imp 27562 89
spec 27561 1 464
+ 332 5
= 27565 179
= 1 130
refl 25
law 27568
subst 27567 25 5 464 27569
subst 3016 5 25 27570 3018
= 27565 1
+ 51 42
s 25
s 130
= 1 27575
= 27575 1
+ 42 51
+ 5 107
+ 27579 51
= 27580 1
+ 1 26504
= 27530 18076
spec 34 1 464
spec 33 51 27584
spec 27583 17 27585
+ 1 27030
+ 5 27284
= 27588 8
= 108 26939
spec 15 17 464
spec 27590 51 27591
refl 27587
law 27593
subst 27589 27030 26504 27592 27594
+ 27579 1
= 27596 27536
spec 22 17 26950
spec 27597 51 27598
subst 27581 27587 27582 27595 27599
subst 27581 27582 27573 27586 27600
s 42
= 1 27580
+ 42 0
s 27604
+ 27579 0
s 27606
= 27607 179
add0 42
law 27609
refl 27605
law 27611
subst 27608 27604 42 27610 27612
addS 42 0
law 27614
subst 27581 27605 27602 27613 27615
refl 27578
law 27617
subst 27603 27578 27602 27616 27618
= 27575 179
spec 27590 1 27591
refl 27574
law 27622
subst 27620 25 42 27621 27623
subst 27577 27602 27578 27619 27624
subst 27577 27578 27573 27601 27625
subst 27576 27574 27573 27626 27623
+ 27272 5
= 27628 1
+ 51 130
= 27630 223
refl 27519
law 27632
subst 27631 25 42 27621 27633
= 27273 27234
spec 18078 17 18079
spec 27635 1 27636
subst 27629 27519 27573 27634 27637
= 27565 13
= 332 1
= 1 27284
= 27284 1
= 27289 179
refl 27036
law 27644
subst 27643 27035 17 27323 27645
addS 17 0
law 27647
subst 27642 27036 154 27646 27648
refl 27030
law 27650
subst 27641 27030 154 27649 27651
subst 27640 27030 26504 27592 27652
refl 155
law 27654
subst 27639 154 26504 27653 27655
subst 27572 26505 27573 27638 27656
subst 27572 27573 27574 27627 27657
subst 27566 25 5 27571 27658
mp 156 27564 27659
intro 27660
mp 27563 464 27661
intro 27662
gen 27663
mp 102 464 27664
intro 27665
dne 27666
intro 27667
gen 27668
gen 27669
mp 162 27559 27670
intro 27671
+ 438 1
= 27673 141
imp 27674 89
all 27675
imp 27676 89
+ 437 1
= 27678 438
imp 27679 89
all 27680
imp 27681 89
+ 26934 900
+ 438 27683
= 27684 141
spec 27680 27683 464
+ 27059 64
+ 437 27687
= 27688 786
= 1 2514
refl 3161
law 27691
subst 27690 3161 122 464 27692
subst 553 122 3161 27693 555
* 2514 5
+ 27059 27695
+ 437 27696
* 2514 1
= 27697 27698
= 1 24958
refl 108
law 27701
subst 27700 108 17 464 27702
subst 562 17 108 27703 564
= 27697 1
+ 26934 799
+ 1108 27706
+ 64 27707
* 3161 108
* 2514 24958
= 1 27710
= 27710 1
+ 5 247
* 27713 26939
+ 17 260
* 27715 26941
= 27716 1
+ 64 26934
+ 1108 799
+ 27718 27719
+ 2998 27059
+ 1116 818
+ 27721 27722
= 27723 1
+ 26934 27719
+ 64 27725
+ 27059 27722
+ 2998 27727
= 27728 7132
+ 27059 1492
+ 1116 27076
= 27730 27731
spec 27083 1108 27084
spec 27732 799 27733
refl 27726
law 27735
subst 27729 27725 27707 27734 27736
+ 27721 1
= 27738 27077
+ 23363 5
+ 27740 1
+ 23363 8
= 27741 27742
all 27743
spec 23 64 464
spec 27744 26934 27745
spec 27739 27719 27746
subst 27724 27726 27708 27737 27747
* 5 26939
* 247 26939
+ 27749 27750
* 17 26941
* 260 26941
+ 27752 27753
= 27754 1
+ 27718 27750
+ 27721 27753
= 27757 27738
= 27753 1
+ 996 438
+ 383 437
= 27761 1
+ 1108 438
+ 1116 437
= 27764 1492
refl 27763
law 27766
subst 27765 438 799 832 27767
= 27761 874
refl 27760
law 27770
subst 27769 996 1108 1820 27771
subst 27762 27763 27719 27768 27772
spec 1827 107 1833
subst 27759 27760 27719 27773 27774
refl 27756
law 27776
subst 27758 27750 27719 27775 27777
+ 1 27753
= 27754 27779
= 27752 1
+ 59 26934
+ 69 27059
+ 1 27059
= 27783 27784
refl 27782
law 27786
subst 27785 59 64 3003 27787
spec 72 107 7230
subst 27781 27782 27718 27788 27789
refl 27751
law 27791
subst 27780 27749 27718 27790 27792
subst 27755 27756 27720 27778 27793
* 27715 1
+ 70 500
= 27795 27796
* 130 1
+ 7225 59
= 27798 27799
all 27800
spec 80 5 464
spec 27801 247 27802
spec 27797 26939 27803
subst 27717 27751 27720 27794 27804
subst 27717 27720 27708 27748 27805
* 27713 108
* 27715 24958
= 27808 27795
refl 27807
law 27810
subst 27809 108 26939 27053 27811
* 1 24958
= 27710 27813
spec 1899 5 1900
refl 27709
law 27816
subst 27814 3161 27713 27815 27817
subst 27712 27807 27714 27812 27818
subst 27712 27714 27708 27806 27819
subst 27711 27709 27708 27820 27817
+ 1108 26934
+ 64 27822
+ 799 27823
+ 1116 27059
+ 2998 27825
+ 818 27826
= 27827 1
+ 799 27822
+ 64 27829
+ 818 27825
+ 2998 27831
= 27832 7132
= 27831 1
+ 799 26934
+ 1108 27835
+ 818 27059
+ 1116 27837
= 27838 1492
+ 1 818
= 820 27840
spec 15 799 464
spec 27841 26934 27842
refl 27836
law 27844
subst 27839 27835 27706 27843 27845
+ 818 1492
+ 1116 820
= 27847 27848
* 247 309
+ 27850 8
+ 27850 1
+ 5 27852
= 27851 27853
all 27854
spec 34 799 464
spec 27855 1108 27856
spec 27849 26934 27857
subst 27834 27836 27707 27846 27858
refl 27830
law 27860
subst 27833 27829 27707 27859 27861
+ 818 7132
+ 2998 820
= 27863 27864
spec 27855 64 27856
spec 27865 27822 27866
subst 27828 27830 27708 27862 27867
* 3161 1
+ 26934 27869
+ 799 27870
+ 818 27696
= 27872 820
= 27696 1
+ 64 1108
+ 26934 27875
+ 2998 1116
+ 27059 27877
= 27878 1
+ 26934 1108
+ 64 27880
+ 27059 1116
+ 2998 27882
= 27883 7132
= 27076 27784
spec 15 26934 464
spec 27885 1108 27886
refl 27881
law 27888
subst 27884 27880 27822 27887 27889
spec 27078 1108 27085
subst 27879 27881 27823 27890 27891
= 27696 27076
= 27695 1
* 27713 1
* 27715 5
= 27896 1
+ 59 996
+ 69 383
= 27899 1
+ 64 996
+ 2998 383
= 27902 7132
refl 27901
law 27904
subst 27903 996 1108 1820 27905
= 27899 2207
refl 27898
law 27908
subst 27907 59 64 3003 27909
subst 27900 27901 27875 27906 27910
spec 27797 1 27803
subst 27897 27898 27875 27911 27912
= 27695 64
refl 27869
law 27915
subst 27914 3161 27713 27815 27916
subst 27894 27895 27875 27913 27917
refl 27870
law 27919
subst 27893 27869 27875 27918 27920
subst 27874 27876 27823 27892 27921
refl 27871
law 27923
subst 27873 27870 27823 27922 27924
+ 1 27696
= 27697 27926
+ 438 27870
refl 27928
law 27929
subst 27927 438 799 832 27930
subst 27705 27871 27824 27925 27931
subst 27705 27824 27708 27868 27932
subst 27705 27708 27709 27821 27933
subst 27699 108 17 27704 27934
subst 27689 3161 122 27694 27935
mp 27685 27686 27936
intro 27937
mp 27682 464 27938
intro 27939
gen 27940
mp 111 464 27941
intro 27942
dne 27943
mp 27677 464 27944
intro 27945
gen 27946
mp 126 464 27947
intro 27948
dne 27949
intro 27950
intro 27951
gen 27952
gen 27953
gen 27954
gen 27955
mp 153 27672 27956
intro 27957
+ 247 107
+ 27959 1
= 27960 128
imp 27961 89
all 27962
imp 27963 89
+ 260 122
+ 27965 1
= 27966 27959
imp 27967 89
all 27968
imp 27969 89
+ 27959 8
= 27971 128
spec 27968 8 464
+ 27965 18
= 27974 26939
+ 2514 1
= 27974 27976
= 27974 1
+ 107 247
+ 5 27979
+ 1 27980
+ 3161 108
+ 2514 24958
= 1 27983
= 27983 1
+ 27713 26939
+ 27715 26941
= 27987 1
+ 1 27979
+ 5 27989
spec 27538 1 27539
spec 32 27979 27991
+ 247 26939
+ 5 27993
+ 260 26941
+ 17 27995
= 27996 25
= 27995 1
+ 1 27959
+ 5 27965
= 28000 8
spec 1899 107 1900
refl 27999
law 28003
subst 28001 27959 27979 28002 28004
+ 260 8
+ 5 1897
= 28006 28007
+ 309 8
+ 5 25027
= 28009 28010
all 28011
spec 34 247 464
spec 28012 1 28013
spec 28008 107 28014
subst 27998 27999 27989 28005 28015
refl 27994
law 28017
subst 27997 27993 27989 28016 28018
+ 27715 1
+ 17 1897
= 28020 28021
+ 130 1
= 28023 27535
all 28024
spec 23 5 464
spec 28025 247 28026
spec 28022 26939 28027
subst 27988 27994 27990 28019 28028
subst 27988 27990 27981 27992 28029
+ 27713 108
+ 27715 24958
= 28032 28020
refl 28031
law 28034
subst 28033 108 26939 27053 28035
+ 1 24958
= 27983 28037
refl 27982
law 28039
subst 28038 3161 27713 27815 28040
subst 27985 28031 27986 28036 28041
subst 27985 27986 27981 28030 28042
subst 27984 27982 27981 28043 28040
+ 27979 13
+ 122 260
+ 28046 1755
= 28047 1
+ 1 27713
+ 107 28049
+ 5 27715
+ 122 28051
= 28052 1
+ 107 27713
+ 1 28054
+ 122 27715
+ 5 28056
= 28057 8
+ 122 25
+ 17 123
= 28059 28060
spec 27117 5 27118
spec 28061 247 28062
refl 28055
law 28064
subst 28058 28054 27980 28063 28065
spec 27113 27713 27119
subst 28053 28055 27981 28066 28067
+ 247 13
+ 107 28069
+ 260 1755
+ 122 28071
= 28072 123
= 28071 1
+ 1 3161
+ 5 2514
= 28076 8
refl 28075
law 28078
subst 28077 3161 27713 27815 28079
spec 28008 5 28014
subst 28074 28075 28049 28080 28081
refl 28070
law 28083
subst 28073 28069 28049 28082 28084
+ 28046 1
+ 122 1897
= 28086 28087
+ 3161 1
= 28089 27114
all 28090
spec 23 107 464
spec 28091 247 28092
spec 28088 13 28093
subst 28048 28070 28050 28085 28094
subst 28048 28050 27981 28068 28095
+ 27979 8
+ 28046 18
= 28098 28086
refl 28097
law 28100
subst 28099 8 13 1891 28101
+ 1 18
= 27974 28103
refl 27971
law 28105
subst 28104 27959 27979 28002 28106
subst 27978 28097 28045 28102 28107
subst 27978 28045 27981 28096 28108
subst 27978 27981 27982 28044 28109
subst 27977 108 17 27704 28110
subst 27975 3161 122 27694 28111
mp 27972 27973 28112
intro 28113
mp 27970 464 28114
intro 28115
gen 28116
mp 111 464 28117
intro 28118
dne 28119
mp 27964 464 28120
intro 28121
gen 28122
mp 126 464 28123
intro 28124
dne 28125
intro 28126
intro 28127
gen 28128
gen 28129
gen 28130
gen 28131
mp 140 27958 28132
intro 28133
= 7492 107
imp 28135 89
all 28136
imp 28137 89
= 27111 17
spec 28136 8 464
+ 247 18
= 28141 1
= 28141 13
= 1 122
+ 247 17
= 1 28145
refl 24958
law 28147
subst 28146 24958 107 464 28148
refl 107
law 28150
subst 28144 107 24958 28149 28151
+ 1 26941
+ 24958 1
+ 28145 5
= 1 28155
= 28155 1
+ 26941 1
+ 17 247
+ 28159 5
= 28160 1
+ 5 24971
spec 32 122 27991
+ 17 3161
= 28164 25
+ 1 247
= 7492 28166
spec 15 122 464
spec 28167 1 28168
refl 27112
law 28170
subst 28165 123 24971 28169 28171
+ 28159 1
+ 17 7492
= 28173 28174
spec 28025 122 28026
spec 28175 1 28176
subst 28161 27112 28162 28172 28177
subst 28161 28162 28153 28163 28178
= 28155 13
spec 28167 5 28168
refl 28154
law 28182
subst 28180 24958 26941 28181 28183
subst 28157 28158 28153 28179 28184
subst 28156 28154 28153 28185 28183
+ 122 13
+ 247 1755
= 28188 1
+ 5 28145
= 28190 8
refl 28037
law 28192
subst 28191 24958 26941 28181 28193
all 28008
spec 34 122 464
spec 28195 1 28196
spec 27116 5 28197
subst 28189 28037 28153 28194 28198
= 28141 7492
refl 27111
law 28201
subst 28200 8 13 1891 28202
subst 28142 28187 28153 28199 28203
subst 28142 28153 28154 28186 28204
subst 28143 24958 107 28152 28205
subst 28142 108 17 27704 28206
mp 28139 28140 28207
intro 28208
mp 28138 464 28209
intro 28210
gen 28211
mp 111 464 28212
intro 28213
dne 28214
mp 26805 464 28215
intro 28216
gen 28217
mp 111 464 28218
intro 28219
dne 28220
intro 28221
intro 28222
gen 28223
gen 28224
gen 28225
mp 121 28134 28226
intro 28227
= 27033 1
spec 101 0 464
= 27035 1
subst 28231 5 1 464 27039
mp 28229 28230 28232
intro 28233
intro 28234
gen 28235
gen 28236
mp 106 28228 28237
intro 28238
spec 95 1 464
spec 3 1 464
mp 3 28240 28241
intro 28242
gen 28243
mp 98 28239 28244
intro 28245
= 26894 1
spec 90 0 464
mp 28247 28248 27256
intro 28249
gen 28250
mp 93 28246 28251
intro 28252
* 69 179
* 17 203
= 28254 28255
imp 84 28256
all 28257
* 59 0
* 1 0
* 5 28260
= 28259 28261
ind 84
* 69 0
= 28264 1
* 5 0
* 17 0
= 28267 70
= 1 28266
mul0 1
law 28270
refl 28260
law 28272
subst 28269 28260 0 28271 28273
refl 28266
law 28275
subst 28268 0 28260 28274 28276
= 1 28267
mul0 5
law 28279
subst 28278 28266 0 28280 28276
subst 3010 28266 28261 28277 28281
mul0 59
law 28283
subst 28265 0 28261 28282 28284
mp 28262 28263 28285
* 250 6
= 28287 1
+ 82 69
* 250 5
+ 28290 250
= 28291 1
+ 83 69
* 107 69
+ 28294 250
= 28295 1
+ 59 5
* 17 28297
+ 69 17
* 107 28299
= 28300 7225
= 1 26913
mulS 5 1
law 28303
refl 203
law 28305
subst 28302 203 28297 28304 28306
refl 28298
law 28308
subst 28301 28297 203 28307 28309
= 1 28300
+ 69 1
* 107 28312
+ 28294 7225
= 28313 28314
spec 24947 59 24948
spec 28315 5 28316
subst 28311 28298 28293 28317 28309
subst 28296 28298 28255 28310 28318
+ 1 250
= 28291 28320
refl 28289
law 28322
subst 28321 82 83 464 28323
subst 28292 28293 28255 28319 28324
mulS 69 1
law 28326
subst 28288 28289 28255 28325 28327
intro 28328
gen 28329
mp 28258 28286 28330
gen 28331
gen 28332
mp 87 28253 28333
intro 28334
* 252 5
= 28336 1
* 5 252
= 28338 1
+ 537 64
+ 26934 2998
= 28341 1
+ 70 64
+ 143 2998
+ 143 1
= 28344 28345
spec 66 1 464
spec 65 5 28347
refl 28343
law 28349
subst 28346 64 59 28348 28350
= 28341 27001
spec 65 17 28347
refl 28340
law 28354
subst 28352 537 70 28353 28355
subst 28342 28343 77 28351 28356
* 5 108
+ 26934 59
= 28358 28359
spec 73 17 7241
spec 28360 5 28361
subst 28339 28340 77 28357 28362
* 252 1
* 1 252
= 28364 28365
spec 66 18 464
spec 28366 1 28367
subst 28337 1895 77 28363 28368
gen 28369
gen 28370
gen 28371
mp 81 28335 28372
intro 28373
* 17 27174
+ 69 202
= 28375 28376
imp 72 28377
all 28378
* 5 26894
+ 59 28266
= 28380 28381
ind 72
* 17 27033
= 28384 1
= 69 1
+ 59 0
+ 69 0
= 28388 28312
refl 28387
law 28390
subst 28389 0 28266 28281 28391
= 1 28388
add0 59
law 28394
subst 28393 28387 59 28395 28391
subst 28386 28387 28381 28392 28396
= 28384 70
refl 28380
law 28399
subst 28398 26894 1 27256 28400
subst 28385 59 28381 28397 28401
mp 28382 28383 28402
* 107 27191
= 28404 1
* 17 9
* 107 27189
= 28407 1
+ 68 17
* 107 18
+ 28410 107
= 28411 1
+ 71 17
+ 250 143
+ 28414 107
= 28415 1
+ 70 17
+ 69 28417
+ 143 107
+ 250 28419
= 28420 26292
mulS 17 1
law 28422
subst 26828 202 28417 28423 26780
refl 28418
law 28425
subst 28421 28417 202 28424 28426
+ 28414 1
+ 250 28345
= 28428 28429
+ 525 5
+ 28431 1
+ 525 8
= 28432 28433
all 28434
spec 23 69 464
spec 28435 70 28436
spec 28430 17 28437
subst 28416 28418 28376 28427 28438
= 28411 26939
refl 28409
law 28441
subst 28440 68 71 464 28442
subst 28412 28413 28376 28439 28443
mulS 17 8
law 28445
subst 28408 28409 28376 28444 28446
= 28404 7225
refl 28375
law 28449
subst 28448 27174 9 27194 28450
subst 28405 28406 28376 28447 28451
intro 28452
gen 28453
mp 28379 28403 28454
gen 28455
gen 28456
mp 75 28374 28457
intro 28458
* 179 5
= 203 28460
imp 65 28461
all 28462
= 28260 48
ind 65
= 28266 1
= 1 582
spec 49 1 464
refl 48
law 28469
subst 28467 48 0 28468 28470
subst 28466 0 48 28471 28271
mp 28464 28465 28472
= 26913 1
= 28299 1
+ 64 5
* 6 17
= 1 28477
spec 62 1 464
spec 61 5 28479
refl 28460
law 28481
subst 28478 28460 28476 28480 28482
= 28299 42
refl 28297
law 28485
subst 28484 59 64 464 28486
subst 28475 28476 28460 28483 28487
subst 28474 28297 28460 28488 28304
intro 28489
gen 28490
mp 28463 28473 28491
gen 28492
mp 67 28459 28493
intro 28494
* 6 179
+ 203 179
= 28496 28497
imp 61 28498
all 28499
* 179 0
+ 28260 0
= 28501 28502
ind 61
* 6 0
= 28505 1
+ 28266 0
= 1 28507
add0 28260
law 28509
refl 28502
law 28511
subst 28508 28502 28260 28510 28512
subst 3010 28260 28502 28513 28274
mul0 179
law 28515
subst 28506 0 28502 28514 28516
mp 28503 28504 28517
* 154 6
= 28519 1
+ 58 6
* 154 5
+ 28522 154
= 28523 1
+ 60 6
+ 69 5
+ 28526 154
= 28527 1
+ 60 5
s 28529
+ 28526 17
s 28531
= 28532 1
+ 28297 1
s 28534
+ 28299 5
s 28536
= 28537 1
+ 28297 179
+ 28299 6
= 28540 27490
refl 28539
law 28542
subst 28541 28297 203 28307 28543
= 1 28540
addS 28297 1
law 28546
subst 28545 28539 28535 28547 28543
subst 28538 28539 28497 28544 28548
= 28532 179
+ 28526 1
+ 28312 5
= 28551 28552
+ 250 5
+ 28554 1
+ 26292 5
= 28555 28556
all 28557
spec 29 59 464
spec 28558 1 28559
spec 28553 5 28560
refl 28530
law 28562
subst 28550 28529 28534 28561 28563
subst 28533 28535 28497 28549 28564
addS 60 5
law 28566
subst 28528 28530 28497 28565 28567
= 28523 27494
refl 28521
law 28570
subst 28569 58 60 464 28571
subst 28524 28525 28497 28568 28572
mulS 6 1
law 28574
subst 28520 28521 28497 28573 28575
intro 28576
gen 28577
mp 28500 28518 28578
gen 28579
mp 63 28495 28580
intro 28581
* 51 179
= 28583 179
imp 56 28584
all 28585
* 51 0
= 28587 0
ind 56
mul0 51
law 28590
mp 28588 28589 28591
* 51 6
= 28593 1
+ 55 51
+ 23225 51
= 28596 1
+ 55 0
s 28598
+ 23225 0
s 28600
= 28601 1
s 55
s 23225
= 28604 179
refl 28603
law 28606
subst 28605 55 1 464 28607
= 28601 179
add0 55
law 28610
refl 28599
law 28612
subst 28609 28598 55 28611 28613
subst 28602 28603 179 28608 28614
addS 55 0
law 28616
subst 28597 28599 179 28615 28617
mulS 51 1
law 28619
subst 28594 28595 179 28618 28620
intro 28621
gen 28622
mp 28586 28592 28623
mp 57 28582 28624
intro 28625
= 26999 1
+ 28260 1
+ 28266 5
= 28629 1
= 28629 13
refl 28628
law 28632
subst 28631 28260 0 28271 28633
subst 28630 2 1 28241 28634
mulS 1 0
law 28636
subst 28627 28628 1 28635 28637
gen 28638
mp 54 28626 28639
intro 28640
= 26751 0
imp 49 28642
all 28643
= 794 0
ind 49
mp 28645 28646 823
= 26770 1
+ 48 0
+ 582 0
= 28650 1
add0 48
law 28652
subst 28651 48 0 464 28653
mulS 0 1
law 28655
subst 28648 28649 0 28654 28656
intro 28657
gen 28658
mp 28644 28647 28659
mp 50 28641 28660
intro 28661
= 108 25
imp 28663 26835
= 123 8
imp 28665 26759
all 28666
spec 40 17 464
spec 28667 5 28668
spec 28664 1 28669
= 130 1
= 27579 1
spec 14 5 27249
subst 28672 13 8 28673 464
subst 28671 42 8 28674 27621
mp 36 28670 28675
intro 28676
gen 28677
gen 28678
gen 28679
mp 47 28662 28680
intro 28681
+ 17 179
= 28683 27174
imp 28684 37
imp 38 28685
all 28686
= 27033 26894
imp 28688 99
ind 38
subst 28231 26894 1 27256 464
subst 26328 27033 1 28691 27508
intro 28692
mp 28689 28690 28693
= 27574 9
inj 25 8
law 28696
+ 107 6
= 28698 1
subst 28699 27174 9 27194 464
= 1 28698
addS 17 1
law 28702
refl 28683
law 28704
subst 28701 28683 27574 28703 28705
subst 27577 28683 9 28700 28706
mp 28695 28697 28707
mp 36 464 28708
intro 28709
intro 28710
gen 28711
mp 28687 28694 28712
gen 28713
gen 28714
mp 41 28682 28715
intro 28716
+ 107 18
= 28718 1
+ 252 5
= 28720 1
+ 1755 1
+ 24888 1
+ 17 108
= 28723 28724
spec 28025 17 28026
spec 28725 1 28726
= 28720 13
spec 27590 5 27591
refl 19
law 28730
subst 28728 18 1755 28729 28731
subst 28721 28722 31 28727 28732
= 1 28720
+ 252 1
+ 107 25
= 28735 28736
= 28154 27111
all 28738
spec 23 17 464
spec 28739 5 28740
spec 28737 1 28741
subst 28734 19 20 28742 28731
subst 28719 19 31 28733 28743
gen 28744
gen 28745
gen 28746
mp 35 28717 28747
intro 28748
+ 17 13
+ 130 17
= 1 28751
spec 28739 1 28740
spec 28024 5 28753
refl 26
law 28755
subst 28752 26 28750 28754 28756
= 28718 108
refl 20
law 28759
subst 28758 8 13 1891 28760
subst 28719 28750 26 28757 28761
subst 28721 20 26 28762 28742
gen 28763
gen 28764
gen 28765
mp 30 28749 28766
intro 28767
+ 18 179
+ 17 27174
= 28769 28770
imp 21 28771
all 28772
+ 8 0
+ 5 26894
= 28774 28775
ind 21
+ 18 0
= 28778 1
= 18 25
= 1 27033
refl 26894
law 28782
subst 28781 26894 1 27256 28783
subst 28780 1 26894 28784 26358
add0 8
law 28786
subst 28779 8 28775 28785 28787
mp 28776 28777 28788
+ 252 6
= 28790 1
s 19
s 28720
= 28793 1
s 20
s 28718
= 28796 1
+ 17 9
+ 107 27189
= 28799 108
refl 28798
law 28801
subst 28800 9 27174 27197 28802
= 1 28799
addS 17 8
law 28805
subst 28804 28798 28795 28806 28802
subst 28797 28798 28770 28803 28807
= 28793 179
refl 28792
law 28810
subst 28809 19 20 464 28811
subst 28794 28795 28770 28808 28812
addS 18 1
law 28814
subst 28791 28792 28770 28813 28815
intro 28816
gen 28817
mp 28773 28789 28818
gen 28819
gen 28820
mp 24 28768 28821
intro 28822
+ 179 5
= 27174 28824
imp 14 28825
all 28826
= 26894 2
ind 14
+ 0 5
= 1 28830
refl 2
law 28832
subst 28831 2 1 28241 28833
subst 28229 1 2 28834 27256
mp 28828 28829 28835
s 13
+ 6 17
= 1 28838
spec 11 1 464
spec 10 5 28840
refl 28824
law 28842
subst 28839 28824 28837 28841 28843
= 27189 179
refl 9
law 28846
subst 28845 8 13 464 28847
subst 27190 28837 28824 28844 28848
subst 27502 9 28824 28849 27194
intro 28850
gen 28851
mp 28827 28836 28852
gen 28853
mp 16 28823 28854
intro 28855
+ 6 179
s 27174
= 28857 28858
imp 10 28859
all 28860
+ 179 0
= 28862 27253
ind 10
+ 6 0
= 28865 1
subst 27426 1 26894 28784 27448
add0 179
law 28868
subst 28866 179 27253 28867 28869
mp 28863 28864 28870
+ 154 6
= 28872 1
s 7
s 27503
= 28875 1
s 9
s 27189
= 28878 179
refl 28877
law 28880
subst 28879 9 27174 27197 28881
= 28875 179
refl 28874
law 28884
subst 28883 7 9 464 28885
subst 28876 28877 28858 28882 28886
addS 6 1
law 28888
subst 28873 28874 28858 28887 28889
intro 28890
gen 28891
mp 28861 28871 28892
gen 28893
mp 12 28856 28894
intro 28895
+ 0 179
= 28897 179
imp 3 28898
all 28899
= 590 0
ind 3
mp 28901 28902 592
+ 0 6
= 28904 1
s 2
s 28830
= 28907 179
refl 28906
law 28909
subst 28908 2 1 464 28910
addS 0 1
law 28912
subst 28905 28906 179 28911 28913
intro 28914
gen 28915
mp 28900 28903 28916
mp 4 28896 28917"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) → False)) → False)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5)))) → False)) → False))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))))))))))))))))))))))) :=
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
