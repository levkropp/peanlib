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
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 704 18
imp 567 705
imp 706 18
imp 707 18
imp 253 708
imp 709 18
* 254 14
s 711
= 46 712
imp 713 18
all 714
imp 715 18
* 12 712
+ 717 44
= 22 718
imp 719 18
all 720
imp 721 18
imp 722 18
imp 716 723
imp 724 18
= 60 271
imp 726 18
all 727
imp 728 18
imp 729 346
all 730
all 731
all 732
imp 733 18
imp 725 734
imp 735 18
imp 736 18
imp 31 737
imp 738 18
imp 739 18
all 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
imp 751 18
all 752
imp 753 18
imp 754 18
all 755
imp 756 18
all 757
all 758
all 759
all 760
all 761
all 762
all 763
imp 710 764"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 8 28
= 23 29
all 30
all 31
all 32
= 28 11
= 20 8
imp 34 35
all 36
all 37
all 38
+ 0 20
= 40 16
imp 41 35
all 42
all 43
all 44
* 0 1
= 46 1
all 47
* 1 0
= 49 1
all 50
s 1
* 52 0
= 53 0
all 54
= 11 8
bot
imp 56 57
all 58
imp 59 57
all 60
= 5 8
imp 62 57
all 63
imp 64 57
all 65
v n3
+ 67 0
= 68 20
imp 69 57
all 70
imp 71 57
= 28 8
imp 73 57
all 74
imp 75 57
= 68 8
imp 77 57
all 78
imp 79 57
imp 76 80
imp 72 81
all 82
all 83
all 84
s 20
+ 86 0
= 87 9
imp 88 57
all 89
imp 90 57
imp 76 91
all 92
all 93
= 10 8
imp 95 57
all 96
imp 97 57
imp 98 57
all 99
= 0 1
imp 101 57
s 0
= 8 103
imp 104 57
all 105
imp 106 57
imp 102 107
all 108
imp 76 57
= 11 20
imp 111 57
all 112
imp 113 57
imp 110 114
all 115
all 116
s 67
+ 118 0
* 52 8
s 120
= 119 121
imp 122 57
all 123
imp 124 57
* 0 121
+ 126 67
= 20 127
imp 128 57
all 129
imp 130 57
imp 131 57
imp 125 132
imp 133 57
= 119 1
imp 135 57
all 136
imp 137 57
v n4
* 118 139
s 140
= 87 141
imp 142 57
all 143
imp 144 57
v n5
* 0 141
+ 147 20
= 146 148
imp 149 57
all 150
imp 151 57
imp 152 57
imp 145 153
imp 154 57
s 118
* 156 139
s 157
= 10 158
imp 159 57
all 160
imp 161 57
* 0 158
+ 163 8
= 146 164
imp 165 57
all 166
imp 167 57
imp 168 57
imp 162 169
imp 170 57
v n9
v n7
v n6
+ 173 174
* 175 175
+ 176 173
+ 146 139
* 178 178
+ 179 146
+ 177 180
* 181 181
+ 182 177
= 172 183
v n8
+ 67 20
* 186 186
+ 187 67
* 11 11
+ 189 8
+ 188 190
* 191 191
+ 192 188
= 185 193
* 67 20
= 195 1
v n17
* 173 197
v n16
* 174 199
+ 198 200
v n19
v n15
* 146 203
v n14
* 139 205
+ 204 206
* 202 207
v n18
* 139 203
* 146 205
+ 210 211
* 209 212
+ 208 213
+ 201 214
+ 215 20
* 174 197
* 173 199
+ 217 218
* 209 207
* 202 212
+ 220 221
+ 219 222
+ 223 67
= 216 224
* 8 0
= 226 1
* 173 203
* 174 205
+ 228 229
* 146 197
* 139 199
+ 231 232
+ 230 233
+ 234 0
* 174 203
* 173 205
+ 236 237
* 139 197
* 146 199
+ 239 240
+ 238 241
+ 242 8
= 235 243
imp 244 57
imp 227 245
imp 246 57
imp 247 57
imp 225 248
imp 249 57
imp 250 57
imp 196 251
imp 252 57
imp 253 57
imp 194 254
imp 255 57
imp 256 57
imp 184 257
imp 258 57
imp 259 57
all 260
imp 261 57
imp 262 57
all 263
imp 264 57
imp 265 57
all 266
imp 267 57
imp 268 57
all 269
imp 270 57
imp 271 57
all 272
imp 273 57
imp 274 57
all 275
imp 276 57
imp 277 57
all 278
imp 279 57
imp 280 57
all 281
imp 282 57
imp 171 283
imp 155 284
imp 138 285
all 286
all 287
all 288
imp 289 57
imp 134 290
imp 291 57
imp 292 57
imp 134 293
imp 294 57
imp 295 57
all 296
imp 297 57
imp 298 57
all 299
imp 300 57
all 301
all 302
all 303
all 304
all 305
all 306
all 307
= 68 21
imp 309 57
imp 227 310
imp 311 57
imp 312 57
all 313
imp 314 57
imp 315 57
all 316
imp 317 57
all 318
all 319
v n11
* 173 321
v n10
* 174 323
+ 322 324
v n13
* 146 172
* 139 185
+ 327 328
* 326 329
v n12
* 139 172
* 146 185
+ 332 333
* 331 334
+ 330 335
+ 325 336
+ 337 20
* 174 321
* 173 323
+ 339 340
* 331 329
* 326 334
+ 342 343
+ 341 344
+ 345 67
= 338 346
* 173 172
* 174 185
+ 348 349
* 146 321
* 139 323
+ 351 352
+ 350 353
+ 354 0
* 174 172
* 173 185
+ 356 357
* 139 321
* 146 323
+ 359 360
+ 358 361
+ 362 8
= 355 363
imp 364 57
imp 227 365
imp 366 57
imp 367 57
imp 347 368
imp 369 57
imp 370 57
imp 196 371
imp 372 57
imp 373 57
all 374
imp 375 57
imp 376 57
all 377
imp 378 57
imp 379 57
all 380
imp 381 57
imp 382 57
all 383
imp 384 57
all 385
all 386
all 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
+ 52 1
* 396 396
+ 397 52
+ 1 1
* 399 399
+ 400 1
+ 398 401
* 402 402
+ 403 398
s 404
+ 405 0
= 406 121
imp 407 57
all 408
imp 409 57
+ 126 404
= 20 411
imp 412 57
all 413
imp 414 57
imp 415 57
imp 410 416
imp 417 57
+ 174 146
* 419 419
+ 420 174
+ 139 67
* 422 422
+ 423 139
+ 421 424
* 425 425
+ 426 421
s 427
+ 428 0
= 429 121
imp 430 57
all 431
imp 432 57
+ 126 427
= 20 434
imp 435 57
all 436
imp 437 57
imp 438 57
imp 433 439
imp 440 57
v n20
* 173 442
* 174 202
+ 443 444
v n22
* 146 209
+ 447 239
* 446 448
v n21
* 139 209
+ 451 231
* 450 452
+ 449 453
+ 445 454
+ 455 20
* 174 442
* 173 202
+ 457 458
* 450 448
* 446 452
+ 460 461
+ 459 462
+ 463 67
= 456 464
* 173 209
+ 466 217
* 146 442
* 139 202
+ 468 469
+ 467 470
+ 471 0
* 174 209
+ 473 198
* 139 442
* 146 202
+ 475 476
+ 474 477
+ 478 8
= 472 479
imp 480 57
imp 227 481
imp 482 57
imp 483 57
imp 465 484
imp 485 57
imp 486 57
imp 196 487
imp 488 57
imp 489 57
imp 194 490
imp 491 57
imp 492 57
imp 184 493
imp 494 57
imp 495 57
all 496
imp 497 57
imp 498 57
all 499
imp 500 57
imp 501 57
all 502
imp 503 57
imp 504 57
all 505
imp 506 57
imp 507 57
all 508
imp 509 57
imp 510 57
all 511
imp 512 57
imp 513 57
all 514
imp 515 57
imp 516 57
all 517
imp 518 57
imp 171 519
imp 155 520
imp 138 521
all 522
all 523
all 524
imp 525 57
imp 441 526
imp 527 57
imp 528 57
imp 418 529
imp 530 57
imp 531 57
all 532
imp 533 57
imp 534 57
all 535
imp 536 57
= 52 67
= 1 20
= 1 8
= 1 0
imp 541 57
imp 540 542
imp 543 57
imp 544 57
imp 539 545
imp 546 57
imp 547 57
imp 538 548
imp 549 57
imp 537 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
s 173
s 562
* 563 8
s 564
= 429 565
imp 566 57
all 567
imp 568 57
* 0 565
+ 570 427
= 20 571
imp 572 57
all 573
imp 574 57
imp 575 57
imp 569 576
imp 577 57
s 323
= 119 579
imp 580 57
all 581
imp 582 57
* 173 450
+ 584 457
v n23
+ 476 451
* 586 587
+ 469 447
* 446 589
+ 588 590
+ 585 591
+ 592 20
* 174 450
+ 594 443
* 446 587
* 586 589
+ 596 597
+ 595 598
+ 599 67
= 593 600
+ 458 473
* 146 450
+ 603 475
+ 602 604
+ 605 0
+ 444 466
* 139 450
+ 608 468
+ 607 609
+ 610 8
= 606 611
imp 612 57
imp 227 613
imp 614 57
imp 615 57
imp 601 616
imp 617 57
imp 618 57
imp 196 619
imp 620 57
imp 621 57
imp 194 622
imp 623 57
imp 624 57
imp 184 625
imp 626 57
imp 627 57
all 628
imp 629 57
imp 630 57
all 631
imp 632 57
imp 633 57
all 634
imp 635 57
imp 636 57
all 637
imp 638 57
imp 639 57
all 640
imp 641 57
imp 642 57
all 643
imp 644 57
imp 645 57
all 646
imp 647 57
imp 648 57
all 649
imp 650 57
imp 171 651
imp 155 652
imp 583 653
all 654
all 655
all 656
imp 657 57
imp 578 658
imp 659 57
imp 660 57
imp 418 661
imp 662 57
imp 663 57
all 664
imp 665 57
imp 666 57
all 667
imp 668 57
s 321
* 670 8
s 671
= 429 672
imp 673 57
all 674
imp 675 57
* 0 672
+ 677 427
= 20 678
imp 679 57
all 680
imp 681 57
imp 682 57
imp 676 683
imp 684 57
= 119 205
imp 686 57
all 687
imp 688 57
v n25
* 173 690
v n24
* 174 692
+ 691 693
v n27
* 146 586
* 139 446
+ 696 697
* 695 698
v n26
* 139 586
* 146 446
+ 701 702
* 700 703
+ 699 704
+ 694 705
+ 706 20
* 174 690
* 173 692
+ 708 709
* 700 698
* 695 703
+ 711 712
+ 710 713
+ 714 67
= 707 715
* 173 586
* 174 446
+ 717 718
* 146 690
* 139 692
+ 720 721
+ 719 722
+ 723 0
* 174 586
* 173 446
+ 725 726
* 139 690
* 146 692
+ 728 729
+ 727 730
+ 731 8
= 724 732
imp 733 57
imp 227 734
imp 735 57
imp 736 57
imp 716 737
imp 738 57
imp 739 57
imp 196 740
imp 741 57
imp 742 57
imp 194 743
imp 744 57
imp 745 57
imp 184 746
imp 747 57
imp 748 57
all 749
imp 750 57
imp 751 57
all 752
imp 753 57
imp 754 57
all 755
imp 756 57
imp 757 57
all 758
imp 759 57
imp 760 57
all 761
imp 762 57
imp 763 57
all 764
imp 765 57
imp 766 57
all 767
imp 768 57
imp 769 57
all 770
imp 771 57
imp 171 772
imp 155 773
imp 689 774
all 775
all 776
all 777
imp 778 57
imp 685 779
imp 780 57
imp 781 57
imp 418 782
imp 783 57
imp 784 57
all 785
imp 786 57
imp 787 57
all 788
imp 789 57
* 173 174
= 791 1
* 67 331
* 20 321
+ 793 794
* 8 323
* 0 172
+ 796 797
* 205 798
* 0 323
* 8 172
+ 800 801
* 326 802
+ 799 803
+ 795 804
+ 805 174
* 20 331
* 67 321
+ 807 808
* 326 798
* 205 802
+ 810 811
+ 809 812
+ 813 173
= 806 814
* 146 139
= 816 1
* 67 323
* 20 172
+ 818 819
* 8 331
* 0 321
+ 821 822
+ 820 823
+ 824 139
* 20 323
* 67 172
+ 826 827
* 0 331
* 8 321
+ 829 830
+ 828 831
+ 832 146
= 825 833
imp 834 57
imp 817 835
imp 836 57
imp 837 57
imp 815 838
imp 839 57
imp 840 57
imp 792 841
imp 842 57
imp 843 57
imp 790 844
imp 845 57
imp 846 57
all 847
imp 848 57
imp 849 57
all 850
imp 851 57
imp 852 57
all 853
imp 854 57
imp 855 57
all 856
imp 857 57
imp 669 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
+ 323 172
* 871 871
+ 872 323
+ 185 173
* 874 874
+ 875 185
+ 873 876
* 877 877
+ 878 873
s 879
+ 880 0
= 881 672
imp 882 57
all 883
imp 884 57
+ 677 879
= 20 886
imp 887 57
all 888
imp 889 57
imp 890 57
imp 885 891
imp 892 57
imp 893 779
imp 894 57
imp 895 57
imp 418 896
imp 897 57
imp 898 57
all 899
imp 900 57
imp 901 57
all 902
imp 903 57
* 173 331
+ 905 339
+ 360 332
* 205 907
+ 352 327
* 326 909
+ 908 910
+ 906 911
+ 912 20
* 174 331
+ 914 322
* 326 907
* 205 909
+ 916 917
+ 915 918
+ 919 67
= 913 920
+ 340 356
* 146 331
+ 923 359
+ 922 924
+ 925 0
+ 324 348
* 139 331
+ 928 351
+ 927 929
+ 930 8
= 926 931
imp 932 57
imp 227 933
imp 934 57
imp 935 57
imp 921 936
imp 937 57
imp 938 57
imp 196 939
imp 940 57
s 670
* 942 8
s 943
= 429 944
imp 945 57
all 946
imp 947 57
* 0 944
+ 949 427
= 20 950
imp 951 57
all 952
imp 953 57
imp 954 57
imp 948 955
imp 956 57
s 205
= 119 958
imp 959 57
all 960
imp 961 57
imp 962 774
all 963
all 964
all 965
imp 966 57
imp 957 967
imp 968 57
imp 969 57
imp 418 970
imp 971 57
imp 972 57
all 973
imp 974 57
imp 975 57
all 976
imp 977 57
imp 941 978
imp 904 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
imp 995 57
imp 870 996
imp 997 57
imp 998 57
imp 561 999
imp 1000 57
imp 1001 995
* 562 8
s 1003
= 429 1004
imp 1005 57
all 1006
imp 1007 57
* 0 1004
+ 1009 427
= 20 1010
imp 1011 57
all 1012
imp 1013 57
imp 1014 57
imp 1008 1015
imp 1016 57
= 119 323
imp 1018 57
all 1019
imp 1020 57
imp 1021 653
all 1022
all 1023
all 1024
imp 1025 57
imp 1017 1026
imp 1027 57
imp 1028 57
imp 418 1029
imp 1030 57
imp 1031 57
all 1032
imp 1033 57
imp 1034 57
all 1035
imp 1036 57
imp 1037 57
all 1038
imp 1039 57
imp 1040 57
all 1041
imp 1042 57
imp 1043 57
all 1044
imp 1045 57
imp 1046 57
all 1047
imp 1048 57
imp 669 57
all 1050
imp 1051 57
imp 1052 57
all 1053
imp 1054 57
imp 1055 57
all 1056
imp 1057 57
imp 1058 57
all 1059
imp 1060 57
imp 1049 1061
all 1062
imp 537 57
all 1064
imp 1065 57
imp 1066 57
all 1067
imp 1068 57
imp 1069 57
all 1070
imp 1071 57
imp 1072 57
all 1073
imp 1074 57
ind 1049
+ 52 146
* 1077 1077
+ 1078 52
+ 1079 424
* 1080 1080
+ 1081 1079
s 1082
+ 1083 0
= 1084 121
imp 1085 57
all 1086
imp 1087 57
+ 126 1082
= 20 1089
imp 1090 57
all 1091
imp 1092 57
imp 1093 57
imp 1088 1094
imp 1095 57
* 450 233
* 442 241
+ 1097 1098
+ 602 1099
+ 1100 20
* 442 233
* 450 241
+ 1102 1103
+ 607 1104
+ 1105 67
= 1101 1106
+ 201 587
+ 1108 0
+ 219 589
+ 1110 8
= 1109 1111
imp 1112 57
imp 227 1113
imp 1114 57
imp 1115 57
imp 1107 1116
imp 1117 57
imp 1118 57
imp 196 1119
imp 1120 57
imp 1121 57
imp 194 1122
imp 1123 57
imp 1124 57
imp 184 1125
imp 1126 57
imp 1127 57
all 1128
imp 1129 57
imp 1130 57
all 1131
imp 1132 57
imp 1133 57
all 1134
imp 1135 57
imp 1136 57
all 1137
imp 1138 57
imp 1139 57
all 1140
imp 1141 57
imp 1142 57
all 1143
imp 1144 57
imp 1145 57
all 1146
imp 1147 57
imp 1148 57
all 1149
imp 1150 57
imp 171 1151
imp 155 1152
imp 138 1153
all 1154
all 1155
all 1156
imp 1157 57
imp 1096 1158
imp 1159 57
imp 1160 57
imp 418 1161
imp 1162 57
imp 1163 57
all 1164
imp 1165 57
imp 1166 57
all 1167
imp 1168 57
imp 1169 57
all 1170
imp 1171 57
imp 1172 57
all 1173
imp 1174 57
imp 1175 57
all 1176
imp 1177 57
hyp
spec 1073 52 1179
+ 398 424
* 1181 1181
+ 1182 398
s 1183
+ 1184 0
= 1185 121
imp 1186 57
all 1187
imp 1188 57
+ 126 1183
= 20 1190
imp 1191 57
all 1192
imp 1193 57
imp 1194 57
imp 1189 1195
imp 1196 57
+ 240 210
* 442 1198
+ 232 204
* 202 1200
+ 1199 1201
+ 467 1202
+ 1203 20
* 202 1198
* 442 1200
+ 1205 1206
+ 474 1207
+ 1208 67
= 1204 1209
+ 218 236
+ 1211 448
+ 1212 0
+ 200 228
+ 1214 452
+ 1215 8
= 1213 1216
imp 1217 57
imp 227 1218
imp 1219 57
imp 1220 57
imp 1210 1221
imp 1222 57
imp 1223 57
imp 196 1224
imp 1225 57
imp 1226 57
imp 194 1227
imp 1228 57
imp 1229 57
imp 184 1230
imp 1231 57
imp 1232 57
all 1233
imp 1234 57
imp 1235 57
all 1236
imp 1237 57
imp 1238 57
all 1239
imp 1240 57
imp 1241 57
all 1242
imp 1243 57
imp 1244 57
all 1245
imp 1246 57
imp 1247 57
all 1248
imp 1249 57
imp 1250 57
all 1251
imp 1252 57
imp 1253 57
all 1254
imp 1255 57
imp 171 1256
imp 155 1257
imp 138 1258
all 1259
all 1260
all 1261
imp 1262 57
imp 1197 1263
imp 1264 57
imp 1265 57
imp 418 1266
imp 1267 57
imp 1268 57
all 1269
imp 1270 57
imp 1271 57
all 1272
imp 1273 57
imp 1274 57
all 1275
imp 1276 57
imp 1277 57
all 1278
imp 1279 57
spec 1176 1 1179
+ 1 67
* 1282 1282
+ 1283 1
+ 398 1284
* 1285 1285
+ 1286 398
s 1287
+ 1288 0
= 1289 121
imp 1290 57
all 1291
imp 1292 57
+ 126 1287
= 20 1294
imp 1295 57
all 1296
imp 1297 57
imp 1298 57
imp 1293 1299
imp 1300 57
imp 1301 290
imp 1302 57
imp 1303 57
imp 418 1304
imp 1305 57
imp 1306 57
all 1307
imp 1308 57
imp 1309 57
all 1310
imp 1311 57
imp 1312 57
all 1313
imp 1314 57
spec 1278 1 1179
* 139 326
+ 211 1317
* 209 1318
* 146 326
+ 206 1320
* 197 1321
+ 1319 1322
+ 1211 1323
+ 1324 20
* 197 1318
* 209 1321
+ 1326 1327
+ 1214 1328
+ 1329 67
= 1325 1330
* 174 326
+ 237 1332
+ 1333 1198
+ 1334 0
* 173 326
+ 229 1336
+ 1337 1200
+ 1338 8
= 1335 1339
imp 1340 57
imp 227 1341
imp 1342 57
imp 1343 57
imp 1331 1344
imp 1345 57
imp 1346 57
imp 196 1347
imp 1348 57
imp 1349 57
imp 194 1350
imp 1351 57
imp 1352 57
imp 184 1353
imp 1354 57
imp 1355 57
all 1356
imp 1357 57
imp 1358 57
all 1359
imp 1360 57
imp 1361 57
all 1362
imp 1363 57
imp 1364 57
all 1365
imp 1366 57
imp 1367 57
all 1368
imp 1369 57
imp 1370 57
all 1371
imp 1372 57
imp 1373 57
all 1374
imp 1375 57
imp 1376 57
all 1377
imp 1378 57
imp 171 1379
imp 155 1380
imp 138 1381
all 1382
all 1383
all 1384
imp 1385 57
imp 418 1386
imp 1387 57
imp 1388 57
imp 418 1389
imp 1390 57
imp 1391 57
all 1392
imp 1393 57
imp 1394 57
all 1395
imp 1396 57
spec 1313 1 1179
+ 240 206
* 442 1399
+ 232 211
* 202 1401
+ 1400 1402
+ 467 1403
+ 1404 20
* 202 1399
* 442 1401
+ 1406 1407
+ 474 1408
+ 1409 67
= 1405 1410
+ 218 229
+ 1412 448
+ 1413 0
+ 200 237
+ 1415 452
+ 1416 8
= 1414 1417
imp 1418 57
imp 227 1419
imp 1420 57
imp 1421 57
imp 1411 1422
imp 1423 57
imp 1424 57
imp 196 1425
imp 1426 57
imp 1427 57
imp 194 1428
imp 1429 57
imp 1430 57
imp 184 1431
imp 1432 57
imp 1433 57
all 1434
imp 1435 57
imp 1436 57
all 1437
imp 1438 57
imp 1439 57
all 1440
imp 1441 57
imp 1442 57
all 1443
imp 1444 57
imp 1445 57
all 1446
imp 1447 57
imp 1448 57
all 1449
imp 1450 57
imp 1451 57
all 1452
imp 1453 57
imp 1454 57
all 1455
imp 1456 57
imp 171 1457
imp 155 1458
imp 138 1459
all 1460
all 1461
all 1462
imp 1463 57
imp 134 1464
imp 1465 57
imp 1466 57
imp 134 1467
imp 1468 57
imp 1469 57
all 1470
imp 1471 57
imp 1472 57
all 1473
imp 1474 57
all 1475
* 450 207
* 442 212
+ 1477 1478
+ 602 1479
+ 1480 20
* 442 207
* 450 212
+ 1482 1483
+ 607 1484
+ 1485 67
= 1481 1486
+ 230 587
+ 1488 0
+ 238 589
+ 1490 8
= 1489 1491
imp 1492 57
imp 227 1493
imp 1494 57
imp 1495 57
imp 1487 1496
imp 1497 57
imp 1498 57
imp 196 1499
imp 1500 57
imp 1501 57
imp 194 1502
imp 1503 57
imp 1504 57
imp 184 1505
imp 1506 57
imp 1507 57
all 1508
imp 1509 57
imp 1510 57
all 1511
imp 1512 57
imp 1513 57
all 1514
imp 1515 57
imp 1516 57
all 1517
imp 1518 57
imp 1519 57
all 1520
imp 1521 57
imp 1522 57
all 1523
imp 1524 57
imp 1525 57
all 1526
imp 1527 57
imp 1528 57
all 1529
imp 1530 57
imp 171 1531
imp 155 1532
imp 138 1533
all 1534
all 1535
all 1536
imp 1537 57
imp 134 1538
imp 1539 57
imp 1540 57
imp 134 1541
imp 1542 57
imp 1543 57
all 1544
imp 1545 57
imp 1546 57
all 1547
imp 1548 57
all 1549
all 1550
+ 443 200
* 446 207
+ 1553 1483
+ 1552 1554
+ 1555 20
+ 457 218
* 446 212
+ 1477 1558
+ 1557 1559
+ 1560 67
= 1556 1561
+ 468 232
+ 230 1563
+ 1564 0
+ 475 240
+ 238 1566
+ 1567 8
= 1565 1568
imp 1569 57
imp 227 1570
imp 1571 57
imp 1572 57
imp 1562 1573
imp 1574 57
imp 1575 57
imp 196 1576
imp 1577 57
imp 1578 57
imp 194 1579
imp 1580 57
imp 1581 57
imp 184 1582
imp 1583 57
imp 1584 57
all 1585
imp 1586 57
imp 1587 57
all 1588
imp 1589 57
imp 1590 57
all 1591
imp 1592 57
imp 1593 57
all 1594
imp 1595 57
imp 1596 57
all 1597
imp 1598 57
imp 1599 57
all 1600
imp 1601 57
imp 1602 57
all 1603
imp 1604 57
imp 1605 57
all 1606
imp 1607 57
imp 171 1608
imp 155 1609
imp 138 1610
all 1611
all 1612
all 1613
imp 1614 57
imp 134 1615
imp 1616 57
imp 1617 57
imp 134 1618
imp 1619 57
imp 1620 57
all 1621
imp 1622 57
imp 1623 57
all 1624
imp 1625 57
all 1626
all 1627
all 1628
* 586 207
+ 1630 1558
+ 201 1631
+ 1632 20
* 586 212
+ 1553 1634
+ 219 1635
+ 1636 67
= 1633 1637
imp 1638 248
imp 1639 57
imp 1640 57
imp 196 1641
imp 1642 57
imp 1643 57
imp 194 1644
imp 1645 57
imp 1646 57
imp 184 1647
imp 1648 57
imp 1649 57
all 1650
imp 1651 57
imp 1652 57
all 1653
imp 1654 57
imp 1655 57
all 1656
imp 1657 57
imp 1658 57
all 1659
imp 1660 57
imp 1661 57
all 1662
imp 1663 57
imp 1664 57
all 1665
imp 1666 57
imp 1667 57
all 1668
imp 1669 57
imp 1670 57
all 1671
imp 1672 57
imp 171 1673
imp 155 1674
imp 138 1675
all 1676
all 1677
all 1678
imp 1679 57
imp 134 1680
imp 1681 57
imp 1682 57
imp 134 1683
imp 1684 57
imp 1685 57
all 1686
imp 1687 57
imp 1688 57
all 1689
imp 1690 57
all 1691
all 1692
all 1693
all 1694
* 692 207
+ 1696 213
+ 201 1697
+ 1698 20
* 692 212
+ 220 1700
+ 219 1701
+ 1702 67
= 1699 1703
imp 1704 248
imp 1705 57
imp 1706 57
imp 196 1707
imp 1708 57
imp 1709 57
imp 194 1710
imp 1711 57
imp 1712 57
imp 184 1713
imp 1714 57
imp 1715 57
all 1716
imp 1717 57
imp 1718 57
all 1719
imp 1720 57
imp 1721 57
all 1722
imp 1723 57
imp 1724 57
all 1725
imp 1726 57
imp 1727 57
all 1728
imp 1729 57
imp 1730 57
all 1731
imp 1732 57
imp 1733 57
all 1734
imp 1735 57
imp 1736 57
all 1737
imp 1738 57
imp 171 1739
imp 155 1740
imp 138 1741
all 1742
all 1743
all 1744
imp 1745 57
imp 134 1746
imp 1747 57
imp 1748 57
imp 134 1749
imp 1750 57
imp 1751 57
all 1752
imp 1753 57
imp 1754 57
all 1755
imp 1756 57
all 1757
all 1758
all 1759
all 1760
all 1761
spec 307 146 1179
spec 1762 139 1763
spec 1695 67 1764
spec 1629 20 1765
spec 1551 8 1766
spec 1476 0 1767
spec 301 404 1768
mp 1397 1398 1769
intro 1770
mp 1315 1316 1771
intro 1772
mp 1280 1281 1773
intro 1774
mp 1178 1180 1775
intro 1776
mp 1075 1076 1777
s 185
s 1779
* 1780 8
s 1781
= 429 1782
imp 1783 57
all 1784
imp 1785 57
* 0 1782
+ 1787 427
= 20 1788
imp 1789 57
all 1790
imp 1791 57
imp 1792 57
imp 1786 1793
imp 1794 57
= 119 670
imp 1796 57
all 1797
imp 1798 57
+ 726 594
* 692 470
* 586 477
+ 1801 1802
+ 1800 1803
+ 1804 20
+ 718 584
* 586 470
* 692 477
+ 1807 1808
+ 1806 1809
+ 1810 67
= 1805 1811
+ 702 608
+ 445 1813
+ 1814 0
+ 697 603
+ 459 1816
+ 1817 8
= 1815 1818
imp 1819 57
imp 227 1820
imp 1821 57
imp 1822 57
imp 1812 1823
imp 1824 57
imp 1825 57
imp 196 1826
imp 1827 57
imp 1828 57
imp 194 1829
imp 1830 57
imp 1831 57
imp 184 1832
imp 1833 57
imp 1834 57
all 1835
imp 1836 57
imp 1837 57
all 1838
imp 1839 57
imp 1840 57
all 1841
imp 1842 57
imp 1843 57
all 1844
imp 1845 57
imp 1846 57
all 1847
imp 1848 57
imp 1849 57
all 1850
imp 1851 57
imp 1852 57
all 1853
imp 1854 57
imp 1855 57
all 1856
imp 1857 57
imp 171 1858
imp 155 1859
imp 1799 1860
all 1861
all 1862
all 1863
imp 1864 57
imp 1795 1865
imp 1866 57
imp 1867 57
imp 418 1868
imp 1869 57
imp 1870 57
all 1871
imp 1872 57
imp 1873 57
all 1874
imp 1875 57
imp 1876 57
all 1877
imp 1878 57
imp 1879 57
all 1880
imp 1881 57
imp 1882 57
all 1883
imp 1884 57
imp 1885 57
all 1886
imp 1887 57
s 172
s 1889
* 1890 8
s 1891
= 429 1892
imp 1893 57
all 1894
imp 1895 57
* 0 1892
+ 1897 427
= 20 1898
imp 1899 57
all 1900
imp 1901 57
imp 1902 57
imp 1896 1903
imp 1904 57
s 331
= 119 1906
imp 1907 57
all 1908
imp 1909 57
* 690 604
* 692 609
+ 1911 1912
+ 719 1913
+ 1914 20
* 692 604
* 690 609
+ 1916 1917
+ 727 1918
+ 1919 67
= 1915 1920
+ 585 698
+ 1922 0
+ 595 703
+ 1924 8
= 1923 1925
imp 1926 57
imp 227 1927
imp 1928 57
imp 1929 57
imp 1921 1930
imp 1931 57
imp 1932 57
imp 196 1933
imp 1934 57
imp 1935 57
imp 194 1936
imp 1937 57
imp 1938 57
imp 184 1939
imp 1940 57
imp 1941 57
all 1942
imp 1943 57
imp 1944 57
all 1945
imp 1946 57
imp 1947 57
all 1948
imp 1949 57
imp 1950 57
all 1951
imp 1952 57
imp 1953 57
all 1954
imp 1955 57
imp 1956 57
all 1957
imp 1958 57
imp 1959 57
all 1960
imp 1961 57
imp 1962 57
all 1963
imp 1964 57
imp 171 1965
imp 155 1966
imp 1910 1967
all 1968
all 1969
all 1970
imp 1971 57
imp 1905 1972
imp 1973 57
imp 1974 57
imp 418 1975
imp 1976 57
imp 1977 57
all 1978
imp 1979 57
imp 1980 57
all 1981
imp 1982 57
imp 1983 57
all 1984
imp 1985 57
imp 1986 57
all 1987
imp 1988 57
imp 1989 57
all 1990
imp 1991 57
imp 1992 57
all 1993
imp 1994 57
s 579
* 1996 8
s 1997
= 429 1998
imp 1999 57
all 2000
imp 2001 57
* 0 1998
+ 2003 427
= 20 2004
imp 2005 57
all 2006
imp 2007 57
imp 2008 57
imp 2002 2009
imp 2010 57
s 326
= 119 2012
imp 2013 57
all 2014
imp 2015 57
+ 709 725
* 700 1813
* 690 1816
+ 2018 2019
+ 2017 2020
+ 2021 20
+ 693 717
* 690 1813
* 700 1816
+ 2024 2025
+ 2023 2026
+ 2027 67
= 2022 2028
+ 729 701
+ 1800 2030
+ 2031 0
+ 721 696
+ 1806 2033
+ 2034 8
= 2032 2035
imp 2036 57
imp 227 2037
imp 2038 57
imp 2039 57
imp 2029 2040
imp 2041 57
imp 2042 57
imp 196 2043
imp 2044 57
imp 2045 57
imp 194 2046
imp 2047 57
imp 2048 57
imp 184 2049
imp 2050 57
imp 2051 57
all 2052
imp 2053 57
imp 2054 57
all 2055
imp 2056 57
imp 2057 57
all 2058
imp 2059 57
imp 2060 57
all 2061
imp 2062 57
imp 2063 57
all 2064
imp 2065 57
imp 2066 57
all 2067
imp 2068 57
imp 2069 57
all 2070
imp 2071 57
imp 2072 57
all 2073
imp 2074 57
imp 171 2075
imp 155 2076
imp 2016 2077
all 2078
all 2079
all 2080
imp 2081 57
imp 2011 2082
imp 2083 57
imp 2084 57
imp 418 2085
imp 2086 57
imp 2087 57
all 2088
imp 2089 57
imp 2090 57
all 2091
imp 2092 57
imp 2093 57
all 2094
imp 2095 57
imp 2096 57
all 2097
imp 2098 57
imp 2099 57
all 2100
imp 2101 57
imp 2102 57
all 2103
imp 2104 57
imp 978 57
all 2106
imp 2107 57
imp 2108 57
all 2109
imp 2110 57
imp 2111 57
all 2112
imp 2113 57
imp 2114 57
all 2115
imp 2116 57
imp 941 57
all 2118
imp 2119 57
imp 2120 57
all 2121
imp 2122 57
imp 2123 57
all 2124
imp 2125 57
imp 2126 57
all 2127
* 185 326
+ 2129 905
+ 339 352
* 203 2131
+ 359 324
* 205 2133
+ 2132 2134
+ 2130 2135
+ 2136 20
* 185 331
+ 1336 2138
* 205 2131
* 203 2133
+ 2140 2141
+ 2139 2142
+ 2143 67
= 2137 2144
* 185 321
+ 2146 340
+ 1332 928
+ 2147 2148
+ 2149 0
* 185 323
+ 322 2151
+ 1317 914
+ 2152 2153
+ 2154 8
= 2150 2155
imp 2156 57
imp 227 2157
imp 2158 57
imp 2159 57
imp 2145 2160
imp 2161 57
imp 2162 57
imp 196 2163
imp 2164 57
imp 2165 57
all 2166
imp 2167 57
imp 2168 57
all 2169
imp 2170 57
imp 2171 57
all 2172
imp 2173 57
imp 2174 57
all 2175
imp 2176 57
* 172 205
+ 2178 2129
* 199 924
* 203 929
+ 2180 2181
+ 2179 2182
+ 2183 20
* 185 205
* 172 326
+ 2185 2186
* 203 924
* 199 929
+ 2188 2189
+ 2187 2190
+ 2191 67
= 2184 2192
* 172 331
+ 2194 2146
+ 2195 1318
+ 2196 0
* 172 321
+ 2138 2198
+ 2199 1321
+ 2200 8
= 2197 2201
imp 2202 57
imp 227 2203
imp 2204 57
imp 2205 57
imp 2193 2206
imp 2207 57
imp 2208 57
imp 196 2209
imp 2210 57
imp 2211 57
all 2212
imp 2213 57
imp 2214 57
all 2215
imp 2216 57
imp 2217 57
all 2218
imp 2219 57
imp 2220 57
all 2221
imp 2222 57
all 2223
* 323 203
+ 2225 229
+ 1320 928
* 197 2227
+ 1317 923
* 199 2229
+ 2228 2230
+ 2226 2231
+ 2232 20
* 323 205
+ 236 2234
* 199 2227
* 197 2229
+ 2236 2237
+ 2235 2238
+ 2239 67
= 2233 2240
* 323 326
+ 2242 914
+ 2243 207
+ 2244 0
* 323 331
+ 1332 2246
+ 2247 212
+ 2248 8
= 2245 2249
imp 2250 57
imp 227 2251
imp 2252 57
imp 2253 57
imp 2241 2254
imp 2255 57
imp 2256 57
imp 196 2257
imp 2258 57
imp 2259 57
all 2260
imp 2261 57
imp 2262 57
all 2263
imp 2264 57
imp 2265 57
all 2266
imp 2267 57
imp 2268 57
all 2269
imp 2270 57
all 2271
all 2272
all 1350
imp 2274 57
imp 2275 57
all 2276
imp 2277 57
imp 2278 57
all 2279
imp 2280 57
imp 2281 57
all 2282
imp 2283 57
all 2284
all 2285
all 2286
+ 204 328
* 202 2288
+ 210 333
* 209 2290
+ 2289 2291
+ 201 2292
+ 2293 20
* 209 2288
* 202 2290
+ 2295 2296
+ 219 2297
+ 2298 67
= 2294 2299
+ 228 349
+ 2301 233
+ 2302 0
+ 236 357
+ 2304 241
+ 2305 8
= 2303 2306
imp 2307 57
imp 227 2308
imp 2309 57
imp 2310 57
imp 2300 2311
imp 2312 57
imp 2313 57
imp 196 2314
imp 2315 57
imp 2316 57
all 2317
imp 2318 57
imp 2319 57
all 2320
imp 2321 57
imp 2322 57
all 2323
imp 2324 57
imp 2325 57
all 2326
imp 2327 57
all 2328
all 2329
all 2330
all 2331
* 442 329
* 202 334
+ 2333 2334
+ 467 2335
+ 2336 20
* 202 329
* 442 334
+ 2338 2339
+ 474 2340
+ 2341 67
= 2337 2342
+ 350 448
+ 2344 0
+ 358 452
+ 2346 8
= 2345 2347
imp 2348 57
imp 227 2349
imp 2350 57
imp 2351 57
imp 2343 2352
imp 2353 57
imp 2354 57
imp 196 2355
imp 2356 57
imp 2357 57
all 2358
imp 2359 57
imp 2360 57
all 2361
imp 2362 57
imp 2363 57
all 2364
imp 2365 57
imp 2366 57
all 2367
imp 2368 57
all 2369
all 2370
all 2371
all 2372
all 2373
+ 458 324
* 450 329
+ 2376 2339
+ 2375 2377
+ 2378 20
+ 444 340
* 450 334
+ 2333 2381
+ 2380 2382
+ 2383 67
= 2379 2384
+ 476 352
+ 350 2386
+ 2387 0
+ 469 360
+ 358 2389
+ 2390 8
= 2388 2391
imp 2392 57
imp 227 2393
imp 2394 57
imp 2395 57
imp 2385 2396
imp 2397 57
imp 2398 57
imp 196 2399
imp 2400 57
imp 2401 57
all 2402
imp 2403 57
imp 2404 57
all 2405
imp 2406 57
imp 2407 57
all 2408
imp 2409 57
imp 2410 57
all 2411
imp 2412 57
all 2413
all 2414
all 2415
all 2416
all 2417
all 2418
* 446 329
+ 2420 2381
+ 325 2421
+ 2422 20
* 446 334
+ 2376 2424
+ 341 2425
+ 2426 67
= 2423 2427
imp 2428 368
imp 2429 57
imp 2430 57
imp 196 2431
imp 2432 57
imp 2433 57
all 2434
imp 2435 57
imp 2436 57
all 2437
imp 2438 57
imp 2439 57
all 2440
imp 2441 57
imp 2442 57
all 2443
imp 2444 57
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
* 586 329
+ 2453 335
+ 325 2454
+ 2455 20
* 586 334
+ 342 2457
+ 341 2458
+ 2459 67
= 2456 2460
imp 2461 368
imp 2462 57
imp 2463 57
imp 196 2464
imp 2465 57
imp 2466 57
all 2467
imp 2468 57
imp 2469 57
all 2470
imp 2471 57
imp 2472 57
all 2473
imp 2474 57
imp 2475 57
all 2476
imp 2477 57
all 2478
all 2479
all 2480
all 2481
all 2482
all 2483
all 2484
all 2485
spec 394 323 1179
spec 2486 172 2487
spec 2452 185 2488
spec 2419 173 2489
spec 2374 174 2490
spec 2332 146 2491
spec 2287 67 2492
spec 2273 20 2493
spec 2224 8 2494
spec 2177 0 2495
s 1906
* 2497 8
s 2498
= 429 2499
imp 2500 57
all 2501
imp 2502 57
* 0 2499
+ 2504 427
= 20 2505
imp 2506 57
all 2507
imp 2508 57
imp 2509 57
imp 2503 2510
imp 2511 57
s 203
= 119 2513
imp 2514 57
all 2515
imp 2516 57
* 173 700
+ 2518 708
v n28
* 2520 2030
* 695 2033
+ 2521 2522
+ 2519 2523
+ 2524 20
* 174 700
+ 2526 691
* 695 2030
* 2520 2033
+ 2528 2529
+ 2527 2530
+ 2531 67
= 2525 2532
* 146 700
+ 2534 728
+ 2017 2535
+ 2536 0
* 139 700
+ 2538 720
+ 2023 2539
+ 2540 8
= 2537 2541
imp 2542 57
imp 227 2543
imp 2544 57
imp 2545 57
imp 2533 2546
imp 2547 57
imp 2548 57
imp 196 2549
imp 2550 57
imp 2551 57
imp 194 2552
imp 2553 57
imp 2554 57
imp 184 2555
imp 2556 57
imp 2557 57
all 2558
imp 2559 57
imp 2560 57
all 2561
imp 2562 57
imp 2563 57
all 2564
imp 2565 57
imp 2566 57
all 2567
imp 2568 57
imp 2569 57
all 2570
imp 2571 57
imp 2572 57
all 2573
imp 2574 57
imp 2575 57
all 2576
imp 2577 57
imp 2578 57
all 2579
imp 2580 57
imp 171 2581
imp 155 2582
imp 2517 2583
all 2584
all 2585
all 2586
imp 2587 57
imp 2512 2588
imp 2589 57
imp 2590 57
imp 418 2591
imp 2592 57
imp 2593 57
all 2594
imp 2595 57
imp 2596 57
all 2597
imp 2598 57
imp 2599 57
all 2600
imp 2601 57
imp 2602 57
all 2603
imp 2604 57
imp 2605 57
all 2606
imp 2607 57
imp 2608 57
all 2609
imp 2610 57
s 2012
* 2612 8
s 2613
= 429 2614
imp 2615 57
all 2616
imp 2617 57
* 0 2614
+ 2619 427
= 20 2620
imp 2621 57
all 2622
imp 2623 57
imp 2624 57
imp 2618 2625
imp 2626 57
s 199
= 119 2628
imp 2629 57
all 2630
imp 2631 57
* 173 695
+ 2633 2526
v n29
* 2635 722
* 2520 730
+ 2636 2637
+ 2634 2638
+ 2639 20
* 174 695
+ 2641 2518
* 2520 722
* 2635 730
+ 2643 2644
+ 2642 2645
+ 2646 67
= 2640 2647
* 146 695
+ 2649 2538
+ 694 2650
+ 2651 0
* 139 695
+ 2653 2534
+ 710 2654
+ 2655 8
= 2652 2656
imp 2657 57
imp 227 2658
imp 2659 57
imp 2660 57
imp 2648 2661
imp 2662 57
imp 2663 57
imp 196 2664
imp 2665 57
imp 2666 57
imp 194 2667
imp 2668 57
imp 2669 57
imp 184 2670
imp 2671 57
imp 2672 57
all 2673
imp 2674 57
imp 2675 57
all 2676
imp 2677 57
imp 2678 57
all 2679
imp 2680 57
imp 2681 57
all 2682
imp 2683 57
imp 2684 57
all 2685
imp 2686 57
imp 2687 57
all 2688
imp 2689 57
imp 2690 57
all 2691
imp 2692 57
imp 2693 57
all 2694
imp 2695 57
imp 171 2696
imp 155 2697
imp 2632 2698
all 2699
all 2700
all 2701
imp 2702 57
imp 2627 2703
imp 2704 57
imp 2705 57
imp 418 2706
imp 2707 57
imp 2708 57
all 2709
imp 2710 57
imp 2711 57
all 2712
imp 2713 57
imp 2714 57
all 2715
imp 2716 57
imp 2717 57
all 2718
imp 2719 57
imp 2720 57
all 2721
imp 2722 57
imp 2723 57
all 2724
imp 2725 57
s 958
* 2727 8
s 2728
= 429 2729
imp 2730 57
all 2731
imp 2732 57
* 0 2729
+ 2734 427
= 20 2735
imp 2736 57
all 2737
imp 2738 57
imp 2739 57
imp 2733 2740
imp 2741 57
s 197
= 119 2743
imp 2744 57
all 2745
imp 2746 57
* 173 2520
+ 2748 2641
v n30
* 2750 2535
* 2635 2539
+ 2751 2752
+ 2749 2753
+ 2754 20
* 174 2520
+ 2756 2633
* 2635 2535
* 2750 2539
+ 2758 2759
+ 2757 2760
+ 2761 67
= 2755 2762
* 146 2520
+ 2764 2653
+ 2519 2765
+ 2766 0
* 139 2520
+ 2768 2649
+ 2527 2769
+ 2770 8
= 2767 2771
imp 2772 57
imp 227 2773
imp 2774 57
imp 2775 57
imp 2763 2776
imp 2777 57
imp 2778 57
imp 196 2779
imp 2780 57
imp 2781 57
imp 194 2782
imp 2783 57
imp 2784 57
imp 184 2785
imp 2786 57
imp 2787 57
all 2788
imp 2789 57
imp 2790 57
all 2791
imp 2792 57
imp 2793 57
all 2794
imp 2795 57
imp 2796 57
all 2797
imp 2798 57
imp 2799 57
all 2800
imp 2801 57
imp 2802 57
all 2803
imp 2804 57
imp 2805 57
all 2806
imp 2807 57
imp 2808 57
all 2809
imp 2810 57
imp 171 2811
imp 155 2812
imp 2747 2813
all 2814
all 2815
all 2816
imp 2817 57
imp 2742 2818
imp 2819 57
imp 2820 57
imp 418 2821
imp 2822 57
imp 2823 57
all 2824
imp 2825 57
imp 2826 57
all 2827
imp 2828 57
imp 2829 57
all 2830
imp 2831 57
imp 2832 57
all 2833
imp 2834 57
imp 2835 57
all 2836
imp 2837 57
imp 2838 57
all 2839
imp 2840 57
s 2513
* 2842 8
s 2843
= 429 2844
imp 2845 57
all 2846
imp 2847 57
* 0 2844
+ 2849 427
= 20 2850
imp 2851 57
all 2852
imp 2853 57
imp 2854 57
imp 2848 2855
imp 2856 57
s 209
= 119 2858
imp 2859 57
all 2860
imp 2861 57
* 173 2635
+ 2863 2756
v n31
* 2865 2650
* 2750 2654
+ 2866 2867
+ 2864 2868
+ 2869 20
* 174 2635
+ 2871 2748
* 2750 2650
* 2865 2654
+ 2873 2874
+ 2872 2875
+ 2876 67
= 2870 2877
* 146 2635
+ 2879 2768
+ 2634 2880
+ 2881 0
* 139 2635
+ 2883 2764
+ 2642 2884
+ 2885 8
= 2882 2886
imp 2887 57
imp 227 2888
imp 2889 57
imp 2890 57
imp 2878 2891
imp 2892 57
imp 2893 57
imp 196 2894
imp 2895 57
imp 2896 57
imp 194 2897
imp 2898 57
imp 2899 57
imp 184 2900
imp 2901 57
imp 2902 57
all 2903
imp 2904 57
imp 2905 57
all 2906
imp 2907 57
imp 2908 57
all 2909
imp 2910 57
imp 2911 57
all 2912
imp 2913 57
imp 2914 57
all 2915
imp 2916 57
imp 2917 57
all 2918
imp 2919 57
imp 2920 57
all 2921
imp 2922 57
imp 2923 57
all 2924
imp 2925 57
imp 171 2926
imp 155 2927
imp 2862 2928
all 2929
all 2930
all 2931
imp 2932 57
imp 2857 2933
imp 2934 57
imp 2935 57
imp 418 2936
imp 2937 57
imp 2938 57
all 2939
imp 2940 57
imp 2941 57
all 2942
imp 2943 57
imp 2944 57
all 2945
imp 2946 57
imp 2947 57
all 2948
imp 2949 57
imp 2950 57
all 2951
imp 2952 57
imp 2953 57
all 2954
imp 2955 57
+ 172 146
* 2957 2957
+ 2958 172
+ 2959 424
* 2960 2960
+ 2961 2959
s 2962
+ 2963 0
= 2964 2729
imp 2965 57
all 2966
imp 2967 57
+ 2734 2962
= 20 2969
imp 2970 57
all 2971
imp 2972 57
imp 2973 57
imp 2968 2974
imp 2975 57
imp 2976 2818
imp 2977 57
imp 2978 57
imp 418 2979
imp 2980 57
imp 2981 57
all 2982
imp 2983 57
imp 2984 57
all 2985
imp 2986 57
imp 2987 57
all 2988
imp 2989 57
imp 2990 57
all 2991
imp 2992 57
imp 2993 57
all 2994
imp 2995 57
spec 2954 67 1179
+ 876 424
* 2998 2998
+ 2999 876
s 3000
+ 3001 0
= 3002 2614
imp 3003 57
all 3004
imp 3005 57
+ 2619 3000
= 20 3007
imp 3008 57
all 3009
imp 3010 57
imp 3011 57
imp 3006 3012
imp 3013 57
imp 3014 2703
imp 3015 57
imp 3016 57
imp 418 3017
imp 3018 57
imp 3019 57
all 3020
imp 3021 57
imp 3022 57
all 3023
imp 3024 57
imp 3025 57
all 3026
imp 3027 57
imp 3028 57
all 3029
imp 3030 57
spec 2994 20 1179
+ 146 67
* 3033 3033
+ 3034 146
+ 177 3035
* 3036 3036
+ 3037 177
s 3038
+ 3039 0
= 3040 2499
imp 3041 57
all 3042
imp 3043 57
+ 2504 3038
= 20 3045
imp 3046 57
all 3047
imp 3048 57
imp 3049 57
imp 3044 3050
imp 3051 57
imp 3052 2588
imp 3053 57
imp 3054 57
imp 418 3055
imp 3056 57
imp 3057 57
all 3058
imp 3059 57
imp 3060 57
all 3061
imp 3062 57
imp 3063 57
all 3064
imp 3065 57
spec 3029 8 1179
spec 3064 0 1179
+ 321 323
* 3069 3069
+ 3070 321
+ 172 185
* 3072 3072
+ 3073 172
+ 3071 3074
* 3075 3075
+ 3076 3071
s 3077
+ 3078 0
* 1906 8
s 3080
= 3079 3081
imp 3082 57
all 3083
imp 3084 57
* 0 3081
+ 3086 3077
= 20 3087
imp 3088 57
all 3089
imp 3090 57
imp 3091 57
imp 3085 3092
imp 3093 57
= 119 203
imp 3095 57
all 3096
imp 3097 57
imp 3098 2583
all 3099
all 3100
all 3101
imp 3102 57
imp 3094 3103
imp 3104 57
imp 3105 57
imp 418 3106
imp 3107 57
imp 3108 57
all 3109
imp 3110 57
imp 3111 57
all 3112
imp 3113 57
* 139 67
= 3115 1
+ 339 360
* 203 3117
+ 351 324
* 205 3119
+ 3118 3120
+ 2130 3121
+ 3122 67
* 205 3117
* 203 3119
+ 3124 3125
+ 2139 3126
+ 3127 139
= 3123 3128
* 20 0
= 3130 1
+ 1332 923
+ 2147 3132
+ 3133 0
+ 1320 914
+ 2152 3135
+ 3136 20
= 3134 3137
imp 3138 57
imp 3131 3139
imp 3140 57
imp 3141 57
imp 3129 3142
imp 3143 57
imp 3144 57
imp 3116 3145
imp 3146 57
imp 3147 3063
imp 3114 3148
+ 331 321
* 3150 3150
+ 3151 331
+ 3152 873
* 3153 3153
+ 3154 3152
s 3155
+ 3156 0
* 2012 8
s 3158
= 3157 3159
imp 3160 57
all 3161
imp 3162 57
* 0 3159
+ 3164 3155
= 20 3165
imp 3166 57
all 3167
imp 3168 57
imp 3169 57
imp 3163 3170
imp 3171 57
= 119 199
imp 3173 57
all 3174
imp 3175 57
imp 3176 2698
all 3177
all 3178
all 3179
imp 3180 57
imp 3172 3181
imp 3182 57
imp 3183 57
imp 418 3184
imp 3185 57
imp 3186 57
all 3187
imp 3188 57
imp 3189 57
all 3190
imp 3191 57
* 199 906
* 203 915
+ 3193 3194
+ 2179 3195
+ 3196 139
* 203 906
* 199 915
+ 3198 3199
+ 2187 3200
+ 3201 146
= 3197 3202
+ 2195 1333
+ 3204 0
+ 2199 1337
+ 3206 8
= 3205 3207
imp 3208 57
imp 227 3209
imp 3210 57
imp 3211 57
imp 3203 3212
imp 3213 57
imp 3214 57
imp 817 3215
imp 3216 57
imp 3217 3025
imp 3192 3218
all 3219
+ 326 331
* 3221 3221
+ 3222 326
+ 3223 3071
* 3224 3224
+ 3225 3223
s 3226
+ 3227 0
* 958 8
s 3229
= 3228 3230
imp 3231 57
all 3232
imp 3233 57
* 0 3230
+ 3235 3226
= 20 3236
imp 3237 57
all 3238
imp 3239 57
imp 3240 57
imp 3234 3241
imp 3242 57
= 119 197
imp 3244 57
all 3245
imp 3246 57
imp 3247 2813
all 3248
all 3249
all 3250
imp 3251 57
imp 3243 3252
imp 3253 57
imp 3254 57
imp 418 3255
imp 3256 57
imp 3257 57
all 3258
imp 3259 57
imp 3260 57
all 3261
imp 3262 57
* 174 20
= 3264 1
+ 2225 2178
* 197 2130
* 199 2139
+ 3267 3268
+ 3266 3269
+ 3270 20
* 172 203
+ 3272 2234
* 199 2130
* 197 2139
+ 3274 3275
+ 3273 3276
+ 3277 174
= 3271 3278
+ 2242 2194
* 185 203
+ 3281 237
+ 3280 3282
+ 3283 0
+ 2186 2246
+ 228 2185
+ 3285 3286
+ 3287 8
= 3284 3288
imp 3289 57
imp 227 3290
imp 3291 57
imp 3292 57
imp 3279 3293
imp 3294 57
imp 3295 57
imp 3265 3296
imp 3297 57
imp 3298 2987
imp 3263 3299
all 3300
all 3301
+ 205 326
* 3303 3303
+ 3304 205
+ 3305 3152
* 3306 3306
+ 3307 3305
s 3308
+ 3309 0
* 2513 8
s 3311
= 3310 3312
imp 3313 57
all 3314
imp 3315 57
* 0 3312
+ 3317 3308
= 20 3318
imp 3319 57
all 3320
imp 3321 57
imp 3322 57
imp 3316 3323
imp 3324 57
= 119 209
imp 3326 57
all 3327
imp 3328 57
imp 3329 2928
all 3330
all 3331
all 3332
imp 3333 57
imp 3325 3334
imp 3335 57
imp 3336 57
imp 418 3337
imp 3338 57
imp 3339 57
all 3340
imp 3341 57
imp 3342 57
all 3343
imp 3344 57
* 321 199
+ 3346 2225
* 209 2179
* 197 2187
+ 3348 3349
+ 3347 3350
+ 3351 20
* 323 199
* 321 203
+ 3353 3354
* 197 2179
* 209 2187
+ 3356 3357
+ 3355 3358
+ 3359 67
= 3352 3360
* 321 205
+ 3362 2242
* 172 199
+ 3364 3281
+ 3363 3365
+ 3366 0
* 321 326
+ 2234 3368
* 185 199
+ 3370 3272
+ 3369 3371
+ 3372 8
= 3367 3373
imp 3374 57
imp 227 3375
imp 3376 57
imp 3377 57
imp 3361 3378
imp 3379 57
imp 3380 57
imp 196 3381
imp 3382 57
imp 3383 2944
imp 3345 3384
all 3385
all 3386
all 3387
+ 203 205
* 3389 3389
+ 3390 203
+ 326 173
* 3392 3392
+ 3393 326
+ 3391 3394
* 3395 3395
+ 3396 3391
s 3397
+ 3398 0
* 2628 8
s 3400
= 3399 3401
imp 3402 57
all 3403
imp 3404 57
* 0 3401
+ 3406 3397
= 20 3407
imp 3408 57
all 3409
imp 3410 57
imp 3411 57
imp 3405 3412
imp 3413 57
= 119 202
imp 3415 57
all 3416
imp 3417 57
* 173 2750
+ 3419 2871
v n32
* 3421 2765
* 2865 2769
+ 3422 3423
+ 3420 3424
+ 3425 20
* 174 2750
+ 3427 2863
* 2865 2765
* 3421 2769
+ 3429 3430
+ 3428 3431
+ 3432 67
= 3426 3433
* 146 2750
+ 3435 2883
+ 2749 3436
+ 3437 0
* 139 2750
+ 3439 2879
+ 2757 3440
+ 3441 8
= 3438 3442
imp 3443 57
imp 227 3444
imp 3445 57
imp 3446 57
imp 3434 3447
imp 3448 57
imp 3449 57
imp 196 3450
imp 3451 57
imp 3452 57
imp 194 3453
imp 3454 57
imp 3455 57
imp 184 3456
imp 3457 57
imp 3458 57
all 3459
imp 3460 57
imp 3461 57
all 3462
imp 3463 57
imp 3464 57
all 3465
imp 3466 57
imp 3467 57
all 3468
imp 3469 57
imp 3470 57
all 3471
imp 3472 57
imp 3473 57
all 3474
imp 3475 57
imp 3476 57
all 3477
imp 3478 57
imp 3479 57
all 3480
imp 3481 57
imp 171 3482
imp 155 3483
imp 3418 3484
all 3485
all 3486
all 3487
imp 3488 57
imp 3414 3489
imp 3490 57
imp 3491 57
imp 418 3492
imp 3493 57
imp 3494 57
all 3495
imp 3496 57
imp 3497 57
all 3498
imp 3499 57
* 331 197
+ 3501 3346
+ 2225 206
* 202 3503
+ 210 2234
* 209 3505
+ 3504 3506
+ 3502 3507
+ 3508 20
* 321 197
* 331 199
+ 3510 3511
* 209 3503
* 202 3505
+ 3513 3514
+ 3512 3515
+ 3516 67
= 3509 3517
* 331 203
+ 3519 3362
* 323 197
+ 3521 232
+ 3520 3522
+ 3523 0
* 331 205
+ 3354 3525
+ 239 3353
+ 3526 3527
+ 3528 8
= 3524 3529
imp 3530 57
imp 227 3531
imp 3532 57
imp 3533 57
imp 3518 3534
imp 3535 57
imp 3536 57
imp 196 3537
imp 3538 57
s 2628
* 3540 8
s 3541
= 429 3542
imp 3543 57
all 3544
imp 3545 57
* 0 3542
+ 3547 427
= 20 3548
imp 3549 57
all 3550
imp 3551 57
imp 3552 57
imp 3546 3553
imp 3554 57
s 202
= 119 3556
imp 3557 57
all 3558
imp 3559 57
imp 3560 3484
all 3561
all 3562
all 3563
imp 3564 57
imp 3555 3565
imp 3566 57
imp 3567 57
imp 418 3568
imp 3569 57
imp 3570 57
all 3571
imp 3572 57
imp 3573 57
all 3574
imp 3575 57
imp 3539 3576
imp 3500 3577
all 3578
all 3579
all 3580
all 3581
+ 199 203
* 3583 3583
+ 3584 199
+ 3585 876
* 3586 3586
+ 3587 3585
s 3588
+ 3589 0
* 2743 8
s 3591
= 3590 3592
imp 3593 57
all 3594
imp 3595 57
* 0 3592
+ 3597 3588
= 20 3598
imp 3599 57
all 3600
imp 3601 57
imp 3602 57
imp 3596 3603
imp 3604 57
= 119 442
imp 3606 57
all 3607
imp 3608 57
* 173 2865
+ 3610 3427
v n33
* 3612 2880
* 3421 2884
+ 3613 3614
+ 3611 3615
+ 3616 20
* 174 2865
+ 3618 3419
* 3421 2880
* 3612 2884
+ 3620 3621
+ 3619 3622
+ 3623 67
= 3617 3624
* 146 2865
+ 3626 3439
+ 2864 3627
+ 3628 0
* 139 2865
+ 3630 3435
+ 2872 3631
+ 3632 8
= 3629 3633
imp 3634 57
imp 227 3635
imp 3636 57
imp 3637 57
imp 3625 3638
imp 3639 57
imp 3640 57
imp 196 3641
imp 3642 57
imp 3643 57
imp 194 3644
imp 3645 57
imp 3646 57
imp 184 3647
imp 3648 57
imp 3649 57
all 3650
imp 3651 57
imp 3652 57
all 3653
imp 3654 57
imp 3655 57
all 3656
imp 3657 57
imp 3658 57
all 3659
imp 3660 57
imp 3661 57
all 3662
imp 3663 57
imp 3664 57
all 3665
imp 3666 57
imp 3667 57
all 3668
imp 3669 57
imp 3670 57
all 3671
imp 3672 57
imp 171 3673
imp 155 3674
imp 3609 3675
all 3676
all 3677
all 3678
imp 3679 57
imp 3605 3680
imp 3681 57
imp 3682 57
imp 418 3683
imp 3684 57
imp 3685 57
all 3686
imp 3687 57
imp 3688 57
all 3689
imp 3690 57
* 326 209
+ 3692 3501
+ 3693 1202
+ 3694 20
* 331 209
* 326 197
+ 3696 3697
+ 3698 1207
+ 3699 67
= 3695 3700
* 326 199
+ 3702 3519
+ 3703 448
+ 3704 0
* 326 203
+ 3511 3706
+ 3707 452
+ 3708 8
= 3705 3709
imp 3710 57
imp 227 3711
imp 3712 57
imp 3713 57
imp 3701 3714
imp 3715 57
imp 3716 57
imp 196 3717
imp 3718 57
s 2743
* 3720 8
s 3721
= 429 3722
imp 3723 57
all 3724
imp 3725 57
* 0 3722
+ 3727 427
= 20 3728
imp 3729 57
all 3730
imp 3731 57
imp 3732 57
imp 3726 3733
imp 3734 57
s 442
= 119 3736
imp 3737 57
all 3738
imp 3739 57
imp 3740 3675
all 3741
all 3742
all 3743
imp 3744 57
imp 3735 3745
imp 3746 57
imp 3747 57
imp 418 3748
imp 3749 57
imp 3750 57
all 3751
imp 3752 57
imp 3753 57
all 3754
imp 3755 57
imp 3719 3756
imp 3691 3757
all 3758
all 3759
all 3760
all 3761
all 3762
+ 197 172
* 3764 3764
+ 3765 197
+ 3766 876
* 3767 3767
+ 3768 3766
s 3769
+ 3770 0
* 2858 8
s 3772
= 3771 3773
imp 3774 57
all 3775
imp 3776 57
* 0 3773
+ 3778 3769
= 20 3779
imp 3780 57
all 3781
imp 3782 57
imp 3783 57
imp 3777 3784
imp 3785 57
= 119 450
imp 3787 57
all 3788
imp 3789 57
* 173 3421
+ 3791 3618
v n34
* 3793 3436
* 3612 3440
+ 3794 3795
+ 3792 3796
+ 3797 20
* 174 3421
+ 3799 3610
* 3612 3436
* 3793 3440
+ 3801 3802
+ 3800 3803
+ 3804 67
= 3798 3805
* 146 3421
+ 3807 3630
+ 3420 3808
+ 3809 0
* 139 3421
+ 3811 3626
+ 3428 3812
+ 3813 8
= 3810 3814
imp 3815 57
imp 227 3816
imp 3817 57
imp 3818 57
imp 3806 3819
imp 3820 57
imp 3821 57
imp 196 3822
imp 3823 57
imp 3824 57
imp 194 3825
imp 3826 57
imp 3827 57
imp 184 3828
imp 3829 57
imp 3830 57
all 3831
imp 3832 57
imp 3833 57
all 3834
imp 3835 57
imp 3836 57
all 3837
imp 3838 57
imp 3839 57
all 3840
imp 3841 57
imp 3842 57
all 3843
imp 3844 57
imp 3845 57
all 3846
imp 3847 57
imp 3848 57
all 3849
imp 3850 57
imp 3851 57
all 3852
imp 3853 57
imp 171 3854
imp 155 3855
imp 3790 3856
all 3857
all 3858
all 3859
imp 3860 57
imp 3786 3861
imp 3862 57
imp 3863 57
imp 418 3864
imp 3865 57
imp 3866 57
all 3867
imp 3868 57
imp 3869 57
all 3870
imp 3871 57
* 205 202
+ 3873 473
+ 3874 1099
+ 3875 20
* 205 209
+ 444 3877
+ 3878 1104
+ 3879 67
= 3876 3880
* 205 197
+ 3882 200
+ 3883 587
+ 3884 0
* 205 199
+ 217 3886
+ 3887 589
+ 3888 8
= 3885 3889
imp 3890 57
imp 227 3891
imp 3892 57
imp 3893 57
imp 3881 3894
imp 3895 57
imp 3896 57
imp 196 3897
imp 3898 57
s 2858
* 3900 8
s 3901
= 429 3902
imp 3903 57
all 3904
imp 3905 57
* 0 3902
+ 3907 427
= 20 3908
imp 3909 57
all 3910
imp 3911 57
imp 3912 57
imp 3906 3913
imp 3914 57
s 450
= 119 3916
imp 3917 57
all 3918
imp 3919 57
imp 3920 3856
all 3921
all 3922
all 3923
imp 3924 57
imp 3915 3925
imp 3926 57
imp 3927 57
imp 418 3928
imp 3929 57
imp 3930 57
all 3931
imp 3932 57
imp 3933 57
all 3934
imp 3935 57
imp 3899 3936
imp 3872 3937
all 3938
all 3939
all 3940
all 3941
all 3942
all 3943
* 3556 8
s 3945
= 881 3946
imp 3947 57
all 3948
imp 3949 57
* 0 3946
+ 3951 879
= 20 3952
imp 3953 57
all 3954
imp 3955 57
imp 3956 57
imp 3950 3957
imp 3958 57
= 119 446
imp 3960 57
all 3961
imp 3962 57
* 173 3612
+ 3964 3799
v n35
* 3966 3627
* 3793 3631
+ 3967 3968
+ 3965 3969
+ 3970 20
* 174 3612
+ 3972 3791
* 3793 3627
* 3966 3631
+ 3974 3975
+ 3973 3976
+ 3977 67
= 3971 3978
* 146 3612
+ 3980 3811
+ 3611 3981
+ 3982 0
* 139 3612
+ 3984 3807
+ 3619 3985
+ 3986 8
= 3983 3987
imp 3988 57
imp 227 3989
imp 3990 57
imp 3991 57
imp 3979 3992
imp 3993 57
imp 3994 57
imp 196 3995
imp 3996 57
imp 3997 57
imp 194 3998
imp 3999 57
imp 4000 57
imp 184 4001
imp 4002 57
imp 4003 57
all 4004
imp 4005 57
imp 4006 57
all 4007
imp 4008 57
imp 4009 57
all 4010
imp 4011 57
imp 4012 57
all 4013
imp 4014 57
imp 4015 57
all 4016
imp 4017 57
imp 4018 57
all 4019
imp 4020 57
imp 4021 57
all 4022
imp 4023 57
imp 4024 57
all 4025
imp 4026 57
imp 171 4027
imp 155 4028
imp 3963 4029
all 4030
all 4031
all 4032
imp 4033 57
imp 3959 4034
imp 4035 57
imp 4036 57
imp 418 4037
imp 4038 57
imp 4039 57
all 4040
imp 4041 57
imp 4042 57
all 4043
imp 4044 57
s 3556
* 4046 8
s 4047
= 429 4048
imp 4049 57
all 4050
imp 4051 57
* 0 4048
+ 4053 427
= 20 4054
imp 4055 57
all 4056
imp 4057 57
imp 4058 57
imp 4052 4059
imp 4060 57
s 446
= 119 4062
imp 4063 57
all 4064
imp 4065 57
imp 4066 4029
all 4067
all 4068
all 4069
imp 4070 57
imp 4061 4071
imp 4072 57
imp 4073 57
imp 418 4074
imp 4075 57
imp 4076 57
all 4077
imp 4078 57
imp 4079 57
all 4080
imp 4081 57
imp 489 4082
imp 4045 4083
all 4084
all 4085
all 4086
all 4087
all 4088
all 4089
all 4090
* 173 3793
+ 4092 3972
v n36
* 4094 3808
* 3966 3812
+ 4095 4096
+ 4093 4097
+ 4098 20
* 174 3793
+ 4100 3964
* 3966 3808
* 4094 3812
+ 4102 4103
+ 4101 4104
+ 4105 67
= 4099 4106
* 146 3793
+ 4108 3984
+ 3792 4109
+ 4110 0
* 139 3793
+ 4112 3980
+ 3800 4113
+ 4114 8
= 4111 4115
imp 4116 57
imp 227 4117
imp 4118 57
imp 4119 57
imp 4107 4120
imp 4121 57
imp 4122 57
imp 196 4123
imp 4124 57
imp 4125 57
imp 194 4126
imp 4127 57
imp 4128 57
imp 184 4129
imp 4130 57
imp 4131 57
all 4132
imp 4133 57
imp 4134 57
all 4135
imp 4136 57
imp 4137 57
all 4138
imp 4139 57
imp 4140 57
all 4141
imp 4142 57
imp 4143 57
all 4144
imp 4145 57
imp 4146 57
all 4147
imp 4148 57
imp 4149 57
all 4150
imp 4151 57
imp 4152 57
all 4153
imp 4154 57
imp 171 4155
imp 155 4156
imp 689 4157
all 4158
all 4159
all 4160
imp 4161 57
imp 893 4162
imp 4163 57
imp 4164 57
imp 418 4165
imp 4166 57
imp 4167 57
all 4168
imp 4169 57
imp 4170 57
all 4171
imp 4172 57
imp 962 4157
all 4174
all 4175
all 4176
imp 4177 57
imp 957 4178
imp 4179 57
imp 4180 57
imp 418 4181
imp 4182 57
imp 4183 57
all 4184
imp 4185 57
imp 4186 57
all 4187
imp 4188 57
imp 621 4189
imp 4173 4190
all 4191
all 4192
all 4193
all 4194
all 4195
all 4196
all 4197
all 4198
* 173 3966
+ 4200 4100
v n37
+ 3980 697
* 4202 4203
+ 3984 702
* 4094 4205
+ 4204 4206
+ 4201 4207
+ 4208 20
* 174 3966
+ 4210 4092
* 4094 4203
* 4202 4205
+ 4212 4213
+ 4211 4214
+ 4215 67
= 4209 4216
+ 3964 718
* 146 3966
+ 4219 4112
+ 4218 4220
+ 4221 0
+ 3972 726
* 139 3966
+ 4224 4108
+ 4223 4225
+ 4226 8
= 4222 4227
imp 4228 57
imp 227 4229
imp 4230 57
imp 4231 57
imp 4217 4232
imp 4233 57
imp 4234 57
imp 196 4235
imp 4236 57
imp 4237 57
imp 194 4238
imp 4239 57
imp 4240 57
imp 184 4241
imp 4242 57
imp 4243 57
all 4244
imp 4245 57
imp 4246 57
all 4247
imp 4248 57
imp 4249 57
all 4250
imp 4251 57
imp 4252 57
all 4253
imp 4254 57
imp 4255 57
all 4256
imp 4257 57
imp 4258 57
all 4259
imp 4260 57
imp 4261 57
all 4262
imp 4263 57
imp 4264 57
all 4265
imp 4266 57
imp 171 4267
imp 155 4268
imp 689 4269
all 4270
all 4271
all 4272
imp 4273 57
imp 893 4274
imp 4275 57
imp 4276 57
imp 418 4277
imp 4278 57
imp 4279 57
all 4280
imp 4281 57
imp 4282 57
all 4283
imp 4284 57
+ 468 332
* 692 4286
+ 475 327
* 586 4288
+ 4287 4289
+ 1800 4290
+ 4291 20
* 586 4286
* 692 4288
+ 4293 4294
+ 1806 4295
+ 4296 67
= 4292 4297
+ 443 356
+ 4299 1813
+ 4300 0
+ 457 348
+ 4302 1816
+ 4303 8
= 4301 4304
imp 4305 57
imp 227 4306
imp 4307 57
imp 4308 57
imp 4298 4309
imp 4310 57
imp 4311 57
imp 196 4312
imp 4313 57
imp 962 4269
all 4315
all 4316
all 4317
imp 4318 57
imp 957 4319
imp 4320 57
imp 4321 57
imp 418 4322
imp 4323 57
imp 4324 57
all 4325
imp 4326 57
imp 4327 57
all 4328
imp 4329 57
imp 4314 4330
imp 4285 4331
all 4332
all 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
* 173 4094
+ 4342 4210
v n38
* 4344 698
* 4202 703
+ 4345 4346
+ 4343 4347
+ 4348 20
* 174 4094
+ 4350 4200
* 4202 698
* 4344 703
+ 4352 4353
+ 4351 4354
+ 4355 67
= 4349 4356
* 146 4094
+ 4358 4224
+ 719 4359
+ 4360 0
* 139 4094
+ 4362 4219
+ 727 4363
+ 4364 8
= 4361 4365
imp 4366 57
imp 227 4367
imp 4368 57
imp 4369 57
imp 4357 4370
imp 4371 57
imp 4372 57
imp 196 4373
imp 4374 57
imp 4375 57
imp 194 4376
imp 4377 57
imp 4378 57
imp 184 4379
imp 4380 57
imp 4381 57
all 4382
imp 4383 57
imp 4384 57
all 4385
imp 4386 57
imp 4387 57
all 4388
imp 4389 57
imp 4390 57
all 4391
imp 4392 57
imp 4393 57
all 4394
imp 4395 57
imp 4396 57
all 4397
imp 4398 57
imp 4399 57
all 4400
imp 4401 57
imp 4402 57
all 4403
imp 4404 57
imp 171 4405
imp 155 4406
imp 689 4407
all 4408
all 4409
all 4410
imp 4411 57
imp 893 4412
imp 4413 57
imp 4414 57
imp 418 4415
imp 4416 57
imp 4417 57
all 4418
imp 4419 57
imp 4420 57
all 4421
imp 4422 57
* 690 907
* 692 909
+ 4424 4425
+ 719 4426
+ 4427 20
* 692 907
* 690 909
+ 4429 4430
+ 727 4431
+ 4432 67
= 4428 4433
+ 922 698
+ 4435 0
+ 927 703
+ 4437 8
= 4436 4438
imp 4439 57
imp 227 4440
imp 4441 57
imp 4442 57
imp 4434 4443
imp 4444 57
imp 4445 57
imp 196 4446
imp 4447 57
imp 962 4407
all 4449
all 4450
all 4451
imp 4452 57
imp 957 4453
imp 4454 57
imp 4455 57
imp 418 4456
imp 4457 57
imp 4458 57
all 4459
imp 4460 57
imp 4461 57
all 4462
imp 4463 57
imp 4448 4464
imp 4423 4465
all 4466
all 4467
all 4468
all 4469
all 4470
all 4471
all 4472
all 4473
all 4474
all 4475
* 173 4202
+ 4477 693
v n39
* 4479 698
+ 4480 4353
+ 4478 4481
+ 4482 20
* 174 4202
+ 4484 709
* 4479 703
+ 4345 4486
+ 4485 4487
+ 4488 67
= 4483 4489
* 146 4202
+ 4491 721
+ 719 4492
+ 4493 0
* 139 4202
+ 4495 729
+ 727 4496
+ 4497 8
= 4494 4498
imp 4499 57
imp 227 4500
imp 4501 57
imp 4502 57
imp 4490 4503
imp 4504 57
imp 4505 57
imp 196 4506
imp 4507 57
imp 4508 57
imp 194 4509
imp 4510 57
imp 4511 57
imp 184 4512
imp 4513 57
imp 4514 57
all 4515
imp 4516 57
imp 4517 57
all 4518
imp 4519 57
imp 4520 57
all 4521
imp 4522 57
imp 4523 57
all 4524
imp 4525 57
imp 4526 57
all 4527
imp 4528 57
imp 4529 57
all 4530
imp 4531 57
imp 4532 57
all 4533
imp 4534 57
imp 4535 57
all 4536
imp 4537 57
imp 171 4538
imp 155 4539
imp 689 4540
all 4541
all 4542
all 4543
imp 4544 57
imp 893 4545
imp 4546 57
imp 4547 57
imp 418 4548
imp 4549 57
imp 4550 57
all 4551
imp 4552 57
imp 4553 57
all 4554
imp 4555 57
+ 709 339
* 700 907
+ 4558 4430
+ 4557 4559
+ 4560 20
+ 693 322
* 700 909
+ 4424 4563
+ 4562 4564
+ 4565 67
= 4561 4566
+ 729 359
+ 922 4568
+ 4569 0
+ 721 351
+ 927 4571
+ 4572 8
= 4570 4573
imp 4574 57
imp 227 4575
imp 4576 57
imp 4577 57
imp 4567 4578
imp 4579 57
imp 4580 57
imp 196 4581
imp 4582 57
imp 962 4540
all 4584
all 4585
all 4586
imp 4587 57
imp 957 4588
imp 4589 57
imp 4590 57
imp 418 4591
imp 4592 57
imp 4593 57
all 4594
imp 4595 57
imp 4596 57
all 4597
imp 4598 57
imp 4583 4599
imp 4556 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
all 4607
all 4608
all 4609
all 4610
all 4611
v n40
* 4613 698
+ 4614 4486
+ 694 4615
+ 4616 20
* 4613 703
+ 4480 4618
+ 710 4619
+ 4620 67
= 4617 4621
imp 4622 737
imp 4623 57
imp 4624 57
imp 196 4625
imp 4626 57
imp 4627 57
imp 194 4628
imp 4629 57
imp 4630 57
imp 184 4631
imp 4632 57
imp 4633 57
all 4634
imp 4635 57
imp 4636 57
all 4637
imp 4638 57
imp 4639 57
all 4640
imp 4641 57
imp 4642 57
all 4643
imp 4644 57
imp 4645 57
all 4646
imp 4647 57
imp 4648 57
all 4649
imp 4650 57
imp 4651 57
all 4652
imp 4653 57
imp 4654 57
all 4655
imp 4656 57
imp 171 4657
imp 155 4658
imp 689 4659
all 4660
all 4661
all 4662
imp 4663 57
imp 893 4664
imp 4665 57
imp 4666 57
imp 418 4667
imp 4668 57
imp 4669 57
all 4670
imp 4671 57
imp 4672 57
all 4673
imp 4674 57
* 695 907
+ 4676 4563
+ 906 4677
+ 4678 20
* 695 909
+ 4558 4680
+ 915 4681
+ 4682 67
= 4679 4683
imp 4684 936
imp 4685 57
imp 4686 57
imp 196 4687
imp 4688 57
imp 962 4659
all 4690
all 4691
all 4692
imp 4693 57
imp 957 4694
imp 4695 57
imp 4696 57
imp 418 4697
imp 4698 57
imp 4699 57
all 4700
imp 4701 57
imp 4702 57
all 4703
imp 4704 57
imp 4689 4705
imp 4675 4706
all 4707
all 4708
all 4709
all 4710
all 4711
all 4712
all 4713
all 4714
all 4715
all 4716
all 4717
all 4718
v n41
* 4720 698
+ 4721 704
+ 694 4722
+ 4723 20
* 4720 703
+ 711 4725
+ 710 4726
+ 4727 67
= 4724 4728
imp 4729 737
imp 4730 57
imp 4731 57
imp 196 4732
imp 4733 57
imp 4734 57
imp 194 4735
imp 4736 57
imp 4737 57
imp 184 4738
imp 4739 57
imp 4740 57
all 4741
imp 4742 57
imp 4743 57
all 4744
imp 4745 57
imp 4746 57
all 4747
imp 4748 57
imp 4749 57
all 4750
imp 4751 57
imp 4752 57
all 4753
imp 4754 57
imp 4755 57
all 4756
imp 4757 57
imp 4758 57
all 4759
imp 4760 57
imp 4761 57
all 4762
imp 4763 57
imp 171 4764
imp 155 4765
imp 689 4766
all 4767
all 4768
all 4769
imp 4770 57
imp 893 4771
imp 4772 57
imp 4773 57
imp 418 4774
imp 4775 57
imp 4776 57
all 4777
imp 4778 57
imp 4779 57
all 4780
imp 4781 57
* 2520 907
+ 4783 910
+ 906 4784
+ 4785 20
* 2520 909
+ 916 4787
+ 915 4788
+ 4789 67
= 4786 4790
imp 4791 936
imp 4792 57
imp 4793 57
imp 196 4794
imp 4795 57
imp 962 4766
all 4797
all 4798
all 4799
imp 4800 57
imp 957 4801
imp 4802 57
imp 4803 57
imp 418 4804
imp 4805 57
imp 4806 57
all 4807
imp 4808 57
imp 4809 57
all 4810
imp 4811 57
imp 4796 4812
imp 4782 4813
all 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
all 4826
mp 1001 1179 1179
spec 994 205 4828
spec 4827 326 4829
spec 4719 331 4830
spec 4612 321 4831
spec 4476 323 4832
spec 4341 172 4833
spec 4199 185 4834
spec 4091 173 4835
spec 3944 174 4836
spec 3763 146 4837
spec 3582 139 4838
spec 3388 67 4839
spec 3302 20 4840
spec 3220 8 4841
spec 3149 0 4842
mp 904 4843 1179
mp 941 4844 1179
mp 978 3068 4845
intro 4846
mp 3066 3067 4847
intro 4848
mp 3031 3032 4849
intro 4850
mp 2996 2997 4851
intro 4852
mp 2956 1179 4853
intro 4854
gen 4855
mp 2119 1179 4856
intro 4857
dne 4858
mp 2841 1179 4859
intro 4860
gen 4861
mp 2122 1179 4862
intro 4863
dne 4864
mp 2726 1179 4865
intro 4866
gen 4867
mp 2125 1179 4868
intro 4869
dne 4870
mp 2611 1179 4871
intro 4872
gen 4873
mp 2128 2496 4874
intro 4875
dne 4876
mp 2117 1179 4877
intro 4878
gen 4879
mp 1039 1179 4880
intro 4881
dne 4882
mp 2105 1179 4883
intro 4884
gen 4885
mp 1042 1179 4886
intro 4887
dne 4888
mp 1995 1179 4889
intro 4890
gen 4891
mp 1045 1179 4892
intro 4893
dne 4894
mp 1888 1179 4895
intro 4896
gen 4897
mp 1048 1179 4898
intro 4899
dne 4900
intro 4901
gen 4902
mp 1063 1778 4903
gen 4904
gen 4905
gen 4906
gen 4907
gen 4908
gen 4909
intro 4910
intro 4911
mp 998 1179 1179
intro 4913
intro 4914
mp 1000 1179 4915
intro 4916
dne 4917
mp 995 1179 1179
intro 4919
intro 4920
mp 997 4918 4921
intro 4922
dne 4923
intro 4924
mp 1002 4912 4925
intro 4926
* 67 173
* 20 174
+ 4928 4929
* 321 4930
* 20 173
* 67 174
+ 4932 4933
* 323 4934
+ 4931 4935
+ 329 4936
+ 4937 0
* 323 4930
* 321 4934
+ 4939 4940
+ 334 4941
+ 4942 8
= 4938 4943
imp 4944 57
imp 227 4945
imp 4946 57
imp 4947 57
all 4948
imp 4949 57
imp 4950 57
all 4951
+ 324 327
+ 328 4928
* 331 4954
* 67 185
* 139 173
+ 4956 4957
* 321 4958
+ 4955 4959
+ 4953 4960
+ 4961 0
= 4962 21
imp 4963 57
imp 227 4964
imp 4965 57
imp 4966 57
all 4967
imp 4968 57
imp 4969 57
all 4970
imp 4971 57
* 8 146
* 0 139
+ 4973 4974
* 185 4975
* 0 146
* 8 139
+ 4977 4978
* 172 4979
+ 4976 4980
+ 4934 4981
* 172 4975
* 185 4979
+ 4983 4984
+ 4930 4985
spec 319 4986 1179
spec 4972 4982 4987
+ 2138 322
* 205 4953
+ 360 356
* 326 4991
+ 4990 4992
+ 4989 4993
+ 4994 20
+ 905 2146
* 326 4953
* 205 4991
+ 4997 4998
+ 4996 4999
+ 5000 67
= 4995 5001
+ 2151 348
+ 914 351
+ 5003 5004
+ 5005 0
* 185 172
+ 340 5007
+ 923 339
+ 5008 5009
+ 5010 8
= 5006 5011
imp 5012 57
imp 227 5013
imp 5014 57
imp 5015 57
imp 5002 5016
imp 5017 57
imp 5018 57
imp 196 5019
imp 5020 57
imp 5021 57
all 5022
imp 5023 57
imp 5024 57
all 5025
imp 5026 57
imp 5027 57
all 5028
imp 5029 57
imp 5030 57
all 5031
imp 5032 57
+ 2186 2138
* 203 325
* 205 341
+ 5035 5036
+ 5034 5037
+ 5038 20
+ 2129 2194
* 205 325
* 203 341
+ 5041 5042
+ 5040 5043
+ 5044 67
= 5039 5045
+ 2198 2151
+ 1336 914
+ 5047 5048
+ 5049 0
* 172 323
+ 2146 5051
+ 1332 905
+ 5052 5053
+ 5054 8
= 5050 5055
imp 5056 57
imp 227 5057
imp 5058 57
imp 5059 57
imp 5046 5060
imp 5061 57
imp 5062 57
imp 196 5063
imp 5064 57
imp 5065 57
all 5066
imp 5067 57
imp 5068 57
all 5069
imp 5070 57
imp 5071 57
all 5072
imp 5073 57
imp 5074 57
all 5075
imp 5076 57
all 368
imp 5078 57
imp 5079 57
all 5080
= 5006 21
imp 5082 57
imp 227 5083
imp 5084 57
imp 5085 57
all 5086
imp 5087 57
imp 5088 57
all 5089
imp 5090 57
* 146 174
+ 4957 5092
+ 819 4956
+ 5093 5094
* 146 173
* 139 174
+ 5096 5097
* 20 185
+ 827 5099
+ 5098 5100
spec 319 5101 1179
spec 5091 5095 5102
+ 2234 2186
* 199 4989
* 203 4996
+ 5105 5106
+ 5104 5107
+ 5108 20
+ 2178 2242
* 203 4989
* 199 4996
+ 5111 5112
+ 5110 5113
+ 5114 67
= 5109 5115
+ 2246 2198
+ 2185 1336
+ 5117 5118
+ 5119 0
* 323 321
+ 2194 5121
+ 237 2129
+ 5122 5123
+ 5124 8
= 5120 5125
imp 5126 57
imp 227 5127
imp 5128 57
imp 5129 57
imp 5116 5130
imp 5131 57
imp 5132 57
imp 196 5133
imp 5134 57
imp 5135 57
all 5136
imp 5137 57
imp 5138 57
all 5139
imp 5140 57
imp 5141 57
all 5142
imp 5143 57
imp 5144 57
all 5145
imp 5146 57
+ 3354 2234
* 197 5034
* 199 5040
+ 5149 5150
+ 5148 5151
+ 5152 20
+ 2225 3362
* 199 5034
* 197 5040
+ 5155 5156
+ 5154 5157
+ 5158 67
= 5153 5159
+ 3368 2246
+ 3272 2185
+ 5161 5162
+ 5163 0
* 321 331
+ 2242 5165
+ 3281 2178
+ 5166 5167
+ 5168 8
= 5164 5169
imp 5170 57
imp 227 5171
imp 5172 57
imp 5173 57
imp 5160 5174
imp 5175 57
imp 5176 57
imp 196 5177
imp 5178 57
imp 5179 57
all 5180
imp 5181 57
imp 5182 57
all 5183
imp 5184 57
imp 5185 57
all 5186
imp 5187 57
imp 5188 57
all 5189
imp 5190 57
imp 347 57
imp 196 5192
imp 5193 57
+ 5114 174
= 5109 5195
imp 5196 5130
imp 5197 57
imp 5198 57
imp 3265 5199
imp 5200 57
imp 5201 57
all 5202
imp 5203 57
imp 5204 57
all 5205
imp 5206 57
imp 5207 57
all 5208
imp 5209 57
spec 5189 67 1179
+ 5038 139
+ 5044 146
= 5212 5213
imp 5214 5060
imp 5215 57
imp 5216 57
imp 817 5217
imp 5218 57
imp 5219 57
all 5220
imp 5221 57
imp 5222 57
all 5223
imp 5224 57
spec 5208 20 1179
+ 4994 67
+ 5000 139
= 5227 5228
+ 5010 20
= 5006 5230
imp 5231 57
imp 3131 5232
imp 5233 57
imp 5234 57
imp 5229 5235
imp 5236 57
imp 5237 57
imp 3116 5238
imp 5239 57
imp 5240 57
all 5241
imp 5242 57
spec 5223 8 1179
spec 5241 0 1179
mp 196 1179 1179
mp 347 1179 1179
mp 227 1179 1179
mp 364 5248 1179
intro 5249
mp 367 5247 5250
intro 5251
mp 370 5246 5252
intro 5253
mp 373 5245 5254
intro 5255
mp 5243 5244 5256
intro 5257
mp 5225 5226 5258
intro 5259
mp 5210 5211 5260
intro 5261
intro 5262
mp 364 1179 1179
intro 5264
intro 5265
mp 366 1179 5266
intro 5267
dne 5268
mp 364 5263 5269
intro 5270
intro 5248
intro 5272
mp 366 1179 5273
intro 5274
dne 5275
mp 227 5271 5276
intro 5277
mp 367 5278 1179
intro 5279
intro 5247
intro 5281
mp 5193 1179 5282
intro 5283
dne 5284
mp 347 5280 5285
intro 5286
intro 5246
intro 5288
mp 5193 1179 5289
intro 5290
dne 5291
mp 196 5287 5292
intro 5293
mp 5194 5294 1179
mp 5191 1179 5295
intro 5296
gen 5297
mp 5078 1179 5298
intro 5299
dne 5300
mp 5147 1179 5301
intro 5302
gen 5303
mp 5081 5103 5304
intro 5305
dne 5306
mp 5077 1179 5307
intro 5308
gen 5309
mp 4949 1179 5310
intro 5311
dne 5312
mp 5033 1179 5313
intro 5314
gen 5315
mp 4952 4988 5316
intro 5317
dne 5318
gen 5319
gen 5320
gen 5321
gen 5322
gen 5323
gen 5324
gen 5325
gen 5326
gen 5327
gen 5328
mp 395 4927 5329
intro 5330
imp 114 57
+ 139 0
+ 67 8
= 5333 5334
imp 5335 57
imp 227 5336
imp 5337 57
imp 5338 57
all 5339
imp 5340 57
imp 5341 57
all 5342
imp 5343 57
+ 20 1
= 68 5345
imp 5346 57
imp 50 5347
imp 5348 57
imp 5349 57
all 5350
imp 5351 57
spec 5342 1 1179
+ 8 1
= 28 5354
imp 5355 57
imp 50 5356
imp 5357 57
spec 5350 0 1179
spec 50 0 1179
mp 50 1179 5360
= 5334 0
= 0 5345
spec 3 8 1179
refl 5354
law 5365
subst 5363 5354 8 5364 5366
subst 5362 8 5354 5367 1179
mp 5355 5361 5368
intro 5369
mp 5358 5359 5370
intro 5371
mp 5352 5353 5372
intro 5373
mp 5344 1179 5374
mp 57 1179 5375
intro 5376
gen 5377
mp 75 1179 5378
intro 5379
dne 5380
intro 5381
spec 116 0 1179
spec 115 8 5383
mp 5332 5384 1179
mp 76 5382 5385
intro 5386
spec 5342 0 1179
= 5345 11
imp 5389 57
imp 47 5390
imp 5391 57
spec 313 1 1179
spec 47 0 1179
mp 47 1179 5394
+ 67 1
= 5396 0
= 0 21
refl 11
law 5399
subst 5398 11 20 1179 5400
spec 3 20 1179
subst 5397 20 11 5401 5402
mp 5389 5395 5403
intro 5404
mp 5392 5393 5405
intro 5406
mp 315 5388 5407
intro 5408
mp 5344 1179 5409
mp 57 1179 5410
intro 5411
gen 5412
mp 113 1179 5413
intro 5414
dne 5415
intro 5416
mp 5332 5387 5417
intro 5418
dne 5419
gen 5420
gen 5421
mp 320 5331 5422
intro 5423
= 87 121
imp 5425 57
all 5426
imp 5427 57
+ 126 20
= 20 5429
imp 5430 57
all 5431
imp 5432 57
imp 5433 57
imp 5428 5434
imp 5435 57
imp 5436 1386
imp 5437 57
imp 5438 57
imp 5436 5439
imp 5440 57
imp 5441 57
all 5442
imp 5443 57
spec 299 0 1179
= 10 121
imp 5446 57
all 5447
imp 5448 57
+ 126 8
= 8 5450
imp 5451 57
all 5452
imp 5453 57
imp 5454 57
imp 5449 5455
imp 5456 57
= 139 148
imp 5458 57
all 5459
imp 5460 57
imp 5461 57
imp 145 5462
imp 5463 57
= 139 164
imp 5465 57
all 5466
imp 5467 57
imp 5468 57
imp 162 5469
imp 5470 57
+ 230 2231
+ 5472 20
+ 238 2238
+ 5474 67
= 5473 5475
+ 5048 207
+ 5477 0
+ 5053 212
+ 5479 8
= 5478 5480
imp 5481 57
imp 227 5482
imp 5483 57
imp 5484 57
imp 5476 5485
imp 5486 57
imp 5487 57
imp 196 5488
imp 5489 57
imp 5490 57
imp 194 5491
imp 5492 57
imp 5493 57
imp 184 5494
imp 5495 57
imp 5496 57
all 5497
imp 5498 57
imp 5499 57
all 5500
imp 5501 57
imp 5502 57
all 5503
imp 5504 57
imp 5505 57
all 5506
imp 5507 57
imp 5508 57
all 5509
imp 5510 57
imp 5511 57
all 5512
imp 5513 57
imp 5514 57
all 5515
imp 5516 57
imp 5517 57
all 5518
imp 5519 57
imp 5471 5520
imp 5464 5521
imp 138 5522
all 5523
all 5524
all 5525
imp 5526 57
imp 5457 5527
imp 5528 57
imp 5529 57
imp 5457 5530
imp 5531 57
spec 5442 0 1179
= 87 8
imp 5534 57
all 5535
imp 5536 57
s 53
= 9 0
+ 52 0
= 0 121
= 121 0
+ 0 52
spec 18 0 1179
spec 17 52 5544
+ 8 52
= 0 5546
= 5546 0
s 2
s 5354
= 5550 103
add0 0
law 5552
refl 5549
law 5554
subst 5551 2 0 5553 5555
addS 0 1
law 5557
subst 5548 5549 103 5556 5558
refl 5543
law 5560
subst 5547 5543 103 5559 5561
= 121 103
spec 54 0 1179
refl 5538
law 5565
subst 5563 53 0 5564 5566
subst 5542 103 5543 5562 5567
subst 5542 5543 5540 5545 5568
subst 5541 5538 5540 5569 5566
subst 5539 5543 5540 5545 5562
subst 5539 5540 5538 5570 5571
spec 60 103 1179
subst 5537 103 5538 5572 5573
mp 5449 1179 5574
* 1 5538
+ 5576 0
= 0 5577
spec 5452 1 1179
* 1 121
+ 5580 8
= 0 5581
= 5581 0
spec 6 0 1179
= 5581 16
= 5580 0
* 1 5540
spec 50 5540 1179
= 5580 49
refl 5576
law 5590
subst 5589 5538 5540 5569 5591
subst 5586 5587 1 5588 5592
refl 5577
law 5594
subst 5585 5576 1 5593 5595
subst 5583 5 0 5584 5596
subst 5582 5577 0 5597 5595
mp 5578 5579 5598
intro 5599
mp 5454 5575 5600
intro 5601
mp 5457 1179 5602
= 119 67
imp 5604 57
all 5605
imp 5606 57
spec 99 20 1179
= 5 67
imp 5609 57
all 5610
imp 5611 57
s 139
+ 5613 0
= 5614 1
imp 5615 57
all 5616
imp 5617 57
= 5614 8
imp 5619 57
all 5620
imp 5621 57
imp 65 5622
imp 5618 5623
s 146
+ 5625 0
= 5626 20
imp 5627 57
all 5628
imp 5629 57
= 5626 8
imp 5631 57
all 5632
imp 5633 57
imp 76 5634
imp 5630 5635
all 5636
spec 84 86 1179
spec 5637 1 5638
spec 5624 20 5639
mp 138 5640 1179
spec 65 20 1179
mp 5612 5641 5642
mp 5607 5608 5643
intro 5644
dne 5645
intro 5646
intro 5647
intro 5648
gen 5649
gen 5650
gen 5651
mp 5526 5603 5652
intro 5653
mp 5529 5603 5654
intro 5655
mp 5532 5533 5656
intro 5657
mp 5444 5445 5658
intro 5659
gen 5660
gen 5661
gen 5662
gen 5663
gen 5664
gen 5665
gen 5666
mp 308 5424 5667
intro 5668
imp 5537 57
= 11 86
imp 5671 57
all 5672
imp 5673 57
imp 5670 5674
all 5675
imp 116 5676
all 5677
imp 65 57
= 11 1
imp 5680 57
all 5681
imp 5682 57
imp 5679 5683
all 5684
ind 116
spec 65 0 1179
mp 65 1179 5687
intro 5688
dne 5689
intro 5690
gen 5691
mp 5685 5686 5692
spec 108 0 1179
mp 102 5694 1179
= 28 118
imp 5696 57
all 5697
imp 5698 57
= 11 5613
imp 5700 57
all 5701
imp 5702 57
= 0 20
refl 8
law 5705
subst 5704 8 103 1179 5706
= 11 67
imp 5708 57
all 5709
imp 5710 57
spec 93 0 1179
spec 92 20 5712
imp 80 57
= 5333 8
imp 5715 57
all 5716
imp 5717 57
imp 5718 57
= 11 139
imp 5720 57
all 5721
imp 5722 57
imp 5719 5723
spec 5724 0 1179
= 119 20
imp 5726 57
all 5727
imp 5728 57
= 5614 9
imp 5730 57
all 5731
imp 5732 57
imp 5718 5733
spec 93 20 1179
spec 5734 0 5735
mp 80 5736 1179
subst 5622 103 8 5707 5737
mp 5729 1179 5738
intro 5739
mp 5714 5725 5740
mp 5711 5713 5741
subst 5703 103 8 5707 5742
mp 5699 1179 5743
intro 5744
gen 5745
mp 106 5695 5746
intro 5747
dne 5748
mp 5674 1179 5749
intro 5750
= 11 118
imp 5752 57
all 5753
imp 5754 57
= 0 8
refl 0
law 5757
subst 5756 0 1 1179 5758
spec 65 9 1179
subst 5755 1 0 5759 5760
mp 5674 1179 5761
intro 5762
mp 102 5751 5763
intro 5764
dne 5765
intro 5766
gen 5767
intro 5768
gen 5769
mp 5678 5693 5770
mp 117 5669 5771
intro 5772
= 103 1
imp 5774 57
= 9 103
imp 5776 57
all 5777
imp 5778 57
imp 5775 5779
imp 108 5780
all 5781
= 1 1
imp 5783 57
= 1 103
imp 5785 57
all 5786
imp 5787 57
imp 5784 5788
ind 108
refl 1
law 5791
mp 5783 1179 5792
intro 5793
dne 5794
intro 5795
mp 5789 5790 5796
= 103 103
spec 5777 0 1179
refl 103
law 5800
mp 5798 5799 5801
intro 5802
intro 5803
intro 5804
gen 5805
mp 5782 5797 5806
mp 109 5773 5807
intro 5808
nz 0
law 5810
+ 8 103
= 5812 5354
+ 0 9
= 5814 2
= 9 1
imp 5815 5816
+ 0 86
= 5818 16
= 86 8
imp 5819 5820
all 5821
spec 44 103 1179
spec 5822 1 5823
spec 5817 8 5824
+ 20 9
= 5826 0
+ 86 8
= 5828 0
add0 8
law 5830
subst 5363 5354 8 5831 5366
subst 5829 8 5354 5832 1179
+ 52 16
= 0 5828
+ 52 8
+ 5836 0
+ 52 20
+ 5838 8
= 5839 0
+ 52 11
+ 52 21
= 5842 5540
= 28 40
spec 18 8 1179
spec 5844 0 5845
refl 5841
law 5847
subst 5843 11 16 5846 5848
+ 5838 0
+ 52 28
= 5850 5851
= 5837 5841
all 5853
spec 26 52 1179
spec 5854 8 5855
spec 5852 0 5856
subst 5840 5841 5834 5849 5857
= 5828 16
= 86 0
spec 5844 52 5845
+ 20 52
= 0 5862
= 5862 0
s 5345
= 5865 103
refl 5550
law 5867
subst 5866 5354 8 5831 5868
addS 8 1
law 5870
subst 5864 5550 9 5869 5871
refl 5546
law 5873
subst 5863 5546 9 5872 5874
subst 5860 5546 5836 5861 5875
refl 10
law 5877
subst 5859 9 5836 5876 5878
subst 5829 5837 5834 5858 5879
subst 5835 10 5834 5880 5878
+ 8 5540
+ 20 5836
= 5883 0
+ 20 5540
= 5885 5851
+ 67 11
+ 8 68
= 5887 5888
all 5889
spec 32 8 1179
spec 5890 52 5891
spec 5886 0 5892
subst 5884 5841 5834 5849 5893
= 5826 28
refl 5812
law 5896
subst 5895 103 5540 5571 5897
subst 5827 5882 5834 5894 5898
subst 5827 5834 10 5881 5899
subst 5827 10 5354 5833 5900
mp 5813 5825 5901
mp 5774 5811 5902
mp 57 1179 5903
intro 5904
gen 5905
mp 97 1179 5906
intro 5907
dne 5908
intro 5909
gen 5910
mp 100 5809 5911
intro 5912
= 119 86
imp 5914 57
all 5915
imp 5916 57
spec 5915 0 1179
+ 118 8
= 5919 103
= 0 5334
refl 28
law 5922
subst 5921 28 8 1179 5923
subst 5704 8 28 5924 5706
= 5919 0
+ 52 40
s 28
s 5334
= 0 5929
= 5929 0
+ 40 52
+ 8 67
+ 5933 52
= 5934 0
+ 0 5838
= 5882 5841
spec 32 0 1179
spec 31 52 5938
spec 5937 20 5939
+ 0 5862
+ 67 52
+ 8 5942
= 5943 11
+ 0 67
= 68 5945
spec 18 20 1179
spec 5946 52 5947
refl 5941
law 5949
subst 5944 5862 5838 5948 5950
+ 5933 0
= 5952 5888
spec 26 0 1179
spec 25 20 5954
spec 5953 52 5955
subst 5935 5941 5936 5951 5956
subst 5935 5936 5927 5940 5957
s 40
= 0 5934
+ 40 1
s 5961
+ 5933 1
s 5963
= 5964 103
add0 40
law 5966
refl 5962
law 5968
subst 5965 5961 40 5967 5969
addS 40 1
law 5971
subst 5935 5962 5959 5970 5972
refl 5932
law 5974
subst 5960 5932 5959 5973 5975
= 5929 103
spec 5946 0 5947
refl 5928
law 5979
subst 5977 28 40 5978 5980
subst 5931 5959 5932 5976 5981
subst 5931 5932 5927 5958 5982
subst 5930 5928 5927 5983 5980
+ 52 67
+ 5985 8
= 5986 0
+ 52 5334
= 5988 5540
refl 5851
law 5990
subst 5989 28 40 5978 5991
+ 5985 0
+ 52 68
= 5993 5994
spec 5854 20 5855
spec 5995 0 5996
subst 5987 5851 5927 5992 5997
= 5919 16
= 118 0
= 0 5942
= 5942 0
s 5396
= 6003 103
add0 20
law 6005
refl 5865
law 6007
subst 6004 5345 20 6006 6008
addS 20 1
law 6010
subst 6002 5865 86 6009 6011
refl 5862
law 6013
subst 6001 5862 86 6012 6014
subst 6000 5862 5838 5948 6015
refl 87
law 6017
subst 5999 86 5838 6016 6018
subst 5926 5850 5927 5998 6019
subst 5926 5927 5928 5984 6020
subst 5920 28 8 5925 6021
mp 88 5918 6022
intro 6023
mp 5917 1179 6024
intro 6025
gen 6026
mp 75 1179 6027
intro 6028
dne 6029
intro 6030
gen 6031
gen 6032
mp 94 5913 6033
intro 6034
= 5333 20
imp 6036 57
all 6037
imp 6038 57
+ 146 0
= 6040 67
imp 6041 57
all 6042
imp 6043 57
+ 139 11
= 6045 20
spec 6042 11 1179
+ 146 21
= 6048 0
= 0 67
+ 139 8
= 0 6051
refl 68
law 6053
subst 6052 68 20 1179 6054
refl 20
law 6056
subst 6050 20 68 6055 6057
= 6048 16
= 0 139
+ 146 20
= 0 6061
refl 6051
law 6063
subst 6062 6051 67 1179 6064
refl 67
law 6066
subst 6060 67 6051 6065 6067
+ 8 139
+ 0 6069
+ 6051 0
+ 6061 8
= 0 6072
= 6072 0
+ 6069 0
+ 20 146
+ 6076 8
= 6077 0
+ 0 139
+ 8 6079
spec 5890 0 5891
spec 30 139 6081
+ 8 5333
+ 146 8
+ 20 6084
= 6085 28
+ 0 146
= 6040 6087
spec 18 139 1179
spec 6088 0 6089
refl 6083
law 6091
subst 6086 5333 6079 6090 6092
+ 6076 0
+ 20 6040
= 6094 6095
+ 5334 0
= 6097 5887
all 6098
spec 26 8 1179
spec 6099 139 6100
spec 6096 0 6101
subst 6078 6083 6080 6093 6102
subst 6078 6080 6070 6082 6103
= 6072 16
spec 6088 8 6089
refl 6071
law 6107
subst 6105 6051 6069 6106 6108
subst 6074 6075 6070 6104 6109
subst 6073 6071 6070 6110 6108
+ 139 16
+ 8 20
+ 146 6113
= 6114 0
+ 0 6051
+ 8 6061
= 6117 11
refl 6116
law 6119
subst 6118 6051 6069 6106 6120
+ 146 11
+ 8 6040
= 6122 6123
+ 174 11
+ 174 0
+ 8 6126
= 6125 6127
all 6128
spec 32 139 1179
spec 6129 0 6130
spec 6124 8 6131
subst 6115 6116 6070 6121 6132
= 6048 6040
refl 6045
law 6135
subst 6134 11 16 5846 6136
subst 6049 6112 6070 6133 6137
subst 6049 6070 6071 6111 6138
subst 6059 6051 67 6068 6139
subst 6049 68 20 6058 6140
mp 6046 6047 6141
intro 6142
mp 6044 1179 6143
intro 6144
gen 6145
mp 71 1179 6146
intro 6147
dne 6148
mp 6039 1179 6149
intro 6150
gen 6151
mp 71 1179 6152
intro 6153
dne 6154
intro 6155
intro 6156
gen 6157
gen 6158
gen 6159
mp 85 6035 6160
intro 6161
spec 63 0 1179
mp 6 6163 5584
intro 6164
gen 6165
mp 66 6162 6166
intro 6167
spec 58 1 1179
mp 3 6169 5553
intro 6170
gen 6171
mp 61 6168 6172
intro 6173
* 52 103
= 6175 103
imp 54 6176
all 6177
* 52 1
= 6179 1
ind 54
mul0 52
law 6182
mp 6180 6181 6183
* 52 9
= 6185 0
+ 53 52
+ 120 52
= 6188 0
+ 53 1
s 6190
+ 120 1
s 6192
= 6193 0
subst 5563 53 0 1179 5566
= 6193 103
add0 53
law 6197
refl 6191
law 6199
subst 6196 6190 53 6198 6200
subst 6194 5538 103 6195 6201
addS 53 1
law 6203
subst 6189 6191 103 6202 6204
mulS 52 0
law 6206
subst 6186 6187 103 6205 6207
intro 6208
gen 6209
mp 6178 6184 6210
mp 55 6174 6211
intro 6212
* 1 103
= 6214 1
imp 50 6215
all 6216
* 1 1
= 6218 1
ind 50
mul0 1
law 6221
mp 6219 6220 6222
* 1 9
= 6224 0
+ 49 1
* 1 8
+ 6227 1
= 6228 0
add0 49
law 6230
subst 6229 49 1 1179 6231
mulS 1 0
law 6233
subst 6225 6226 1 6232 6234
intro 6235
gen 6236
mp 6217 6223 6237
mp 51 6213 6238
intro 6239
mul0 0
law 6241
gen 6242
mp 48 6240 6243
intro 6244
= 68 28
= 67 20
imp 6246 6247
= 5333 11
= 139 8
imp 6249 6250
all 6251
spec 38 20 1179
spec 6252 8 6253
spec 6248 0 6254
= 5933 0
spec 17 8 5544
subst 6256 16 11 6257 1179
subst 5362 40 11 6258 5978
mp 34 6255 6259
intro 6260
gen 6261
gen 6262
gen 6263
mp 45 6245 6264
intro 6265
+ 20 103
= 6267 5812
imp 6268 35
imp 36 6269
all 6270
= 5354 2
= 8 0
imp 6272 6273
ind 36
= 20 0
= 5345 0
subst 6277 2 0 5553 1179
subst 6276 5354 0 6278 5832
intro 6279
mp 6274 6275 6280
= 5928 12
inj 28 11
law 6283
+ 67 9
= 6285 0
addS 8 0
law 6287
subst 6286 5812 12 6288 1179
= 0 6285
addS 20 0
law 6291
refl 6267
law 6293
subst 6290 6267 5928 6292 6294
subst 5931 6267 12 6289 6295
mp 6282 6284 6296
mp 34 1179 6297
intro 6298
intro 6299
gen 6300
mp 6271 6281 6301
gen 6302
gen 6303
mp 39 6266 6304
intro 6305
+ 67 21
= 6307 0
+ 186 8
= 6309 0
+ 6113 0
+ 20 67
+ 6312 0
+ 20 68
= 6313 6314
spec 6099 20 6100
spec 6315 0 6316
= 6309 16
spec 5946 8 5947
refl 22
law 6320
subst 6318 21 6113 6319 6321
subst 6310 6311 29 6317 6322
= 0 6309
+ 186 0
+ 67 28
= 6325 6326
= 6071 6045
all 6328
spec 26 20 1179
spec 6329 8 6330
spec 6327 0 6331
subst 6324 22 23 6332 6321
subst 6308 22 29 6323 6333
gen 6334
gen 6335
gen 6336
mp 33 6306 6337
intro 6338
+ 21 103
+ 20 5812
= 6340 6341
imp 24 6342
all 6343
+ 11 1
+ 8 2
= 6345 6346
ind 24
+ 21 1
= 6349 0
= 21 28
= 0 5354
refl 2
law 6353
subst 6352 2 0 5553 6354
subst 6351 0 2 6355 5400
add0 11
law 6357
subst 6350 11 6346 6356 6358
mp 6347 6348 6359
+ 186 9
= 6361 0
s 22
s 6309
= 6364 0
s 23
s 6307
= 6367 0
+ 20 12
s 21
+ 67 6370
= 6371 68
= 0 5826
subst 6373 5812 12 6288 5897
refl 6369
law 6375
subst 6372 12 5812 6374 6376
= 0 6371
addS 20 11
law 6379
subst 6378 6369 6366 6380 6376
subst 6368 6369 6341 6377 6381
= 6364 103
refl 6363
law 6384
subst 6383 22 23 1179 6385
subst 6365 6366 6341 6382 6386
addS 21 0
law 6388
subst 6362 6363 6341 6387 6389
intro 6390
gen 6391
mp 6344 6360 6392
gen 6393
gen 6394
mp 27 6339 6395
intro 6396
+ 103 8
= 5812 6398
imp 17 6399
all 6400
= 2 5
ind 17
= 5354 0
+ 1 8
= 0 6405
refl 5
law 6407
subst 6406 5 0 5584 6408
subst 6404 0 5 6409 5553
mp 6402 6403 6410
= 6370 0
s 16
+ 9 20
= 0 6414
spec 14 0 1179
spec 13 8 6416
refl 6398
law 6418
subst 6415 6398 6413 6417 6419
= 6370 103
refl 12
law 6422
subst 6421 11 16 1179 6423
subst 6412 6413 6398 6420 6424
subst 5827 12 6398 6425 6288
intro 6426
gen 6427
mp 6401 6411 6428
gen 6429
mp 19 6397 6430
intro 6431
+ 9 103
s 5812
= 6433 6434
imp 13 6435
all 6436
+ 103 1
= 6438 5549
ind 13
+ 9 1
= 6441 0
subst 5776 0 2 6355 5801
add0 103
law 6444
subst 6442 103 5549 6443 6445
mp 6439 6440 6446
+ 86 9
= 6448 0
s 10
s 5828
= 6451 0
s 12
s 6370
= 6454 103
refl 6453
law 6456
subst 6455 12 5812 6374 6457
= 6451 103
refl 6450
law 6460
subst 6459 10 12 1179 6461
subst 6452 6453 6434 6458 6462
addS 9 0
law 6464
subst 6449 6450 6434 6463 6465
intro 6466
gen 6467
mp 6437 6447 6468
gen 6469
mp 15 6432 6470
intro 6471
+ 1 103
= 6473 103
imp 6 6474
all 6475
= 399 1
ind 6
add0 1
law 6479
mp 6477 6478 6480
+ 1 9
= 6482 0
s 5
s 6405
= 6485 103
refl 6484
law 6487
subst 6486 5 0 1179 6488
addS 1 0
law 6490
subst 6483 6484 103 6489 6491
intro 6492
gen 6493
mp 6476 6481 6494
mp 7 6472 6495
intro 6496
gen 5553
mp 4 6497 6498"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))))))))))))))) :=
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
