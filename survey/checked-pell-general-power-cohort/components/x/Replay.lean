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
* 254 14
s 705
= 46 706
imp 707 18
all 708
imp 709 18
* 12 706
+ 711 44
= 22 712
imp 713 18
all 714
imp 715 18
imp 716 18
imp 710 717
imp 718 18
= 60 271
imp 720 18
all 721
imp 722 18
imp 723 346
all 724
all 725
all 726
imp 727 18
imp 719 728
imp 729 18
imp 730 18
imp 31 731
imp 732 18
imp 733 18
all 734
imp 735 18
imp 736 18
all 737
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
all 751
all 752
all 753
all 754
all 755
all 756
all 757
= 101 38
= 32 22
= 33 14
= 37 12
imp 762 18
imp 761 763
imp 764 18
imp 765 18
imp 760 766
imp 767 18
imp 768 18
imp 759 769
imp 770 18
imp 485 771
imp 601 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
imp 687 650
imp 601 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
imp 805 18
imp 788 806
imp 807 18
imp 808 18
imp 758 809
imp 810 18
imp 811 18
imp 704 812
imp 813 18
imp 814 18
imp 567 815
imp 816 18
imp 817 18
imp 253 818
imp 819 18
* 38 38
* 22 22
+ 821 822
* 14 14
* 12 12
+ 824 825
* 37 826
* 12 14
+ 828 154
* 33 829
+ 827 830
+ 823 831
+ 832 0
* 22 38
+ 834 123
* 33 826
* 37 829
+ 836 837
+ 835 838
+ 839 1
= 833 840
* 100 826
* 271 829
+ 842 843
+ 823 844
+ 845 0
* 271 826
* 100 829
+ 847 848
+ 835 849
+ 850 1
= 846 851
imp 852 18
imp 155 853
imp 854 18
imp 855 18
imp 124 856
imp 857 18
imp 739 858
all 859
all 860
all 861
all 862
all 863
imp 841 864
imp 155 865
imp 124 866
imp 514 867
all 868
all 869
all 870
all 871
all 872
all 873
* 100 112
= 875 0
* 112 106
+ 103 877
* 100 106
+ 1 879
= 878 880
* 112 117
+ 114 882
* 100 117
+ 1 884
= 883 885
+ 254 12
= 887 112
imp 888 18
all 889
imp 890 18
= 60 37
imp 892 18
all 893
imp 894 18
+ 22 14
* 34 896
* 568 897
s 898
+ 899 12
* 571 39
= 900 901
imp 902 18
all 903
imp 904 18
imp 895 905
imp 891 906
imp 886 907
imp 881 908
imp 155 909
imp 124 910
imp 514 911
imp 487 912
imp 876 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
* 101 37
* 112 38
+ 925 926
* 32 22
* 33 14
+ 928 929
* 100 930
* 33 22
* 32 14
+ 932 933
* 271 934
+ 931 935
+ 927 936
s 937
+ 938 12
* 112 37
* 101 38
+ 940 941
* 271 930
* 100 934
+ 943 944
+ 942 945
= 939 946
imp 947 18
all 948
imp 949 18
imp 895 950
imp 891 951
imp 886 952
imp 881 953
imp 155 954
imp 124 955
imp 514 956
imp 487 957
imp 876 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
s 33
+ 970 12
= 971 32
imp 972 18
all 973
imp 974 18
= 83 22
imp 976 18
all 977
imp 978 18
* 101 22
* 112 14
+ 980 981
* 32 38
+ 513 983
+ 982 984
s 985
+ 986 12
* 112 22
* 101 14
+ 988 989
* 32 37
* 33 38
+ 991 992
+ 990 993
= 987 994
imp 995 18
all 996
imp 997 18
imp 979 998
imp 895 999
imp 975 1000
imp 891 1001
imp 155 1002
imp 124 1003
imp 514 1004
imp 487 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
imp 1014 18
imp 969 1015
imp 1016 18
imp 1017 18
imp 924 1018
imp 1019 18
imp 739 895
all 1021
all 1022
all 1023
all 1024
all 1025
imp 895 1026
imp 841 1027
imp 155 1028
imp 124 1029
imp 514 1030
all 1031
all 1032
all 1033
all 1034
all 1035
all 1036
imp 1020 1037
imp 874 1038
imp 820 1039"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
s 17
+ 138 1
= 139 6
imp 140 86
all 141
imp 142 86
imp 100 143
all 144
all 145
= 7 5
imp 147 86
all 148
imp 149 86
imp 150 86
all 151
= 1 0
imp 153 86
s 1
= 5 155
imp 156 86
all 157
imp 158 86
imp 154 159
all 160
imp 100 86
= 8 17
imp 163 86
all 164
imp 165 86
imp 162 166
all 167
all 168
imp 96 86
= 139 5
imp 171 86
all 172
imp 173 86
imp 170 174
imp 100 175
all 176
all 177
+ 51 0
* 179 179
+ 180 51
+ 0 0
* 182 182
+ 183 0
+ 181 184
* 185 185
+ 186 181
s 187
+ 188 1
* 51 5
s 190
= 189 191
imp 192 86
all 193
imp 194 86
* 1 191
+ 196 187
= 17 197
imp 198 86
all 199
imp 200 86
imp 201 86
imp 195 202
imp 203 86
v n6
v n5
+ 205 206
* 207 207
+ 208 205
+ 119 104
* 210 210
+ 211 119
+ 209 212
* 213 213
+ 214 209
s 215
+ 216 1
= 217 191
imp 218 86
all 219
imp 220 86
+ 196 215
= 17 222
imp 223 86
all 224
imp 225 86
imp 226 86
imp 221 227
imp 228 86
s 104
+ 230 1
= 231 0
imp 232 86
all 233
imp 234 86
* 230 119
s 236
= 139 237
imp 238 86
all 239
imp 240 86
* 1 237
+ 242 17
= 206 243
imp 244 86
all 245
imp 246 86
imp 247 86
imp 241 248
imp 249 86
s 230
* 251 119
s 252
= 7 253
imp 254 86
all 255
imp 256 86
* 1 253
+ 258 5
= 206 259
imp 260 86
all 261
imp 262 86
imp 263 86
imp 257 264
imp 265 86
v n9
v n7
+ 268 205
* 269 269
+ 270 268
+ 206 119
* 272 272
+ 273 206
+ 271 274
* 275 275
+ 276 271
= 267 277
v n8
+ 104 17
* 280 280
+ 281 104
* 8 8
+ 283 5
+ 282 284
* 285 285
+ 286 282
= 279 287
* 104 17
= 289 0
v n20
* 268 291
v n19
* 205 293
+ 292 294
v n22
v n18
* 206 297
v n17
* 119 299
+ 298 300
* 296 301
v n21
* 119 297
* 206 299
+ 304 305
* 303 306
+ 302 307
+ 295 308
+ 309 17
* 205 291
* 268 293
+ 311 312
* 303 301
* 296 306
+ 314 315
+ 313 316
+ 317 104
= 310 318
= 56 0
* 268 297
* 205 299
+ 321 322
* 206 291
* 119 293
+ 324 325
+ 323 326
+ 327 1
* 205 297
* 268 299
+ 329 330
* 119 291
* 206 293
+ 332 333
+ 331 334
+ 335 5
= 328 336
imp 337 86
imp 320 338
imp 339 86
imp 340 86
imp 319 341
imp 342 86
imp 343 86
imp 290 344
imp 345 86
imp 346 86
imp 288 347
imp 348 86
imp 349 86
imp 278 350
imp 351 86
imp 352 86
all 353
imp 354 86
imp 355 86
all 356
imp 357 86
imp 358 86
all 359
imp 360 86
imp 361 86
all 362
imp 363 86
imp 364 86
all 365
imp 366 86
imp 367 86
all 368
imp 369 86
imp 370 86
all 371
imp 372 86
imp 373 86
all 374
imp 375 86
imp 266 376
imp 250 377
imp 235 378
all 379
all 380
all 381
imp 382 86
imp 229 383
imp 384 86
imp 385 86
imp 204 386
imp 387 86
imp 388 86
all 389
imp 390 86
imp 391 86
all 392
imp 393 86
= 51 104
= 0 17
= 0 5
= 0 1
imp 398 86
imp 397 399
imp 400 86
imp 401 86
imp 396 402
imp 403 86
imp 404 86
imp 395 405
imp 406 86
imp 394 407
all 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
all 417
s 268
s 419
* 420 5
s 421
= 217 422
imp 423 86
all 424
imp 425 86
* 1 422
+ 427 215
= 17 428
imp 429 86
all 430
imp 431 86
imp 432 86
imp 426 433
imp 434 86
v n10
s 436
= 231 437
imp 438 86
all 439
imp 440 86
* 268 303
+ 442 311
v n23
+ 333 304
* 444 445
+ 325 298
* 296 447
+ 446 448
+ 443 449
+ 450 17
* 205 303
+ 452 292
* 296 445
* 444 447
+ 454 455
+ 453 456
+ 457 104
= 451 458
+ 312 329
* 206 303
+ 461 332
+ 460 462
+ 463 1
+ 294 321
* 119 303
+ 466 324
+ 465 467
+ 468 5
= 464 469
imp 470 86
imp 320 471
imp 472 86
imp 473 86
imp 459 474
imp 475 86
imp 476 86
imp 290 477
imp 478 86
imp 479 86
imp 288 480
imp 481 86
imp 482 86
imp 278 483
imp 484 86
imp 485 86
all 486
imp 487 86
imp 488 86
all 489
imp 490 86
imp 491 86
all 492
imp 493 86
imp 494 86
all 495
imp 496 86
imp 497 86
all 498
imp 499 86
imp 500 86
all 501
imp 502 86
imp 503 86
all 504
imp 505 86
imp 506 86
all 507
imp 508 86
imp 266 509
imp 250 510
imp 441 511
all 512
all 513
all 514
imp 515 86
imp 435 516
imp 517 86
imp 518 86
imp 204 519
imp 520 86
imp 521 86
all 522
imp 523 86
imp 524 86
all 525
imp 526 86
v n11
s 528
* 529 5
s 530
= 217 531
imp 532 86
all 533
imp 534 86
* 1 531
+ 536 215
= 17 537
imp 538 86
all 539
imp 540 86
imp 541 86
imp 535 542
imp 543 86
v n14
= 231 545
imp 546 86
all 547
imp 548 86
v n25
* 268 550
v n24
* 205 552
+ 551 553
v n27
* 206 444
* 119 296
+ 556 557
* 555 558
v n26
* 119 444
* 206 296
+ 561 562
* 560 563
+ 559 564
+ 554 565
+ 566 17
* 205 550
* 268 552
+ 568 569
* 560 558
* 555 563
+ 571 572
+ 570 573
+ 574 104
= 567 575
* 268 444
* 205 296
+ 577 578
* 206 550
* 119 552
+ 580 581
+ 579 582
+ 583 1
* 205 444
* 268 296
+ 585 586
* 119 550
* 206 552
+ 588 589
+ 587 590
+ 591 5
= 584 592
imp 593 86
imp 320 594
imp 595 86
imp 596 86
imp 576 597
imp 598 86
imp 599 86
imp 290 600
imp 601 86
imp 602 86
imp 288 603
imp 604 86
imp 605 86
imp 278 606
imp 607 86
imp 608 86
all 609
imp 610 86
imp 611 86
all 612
imp 613 86
imp 614 86
all 615
imp 616 86
imp 617 86
all 618
imp 619 86
imp 620 86
all 621
imp 622 86
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
imp 629 86
all 630
imp 631 86
imp 266 632
imp 250 633
imp 549 634
all 635
all 636
all 637
imp 638 86
imp 544 639
imp 640 86
imp 641 86
imp 204 642
imp 643 86
imp 644 86
all 645
imp 646 86
imp 647 86
all 648
imp 649 86
* 268 205
= 651 0
v n12
* 104 653
* 17 528
+ 654 655
* 5 436
* 1 267
+ 657 658
* 545 659
v n13
* 1 436
* 5 267
+ 662 663
* 661 664
+ 660 665
+ 656 666
+ 667 205
* 17 653
* 104 528
+ 669 670
* 661 659
* 545 664
+ 672 673
+ 671 674
+ 675 268
= 668 676
* 206 119
= 678 0
* 104 436
* 17 267
+ 680 681
* 5 653
* 1 528
+ 683 684
+ 682 685
+ 686 119
* 17 436
* 104 267
+ 688 689
* 1 653
* 5 528
+ 691 692
+ 690 693
+ 694 206
= 687 695
imp 696 86
imp 679 697
imp 698 86
imp 699 86
imp 677 700
imp 701 86
imp 702 86
imp 652 703
imp 704 86
imp 705 86
imp 650 706
imp 707 86
imp 708 86
all 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 714 86
all 715
imp 716 86
imp 717 86
all 718
imp 719 86
imp 527 720
all 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
+ 436 267
* 733 733
+ 734 436
+ 279 268
* 736 736
+ 737 279
+ 735 738
* 739 739
+ 740 735
s 741
+ 742 1
= 743 531
imp 744 86
all 745
imp 746 86
+ 536 741
= 17 748
imp 749 86
all 750
imp 751 86
imp 752 86
imp 747 753
imp 754 86
imp 755 639
imp 756 86
imp 757 86
imp 204 758
imp 759 86
imp 760 86
all 761
imp 762 86
imp 763 86
all 764
imp 765 86
* 268 653
* 205 528
+ 767 768
* 206 436
* 119 267
+ 770 771
* 545 772
* 119 436
* 206 267
+ 774 775
* 661 776
+ 773 777
+ 769 778
+ 779 17
* 205 653
* 268 528
+ 781 782
* 661 772
* 545 776
+ 784 785
+ 783 786
+ 787 104
= 780 788
* 268 436
* 205 267
+ 790 791
* 206 653
* 119 528
+ 793 794
+ 792 795
+ 796 1
* 205 436
* 268 267
+ 798 799
* 119 653
* 206 528
+ 801 802
+ 800 803
+ 804 5
= 797 805
imp 806 86
imp 320 807
imp 808 86
imp 809 86
imp 789 810
imp 811 86
imp 812 86
imp 290 813
imp 814 86
s 529
* 816 5
s 817
= 217 818
imp 819 86
all 820
imp 821 86
* 1 818
+ 823 215
= 17 824
imp 825 86
all 826
imp 827 86
imp 828 86
imp 822 829
imp 830 86
s 545
= 231 832
imp 833 86
all 834
imp 835 86
imp 836 634
all 837
all 838
all 839
imp 840 86
imp 831 841
imp 842 86
imp 843 86
imp 204 844
imp 845 86
imp 846 86
all 847
imp 848 86
imp 849 86
all 850
imp 851 86
imp 815 852
imp 766 853
all 854
all 855
all 856
all 857
all 858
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
* 419 5
s 870
= 217 871
imp 872 86
all 873
imp 874 86
* 1 871
+ 876 215
= 17 877
imp 878 86
all 879
imp 880 86
imp 881 86
imp 875 882
imp 883 86
= 231 436
imp 885 86
all 886
imp 887 86
imp 888 511
all 889
all 890
all 891
imp 892 86
imp 884 893
imp 894 86
imp 895 86
imp 204 896
imp 897 86
imp 898 86
all 899
imp 900 86
imp 901 86
all 902
imp 903 86
imp 904 86
all 905
imp 906 86
imp 907 86
all 908
imp 909 86
imp 910 86
all 911
imp 912 86
imp 913 86
all 914
imp 915 86
all 916
all 917
all 918
all 919
all 920
all 921
all 922
= 268 104
= 205 17
= 206 5
= 119 1
imp 927 86
imp 926 928
imp 929 86
imp 930 86
imp 925 931
imp 932 86
imp 933 86
imp 924 934
imp 935 86
imp 650 936
imp 766 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
imp 852 815
imp 766 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
imp 970 86
imp 953 971
imp 972 86
imp 973 86
imp 923 974
imp 975 86
imp 976 86
imp 869 977
imp 978 86
imp 979 86
imp 732 980
imp 981 86
imp 982 86
imp 418 983
imp 984 86
imp 985 418
imp 985 732
* 104 104
* 17 17
+ 988 989
* 5 5
* 1 1
+ 991 992
* 119 993
+ 61 56
* 206 995
+ 994 996
+ 990 997
+ 998 0
* 17 104
+ 1000 289
* 206 993
* 119 995
+ 1002 1003
+ 1001 1004
+ 1005 51
= 999 1006
* 267 993
* 436 995
+ 1008 1009
+ 990 1010
+ 1011 0
* 436 993
* 267 995
+ 1013 1014
+ 1001 1015
+ 1016 51
= 1012 1017
imp 1018 86
imp 320 1019
imp 1020 86
imp 1021 86
imp 290 1022
imp 1023 86
imp 904 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 1007 1030
imp 320 1031
imp 290 1032
imp 679 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
imp 1040 1040
+ 206 17
= 1042 210
= 105 18
+ 206 1
+ 119 5
= 1045 1046
imp 1044 1047
imp 1043 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
+ 268 119
= 1056 207
+ 268 104
+ 1058 120
+ 205 17
+ 206 5
+ 1060 1061
= 1059 1062
imp 1044 1063
imp 1057 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
+ 5 17
+ 1 104
= 1074 1075
imp 1044 1076
all 1077
all 1078
all 1079
all 1080
+ 993 0
+ 995 283
= 1082 1083
imp 320 1084
all 1085
all 1086
= 18 105
imp 1044 1088
all 1089
all 1090
all 1091
all 1092
* 206 5
* 119 1
+ 1094 1095
* 104 1
+ 66 1097
+ 1096 1098
* 119 5
* 206 1
+ 1100 1101
* 104 5
+ 1103 67
+ 1102 1104
= 1099 1105
imp 1043 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
* 268 104
* 205 17
+ 1114 1115
+ 1116 1102
* 205 104
* 268 17
+ 1118 1119
+ 1120 1096
= 1117 1121
imp 1044 1122
imp 1057 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
* 119 283
+ 281 1133
* 206 283
+ 51 1135
= 1134 1136
imp 1007 1137
imp 320 1138
imp 290 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
= 7 17
imp 1147 86
all 1148
imp 1149 86
imp 162 1150
all 1151
all 1152
s 119
+ 1154 1
= 1155 104
imp 1156 86
all 1157
imp 1158 86
s 125
+ 1160 1
= 1161 127
imp 1162 86
all 1163
imp 1164 86
imp 100 1165
imp 1159 1166
all 1167
all 1168
all 1169
all 1170
= 231 119
imp 1172 86
all 1173
imp 1174 86
imp 1175 1150
imp 1044 1176
all 1177
all 1178
all 1179
all 1180
* 267 279
= 1182 0
* 279 273
+ 270 1184
* 267 273
+ 51 1186
= 1185 1187
* 279 283
+ 281 1189
* 267 283
+ 51 1191
= 1190 1192
+ 419 1
= 1194 279
imp 1195 86
all 1196
imp 1197 86
* 207 18
* 733 1199
s 1200
+ 1201 1
* 736 210
= 1202 1203
imp 1204 86
all 1205
imp 1206 86
imp 1175 1207
imp 1198 1208
imp 1193 1209
imp 1188 1210
imp 320 1211
imp 290 1212
imp 679 1213
imp 652 1214
imp 1183 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
* 268 119
* 279 104
+ 1227 1228
+ 1115 1094
* 267 1230
* 206 17
* 205 5
+ 1232 1233
* 436 1234
+ 1231 1235
+ 1229 1236
s 1237
+ 1238 1
* 279 119
+ 1240 1114
* 436 1230
* 267 1234
+ 1242 1243
+ 1241 1244
= 1239 1245
imp 1246 86
all 1247
imp 1248 86
imp 1175 1249
imp 1198 1250
imp 1193 1251
imp 1188 1252
imp 320 1253
imp 290 1254
imp 679 1255
imp 652 1256
imp 1183 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
s 206
+ 1269 1
= 1270 205
imp 1271 86
all 1272
imp 1273 86
* 279 5
+ 1119 1275
+ 678 1118
+ 1276 1277
s 1278
+ 1279 1
* 279 17
* 268 5
+ 1281 1282
* 205 119
* 206 104
+ 1284 1285
+ 1283 1286
= 1280 1287
imp 1288 86
all 1289
imp 1290 86
imp 1150 1291
imp 1175 1292
imp 1274 1293
imp 1198 1294
imp 320 1295
imp 290 1296
imp 679 1297
imp 652 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
all 1305
all 1306
imp 1307 86
imp 1268 1308
imp 1309 86
imp 1310 86
imp 1226 1311
imp 1312 86
imp 1313 1268
imp 904 1175
all 1315
all 1316
all 1317
all 1318
imp 527 1175
all 1320
all 1321
all 1322
all 1323
imp 1319 1324
all 1325
imp 394 1175
all 1327
all 1328
all 1329
all 1330
ind 1319
= 1155 206
imp 1333 86
all 1334
imp 1335 86
hyp
= 7 206
imp 1338 86
all 1339
imp 1340 86
+ 51 1
= 1342 5
imp 1343 86
all 1344
imp 1345 86
spec 89 51 1337
subst 1346 51 104 1337 1347
subst 1341 0 17 1337 1348
subst 1336 0 5 1337 1349
subst 1336 0 1 1337 1350
intro 1351
mp 398 1337 1337
intro 1353
intro 1354
mp 400 1337 1355
intro 1356
dne 1357
mp 398 1352 1358
intro 1359
mp 397 1337 1337
intro 1361
intro 1362
mp 400 1337 1363
intro 1364
dne 1365
mp 397 1360 1366
intro 1367
mp 401 1337 1337
intro 1369
intro 1370
mp 403 1337 1371
intro 1372
dne 1373
mp 401 1368 1374
intro 1375
mp 396 1337 1337
intro 1377
intro 1378
mp 403 1337 1379
intro 1380
dne 1381
mp 396 1376 1382
intro 1383
mp 404 1337 1337
intro 1385
intro 1386
mp 406 1337 1387
intro 1388
dne 1389
mp 404 1384 1390
intro 1391
mp 395 1337 1337
intro 1393
intro 1394
mp 406 1337 1395
intro 1396
dne 1397
mp 395 1392 1398
intro 1399
+ 206 104
* 1401 1401
+ 1402 206
+ 271 1403
* 1404 1404
+ 1405 271
s 1406
+ 1407 1
= 1408 191
imp 1409 86
all 1410
imp 1411 86
+ 196 1406
= 17 1413
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
imp 1412 1418
imp 1419 86
imp 235 511
all 1421
all 1422
all 1423
imp 1424 86
imp 1420 1425
imp 1426 86
imp 1427 86
imp 204 1428
imp 1429 86
imp 1430 86
all 1431
imp 1432 86
imp 1433 86
all 1434
imp 1435 86
= 51 119
= 0 104
imp 396 399
imp 1439 86
imp 1440 86
imp 1438 1441
imp 1442 86
imp 1443 86
imp 1437 1444
imp 1445 86
imp 1436 1446
+ 738 212
* 1448 1448
+ 1449 738
s 1450
+ 1451 1
= 1452 191
imp 1453 86
all 1454
imp 1455 86
+ 196 1450
= 17 1457
imp 1458 86
all 1459
imp 1460 86
imp 1461 86
imp 1456 1462
imp 1463 86
+ 586 452
* 552 326
* 444 334
+ 1466 1467
+ 1465 1468
+ 1469 17
+ 578 442
* 444 326
* 552 334
+ 1472 1473
+ 1471 1474
+ 1475 104
= 1470 1476
+ 562 466
+ 295 1478
+ 1479 1
+ 557 461
+ 313 1481
+ 1482 5
= 1480 1483
imp 1484 86
imp 320 1485
imp 1486 86
imp 1487 86
imp 1477 1488
imp 1489 86
imp 1490 86
imp 290 1491
imp 1492 86
imp 1493 86
imp 288 1494
imp 1495 86
imp 1496 86
imp 278 1497
imp 1498 86
imp 1499 86
all 1500
imp 1501 86
imp 1502 86
all 1503
imp 1504 86
imp 1505 86
all 1506
imp 1507 86
imp 1508 86
all 1509
imp 1510 86
imp 1511 86
all 1512
imp 1513 86
imp 1514 86
all 1515
imp 1516 86
imp 1517 86
all 1518
imp 1519 86
imp 1520 86
all 1521
imp 1522 86
imp 266 1523
imp 250 1524
imp 235 1525
all 1526
all 1527
all 1528
imp 1529 86
imp 1464 1530
imp 1531 86
imp 1532 86
imp 204 1533
imp 1534 86
imp 1535 86
all 1536
imp 1537 86
imp 1538 86
all 1539
imp 1540 86
= 51 206
= 0 119
imp 1543 402
imp 1544 86
imp 1545 86
imp 1542 1546
imp 1547 86
imp 1541 1548
all 1549
+ 267 206
* 1551 1551
+ 1552 267
+ 1553 212
* 1554 1554
+ 1555 1553
s 1556
+ 1557 1
= 1558 191
imp 1559 86
all 1560
imp 1561 86
+ 196 1556
= 17 1563
imp 1564 86
all 1565
imp 1566 86
imp 1567 86
imp 1562 1568
imp 1569 86
* 550 462
* 552 467
+ 1571 1572
+ 579 1573
+ 1574 17
* 552 462
* 550 467
+ 1576 1577
+ 587 1578
+ 1579 104
= 1575 1580
+ 443 558
+ 1582 1
+ 453 563
+ 1584 5
= 1583 1585
imp 1586 86
imp 320 1587
imp 1588 86
imp 1589 86
imp 1581 1590
imp 1591 86
imp 1592 86
imp 290 1593
imp 1594 86
imp 1595 86
imp 288 1596
imp 1597 86
imp 1598 86
imp 278 1599
imp 1600 86
imp 1601 86
all 1602
imp 1603 86
imp 1604 86
all 1605
imp 1606 86
imp 1607 86
all 1608
imp 1609 86
imp 1610 86
all 1611
imp 1612 86
imp 1613 86
all 1614
imp 1615 86
imp 1616 86
all 1617
imp 1618 86
imp 1619 86
all 1620
imp 1621 86
imp 1622 86
all 1623
imp 1624 86
imp 266 1625
imp 250 1626
imp 235 1627
all 1628
all 1629
all 1630
imp 1631 86
imp 1570 1632
imp 1633 86
imp 1634 86
imp 204 1635
imp 1636 86
imp 1637 86
all 1638
imp 1639 86
imp 1640 86
all 1641
imp 1642 86
= 51 205
imp 1644 405
imp 1645 86
imp 1643 1646
all 1647
all 1648
+ 569 585
* 560 1478
* 550 1481
+ 1651 1652
+ 1650 1653
+ 1654 17
+ 553 577
* 550 1478
* 560 1481
+ 1657 1658
+ 1656 1659
+ 1660 104
= 1655 1661
+ 589 561
+ 1465 1663
+ 1664 1
+ 581 556
+ 1471 1666
+ 1667 5
= 1665 1668
imp 1669 86
imp 320 1670
imp 1671 86
imp 1672 86
imp 1662 1673
imp 1674 86
imp 1675 86
imp 290 1676
imp 1677 86
imp 1678 86
imp 288 1679
imp 1680 86
imp 1681 86
imp 278 1682
imp 1683 86
imp 1684 86
all 1685
imp 1686 86
imp 1687 86
all 1688
imp 1689 86
imp 1690 86
all 1691
imp 1692 86
imp 1693 86
all 1694
imp 1695 86
imp 1696 86
all 1697
imp 1698 86
imp 1699 86
all 1700
imp 1701 86
imp 1702 86
all 1703
imp 1704 86
imp 1705 86
all 1706
imp 1707 86
imp 266 1708
imp 250 1709
imp 235 1710
all 1711
all 1712
all 1713
imp 1714 86
imp 229 1715
imp 1716 86
imp 1717 86
imp 204 1718
imp 1719 86
imp 1720 86
all 1721
imp 1722 86
imp 1723 86
all 1724
imp 1725 86
imp 1726 407
all 1727
all 1728
all 1729
+ 556 300
* 555 1731
+ 561 305
* 560 1733
+ 1732 1734
+ 554 1735
+ 1736 17
* 560 1731
* 555 1733
+ 1738 1739
+ 570 1740
+ 1741 104
= 1737 1742
+ 577 322
+ 1744 582
+ 1745 1
+ 585 330
+ 1747 590
+ 1748 5
= 1746 1749
imp 1750 86
imp 320 1751
imp 1752 86
imp 1753 86
imp 1743 1754
imp 1755 86
imp 1756 86
imp 290 1757
imp 1758 86
imp 1759 86
imp 288 1760
imp 1761 86
imp 1762 86
imp 278 1763
imp 1764 86
imp 1765 86
all 1766
imp 1767 86
imp 1768 86
all 1769
imp 1770 86
imp 1771 86
all 1772
imp 1773 86
imp 1774 86
all 1775
imp 1776 86
imp 1777 86
all 1778
imp 1779 86
imp 1780 86
all 1781
imp 1782 86
imp 1783 86
all 1784
imp 1785 86
imp 1786 86
all 1787
imp 1788 86
imp 266 1789
imp 250 1790
imp 235 1791
all 1792
all 1793
all 1794
imp 1795 86
imp 229 1796
imp 1797 86
imp 1798 86
imp 204 1799
imp 1800 86
imp 1801 86
all 1802
imp 1803 86
imp 1804 86
all 1805
imp 1806 86
imp 1807 407
all 1808
all 1809
all 1810
all 1811
* 268 560
+ 1813 568
v n28
* 1815 301
* 555 306
+ 1816 1817
+ 1814 1818
+ 1819 17
* 205 560
+ 1821 551
* 555 301
* 1815 306
+ 1823 1824
+ 1822 1825
+ 1826 104
= 1820 1827
* 206 560
+ 1829 588
+ 323 1830
+ 1831 1
* 119 560
+ 1833 580
+ 331 1834
+ 1835 5
= 1832 1836
imp 1837 86
imp 320 1838
imp 1839 86
imp 1840 86
imp 1828 1841
imp 1842 86
imp 1843 86
imp 290 1844
imp 1845 86
imp 1846 86
imp 288 1847
imp 1848 86
imp 1849 86
imp 278 1850
imp 1851 86
imp 1852 86
all 1853
imp 1854 86
imp 1855 86
all 1856
imp 1857 86
imp 1858 86
all 1859
imp 1860 86
imp 1861 86
all 1862
imp 1863 86
imp 1864 86
all 1865
imp 1866 86
imp 1867 86
all 1868
imp 1869 86
imp 1870 86
all 1871
imp 1872 86
imp 1873 86
all 1874
imp 1875 86
imp 266 1876
imp 250 1877
imp 235 1878
all 1879
all 1880
all 1881
imp 1882 86
imp 229 1883
imp 1884 86
imp 1885 86
imp 204 1886
imp 1887 86
imp 1888 86
all 1889
imp 1890 86
imp 1891 86
all 1892
imp 1893 86
imp 1894 407
all 1895
all 1896
all 1897
all 1898
all 1899
* 268 555
+ 1901 294
v n29
* 1903 301
+ 1904 1824
+ 1902 1905
+ 1906 17
* 205 555
+ 1908 312
* 1903 306
+ 1816 1910
+ 1909 1911
+ 1912 104
= 1907 1913
* 206 555
+ 1915 325
+ 323 1916
+ 1917 1
* 119 555
+ 1919 333
+ 331 1920
+ 1921 5
= 1918 1922
imp 1923 86
imp 320 1924
imp 1925 86
imp 1926 86
imp 1914 1927
imp 1928 86
imp 1929 86
imp 290 1930
imp 1931 86
imp 1932 86
imp 288 1933
imp 1934 86
imp 1935 86
imp 278 1936
imp 1937 86
imp 1938 86
all 1939
imp 1940 86
imp 1941 86
all 1942
imp 1943 86
imp 1944 86
all 1945
imp 1946 86
imp 1947 86
all 1948
imp 1949 86
imp 1950 86
all 1951
imp 1952 86
imp 1953 86
all 1954
imp 1955 86
imp 1956 86
all 1957
imp 1958 86
imp 1959 86
all 1960
imp 1961 86
imp 266 1962
imp 250 1963
imp 235 1964
all 1965
all 1966
all 1967
imp 1968 86
imp 229 1969
imp 1970 86
imp 1971 86
imp 204 1972
imp 1973 86
imp 1974 86
all 1975
imp 1976 86
imp 1977 86
all 1978
imp 1979 86
imp 1980 407
all 1981
all 1982
all 1983
all 1984
all 1985
all 1986
v n30
* 1988 301
+ 1989 1910
+ 295 1990
+ 1991 17
* 1988 306
+ 1904 1993
+ 313 1994
+ 1995 104
= 1992 1996
imp 1997 341
imp 1998 86
imp 1999 86
imp 290 2000
imp 2001 86
imp 2002 86
imp 288 2003
imp 2004 86
imp 2005 86
imp 278 2006
imp 2007 86
imp 2008 86
all 2009
imp 2010 86
imp 2011 86
all 2012
imp 2013 86
imp 2014 86
all 2015
imp 2016 86
imp 2017 86
all 2018
imp 2019 86
imp 2020 86
all 2021
imp 2022 86
imp 2023 86
all 2024
imp 2025 86
imp 2026 86
all 2027
imp 2028 86
imp 2029 86
all 2030
imp 2031 86
imp 266 2032
imp 250 2033
imp 235 2034
all 2035
all 2036
all 2037
imp 2038 86
imp 229 2039
imp 2040 86
imp 2041 86
imp 204 2042
imp 2043 86
imp 2044 86
all 2045
imp 2046 86
imp 2047 86
all 2048
imp 2049 86
imp 2050 407
all 2051
all 2052
all 2053
all 2054
all 2055
all 2056
all 2057
v n31
* 2059 301
+ 2060 307
+ 295 2061
+ 2062 17
* 2059 306
+ 314 2064
+ 313 2065
+ 2066 104
= 2063 2067
imp 2068 341
imp 2069 86
imp 2070 86
imp 290 2071
imp 2072 86
imp 2073 86
imp 288 2074
imp 2075 86
imp 2076 86
imp 278 2077
imp 2078 86
imp 2079 86
all 2080
imp 2081 86
imp 2082 86
all 2083
imp 2084 86
imp 2085 86
all 2086
imp 2087 86
imp 2088 86
all 2089
imp 2090 86
imp 2091 86
all 2092
imp 2093 86
imp 2094 86
all 2095
imp 2096 86
imp 2097 86
all 2098
imp 2099 86
imp 2100 86
all 2101
imp 2102 86
imp 266 2103
imp 250 2104
imp 235 2105
all 2106
all 2107
all 2108
imp 2109 86
imp 229 2110
imp 2111 86
imp 2112 86
imp 204 2113
imp 2114 86
imp 2115 86
all 2116
imp 2117 86
imp 2118 86
all 2119
imp 2120 86
imp 2121 407
all 2122
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
all 2129
mp 985 1337 1337
spec 417 267 2131
spec 2130 279 2132
spec 2058 268 2133
spec 1987 205 2134
spec 1900 206 2135
spec 1812 119 2136
spec 1730 104 2137
spec 1649 17 2138
spec 1550 5 2139
spec 1447 1 2140
mp 394 2141 1337
mp 407 1400 2142
intro 2143
gen 2144
gen 2145
gen 2146
gen 2147
mp 1331 1332 2148
s 279
s 2150
* 2151 5
s 2152
= 1408 2153
imp 2154 86
all 2155
imp 2156 86
* 1 2153
+ 2158 1406
= 17 2159
imp 2160 86
all 2161
imp 2162 86
imp 2163 86
imp 2157 2164
imp 2165 86
= 231 529
imp 2167 86
all 2168
imp 2169 86
imp 2170 1525
all 2171
all 2172
all 2173
imp 2174 86
imp 2166 2175
imp 2176 86
imp 2177 86
imp 204 2178
imp 2179 86
imp 2180 86
all 2181
imp 2182 86
imp 2183 86
all 2184
imp 2185 86
s 653
* 2187 5
s 2188
= 217 2189
imp 2190 86
all 2191
imp 2192 86
* 1 2189
+ 2194 215
= 17 2195
imp 2196 86
all 2197
imp 2198 86
imp 2199 86
imp 2193 2200
imp 2201 86
v n15
= 231 2203
imp 2204 86
all 2205
imp 2206 86
* 1815 1663
* 555 1666
+ 2208 2209
+ 1814 2210
+ 2211 17
* 555 1663
* 1815 1666
+ 2213 2214
+ 1822 2215
+ 2216 104
= 2212 2217
+ 1650 1830
+ 2219 1
+ 1656 1834
+ 2221 5
= 2220 2222
imp 2223 86
imp 320 2224
imp 2225 86
imp 2226 86
imp 2218 2227
imp 2228 86
imp 2229 86
imp 290 2230
imp 2231 86
imp 2232 86
imp 288 2233
imp 2234 86
imp 2235 86
imp 278 2236
imp 2237 86
imp 2238 86
all 2239
imp 2240 86
imp 2241 86
all 2242
imp 2243 86
imp 2244 86
all 2245
imp 2246 86
imp 2247 86
all 2248
imp 2249 86
imp 2250 86
all 2251
imp 2252 86
imp 2253 86
all 2254
imp 2255 86
imp 2256 86
all 2257
imp 2258 86
imp 2259 86
all 2260
imp 2261 86
imp 266 2262
imp 250 2263
imp 2207 2264
all 2265
all 2266
all 2267
imp 2268 86
imp 2202 2269
imp 2270 86
imp 2271 86
imp 204 2272
imp 2273 86
imp 2274 86
all 2275
imp 2276 86
imp 2277 86
all 2278
imp 2279 86
* 279 268
= 2281 0
* 104 661
+ 2283 669
+ 692 662
* 2203 2285
+ 684 657
* 545 2287
+ 2286 2288
+ 2284 2289
+ 2290 268
* 17 661
+ 2292 654
* 545 2285
* 2203 2287
+ 2294 2295
+ 2293 2296
+ 2297 279
= 2291 2298
= 1284 0
+ 670 688
* 5 661
+ 2302 691
+ 2301 2303
+ 2304 119
+ 655 680
* 1 661
+ 2307 683
+ 2306 2308
+ 2309 205
= 2305 2310
imp 2311 86
imp 2300 2312
imp 2313 86
imp 2314 86
imp 2299 2315
imp 2316 86
imp 2317 86
imp 2282 2318
imp 2319 86
imp 2320 86
imp 2280 2321
imp 2322 86
imp 2323 86
all 2324
imp 2325 86
imp 2326 86
all 2327
imp 2328 86
imp 2329 86
all 2330
imp 2331 86
imp 2332 86
all 2333
imp 2334 86
imp 2186 2335
s 267
s 2337
* 2338 5
s 2339
= 1452 2340
imp 2341 86
all 2342
imp 2343 86
* 1 2340
+ 2345 1450
= 17 2346
imp 2347 86
all 2348
imp 2349 86
imp 2350 86
imp 2344 2351
imp 2352 86
= 231 2187
imp 2354 86
all 2355
imp 2356 86
imp 2357 1627
all 2358
all 2359
all 2360
imp 2361 86
imp 2353 2362
imp 2363 86
imp 2364 86
imp 204 2365
imp 2366 86
imp 2367 86
all 2368
imp 2369 86
imp 2370 86
all 2371
imp 2372 86
s 661
* 2374 5
s 2375
= 217 2376
imp 2377 86
all 2378
imp 2379 86
* 1 2376
+ 2381 215
= 17 2382
imp 2383 86
all 2384
imp 2385 86
imp 2386 86
imp 2380 2387
imp 2388 86
v n16
= 231 2390
imp 2391 86
all 2392
imp 2393 86
+ 1901 1821
* 1903 582
* 1815 590
+ 2396 2397
+ 2395 2398
+ 2399 17
+ 1908 1813
* 1815 582
* 1903 590
+ 2402 2403
+ 2401 2404
+ 2405 104
= 2400 2406
+ 1915 1833
+ 554 2408
+ 2409 1
+ 1919 1829
+ 570 2411
+ 2412 5
= 2410 2413
imp 2414 86
imp 320 2415
imp 2416 86
imp 2417 86
imp 2407 2418
imp 2419 86
imp 2420 86
imp 290 2421
imp 2422 86
imp 2423 86
imp 288 2424
imp 2425 86
imp 2426 86
imp 278 2427
imp 2428 86
imp 2429 86
all 2430
imp 2431 86
imp 2432 86
all 2433
imp 2434 86
imp 2435 86
all 2436
imp 2437 86
imp 2438 86
all 2439
imp 2440 86
imp 2441 86
all 2442
imp 2443 86
imp 2444 86
all 2445
imp 2446 86
imp 2447 86
all 2448
imp 2449 86
imp 2450 86
all 2451
imp 2452 86
imp 266 2453
imp 250 2454
imp 2394 2455
all 2456
all 2457
all 2458
imp 2459 86
imp 2389 2460
imp 2461 86
imp 2462 86
imp 204 2463
imp 2464 86
imp 2465 86
all 2466
imp 2467 86
imp 2468 86
all 2469
imp 2470 86
* 104 545
+ 2472 2292
* 2390 685
* 2203 693
+ 2474 2475
+ 2473 2476
+ 2477 279
* 17 545
+ 2479 2283
* 2203 685
* 2390 693
+ 2481 2482
+ 2480 2483
+ 2484 267
= 2478 2485
* 5 545
+ 2487 2307
+ 656 2488
+ 2489 119
* 1 545
+ 2491 2302
+ 671 2492
+ 2493 206
= 2490 2494
imp 2495 86
imp 679 2496
imp 2497 86
imp 2498 86
imp 2486 2499
imp 2500 86
imp 2501 86
imp 1183 2502
imp 2503 86
imp 2504 86
imp 2471 2505
imp 2506 86
imp 2507 86
all 2508
imp 2509 86
imp 2510 86
all 2511
imp 2512 86
imp 2513 86
all 2514
imp 2515 86
imp 2516 86
all 2517
imp 2518 86
imp 2373 2519
all 2520
s 437
* 2522 5
s 2523
= 1558 2524
imp 2525 86
all 2526
imp 2527 86
* 1 2524
+ 2529 1556
= 17 2530
imp 2531 86
all 2532
imp 2533 86
imp 2534 86
imp 2528 2535
imp 2536 86
= 231 2374
imp 2538 86
all 2539
imp 2540 86
imp 2541 1710
all 2542
all 2543
all 2544
imp 2545 86
imp 2537 2546
imp 2547 86
imp 2548 86
imp 204 2549
imp 2550 86
imp 2551 86
all 2552
imp 2553 86
imp 2554 86
all 2555
imp 2556 86
* 832 5
s 2558
= 217 2559
imp 2560 86
all 2561
imp 2562 86
* 1 2559
+ 2564 215
= 17 2565
imp 2566 86
all 2567
imp 2568 86
imp 2569 86
imp 2563 2570
imp 2571 86
= 231 299
imp 2573 86
all 2574
imp 2575 86
* 268 1815
+ 2577 1908
* 1988 1830
* 1903 1834
+ 2579 2580
+ 2578 2581
+ 2582 17
* 205 1815
+ 2584 1901
* 1903 1830
* 1988 1834
+ 2586 2587
+ 2585 2588
+ 2589 104
= 2583 2590
* 206 1815
+ 2592 1919
+ 1814 2593
+ 2594 1
* 119 1815
+ 2596 1915
+ 1822 2597
+ 2598 5
= 2595 2599
imp 2600 86
imp 320 2601
imp 2602 86
imp 2603 86
imp 2591 2604
imp 2605 86
imp 2606 86
imp 290 2607
imp 2608 86
imp 2609 86
imp 288 2610
imp 2611 86
imp 2612 86
imp 278 2613
imp 2614 86
imp 2615 86
all 2616
imp 2617 86
imp 2618 86
all 2619
imp 2620 86
imp 2621 86
all 2622
imp 2623 86
imp 2624 86
all 2625
imp 2626 86
imp 2627 86
all 2628
imp 2629 86
imp 2630 86
all 2631
imp 2632 86
imp 2633 86
all 2634
imp 2635 86
imp 2636 86
all 2637
imp 2638 86
imp 266 2639
imp 250 2640
imp 2576 2641
all 2642
all 2643
all 2644
imp 2645 86
imp 2572 2646
imp 2647 86
imp 2648 86
imp 204 2649
imp 2650 86
imp 2651 86
all 2652
imp 2653 86
imp 2654 86
all 2655
imp 2656 86
* 436 205
= 2658 0
* 104 2203
+ 2660 2479
* 299 2303
* 2390 2308
+ 2662 2663
+ 2661 2664
+ 2665 205
* 17 2203
+ 2667 2472
* 2390 2303
* 299 2308
+ 2669 2670
+ 2668 2671
+ 2672 436
= 2666 2673
* 5 2203
+ 2675 2491
+ 2284 2676
+ 2677 119
* 1 2203
+ 2679 2487
+ 2293 2680
+ 2681 206
= 2678 2682
imp 2683 86
imp 679 2684
imp 2685 86
imp 2686 86
imp 2674 2687
imp 2688 86
imp 2689 86
imp 2659 2690
imp 2691 86
imp 2692 86
imp 2657 2693
imp 2694 86
imp 2695 86
all 2696
imp 2697 86
imp 2698 86
all 2699
imp 2700 86
imp 2701 86
all 2702
imp 2703 86
imp 2704 86
all 2705
imp 2706 86
imp 2557 2707
all 2708
all 2709
s 2203
* 2711 5
s 2712
= 217 2713
imp 2714 86
all 2715
imp 2716 86
* 1 2713
+ 2718 215
= 17 2719
imp 2720 86
all 2721
imp 2722 86
imp 2723 86
imp 2717 2724
imp 2725 86
= 231 297
imp 2727 86
all 2728
imp 2729 86
* 268 1903
+ 2731 2584
* 2059 2408
* 1988 2411
+ 2733 2734
+ 2732 2735
+ 2736 17
* 205 1903
+ 2738 2577
* 1988 2408
* 2059 2411
+ 2740 2741
+ 2739 2742
+ 2743 104
= 2737 2744
* 206 1903
+ 2746 2596
+ 2395 2747
+ 2748 1
* 119 1903
+ 2750 2592
+ 2401 2751
+ 2752 5
= 2749 2753
imp 2754 86
imp 320 2755
imp 2756 86
imp 2757 86
imp 2745 2758
imp 2759 86
imp 2760 86
imp 290 2761
imp 2762 86
imp 2763 86
imp 288 2764
imp 2765 86
imp 2766 86
imp 278 2767
imp 2768 86
imp 2769 86
all 2770
imp 2771 86
imp 2772 86
all 2773
imp 2774 86
imp 2775 86
all 2776
imp 2777 86
imp 2778 86
all 2779
imp 2780 86
imp 2781 86
all 2782
imp 2783 86
imp 2784 86
all 2785
imp 2786 86
imp 2787 86
all 2788
imp 2789 86
imp 2790 86
all 2791
imp 2792 86
imp 266 2793
imp 250 2794
imp 2730 2795
all 2796
all 2797
all 2798
imp 2799 86
imp 2726 2800
imp 2801 86
imp 2802 86
imp 204 2803
imp 2804 86
imp 2805 86
all 2806
imp 2807 86
imp 2808 86
all 2809
imp 2810 86
* 104 2390
+ 2812 2667
* 297 2488
* 299 2492
+ 2814 2815
+ 2813 2816
+ 2817 205
* 17 2390
+ 2819 2660
* 299 2488
* 297 2492
+ 2821 2822
+ 2820 2823
+ 2824 268
= 2818 2825
* 5 2390
+ 2827 2679
+ 2473 2828
+ 2829 119
* 1 2390
+ 2831 2675
+ 2480 2832
+ 2833 206
= 2830 2834
imp 2835 86
imp 679 2836
imp 2837 86
imp 2838 86
imp 2826 2839
imp 2840 86
imp 2841 86
imp 652 2842
imp 2843 86
imp 2844 86
imp 2811 2845
imp 2846 86
imp 2847 86
all 2848
imp 2849 86
imp 2850 86
all 2851
imp 2852 86
imp 2853 86
all 2854
imp 2855 86
imp 2856 86
all 2857
imp 2858 86
imp 852 2859
all 2860
all 2861
all 2862
imp 441 2264
all 2864
all 2865
all 2866
imp 2867 86
imp 435 2868
imp 2869 86
imp 2870 86
imp 204 2871
imp 2872 86
imp 2873 86
all 2874
imp 2875 86
imp 2876 86
all 2877
imp 2878 86
* 268 1988
+ 2880 2738
v n32
* 2882 2593
* 2059 2597
+ 2883 2884
+ 2881 2885
+ 2886 17
* 205 1988
+ 2888 2731
* 2059 2593
* 2882 2597
+ 2890 2891
+ 2889 2892
+ 2893 104
= 2887 2894
* 206 1988
+ 2896 2750
+ 2578 2897
+ 2898 1
* 119 1988
+ 2900 2746
+ 2585 2901
+ 2902 5
= 2899 2903
imp 2904 86
imp 320 2905
imp 2906 86
imp 2907 86
imp 2895 2908
imp 2909 86
imp 2910 86
imp 290 2911
imp 2912 86
imp 2913 86
imp 288 2914
imp 2915 86
imp 2916 86
imp 278 2917
imp 2918 86
imp 2919 86
all 2920
imp 2921 86
imp 2922 86
all 2923
imp 2924 86
imp 2925 86
all 2926
imp 2927 86
imp 2928 86
all 2929
imp 2930 86
imp 2931 86
all 2932
imp 2933 86
imp 2934 86
all 2935
imp 2936 86
imp 2937 86
all 2938
imp 2939 86
imp 2940 86
all 2941
imp 2942 86
imp 266 2943
imp 250 2944
imp 549 2945
all 2946
all 2947
all 2948
imp 2949 86
imp 544 2950
imp 2951 86
imp 2952 86
imp 204 2953
imp 2954 86
imp 2955 86
all 2956
imp 2957 86
imp 2958 86
all 2959
imp 2960 86
* 104 299
+ 2962 2819
* 293 2676
* 297 2680
+ 2964 2965
+ 2963 2966
+ 2967 205
* 17 299
+ 2969 2812
* 297 2676
* 293 2680
+ 2971 2972
+ 2970 2973
+ 2974 268
= 2968 2975
* 5 299
+ 2977 2831
+ 2661 2978
+ 2979 119
* 1 299
+ 2981 2827
+ 2668 2982
+ 2983 206
= 2980 2984
imp 2985 86
imp 679 2986
imp 2987 86
imp 2988 86
imp 2976 2989
imp 2990 86
imp 2991 86
imp 652 2992
imp 2993 86
imp 2994 86
imp 2961 2995
imp 2996 86
imp 2997 86
all 2998
imp 2999 86
imp 3000 86
all 3001
imp 3002 86
imp 3003 86
all 3004
imp 3005 86
imp 3006 86
all 3007
imp 3008 86
imp 2879 3009
all 3010
all 3011
all 3012
all 3013
+ 580 304
* 1903 3015
+ 588 298
* 1815 3017
+ 3016 3018
+ 2395 3019
+ 3020 17
* 1815 3015
* 1903 3017
+ 3022 3023
+ 2401 3024
+ 3025 104
= 3021 3026
+ 551 329
+ 3028 2408
+ 3029 1
+ 568 321
+ 3031 2411
+ 3032 5
= 3030 3033
imp 3034 86
imp 320 3035
imp 3036 86
imp 3037 86
imp 3027 3038
imp 3039 86
imp 3040 86
imp 290 3041
imp 3042 86
imp 3043 86
imp 288 3044
imp 3045 86
imp 3046 86
imp 278 3047
imp 3048 86
imp 3049 86
all 3050
imp 3051 86
imp 3052 86
all 3053
imp 3054 86
imp 3055 86
all 3056
imp 3057 86
imp 3058 86
all 3059
imp 3060 86
imp 3061 86
all 3062
imp 3063 86
imp 3064 86
all 3065
imp 3066 86
imp 3067 86
all 3068
imp 3069 86
imp 3070 86
all 3071
imp 3072 86
imp 266 3073
imp 250 3074
imp 441 3075
all 3076
all 3077
all 3078
imp 3079 86
imp 435 3080
imp 3081 86
imp 3082 86
imp 204 3083
imp 3084 86
imp 3085 86
all 3086
imp 3087 86
imp 3088 86
all 3089
imp 3090 86
* 268 2059
+ 3092 2888
v n33
+ 2746 557
* 3094 3095
+ 2750 562
* 2882 3097
+ 3096 3098
+ 3093 3099
+ 3100 17
* 205 2059
+ 3102 2880
* 2882 3095
* 3094 3097
+ 3104 3105
+ 3103 3106
+ 3107 104
= 3101 3108
+ 2731 578
* 206 2059
+ 3111 2900
+ 3110 3112
+ 3113 1
+ 2738 586
* 119 2059
+ 3116 2896
+ 3115 3117
+ 3118 5
= 3114 3119
imp 3120 86
imp 320 3121
imp 3122 86
imp 3123 86
imp 3109 3124
imp 3125 86
imp 3126 86
imp 290 3127
imp 3128 86
imp 3129 86
imp 288 3130
imp 3131 86
imp 3132 86
imp 278 3133
imp 3134 86
imp 3135 86
all 3136
imp 3137 86
imp 3138 86
all 3139
imp 3140 86
imp 3141 86
all 3142
imp 3143 86
imp 3144 86
all 3145
imp 3146 86
imp 3147 86
all 3148
imp 3149 86
imp 3150 86
all 3151
imp 3152 86
imp 3153 86
all 3154
imp 3155 86
imp 3156 86
all 3157
imp 3158 86
imp 266 3159
imp 250 3160
imp 549 3161
all 3162
all 3163
all 3164
imp 3165 86
imp 544 3166
imp 3167 86
imp 3168 86
imp 204 3169
imp 3170 86
imp 3171 86
all 3172
imp 3173 86
imp 3174 86
all 3175
imp 3176 86
* 104 297
+ 3178 2969
+ 2827 658
* 291 3180
+ 2831 663
* 293 3182
+ 3181 3183
+ 3179 3184
+ 3185 205
* 17 297
+ 3187 2962
* 293 3180
* 291 3182
+ 3189 3190
+ 3188 3191
+ 3192 268
= 3186 3193
+ 2812 681
* 5 297
+ 3196 2981
+ 3195 3197
+ 3198 119
+ 2819 689
* 1 297
+ 3201 2977
+ 3200 3202
+ 3203 206
= 3199 3204
imp 3205 86
imp 679 3206
imp 3207 86
imp 3208 86
imp 3194 3209
imp 3210 86
imp 3211 86
imp 652 3212
imp 3213 86
imp 3214 86
imp 3177 3215
imp 3216 86
imp 3217 86
all 3218
imp 3219 86
imp 3220 86
all 3221
imp 3222 86
imp 3223 86
all 3224
imp 3225 86
imp 3226 86
all 3227
imp 3228 86
imp 3091 3229
all 3230
all 3231
all 3232
all 3233
all 3234
* 1988 445
* 1903 447
+ 3236 3237
+ 2578 3238
+ 3239 17
* 1903 445
* 1988 447
+ 3241 3242
+ 2585 3243
+ 3244 104
= 3240 3245
+ 460 2593
+ 3247 1
+ 465 2597
+ 3249 5
= 3248 3250
imp 3251 86
imp 320 3252
imp 3253 86
imp 3254 86
imp 3246 3255
imp 3256 86
imp 3257 86
imp 290 3258
imp 3259 86
imp 3260 86
imp 288 3261
imp 3262 86
imp 3263 86
imp 278 3264
imp 3265 86
imp 3266 86
all 3267
imp 3268 86
imp 3269 86
all 3270
imp 3271 86
imp 3272 86
all 3273
imp 3274 86
imp 3275 86
all 3276
imp 3277 86
imp 3278 86
all 3279
imp 3280 86
imp 3281 86
all 3282
imp 3283 86
imp 3284 86
all 3285
imp 3286 86
imp 3287 86
all 3288
imp 3289 86
imp 266 3290
imp 250 3291
imp 441 3292
all 3293
all 3294
all 3295
imp 3296 86
imp 435 3297
imp 3298 86
imp 3299 86
imp 204 3300
imp 3301 86
imp 3302 86
all 3303
imp 3304 86
imp 3305 86
all 3306
imp 3307 86
* 268 2882
+ 3309 3102
v n34
* 3311 558
* 3094 563
+ 3312 3313
+ 3310 3314
+ 3315 17
* 205 2882
+ 3317 3092
* 3094 558
* 3311 563
+ 3319 3320
+ 3318 3321
+ 3322 104
= 3316 3323
* 206 2882
+ 3325 3116
+ 579 3326
+ 3327 1
* 119 2882
+ 3329 3111
+ 587 3330
+ 3331 5
= 3328 3332
imp 3333 86
imp 320 3334
imp 3335 86
imp 3336 86
imp 3324 3337
imp 3338 86
imp 3339 86
imp 290 3340
imp 3341 86
imp 3342 86
imp 288 3343
imp 3344 86
imp 3345 86
imp 278 3346
imp 3347 86
imp 3348 86
all 3349
imp 3350 86
imp 3351 86
all 3352
imp 3353 86
imp 3354 86
all 3355
imp 3356 86
imp 3357 86
all 3358
imp 3359 86
imp 3360 86
all 3361
imp 3362 86
imp 3363 86
all 3364
imp 3365 86
imp 3366 86
all 3367
imp 3368 86
imp 3369 86
all 3370
imp 3371 86
imp 266 3372
imp 250 3373
imp 549 3374
all 3375
all 3376
all 3377
imp 3378 86
imp 544 3379
imp 3380 86
imp 3381 86
imp 204 3382
imp 3383 86
imp 3384 86
all 3385
imp 3386 86
imp 3387 86
all 3388
imp 3389 86
* 104 293
+ 3391 3187
* 303 659
* 291 664
+ 3393 3394
+ 3392 3395
+ 3396 205
* 17 293
+ 3398 3178
* 291 659
* 303 664
+ 3400 3401
+ 3399 3402
+ 3403 268
= 3397 3404
* 5 293
+ 3406 3201
+ 682 3407
+ 3408 119
* 1 293
+ 3410 3196
+ 690 3411
+ 3412 206
= 3409 3413
imp 3414 86
imp 679 3415
imp 3416 86
imp 3417 86
imp 3405 3418
imp 3419 86
imp 3420 86
imp 652 3421
imp 3422 86
imp 3423 86
imp 3390 3424
imp 3425 86
imp 3426 86
all 3427
imp 3428 86
imp 3429 86
all 3430
imp 3431 86
imp 3432 86
all 3433
imp 3434 86
imp 3435 86
all 3436
imp 3437 86
imp 3308 3438
all 3439
all 3440
all 3441
all 3442
all 3443
all 3444
+ 2731 311
* 2059 445
+ 3447 3242
+ 3446 3448
+ 3449 17
+ 2738 292
* 2059 447
+ 3236 3452
+ 3451 3453
+ 3454 104
= 3450 3455
+ 2746 332
+ 460 3457
+ 3458 1
+ 2750 324
+ 465 3460
+ 3461 5
= 3459 3462
imp 3463 86
imp 320 3464
imp 3465 86
imp 3466 86
imp 3456 3467
imp 3468 86
imp 3469 86
imp 290 3470
imp 3471 86
imp 3472 86
imp 288 3473
imp 3474 86
imp 3475 86
imp 278 3476
imp 3477 86
imp 3478 86
all 3479
imp 3480 86
imp 3481 86
all 3482
imp 3483 86
imp 3484 86
all 3485
imp 3486 86
imp 3487 86
all 3488
imp 3489 86
imp 3490 86
all 3491
imp 3492 86
imp 3493 86
all 3494
imp 3495 86
imp 3496 86
all 3497
imp 3498 86
imp 3499 86
all 3500
imp 3501 86
imp 266 3502
imp 250 3503
imp 441 3504
all 3505
all 3506
all 3507
imp 3508 86
imp 435 3509
imp 3510 86
imp 3511 86
imp 204 3512
imp 3513 86
imp 3514 86
all 3515
imp 3516 86
imp 3517 86
all 3518
imp 3519 86
* 268 3094
+ 3521 553
v n35
* 3523 558
+ 3524 3320
+ 3522 3525
+ 3526 17
* 205 3094
+ 3528 569
* 3523 563
+ 3312 3530
+ 3529 3531
+ 3532 104
= 3527 3533
* 206 3094
+ 3535 581
+ 579 3536
+ 3537 1
* 119 3094
+ 3539 589
+ 587 3540
+ 3541 5
= 3538 3542
imp 3543 86
imp 320 3544
imp 3545 86
imp 3546 86
imp 3534 3547
imp 3548 86
imp 3549 86
imp 290 3550
imp 3551 86
imp 3552 86
imp 288 3553
imp 3554 86
imp 3555 86
imp 278 3556
imp 3557 86
imp 3558 86
all 3559
imp 3560 86
imp 3561 86
all 3562
imp 3563 86
imp 3564 86
all 3565
imp 3566 86
imp 3567 86
all 3568
imp 3569 86
imp 3570 86
all 3571
imp 3572 86
imp 3573 86
all 3574
imp 3575 86
imp 3576 86
all 3577
imp 3578 86
imp 3579 86
all 3580
imp 3581 86
imp 266 3582
imp 250 3583
imp 549 3584
all 3585
all 3586
all 3587
imp 3588 86
imp 544 3589
imp 3590 86
imp 3591 86
imp 204 3592
imp 3593 86
imp 3594 86
all 3595
imp 3596 86
imp 3597 86
all 3598
imp 3599 86
* 104 291
+ 3601 655
* 296 659
+ 3603 3401
+ 3602 3604
+ 3605 205
* 17 291
+ 3607 670
* 296 664
+ 3393 3609
+ 3608 3610
+ 3611 268
= 3606 3612
* 5 291
+ 3614 684
+ 682 3615
+ 3616 119
* 1 291
+ 3618 692
+ 690 3619
+ 3620 206
= 3617 3621
imp 3622 86
imp 679 3623
imp 3624 86
imp 3625 86
imp 3613 3626
imp 3627 86
imp 3628 86
imp 652 3629
imp 3630 86
imp 3631 86
imp 3600 3632
imp 3633 86
imp 3634 86
all 3635
imp 3636 86
imp 3637 86
all 3638
imp 3639 86
imp 3640 86
all 3641
imp 3642 86
imp 3643 86
all 3644
imp 3645 86
imp 3520 3646
all 3647
all 3648
all 3649
all 3650
all 3651
all 3652
all 3653
* 2882 445
+ 3655 3452
+ 443 3656
+ 3657 17
* 2882 447
+ 3447 3659
+ 453 3660
+ 3661 104
= 3658 3662
imp 3663 474
imp 3664 86
imp 3665 86
imp 290 3666
imp 3667 86
imp 3668 86
imp 288 3669
imp 3670 86
imp 3671 86
imp 278 3672
imp 3673 86
imp 3674 86
all 3675
imp 3676 86
imp 3677 86
all 3678
imp 3679 86
imp 3680 86
all 3681
imp 3682 86
imp 3683 86
all 3684
imp 3685 86
imp 3686 86
all 3687
imp 3688 86
imp 3689 86
all 3690
imp 3691 86
imp 3692 86
all 3693
imp 3694 86
imp 3695 86
all 3696
imp 3697 86
imp 266 3698
imp 250 3699
imp 441 3700
all 3701
all 3702
all 3703
imp 3704 86
imp 435 3705
imp 3706 86
imp 3707 86
imp 204 3708
imp 3709 86
imp 3710 86
all 3711
imp 3712 86
imp 3713 86
all 3714
imp 3715 86
v n36
* 3717 558
+ 3718 3530
+ 554 3719
+ 3720 17
* 3717 563
+ 3524 3722
+ 570 3723
+ 3724 104
= 3721 3725
imp 3726 597
imp 3727 86
imp 3728 86
imp 290 3729
imp 3730 86
imp 3731 86
imp 288 3732
imp 3733 86
imp 3734 86
imp 278 3735
imp 3736 86
imp 3737 86
all 3738
imp 3739 86
imp 3740 86
all 3741
imp 3742 86
imp 3743 86
all 3744
imp 3745 86
imp 3746 86
all 3747
imp 3748 86
imp 3749 86
all 3750
imp 3751 86
imp 3752 86
all 3753
imp 3754 86
imp 3755 86
all 3756
imp 3757 86
imp 3758 86
all 3759
imp 3760 86
imp 266 3761
imp 250 3762
imp 549 3763
all 3764
all 3765
all 3766
imp 3767 86
imp 544 3768
imp 3769 86
imp 3770 86
imp 204 3771
imp 3772 86
imp 3773 86
all 3774
imp 3775 86
imp 3776 86
all 3777
imp 3778 86
* 444 659
+ 3780 3609
+ 656 3781
+ 3782 205
* 444 664
+ 3603 3784
+ 671 3785
+ 3786 268
= 3783 3787
imp 3788 700
imp 3789 86
imp 3790 86
imp 652 3791
imp 3792 86
imp 3793 86
imp 3779 3794
imp 3795 86
imp 3796 86
all 3797
imp 3798 86
imp 3799 86
all 3800
imp 3801 86
imp 3802 86
all 3803
imp 3804 86
imp 3805 86
all 3806
imp 3807 86
imp 3716 3808
all 3809
all 3810
all 3811
all 3812
all 3813
all 3814
all 3815
all 3816
* 3094 445
+ 3818 448
+ 443 3819
+ 3820 17
* 3094 447
+ 454 3822
+ 453 3823
+ 3824 104
= 3821 3825
imp 3826 474
imp 3827 86
imp 3828 86
imp 290 3829
imp 3830 86
imp 3831 86
imp 288 3832
imp 3833 86
imp 3834 86
imp 278 3835
imp 3836 86
imp 3837 86
all 3838
imp 3839 86
imp 3840 86
all 3841
imp 3842 86
imp 3843 86
all 3844
imp 3845 86
imp 3846 86
all 3847
imp 3848 86
imp 3849 86
all 3850
imp 3851 86
imp 3852 86
all 3853
imp 3854 86
imp 3855 86
all 3856
imp 3857 86
imp 3858 86
all 3859
imp 3860 86
imp 266 3861
imp 250 3862
imp 441 3863
all 3864
all 3865
all 3866
imp 3867 86
imp 435 3868
imp 3869 86
imp 3870 86
imp 204 3871
imp 3872 86
imp 3873 86
all 3874
imp 3875 86
imp 3876 86
all 3877
imp 3878 86
v n37
* 3880 558
+ 3881 564
+ 554 3882
+ 3883 17
* 3880 563
+ 571 3885
+ 570 3886
+ 3887 104
= 3884 3888
imp 3889 597
imp 3890 86
imp 3891 86
imp 290 3892
imp 3893 86
imp 3894 86
imp 288 3895
imp 3896 86
imp 3897 86
imp 278 3898
imp 3899 86
imp 3900 86
all 3901
imp 3902 86
imp 3903 86
all 3904
imp 3905 86
imp 3906 86
all 3907
imp 3908 86
imp 3909 86
all 3910
imp 3911 86
imp 3912 86
all 3913
imp 3914 86
imp 3915 86
all 3916
imp 3917 86
imp 3918 86
all 3919
imp 3920 86
imp 3921 86
all 3922
imp 3923 86
imp 266 3924
imp 250 3925
imp 549 3926
all 3927
all 3928
all 3929
imp 3930 86
imp 544 3931
imp 3932 86
imp 3933 86
imp 204 3934
imp 3935 86
imp 3936 86
all 3937
imp 3938 86
imp 3939 86
all 3940
imp 3941 86
* 552 659
+ 3943 665
+ 656 3944
+ 3945 205
* 552 664
+ 672 3947
+ 671 3948
+ 3949 268
= 3946 3950
imp 3951 700
imp 3952 86
imp 3953 86
imp 652 3954
imp 3955 86
imp 3956 86
imp 3942 3957
imp 3958 86
imp 3959 86
all 3960
imp 3961 86
imp 3962 86
all 3963
imp 3964 86
imp 3965 86
all 3966
imp 3967 86
imp 3968 86
all 3969
imp 3970 86
imp 3879 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
all 3979
all 3980
spec 731 436 2131
spec 3981 267 3982
spec 3817 279 3983
spec 3654 268 3984
spec 3445 205 3985
spec 3235 206 3986
spec 3014 119 3987
spec 2863 104 3988
spec 2710 17 3989
spec 2521 5 3990
spec 2336 1 3991
mp 527 3992 1337
s 205
+ 3994 1
= 3995 268
imp 3996 86
all 3997
imp 3998 86
* 661 993
* 545 995
+ 4000 4001
+ 990 4002
+ 4003 0
* 545 993
* 661 995
+ 4005 4006
+ 1001 4007
+ 4008 51
= 4004 4009
imp 4010 86
imp 320 4011
imp 4012 86
imp 4013 86
imp 290 4014
imp 4015 86
* 661 283
+ 281 4017
* 545 283
+ 51 4019
= 4018 4020
+ 653 528
* 4022 4022
* 661 734
+ 4023 4024
* 545 734
+ 51 4026
= 4025 4027
+ 2283 801
+ 655 657
* 545 4030
+ 692 688
* 2203 4032
+ 4031 4033
+ 4029 4034
s 4035
+ 4036 1
* 119 661
+ 4038 654
* 2203 4030
* 545 4032
+ 4040 4041
+ 4039 4042
= 4037 4043
imp 4044 86
all 4045
imp 4046 86
+ 4043 1
+ 4035 279
= 4048 4049
* 119 545
* 206 661
+ 4051 4052
* 2203 656
* 2390 671
+ 4054 4055
+ 4053 4056
s 4057
+ 4058 1
* 206 545
+ 4060 4038
* 2390 656
* 2203 671
+ 4062 4063
+ 4061 4064
= 4059 4065
imp 4066 86
all 4067
imp 4068 86
= 7 267
imp 4070 86
all 4071
imp 4072 86
imp 4069 4073
imp 4050 4074
+ 4065 1
+ 4057 5
= 4076 4077
* 206 2203
* 205 545
+ 4079 4080
* 2390 4039
* 299 4029
+ 4082 4083
+ 4081 4084
s 4085
+ 4086 1
* 205 2203
+ 4088 4060
* 299 4039
* 2390 4029
+ 4090 4091
+ 4089 4092
= 4087 4093
imp 4094 86
all 4095
imp 4096 86
imp 4097 1150
imp 4078 4098
all 4099
+ 4093 1
= 4101 18
* 268 2390
+ 4103 4088
* 297 4061
* 299 4053
+ 4105 4106
+ 4104 4107
= 231 4108
imp 4109 86
all 4110
imp 4111 86
imp 4112 1150
imp 4102 4113
all 4114
all 4115
spec 1180 667 1337
spec 4116 675 4117
spec 4100 268 4118
spec 4075 205 4119
mp 677 4120 1337
+ 2187 1
= 4122 661
imp 4123 86
all 4124
imp 4125 86
* 436 267
= 4127 0
* 653 528
= 4129 0
* 545 661
= 4131 0
* 2203 545
= 4133 0
* 119 104
= 4135 0
= 66 0
* 661 653
= 4138 0
* 528 1
= 4140 0
* 18 18
* 545 4142
+ 211 4143
* 2203 4142
+ 51 4145
= 4144 4146
+ 661 653
* 4148 4148
+ 528 1
* 4150 4150
* 545 4151
+ 4149 4152
* 2203 4151
+ 51 4154
= 4153 4155
+ 2374 1
= 4157 545
imp 4158 86
all 4159
imp 4160 86
+ 654 66
* 2203 4162
+ 669 1103
* 2390 4164
+ 4163 4165
+ 4053 4166
s 4167
+ 4168 1
* 2390 4162
* 2203 4164
+ 4170 4171
+ 4061 4172
= 4169 4173
imp 4174 86
all 4175
imp 4176 86
imp 4161 4177
imp 1336 4178
imp 4156 4179
imp 4147 4180
imp 4141 4181
imp 4139 4182
imp 4137 4183
imp 4136 4184
imp 4134 4185
* 2390 2203
= 4187 0
* 2203 281
+ 273 4189
* 2390 281
+ 51 4191
= 4190 4192
+ 545 661
* 4194 4194
* 2203 283
+ 4195 4196
* 2390 283
+ 51 4198
= 4197 4199
+ 832 1
= 4201 2203
imp 4202 86
all 4203
imp 4204 86
* 119 17
+ 4206 1103
* 2390 4207
+ 289 1100
* 299 4209
+ 4208 4210
+ 4081 4211
s 4212
+ 4213 1
* 299 4207
* 2390 4209
+ 4215 4216
+ 4089 4217
= 4214 4218
imp 4219 86
all 4220
imp 4221 86
imp 4205 4222
imp 1274 4223
imp 4200 4224
imp 4193 4225
imp 320 4226
imp 4132 4227
imp 290 4228
imp 679 4229
imp 4188 4230
all 4231
* 299 2390
= 4233 0
* 205 206
= 4235 0
* 2203 17
= 4237 0
* 2390 211
+ 208 4239
* 299 211
+ 51 4241
= 4240 4242
+ 2203 17
* 4244 4244
+ 4245 4198
* 299 283
+ 51 4247
= 4246 4248
* 205 2390
+ 4250 1114
+ 1232 1100
* 299 4252
+ 4206 1094
* 297 4254
+ 4253 4255
+ 4251 4256
s 4257
+ 4258 1
+ 4103 1118
* 297 4252
* 299 4254
+ 4261 4262
+ 4260 4263
= 4259 4264
imp 4265 86
all 4266
imp 4267 86
imp 2394 4268
imp 3999 4269
imp 4249 4270
imp 4243 4271
imp 320 4272
imp 4238 4273
imp 4136 4274
imp 4236 4275
imp 4234 4276
all 4277
all 4278
* 297 299
= 4280 0
* 299 273
+ 270 4282
* 297 273
+ 51 4284
= 4283 4285
+ 281 4247
* 297 283
+ 51 4288
= 4287 4289
* 297 1230
* 293 1234
+ 4291 4292
+ 1229 4293
s 4294
+ 4295 1
* 293 1230
* 297 1234
+ 4297 4298
+ 1241 4299
= 4296 4300
imp 4301 86
all 4302
imp 4303 86
imp 1175 4304
imp 1198 4305
imp 4290 4306
imp 4286 4307
imp 320 4308
imp 290 4309
imp 679 4310
imp 652 4311
imp 4281 4312
all 4313
all 4314
all 4315
* 293 297
= 4317 0
+ 205 119
* 4319 4319
* 297 4320
+ 737 4321
* 293 4320
+ 51 4323
= 4322 4324
+ 281 4288
* 293 283
+ 51 4327
= 4326 4328
+ 2150 1
= 4330 267
imp 4331 86
all 4332
imp 4333 86
* 267 104
+ 1240 4335
+ 1119 1094
* 293 4337
+ 1232 1282
* 291 4339
+ 4338 4340
+ 4336 4341
s 4342
+ 4343 1
* 267 119
+ 4345 1228
* 291 4337
* 293 4339
+ 4347 4348
+ 4346 4349
= 4344 4350
imp 4351 86
all 4352
imp 4353 86
imp 1175 4354
imp 4334 4355
imp 4329 4356
imp 4325 4357
imp 320 4358
imp 290 4359
imp 2300 4360
imp 2282 4361
imp 4318 4362
all 4363
all 4364
all 4365
all 4366
* 291 293
= 4368 0
+ 267 279
* 4370 4370
* 293 273
+ 4371 4372
* 291 273
+ 51 4374
= 4373 4375
+ 281 4327
* 291 283
+ 51 4378
= 4377 4379
+ 2337 1
= 4381 436
imp 4382 86
all 4383
imp 4384 86
* 436 104
+ 4345 4386
* 291 1230
* 303 1234
+ 4388 4389
+ 4387 4390
s 4391
+ 4392 1
* 436 119
+ 4394 4335
* 303 1230
* 291 1234
+ 4396 4397
+ 4395 4398
= 4393 4399
imp 4400 86
all 4401
imp 4402 86
imp 1175 4403
imp 4385 4404
imp 4380 4405
imp 4376 4406
imp 320 4407
imp 290 4408
imp 679 4409
imp 1183 4410
imp 4369 4411
all 4412
all 4413
all 4414
all 4415
all 4416
* 303 291
= 4418 0
+ 436 205
* 4420 4420
+ 4421 4374
* 303 273
+ 51 4423
= 4422 4424
+ 281 4378
* 303 283
+ 51 4427
= 4426 4428
= 1194 528
imp 4430 86
all 4431
imp 4432 86
* 528 104
+ 1227 4434
* 296 1234
+ 4396 4436
+ 4435 4437
s 4438
+ 4439 1
* 528 119
+ 4441 1114
* 296 1230
+ 4443 4389
+ 4442 4444
= 4440 4445
imp 4446 86
all 4447
imp 4448 86
imp 1175 4449
imp 4433 4450
imp 4429 4451
imp 4425 4452
imp 320 4453
imp 290 4454
imp 679 4455
imp 2659 4456
imp 4419 4457
all 4458
all 4459
all 4460
all 4461
all 4462
all 4463
* 296 303
= 4465 0
+ 270 4423
* 296 273
+ 51 4468
= 4467 4469
+ 281 4427
* 296 283
+ 51 4472
= 4471 4473
* 444 1234
+ 4443 4475
+ 1229 4476
s 4477
+ 4478 1
* 444 1230
+ 4480 4436
+ 1241 4481
= 4479 4482
imp 4483 86
all 4484
imp 4485 86
imp 1175 4486
imp 1198 4487
imp 4474 4488
imp 4470 4489
imp 320 4490
imp 290 4491
imp 679 4492
imp 652 4493
imp 4466 4494
all 4495
all 4496
all 4497
all 4498
all 4499
all 4500
all 4501
* 444 279
= 4503 0
* 444 273
+ 51 4505
= 1185 4506
* 444 283
+ 51 4508
= 1190 4509
* 552 1234
+ 1231 4511
+ 1229 4512
s 4513
+ 4514 1
* 552 1230
+ 4516 1243
+ 1241 4517
= 4515 4518
imp 4519 86
all 4520
imp 4521 86
imp 1175 4522
imp 1198 4523
imp 4510 4524
imp 4507 4525
imp 320 4526
imp 290 4527
imp 679 4528
imp 652 4529
imp 4504 4530
all 4531
all 4532
all 4533
all 4534
all 4535
all 4536
all 4537
all 4538
mp 1313 1337 1337
spec 1267 545 4540
spec 4539 661 4541
spec 4502 104 4542
spec 4464 17 4543
spec 4417 5 4544
spec 4367 1 4545
spec 4316 653 4546
spec 4279 528 4547
spec 4232 436 4548
spec 4186 267 4549
mp 4132 4550 1337
mp 290 4551 1337
mp 320 4552 1337
mp 4130 4553 1337
mp 4128 4554 1337
mp 4021 4555 1337
mp 4028 4556 1337
mp 1175 4557 1337
mp 4126 4558 1337
mp 4047 4121 4559
intro 4560
mp 696 1337 1337
intro 4562
intro 4563
mp 698 1337 4564
intro 4565
dne 4566
mp 696 4561 4567
intro 4568
mp 679 1337 1337
intro 4570
intro 4571
mp 698 1337 4572
intro 4573
dne 4574
mp 679 4569 4575
intro 4576
mp 699 1337 1337
intro 4578
intro 4579
mp 701 1337 4580
intro 4581
dne 4582
mp 699 4577 4583
intro 4584
mp 677 1337 1337
intro 4586
intro 4587
mp 701 1337 4588
intro 4589
dne 4590
mp 677 4585 4591
intro 4592
mp 702 1337 1337
intro 4594
intro 4595
mp 704 1337 4596
intro 4597
dne 4598
mp 702 4593 4599
intro 4600
mp 652 1337 1337
intro 4602
intro 4603
mp 704 1337 4604
intro 4605
dne 4606
mp 652 4601 4607
intro 4608
mp 705 4609 1337
intro 4610
* 653 653
* 528 528
+ 4612 4613
* 436 436
* 267 267
+ 4615 4616
* 661 4617
* 267 436
+ 4619 4127
* 545 4620
+ 4618 4621
+ 4614 4622
+ 4623 0
* 528 653
+ 4625 4129
* 545 4617
* 661 4620
+ 4627 4628
+ 4626 4629
+ 4630 51
= 4624 4631
* 661 661
+ 4633 4612
+ 4613 992
* 545 4635
+ 684 4140
* 2203 4637
+ 4636 4638
+ 4634 4639
+ 4640 0
* 653 661
+ 4642 4138
* 2203 4635
* 545 4637
+ 4644 4645
+ 4643 4646
+ 4647 51
= 4641 4648
imp 4649 4156
imp 4141 4650
imp 4139 4651
* 545 545
+ 4653 4633
* 2203 993
* 2390 995
+ 4655 4656
+ 4654 4657
+ 4658 0
* 661 545
+ 4660 4131
* 2390 993
* 2203 995
+ 4662 4663
+ 4661 4664
+ 4665 51
= 4659 4666
imp 4667 4200
imp 320 4668
imp 4132 4669
all 4670
* 2203 2203
+ 4672 989
* 299 995
+ 4662 4674
+ 4673 4675
+ 4676 0
+ 2667 4237
* 299 993
+ 4679 4656
+ 4678 4680
+ 4681 51
= 4677 4682
imp 4683 4249
imp 320 4684
imp 4238 4685
all 4686
all 4687
* 297 995
+ 4679 4689
+ 990 4690
+ 4691 0
* 297 993
+ 4693 4674
+ 1001 4694
+ 4695 51
= 4692 4696
imp 4697 4290
imp 320 4698
imp 290 4699
all 4700
all 4701
all 4702
* 293 995
+ 994 4704
+ 990 4705
+ 4706 0
* 293 993
+ 4708 1003
+ 1001 4709
+ 4710 51
= 4707 4711
= 1134 4328
imp 4712 4713
imp 320 4714
imp 290 4715
all 4716
all 4717
all 4718
all 4719
spec 1145 545 1337
spec 4720 661 4721
spec 4703 653 4722
spec 4688 528 4723
spec 4671 436 4724
spec 4652 267 4725
mp 4130 4726 1337
mp 4128 4727 1337
mp 4632 4728 1337
mp 4028 4611 4729
intro 4730
= 67 0
* 119 119
+ 4733 988
+ 989 992
* 545 4735
* 1 17
+ 4737 67
* 2203 4738
+ 4736 4739
+ 4734 4740
+ 4741 0
* 104 119
+ 4743 4135
* 2203 4735
* 545 4738
+ 4745 4746
+ 4744 4747
+ 4748 51
= 4742 4749
* 25 25
* 545 4751
+ 211 4752
* 2203 4751
+ 51 4754
= 4753 4755
imp 4750 4756
imp 4732 4757
imp 4136 4758
* 206 206
+ 4760 4733
+ 4761 4657
+ 4762 0
* 119 206
+ 4764 678
+ 4765 4664
+ 4766 51
= 4763 4767
+ 273 4196
= 4769 4199
imp 4768 4770
imp 320 4771
imp 679 4772
all 4773
= 1115 0
* 205 205
+ 4776 989
+ 4777 4675
+ 4778 0
* 17 205
+ 4780 1115
+ 4781 4680
+ 4782 51
= 4779 4783
* 1060 1060
+ 4785 4198
= 4786 4248
imp 4784 4787
imp 320 4788
imp 4775 4789
all 4790
all 4791
spec 4703 104 4722
spec 4792 17 4793
spec 4774 5 4794
spec 4759 1 4795
mp 290 4796 1337
mp 320 4797 1337
mp 4010 4798 1337
mp 4021 4731 4799
intro 4800
mp 4010 1337 1337
intro 4802
intro 4803
mp 4012 1337 4804
intro 4805
dne 4806
mp 4010 4801 4807
intro 4808
mp 320 1337 1337
intro 4810
intro 4811
mp 4012 1337 4812
intro 4813
dne 4814
mp 320 4809 4815
intro 4816
mp 4013 1337 1337
intro 4818
intro 4819
mp 4015 1337 4820
intro 4821
dne 4822
mp 4013 4817 4823
intro 4824
mp 290 1337 1337
intro 4826
intro 4827
mp 4015 1337 4828
intro 4829
dne 4830
mp 290 4825 4831
intro 4832
= 1408 2189
imp 4834 86
all 4835
imp 4836 86
+ 2194 1406
= 17 4838
imp 4839 86
all 4840
imp 4841 86
imp 4842 86
imp 4837 4843
imp 4844 86
imp 4845 2269
imp 4846 86
imp 4847 86
imp 204 4848
imp 4849 86
imp 4850 86
all 4851
imp 4852 86
imp 4853 86
all 4854
imp 4855 86
imp 4750 86
imp 4732 4857
imp 4858 86
imp 4859 86
imp 4136 4860
imp 4861 86
imp 4856 4862
= 1452 2376
imp 4864 86
all 4865
imp 4866 86
+ 2381 1450
= 17 4868
imp 4869 86
all 4870
imp 4871 86
imp 4872 86
imp 4867 4873
imp 4874 86
imp 4875 2460
imp 4876 86
imp 4877 86
imp 204 4878
imp 4879 86
imp 4880 86
all 4881
imp 4882 86
imp 4883 86
all 4884
imp 4885 86
imp 4768 86
imp 320 4887
imp 4888 86
imp 4889 86
imp 679 4890
imp 4891 86
imp 4886 4892
all 4893
= 1558 2559
imp 4895 86
all 4896
imp 4897 86
+ 2564 1556
= 17 4899
imp 4900 86
all 4901
imp 4902 86
imp 4903 86
imp 4898 4904
imp 4905 86
imp 4906 2646
imp 4907 86
imp 4908 86
imp 204 4909
imp 4910 86
imp 4911 86
all 4912
imp 4913 86
imp 4914 86
all 4915
imp 4916 86
imp 4784 86
imp 320 4918
imp 4919 86
imp 4920 86
imp 4775 4921
imp 4922 86
imp 4917 4923
all 4924
all 4925
imp 4697 86
imp 320 4927
imp 4928 86
imp 4929 86
imp 290 4930
imp 4931 86
imp 2811 4932
all 4933
all 4934
all 4935
imp 888 2945
all 4937
all 4938
all 4939
imp 4940 86
imp 884 4941
imp 4942 86
imp 4943 86
imp 204 4944
imp 4945 86
imp 4946 86
all 4947
imp 4948 86
imp 4949 86
all 4950
imp 4951 86
+ 4693 4704
+ 990 4953
+ 4954 0
+ 4708 4689
+ 1001 4956
+ 4957 51
= 4955 4958
imp 4959 86
imp 320 4960
imp 4961 86
imp 4962 86
imp 290 4963
imp 4964 86
imp 4952 4965
all 4966
all 4967
all 4968
all 4969
+ 2746 304
* 3094 4971
+ 2750 298
* 2882 4973
+ 4972 4974
+ 3093 4975
+ 4976 17
* 2882 4971
* 3094 4973
+ 4978 4979
+ 3103 4980
+ 4981 104
= 4977 4982
+ 2731 329
+ 4984 3112
+ 4985 1
+ 2738 321
+ 4987 3117
+ 4988 5
= 4986 4989
imp 4990 86
imp 320 4991
imp 4992 86
imp 4993 86
imp 4983 4994
imp 4995 86
imp 4996 86
imp 290 4997
imp 4998 86
imp 4999 86
imp 288 5000
imp 5001 86
imp 5002 86
imp 278 5003
imp 5004 86
imp 5005 86
all 5006
imp 5007 86
imp 5008 86
all 5009
imp 5010 86
imp 5011 86
all 5012
imp 5013 86
imp 5014 86
all 5015
imp 5016 86
imp 5017 86
all 5018
imp 5019 86
imp 5020 86
all 5021
imp 5022 86
imp 5023 86
all 5024
imp 5025 86
imp 5026 86
all 5027
imp 5028 86
imp 266 5029
imp 250 5030
imp 888 5031
all 5032
all 5033
all 5034
imp 5035 86
imp 884 5036
imp 5037 86
imp 5038 86
imp 204 5039
imp 5040 86
imp 5041 86
all 5042
imp 5043 86
imp 5044 86
all 5045
imp 5046 86
* 291 995
+ 4708 5048
+ 990 5049
+ 5050 0
* 291 993
+ 5052 4704
+ 1001 5053
+ 5054 51
= 5051 5055
imp 5056 86
imp 320 5057
imp 5058 86
imp 5059 86
imp 290 5060
imp 5061 86
imp 5047 5062
all 5063
all 5064
all 5065
all 5066
all 5067
imp 4649 5068
imp 4141 5069
imp 4139 5070
imp 4134 5071
* 3311 445
+ 5073 3822
+ 3310 5074
+ 5075 17
* 3311 447
+ 3818 5077
+ 3318 5078
+ 5079 104
= 5076 5080
+ 460 3326
+ 5082 1
+ 465 3330
+ 5084 5
= 5083 5085
imp 5086 86
imp 320 5087
imp 5088 86
imp 5089 86
imp 5081 5090
imp 5091 86
imp 5092 86
imp 290 5093
imp 5094 86
imp 5095 86
imp 288 5096
imp 5097 86
imp 5098 86
imp 278 5099
imp 5100 86
imp 5101 86
all 5102
imp 5103 86
imp 5104 86
all 5105
imp 5106 86
imp 5107 86
all 5108
imp 5109 86
imp 5110 86
all 5111
imp 5112 86
imp 5113 86
all 5114
imp 5115 86
imp 5116 86
all 5117
imp 5118 86
imp 5119 86
all 5120
imp 5121 86
imp 5122 86
all 5123
imp 5124 86
imp 266 5125
imp 250 5126
imp 888 5127
all 5128
all 5129
all 5130
imp 5131 86
imp 884 5132
imp 5133 86
imp 5134 86
imp 204 5135
imp 5136 86
imp 5137 86
all 5138
imp 5139 86
imp 5140 86
all 5141
imp 5142 86
* 303 995
+ 5052 5144
+ 990 5145
+ 5146 0
* 303 993
+ 5148 5048
+ 1001 5149
+ 5150 51
= 5147 5151
imp 5152 86
imp 320 5153
imp 5154 86
imp 5155 86
imp 290 5156
imp 5157 86
imp 5143 5158
all 5159
all 5160
all 5161
all 5162
all 5163
imp 4667 5164
imp 320 5165
imp 4132 5166
imp 4188 5167
all 5168
+ 3521 311
* 3523 445
+ 5171 5077
+ 5170 5172
+ 5173 17
+ 3528 292
* 3523 447
+ 5073 5176
+ 5175 5177
+ 5178 104
= 5174 5179
+ 3535 332
+ 460 5181
+ 5182 1
+ 3539 324
+ 465 5184
+ 5185 5
= 5183 5186
imp 5187 86
imp 320 5188
imp 5189 86
imp 5190 86
imp 5180 5191
imp 5192 86
imp 5193 86
imp 290 5194
imp 5195 86
imp 5196 86
imp 288 5197
imp 5198 86
imp 5199 86
imp 278 5200
imp 5201 86
imp 5202 86
all 5203
imp 5204 86
imp 5205 86
all 5206
imp 5207 86
imp 5208 86
all 5209
imp 5210 86
imp 5211 86
all 5212
imp 5213 86
imp 5214 86
all 5215
imp 5216 86
imp 5217 86
all 5218
imp 5219 86
imp 5220 86
all 5221
imp 5222 86
imp 5223 86
all 5224
imp 5225 86
imp 266 5226
imp 250 5227
imp 888 5228
all 5229
all 5230
all 5231
imp 5232 86
imp 884 5233
imp 5234 86
imp 5235 86
imp 204 5236
imp 5237 86
imp 5238 86
all 5239
imp 5240 86
imp 5241 86
all 5242
imp 5243 86
* 296 995
+ 5148 5245
+ 990 5246
+ 5247 0
* 296 993
+ 5249 5144
+ 1001 5250
+ 5251 51
= 5248 5252
imp 5253 86
imp 320 5254
imp 5255 86
imp 5256 86
imp 290 5257
imp 5258 86
imp 5244 5259
all 5260
all 5261
all 5262
all 5263
all 5264
imp 4683 5265
imp 320 5266
imp 4238 5267
imp 4234 5268
all 5269
all 5270
* 3717 445
+ 5272 5176
+ 443 5273
+ 5274 17
* 3717 447
+ 5171 5276
+ 453 5277
+ 5278 104
= 5275 5279
imp 5280 474
imp 5281 86
imp 5282 86
imp 290 5283
imp 5284 86
imp 5285 86
imp 288 5286
imp 5287 86
imp 5288 86
imp 278 5289
imp 5290 86
imp 5291 86
all 5292
imp 5293 86
imp 5294 86
all 5295
imp 5296 86
imp 5297 86
all 5298
imp 5299 86
imp 5300 86
all 5301
imp 5302 86
imp 5303 86
all 5304
imp 5305 86
imp 5306 86
all 5307
imp 5308 86
imp 5309 86
all 5310
imp 5311 86
imp 5312 86
all 5313
imp 5314 86
imp 266 5315
imp 250 5316
imp 888 5317
all 5318
all 5319
all 5320
imp 5321 86
imp 884 5322
imp 5323 86
imp 5324 86
imp 204 5325
imp 5326 86
imp 5327 86
all 5328
imp 5329 86
imp 5330 86
all 5331
imp 5332 86
* 444 995
+ 5249 5334
+ 990 5335
+ 5336 0
* 444 993
+ 5338 5245
+ 1001 5339
+ 5340 51
= 5337 5341
imp 5342 86
imp 320 5343
imp 5344 86
imp 5345 86
imp 290 5346
imp 5347 86
imp 5333 5348
all 5349
all 5350
all 5351
all 5352
all 5353
imp 4697 5354
imp 320 5355
imp 290 5356
imp 4281 5357
all 5358
all 5359
all 5360
* 293 119
= 5362 0
* 3880 445
+ 5364 448
+ 443 5365
+ 5366 17
* 3880 447
+ 454 5368
+ 453 5369
+ 5370 104
= 5367 5371
imp 5372 474
imp 5373 86
imp 5374 86
imp 290 5375
imp 5376 86
imp 5377 86
imp 288 5378
imp 5379 86
imp 5380 86
imp 278 5381
imp 5382 86
imp 5383 86
all 5384
imp 5385 86
imp 5386 86
all 5387
imp 5388 86
imp 5389 86
all 5390
imp 5391 86
imp 5392 86
all 5393
imp 5394 86
imp 5395 86
all 5396
imp 5397 86
imp 5398 86
all 5399
imp 5400 86
imp 5401 86
all 5402
imp 5403 86
imp 5404 86
all 5405
imp 5406 86
imp 266 5407
imp 250 5408
imp 888 5409
all 5410
all 5411
all 5412
imp 5413 86
imp 884 5414
imp 5415 86
imp 5416 86
imp 204 5417
imp 5418 86
imp 5419 86
all 5420
imp 5421 86
imp 5422 86
all 5423
imp 5424 86
* 552 995
+ 1008 5426
+ 990 5427
+ 5428 0
* 552 993
+ 5430 1014
+ 1001 5431
+ 5432 51
= 5429 5433
imp 5434 86
imp 320 5435
imp 5436 86
imp 5437 86
imp 290 5438
imp 5439 86
imp 5425 5440
all 5441
all 5442
all 5443
all 5444
all 5445
imp 4712 5446
imp 320 5447
imp 290 5448
imp 5363 5449
all 5450
all 5451
all 5452
all 5453
mp 1040 1337 1337
spec 1039 545 5455
spec 5454 661 5456
spec 5361 653 5457
spec 5271 528 5458
spec 5169 436 5459
spec 5072 267 5460
mp 4132 5461 1337
mp 4130 5462 1337
mp 4128 5463 1337
mp 4632 5464 1337
spec 4970 279 5465
spec 4936 104 5466
spec 4926 17 5467
spec 4894 5 5468
spec 4863 1 5469
mp 650 5470 1337
mp 4016 4833 5471
intro 5472
imp 4856 1336
imp 4886 1274
all 5475
= 231 268
imp 5477 86
all 5478
imp 5479 86
imp 4917 5480
all 5481
all 5482
imp 2811 1175
all 5484
all 5485
all 5486
spec 5487 104 1337
spec 5483 17 5488
spec 5476 5 5489
spec 5474 1 5490
mp 650 5491 1337
mp 1175 5473 5492
intro 5493
mp 705 1337 1337
intro 5495
intro 5496
mp 707 1337 5497
intro 5498
dne 5499
mp 705 5494 5500
intro 5501
mp 650 1337 1337
intro 5503
intro 5504
mp 707 1337 5505
intro 5506
dne 5507
mp 650 5502 5508
intro 5509
mp 708 5510 1337
mp 1198 1337 5511
intro 5512
gen 5513
mp 710 1337 5514
intro 5515
dne 5516
mp 3999 1337 5517
intro 5518
gen 5519
mp 713 1337 5520
intro 5521
dne 5522
mp 1274 1337 5523
intro 5524
gen 5525
mp 716 1337 5526
intro 5527
dne 5528
mp 1336 1337 5529
intro 5530
gen 5531
mp 719 3993 5532
intro 5533
dne 5534
intro 5535
gen 5536
gen 5537
gen 5538
gen 5539
intro 5540
gen 5541
mp 1326 2149 5542
intro 5543
intro 5544
intro 5545
intro 5546
intro 5547
gen 5548
gen 5549
gen 5550
gen 5551
gen 5552
gen 5553
intro 5554
intro 5555
intro 5556
intro 5557
mp 1310 1337 1337
intro 5559
intro 5560
mp 1312 1337 5561
intro 5562
dne 5563
mp 1268 1337 1337
intro 5565
intro 5566
mp 1309 5564 5567
intro 5568
dne 5569
intro 5570
mp 1314 5558 5571
intro 5572
imp 113 86
= 7 104
imp 5575 86
all 5576
imp 5577 86
imp 5574 5578
spec 1152 5 1337
spec 5579 1 5580
s 280
+ 5582 1
= 5583 280
imp 5584 86
all 5585
imp 5586 86
spec 151 18 1337
+ 1046 1
= 5589 280
imp 5590 86
all 5591
imp 5592 86
= 5583 1046
imp 5594 86
all 5595
imp 5596 86
s 210
+ 5598 1
= 5599 1042
imp 5600 86
all 5601
imp 5602 86
+ 1042 1
= 5604 5
imp 5605 86
all 5606
imp 5607 86
= 5599 5
imp 5609 86
all 5610
imp 5611 86
imp 5608 5612
imp 5603 5613
s 272
+ 5615 1
= 5616 17
imp 5617 86
all 5618
imp 5619 86
= 5616 5
imp 5621 86
all 5622
imp 5623 86
imp 100 5624
imp 5620 5625
all 5626
s 18
spec 117 5628 1337
spec 5627 105 5629
spec 5614 18 5630
= 5599 1061
imp 5632 86
all 5633
imp 5634 86
imp 113 5635
imp 1336 5636
s 1042
+ 5638 1
+ 205 5
= 5639 5640
imp 5641 86
all 5642
imp 5643 86
imp 100 5644
imp 1274 5645
all 5646
= 3995 104
imp 5648 86
all 5649
imp 5650 86
s 1060
+ 5652 1
= 5653 127
imp 5654 86
all 5655
imp 5656 86
imp 100 5657
imp 5651 5658
all 5659
all 5660
spec 1170 17 1337
spec 5661 104 5662
spec 5647 5 5663
spec 5637 1 5664
mp 1175 5665 1337
mp 100 5666 1337
mp 5597 5631 5667
= 1046 1
imp 5669 5608
spec 102 105 1337
spec 5670 18 5671
mp 1044 5672 1337
mp 5593 5668 5673
mp 5587 5588 5674
intro 5675
mp 162 5581 5676
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 1181 5573 5683
intro 5684
+ 1154 17
+ 5686 1
= 5687 127
imp 5688 86
all 5689
imp 5690 86
= 1161 5686
imp 5692 86
all 5693
imp 5694 86
s 1401
+ 5696 1
+ 1269 104
= 5697 5698
imp 5699 86
all 5700
imp 5701 86
+ 5698 1
= 5703 5
imp 5704 86
all 5705
imp 5706 86
= 5697 5
imp 5708 86
all 5709
imp 5710 86
imp 5707 5711
imp 5702 5712
s 4319
+ 5714 1
= 5715 17
imp 5716 86
all 5717
imp 5718 86
= 5715 5
imp 5720 86
all 5721
imp 5722 86
imp 100 5723
imp 5719 5724
all 5725
+ 230 5
s 127
spec 117 5728 1337
spec 5726 5727 5729
spec 5713 25 5730
= 5728 5727
= 1160 1
imp 5733 5711
spec 102 5728 1337
spec 5734 5727 5735
= 1 5686
s 120
= 1155 5738
spec 11 104 1337
spec 5739 5 5740
refl 5727
law 5742
subst 5737 5727 5728 5741 5743
mp 5732 5736 5744
mp 5695 5731 5745
= 1270 119
imp 5747 86
all 5748
imp 5749 86
= 5703 1046
imp 5751 86
all 5752
imp 5753 86
imp 113 5754
imp 5750 5755
= 3995 206
imp 5757 86
all 5758
imp 5759 86
+ 3994 17
+ 5761 1
= 5762 1061
imp 5763 86
all 5764
imp 5765 86
imp 100 5766
imp 5760 5767
all 5768
= 1194 104
imp 5770 86
all 5771
imp 5772 86
+ 419 17
+ 5774 1
= 5775 127
imp 5776 86
all 5777
imp 5778 86
imp 100 5779
imp 5773 5780
all 5781
all 5782
spec 136 230 1337
spec 5783 17 5784
spec 5769 5 5785
spec 5756 1 5786
mp 1159 5787 1337
mp 100 5788 1337
mp 5691 5746 5789
intro 5790
intro 5791
gen 5792
gen 5793
gen 5794
gen 5795
mp 1171 5685 5796
intro 5797
= 1 5
imp 5799 86
spec 177 1 1337
spec 176 5 5801
= 8 104
imp 5803 86
all 5804
imp 5805 86
imp 5574 5806
spec 168 5 1337
spec 5807 1 5808
mp 162 5809 1337
mp 166 5802 5810
= 17 1
imp 5812 113
spec 102 5 1337
spec 5813 1 5814
refl 1
law 5816
subst 5799 1 5 1337 5817
mp 96 5815 5818
mp 100 1337 5819
intro 5820
mp 5800 5811 5821
intro 5822
gen 5823
gen 5824
mp 1153 5798 5825
intro 5826
* 206 4142
+ 211 5828
= 5829 1
* 206 0
+ 1133 5831
+ 281 5832
+ 5833 0
* 205 0
+ 5828 5835
+ 211 5836
+ 5837 0
= 5838 1
* 119 0
+ 1135 5840
+ 0 5841
+ 5842 51
* 205 4142
+ 5844 5831
+ 0 5845
+ 5846 51
= 5847 1
* 1 206
* 1 5849
* 5 206
* 1 5851
* 5 5851
+ 5852 5853
+ 5852 5854
+ 5850 5855
+ 51 5856
+ 51 5844
= 1 5858
= 5858 1342
= 5844 1
+ 61 991
+ 61 5862
+ 992 5863
* 206 5864
* 5 17
+ 5866 989
+ 5866 5867
+ 991 5868
* 205 5869
= 5870 1
* 206 992
* 206 5863
+ 5872 5873
* 205 991
* 205 5868
+ 5875 5876
= 5877 1
+ 5850 5873
* 5 205
* 5 5880
+ 5881 5876
+ 5881 1
= 5882 5883
= 5876 1
* 206 61
* 206 5862
+ 5886 5887
* 205 5866
* 205 5867
+ 5889 5890
= 5891 1
+ 5852 5887
* 5 4780
+ 5894 5890
+ 5894 1
= 5895 5896
= 5890 1
* 206 991
+ 5886 5899
* 205 989
+ 5889 5901
= 5902 1
+ 5852 5899
+ 5894 5901
= 5905 5896
= 5901 1
* 5 1094
* 17 1115
= 5909 67
* 205 1
* 1 205
= 5911 5912
spec 63 206 1337
spec 5913 5 5914
refl 5908
law 5916
subst 5910 1094 5851 5915 5917
* 5851 5
* 4780 1
* 17 5911
= 5920 5921
* 1103 1
* 104 56
= 5923 5924
all 5925
spec 83 5 1337
spec 5926 206 5927
spec 5922 5 5928
* 1094 5
* 1115 17
= 5931 4737
refl 5930
law 5933
subst 5932 1094 5851 5915 5934
= 1 5931
* 1115 1
* 205 67
= 5937 5938
* 1282 1
* 268 56
= 5940 5941
all 5942
spec 83 206 1337
spec 5943 5 5944
spec 5939 5 5945
subst 5936 5930 5899 5946 5934
subst 5907 5930 5919 5935 5947
subst 5907 5919 5908 5929 5948
subst 5907 5908 5853 5918 5949
refl 5904
law 5951
subst 5906 5899 5853 5950 5952
+ 1 5901
= 5902 5954
= 5889 1
* 1 1094
* 5 1115
= 5958 56
refl 5957
law 5960
subst 5959 1094 5851 5915 5961
* 5849 5
* 5880 1
* 5 5911
= 5964 5965
spec 83 1 1337
spec 82 206 5967
spec 5966 5 5968
* 1101 5
* 1233 17
= 5971 4737
spec 5913 1 5914
refl 5970
law 5974
subst 5972 1101 5849 5973 5975
= 1 5971
* 1233 1
* 205 56
= 5978 5979
spec 5943 1 5944
spec 5980 5 5981
subst 5977 5970 5886 5982 5975
subst 5956 5970 5963 5976 5983
subst 5956 5963 5957 5969 5984
subst 5956 5957 5852 5962 5985
refl 5900
law 5987
subst 5955 5886 5852 5986 5988
subst 5903 5904 5854 5953 5989
+ 5866 1
* 205 5991
+ 5889 5911
= 5992 5993
* 268 8
* 268 1
+ 1282 5996
= 5995 5997
all 5998
spec 71 206 1337
spec 5999 61 6000
spec 5994 991 6001
subst 5898 5900 5854 5990 6002
refl 5893
law 6004
subst 5897 5887 5854 6003 6005
+ 1 5890
= 5891 6007
refl 5888
law 6009
subst 6008 5886 5852 5986 6010
subst 5892 5893 5855 6006 6011
spec 5994 5862 6001
subst 5885 5888 5855 6012 6013
refl 5879
law 6015
subst 5884 5873 5855 6014 6016
+ 1 5876
= 5877 6018
= 5875 1
* 1 1101
* 5 1233
= 6022 56
refl 6021
law 6024
subst 6023 1101 5849 5973 6025
* 5849 1
spec 5966 1 5968
* 1101 1
* 1233 5
= 6030 61
refl 6029
law 6032
subst 6031 1101 5849 5973 6033
= 1 6030
spec 5980 1 5981
subst 6035 6029 5872 6036 6033
subst 6020 6029 6027 6034 6037
subst 6020 6027 6021 6028 6038
subst 6020 6021 5850 6026 6039
refl 5874
law 6041
subst 6019 5872 5850 6040 6042
subst 5878 5879 5856 6017 6043
+ 991 1
* 205 6045
+ 5875 5911
= 6046 6047
spec 5999 992 6000
spec 6048 5863 6049
subst 5871 5874 5856 6044 6050
= 5844 5911
= 4142 1
* 13 13
* 1074 1074
= 6055 1
+ 992 61
+ 6057 5862
+ 991 5866
+ 6059 1
+ 991 5991
= 6060 6061
+ 989 5
+ 6063 1
+ 989 8
= 6064 6065
all 6066
spec 23 992 1337
spec 6067 61 6068
spec 6062 5862 6069
* 1 13
* 5 13
+ 6071 6072
* 5 1074
* 17 1074
+ 6074 6075
= 6076 1
+ 6057 6072
+ 6059 6075
= 6079 6060
= 6075 1
+ 56 991
+ 66 989
+ 1 989
= 6083 6084
= 67 4737
spec 63 5 1337
spec 6086 1 6087
refl 6082
law 6089
subst 6085 56 61 6088 6090
* 104 8
+ 1103 1097
= 6092 6093
all 6094
spec 71 5 1337
spec 6095 1 6096
spec 69 5 6097
subst 6081 6082 5862 6091 6098
refl 6078
law 6100
subst 6080 6072 5862 6099 6101
+ 1 6075
= 6076 6103
* 5 8
+ 991 56
= 6105 6106
spec 71 1 1337
spec 70 1 6108
spec 6107 5 6109
refl 6073
law 6111
subst 6104 6071 6057 6110 6112
subst 6077 6078 6058 6102 6113
* 1074 1
+ 56 67
= 6115 6116
spec 77 1 1337
spec 76 5 6118
spec 6117 13 6119
subst 6056 6073 6058 6114 6120
subst 6056 6058 5864 6070 6121
* 13 8
* 1074 18
= 6124 6115
= 25 42
spec 15 5 1337
spec 6126 1 6127
refl 6123
law 6129
subst 6125 8 13 6128 6130
* 1 18
= 4142 6132
refl 283
law 6134
subst 6133 8 13 6128 6135
subst 6053 6123 6054 6131 6136
subst 6053 6054 5864 6122 6137
refl 1135
law 6139
subst 6052 283 5864 6138 6140
subst 5861 5865 5856 6051 6141
refl 1136
law 6143
subst 5860 1135 5856 6142 6144
subst 5859 1136 5857 6145 6144
+ 5856 51
* 17 4780
+ 5894 6148
+ 5894 6149
+ 5881 6150
+ 6151 51
= 6152 1
+ 51 5855
+ 5850 6154
+ 5881 1342
+ 51 5883
= 6156 6157
* 17 268
* 17 6159
+ 6160 8
+ 6160 1
+ 5 6162
= 6161 6163
all 6164
spec 34 5850 1337
spec 6165 51 6166
spec 6158 5855 6167
+ 5855 51
+ 5850 6169
+ 6150 51
+ 5881 6171
= 6172 5883
= 6171 1
+ 51 5854
+ 5852 6175
+ 5894 1342
+ 51 5896
= 6177 6178
* 104 268
* 17 6180
+ 6181 8
+ 6181 1
+ 5 6183
= 6182 6184
all 6185
spec 34 5852 1337
spec 6186 51 6187
spec 6179 5854 6188
+ 5854 51
+ 5852 6190
+ 6149 51
+ 5894 6192
= 6193 5896
= 6192 1
+ 51 5853
+ 5852 6196
spec 6179 5853 6188
+ 5853 51
+ 5852 6199
+ 6148 51
+ 5894 6201
= 6202 5896
+ 6148 1
+ 1 6148
= 6204 6205
spec 15 5853 1337
spec 6206 51 6207
refl 6200
law 6209
subst 6203 6199 6196 6208 6210
+ 6149 1
+ 5894 6204
= 6212 6213
+ 6181 5
+ 6215 1
= 6216 6182
all 6217
spec 23 5852 1337
spec 6218 5853 6219
spec 6214 51 6220
subst 6195 6200 6197 6211 6221
subst 6195 6197 6175 6198 6222
refl 6191
law 6224
subst 6194 6190 6175 6223 6225
+ 6150 1
+ 5894 6212
= 6227 6228
spec 6218 5854 6219
spec 6229 51 6230
subst 6174 6191 6176 6226 6231
subst 6174 6176 6154 6189 6232
refl 6170
law 6234
subst 6173 6169 6154 6233 6235
+ 6151 1
+ 5881 6227
= 6237 6238
+ 6160 5
+ 6240 1
= 6241 6161
all 6242
spec 23 5850 1337
spec 6243 5855 6244
spec 6239 51 6245
subst 6153 6170 6155 6236 6246
subst 6153 6155 5857 6168 6247
+ 1 51
= 5847 6249
= 5846 1
+ 0 5856
spec 3 5856 1337
= 5846 2
= 5845 1
+ 5856 0
add0 5856
law 6257
+ 5856 5840
+ 6151 5831
= 6260 6237
mul0 119
law 6262
refl 6259
law 6264
subst 6261 5840 0 6263 6265
+ 1 5831
= 5845 6267
refl 5841
law 6269
subst 6268 1135 5856 6142 6270
subst 6255 6259 6256 6266 6271
subst 6255 6256 5856 6258 6272
refl 5842
law 6274
subst 6254 5841 5856 6273 6275
subst 6251 6252 5856 6253 6276
refl 5843
law 6278
subst 6250 5842 5856 6277 6279
subst 5848 6147 5857 6248 6280
subst 5848 5857 1136 6146 6281
+ 5833 1005
+ 5842 998
= 6283 6284
+ 989 991
* 205 6286
+ 5866 66
* 206 6288
+ 6287 6289
+ 4744 6290
+ 5837 6291
* 206 6286
* 205 6288
+ 6293 6294
+ 4734 6295
+ 5846 6296
= 6292 6297
+ 6296 1
+ 6291 51
= 6299 6300
+ 5837 1
= 6302 5847
imp 6301 6303
imp 6298 6304
* 205 281
* 268 0
+ 6306 6307
+ 273 6308
* 268 990
* 205 1001
+ 6310 6311
+ 4765 6312
+ 6309 6313
* 268 281
+ 6315 5835
+ 0 6316
* 205 990
* 268 1001
+ 6318 6319
+ 4761 6320
+ 6317 6321
= 6314 6322
+ 6321 1
+ 6313 5
= 6324 6325
+ 6309 1
+ 6317 5
= 6327 6328
imp 6326 6329
imp 6323 6330
all 6331
* 268 211
* 279 0
+ 6333 6334
+ 208 6335
+ 6336 17
* 279 211
+ 6338 6307
+ 0 6339
+ 4776 4760
* 268 4734
* 279 4744
+ 6342 6343
+ 6341 6344
+ 6340 6345
= 6337 6346
+ 6345 1
= 6348 18
+ 6336 1
+ 6340 5
= 6350 6351
imp 6349 6352
imp 6347 6353
all 6354
all 6355
* 267 0
+ 1184 6357
+ 270 6358
+ 6359 17
+ 1186 6334
+ 0 6361
+ 6362 104
= 6360 6363
+ 6359 1
+ 6362 5
= 6365 6366
imp 1044 6367
imp 6364 6368
all 6369
all 6370
all 6371
* 267 208
* 436 0
+ 6373 6374
+ 737 6375
+ 6376 17
= 6377 210
+ 6376 1
= 6379 1046
imp 1044 6380
imp 6378 6381
all 6382
all 6383
all 6384
all 6385
spec 1054 5833 1337
spec 6386 5842 6387
spec 6372 998 6388
spec 6356 1005 6389
spec 6332 51 6390
spec 6305 0 6391
+ 5832 1004
+ 5841 997
= 6393 6394
+ 281 1001
+ 0 990
= 6396 6397
+ 211 4744
+ 0 4734
= 6399 6400
+ 5836 1
+ 5845 6295
= 6402 6403
+ 4744 1
+ 5837 6405
= 6406 6297
imp 6404 6407
imp 6401 6408
+ 273 4765
+ 0 4761
= 6410 6411
+ 6308 1
+ 6316 5
= 6413 6414
+ 4765 1
+ 6309 6416
+ 4761 5
+ 6317 6418
= 6417 6419
imp 6415 6420
imp 6412 6421
all 6422
* 206 205
+ 6424 4235
+ 208 6425
+ 0 6341
= 6426 6427
+ 6335 1
= 6429 18
+ 6425 1
+ 6336 6431
+ 0 17
+ 6341 5
+ 6433 6434
= 6432 6435
imp 6430 6436
imp 6428 6437
all 6438
all 6439
* 205 268
+ 6441 651
+ 270 6442
* 268 268
+ 6444 4776
+ 0 6445
= 6443 6446
+ 270 104
+ 6442 1
+ 6448 6449
+ 6445 5
+ 6433 6451
= 6450 6452
imp 1044 6453
imp 6447 6454
all 6455
all 6456
all 6457
+ 737 119
* 279 279
+ 6460 6444
+ 0 6461
= 6459 6462
+ 737 104
+ 6464 120
+ 6461 5
+ 6433 6466
= 6465 6467
imp 1044 6468
imp 6463 6469
all 6470
all 6471
all 6472
all 6473
+ 4371 119
+ 0 206
= 6475 6476
+ 4371 104
+ 6478 120
+ 6433 1061
= 6479 6480
imp 1044 6481
imp 6477 6482
all 6483
all 6484
all 6485
all 6486
all 6487
+ 734 119
= 6489 207
+ 734 104
+ 6491 120
= 6492 1062
imp 1044 6493
imp 6490 6494
all 6495
all 6496
all 6497
all 6498
all 6499
all 6500
spec 1072 281 1337
spec 6501 0 6502
spec 6488 990 6503
spec 6474 1001 6504
spec 6458 5832 6505
spec 6440 5841 6506
spec 6423 997 6507
spec 6409 1004 6508
+ 990 0
+ 1001 281
= 6510 6511
+ 4734 1
+ 4744 211
= 6513 6514
+ 1 4734
= 6399 6516
imp 6515 6517
+ 4761 1
+ 4765 5
= 6519 6520
+ 5 4765
+ 1 4761
= 6522 6523
imp 6521 6524
all 6525
+ 6341 1
= 6527 18
+ 1 6341
= 1074 6529
imp 6528 6530
all 6531
all 6532
spec 1080 990 1337
spec 6533 1001 6534
spec 6526 281 6535
spec 6518 0 6536
= 1095 0
+ 4733 992
+ 6539 0
* 1 119
+ 6541 1095
* 120 120
+ 6542 6543
= 6540 6544
imp 6538 6545
spec 1086 104 1337
spec 6546 17 6547
mp 290 6548 1337
mp 6512 6537 6549
mp 6398 6509 6550
= 6394 6393
+ 5845 1
+ 5836 6290
= 6553 6554
= 6554 6553
imp 6555 6556
+ 6316 1
+ 6308 5
= 6558 6559
= 6559 6558
imp 6560 6561
all 6562
+ 6339 1
= 6564 18
= 18 6564
imp 6565 6566
all 6567
all 6568
spec 1092 5841 1337
spec 6569 5832 6570
spec 6563 1004 6571
spec 6557 997 6572
+ 283 995
+ 0 993
= 6574 6575
+ 119 206
= 272 6577
+ 206 205
= 207 6579
+ 4142 1
+ 0 6286
= 6581 6582
+ 6293 5911
+ 5845 6584
+ 6287 1101
+ 5836 6586
= 6585 6587
imp 6583 6588
imp 6580 6589
+ 205 268
= 269 6591
+ 281 1
+ 0 5
= 6593 6594
+ 1233 5996
+ 6316 6596
+ 1282 5911
+ 6308 6598
= 6597 6599
imp 6595 6600
imp 6592 6601
all 6602
+ 268 279
= 736 6604
+ 211 1
= 6606 18
+ 6338 1119
* 279 1
+ 1282 6609
+ 6608 6610
+ 6333 1281
+ 1275 5996
+ 6612 6613
= 6611 6614
imp 6607 6615
imp 6605 6616
all 6617
all 6618
+ 279 267
= 4370 6620
+ 4335 1281
* 267 1
+ 1275 6623
+ 6622 6624
* 267 17
+ 1228 6626
* 267 5
+ 6628 6609
+ 6627 6629
= 6625 6630
imp 1044 6631
imp 6621 6632
all 6633
all 6634
all 6635
+ 436 119
+ 267 436
= 6637 6638
+ 4386 6626
* 436 1
+ 1100 6641
+ 6640 6642
* 436 17
+ 4335 6644
* 436 5
+ 6646 1095
+ 6645 6647
= 6643 6648
imp 1044 6649
imp 6639 6650
all 6651
all 6652
all 6653
all 6654
+ 528 119
+ 436 206
= 6656 6657
+ 4434 6644
+ 6659 1102
* 528 17
+ 4386 6661
+ 6662 1096
= 6660 6663
imp 1044 6664
imp 6658 6665
all 6666
all 6667
all 6668
all 6669
all 6670
+ 653 119
= 6672 207
* 653 104
+ 6674 1115
+ 6675 1102
* 653 17
+ 1118 6677
+ 6678 1096
= 6676 6679
imp 1044 6680
imp 6673 6681
all 6682
all 6683
all 6684
all 6685
all 6686
all 6687
spec 1131 206 1337
spec 6688 119 6689
spec 6671 206 6690
spec 6655 119 6691
spec 6636 283 6692
spec 6619 0 6693
spec 6603 993 6694
spec 6590 995 6695
+ 205 1
+ 1 205
= 6697 6698
spec 15 206 1337
spec 6699 119 6700
mp 6578 6696 6701
+ 6286 1
+ 6288 4142
= 6703 6704
+ 4142 6288
+ 1 6286
= 6706 6707
imp 6705 6708
+ 990 1
+ 1001 5
= 6710 6711
+ 5 1001
+ 1 990
= 6713 6714
imp 6712 6715
all 6716
= 6513 18
= 1074 6516
imp 6718 6719
all 6720
all 6721
spec 1080 993 1337
spec 6722 995 6723
spec 6717 283 6724
spec 6709 0 6725
+ 4735 0
+ 4738 4751
= 6727 6728
imp 4732 6729
spec 1086 5 1337
spec 6730 1 6731
mp 320 6732 1337
mp 1084 6726 6733
mp 6576 6702 6734
mp 6552 6573 6735
mp 6395 6551 6736
mp 6285 6392 6737
mp 1007 6738 1337
subst 5839 5843 1136 6282 6739
* 1 6541
* 5 119
* 1 6742
* 5 6742
+ 1000 988
+ 1000 6745
+ 989 6746
+ 6744 6747
+ 6743 6748
+ 6743 6749
+ 6741 6750
= 1 5838
+ 6751 0
add0 6751
law 6754
+ 1 0
= 5838 6756
= 5837 1
+ 6743 6744
+ 6743 6759
+ 6741 6760
+ 6747 6761
+ 4743 4733
+ 4743 6763
+ 988 6764
* 17 206
* 5 6766
* 17 6766
+ 6767 6768
+ 6767 6769
+ 5853 6770
+ 6765 6771
= 6772 1
+ 6744 6746
+ 6743 6774
+ 6743 6775
+ 6741 6776
+ 989 6777
+ 6768 6764
+ 6767 6779
+ 6767 6780
+ 5853 6781
+ 988 6782
= 6783 1
+ 989 6776
+ 6741 6785
+ 988 6781
+ 5853 6787
+ 5853 1
= 6788 6789
= 6787 1
+ 989 6775
+ 6743 6792
+ 988 6780
+ 6767 6794
+ 6767 1
= 6795 6796
= 6794 1
+ 989 6774
+ 6743 6799
+ 988 6779
+ 6767 6801
= 6802 6796
+ 6768 1
+ 988 6804
+ 988 1
+ 6768 6806
= 6805 6807
+ 4733 8
+ 4733 1
+ 5 6810
= 6809 6811
all 6812
spec 34 989 1337
spec 6813 6744 6814
spec 6808 6746 6815
refl 6800
law 6817
subst 6803 6799 6748 6816 6818
+ 988 6796
+ 6767 6806
= 6820 6821
spec 6813 6743 6814
spec 6822 6774 6823
subst 6798 6800 6749 6819 6824
refl 6793
law 6826
subst 6797 6792 6749 6825 6827
spec 6822 6775 6823
subst 6791 6793 6750 6828 6829
refl 6786
law 6831
subst 6790 6785 6750 6830 6832
+ 988 6789
+ 5853 6806
= 6834 6835
spec 6813 6741 6814
spec 6836 6776 6837
subst 6784 6786 6751 6833 6838
+ 6746 6761
+ 989 6840
+ 6764 6771
+ 988 6842
= 6843 6806
= 6842 1
+ 6744 6745
+ 6743 6846
+ 6743 6847
+ 6741 6848
+ 1000 6849
+ 6768 6763
+ 6767 6851
+ 6767 6852
+ 5853 6853
+ 4743 6854
= 6855 1
+ 1000 6848
+ 6741 6857
+ 4743 6853
+ 5853 6859
= 6860 6789
= 6859 1
+ 1000 6847
+ 6743 6863
+ 4743 6852
+ 6767 6865
= 6866 6796
= 6865 1
+ 1000 6846
+ 6743 6869
+ 4743 6851
+ 6767 6871
= 6872 6796
+ 4743 6804
+ 4743 1
+ 6768 6875
= 6874 6876
+ 4764 8
+ 4764 1
+ 5 6879
= 6878 6880
all 6881
spec 34 1000 1337
spec 6882 6744 6883
spec 6877 6745 6884
refl 6870
law 6886
subst 6873 6869 6774 6885 6887
+ 4743 6796
+ 6767 6875
= 6889 6890
spec 6882 6743 6883
spec 6891 6846 6892
subst 6868 6870 6775 6888 6893
refl 6864
law 6895
subst 6867 6863 6775 6894 6896
spec 6891 6847 6892
subst 6862 6864 6776 6897 6898
refl 6858
law 6900
subst 6861 6857 6776 6899 6901
+ 4743 6789
+ 5853 6875
= 6903 6904
spec 6882 6741 6883
spec 6905 6848 6906
subst 6856 6858 6777 6902 6907
+ 6745 6761
+ 1000 6909
+ 6763 6771
+ 4743 6911
= 6912 6875
= 6911 1
+ 6744 988
+ 6743 6915
+ 6743 6916
+ 6741 6917
+ 1000 6918
+ 6768 4733
+ 6767 6920
+ 6767 6921
+ 5853 6922
+ 4743 6923
= 6924 1
+ 1000 6917
+ 6741 6926
+ 4743 6922
+ 5853 6928
= 6929 6789
= 6928 1
+ 1000 6916
+ 6743 6932
+ 4743 6921
+ 6767 6934
= 6935 6796
= 6934 1
+ 1000 6915
+ 6743 6938
+ 4743 6920
+ 6767 6940
= 6941 6796
spec 6877 988 6884
refl 6939
law 6944
subst 6942 6938 6846 6943 6945
spec 6891 6915 6892
subst 6937 6939 6847 6946 6947
refl 6933
law 6949
subst 6936 6932 6847 6948 6950
spec 6891 6916 6892
subst 6931 6933 6848 6951 6952
refl 6927
law 6954
subst 6930 6926 6848 6953 6955
spec 6905 6917 6906
subst 6925 6927 6849 6956 6957
+ 988 6761
+ 1000 6959
+ 4733 6771
+ 4743 6961
= 6962 6875
= 6961 1
+ 988 6760
+ 6741 6965
+ 4733 6770
+ 5853 6967
= 6968 6789
= 6967 1
+ 988 6759
+ 6743 6971
+ 4733 6769
+ 6767 6973
= 6974 6796
= 6973 1
+ 988 6744
+ 6743 6977
+ 4733 6768
+ 6767 6979
= 6980 6796
+ 1 4733
= 6810 6982
spec 15 988 1337
spec 6983 6744 6984
refl 6978
law 6986
subst 6981 6977 6915 6985 6987
+ 4733 6796
+ 6767 6810
= 6989 6990
+ 4760 8
+ 4760 1
+ 5 6993
= 6992 6994
all 6995
spec 34 988 1337
spec 6996 6743 6997
spec 6991 6744 6998
subst 6976 6978 6916 6988 6999
refl 6972
law 7001
subst 6975 6971 6916 7000 7002
spec 6991 6759 6998
subst 6970 6972 6917 7003 7004
refl 6966
law 7006
subst 6969 6965 6917 7005 7007
+ 4733 6789
+ 5853 6810
= 7009 7010
spec 6996 6741 6997
spec 7011 6760 7012
subst 6964 6966 6918 7008 7013
refl 6960
law 7015
subst 6963 6959 6918 7014 7016
+ 6763 1
+ 4743 6810
= 7018 7019
+ 4764 5
+ 7021 1
= 7022 6878
all 7023
spec 23 1000 1337
spec 7024 988 7025
spec 7020 6761 7026
subst 6914 6960 6919 7017 7027
subst 6914 6919 6849 6958 7028
refl 6910
law 7030
subst 6913 6909 6849 7029 7031
+ 6764 1
+ 4743 7018
= 7033 7034
spec 7024 6745 7025
spec 7035 6761 7036
subst 6845 6910 6850 7032 7037
subst 6845 6850 6777 6908 7038
refl 6841
law 7040
subst 6844 6840 6777 7039 7041
+ 6765 1
+ 988 7033
= 7043 7044
+ 4733 5
+ 7046 1
= 7047 6809
all 7048
spec 23 989 1337
spec 7049 6746 7050
spec 7045 6761 7051
subst 6773 6841 6778 7042 7052
subst 6773 6778 6751 6839 7053
+ 6747 5832
+ 6765 5836
= 7056 7043
= 5836 1
+ 6761 0
add0 6761
law 7060
+ 6761 5831
+ 6771 5835
+ 6771 1
= 7063 7064
mul0 206
law 7066
refl 7062
law 7068
subst 7065 5831 0 7067 7069
+ 1 5835
= 5836 7071
= 5828 1
* 119 5864
* 206 5869
= 7075 1
* 119 992
* 119 5863
+ 7077 7078
* 206 5868
+ 5899 7080
= 7081 1
+ 6741 7078
+ 5853 7080
= 7084 6789
= 7080 1
* 119 61
* 119 5862
+ 7087 7088
* 206 5866
* 206 5867
+ 7090 7091
= 7092 1
+ 6743 7088
+ 6767 7091
= 7095 6796
= 7091 1
* 119 991
+ 7087 7098
* 206 989
+ 7090 7100
= 7101 1
+ 6743 7098
+ 6767 7100
= 7104 6796
= 7100 1
* 5 1100
* 17 1232
= 7108 67
= 1101 5849
spec 63 119 1337
spec 7110 5 7111
refl 7107
law 7113
subst 7109 1100 6742 7112 7114
* 6742 5
* 6766 1
* 17 1101
= 7117 7118
spec 5926 119 5927
spec 7119 5 7120
* 1100 5
* 1232 17
= 7123 4737
refl 7122
law 7125
subst 7124 1100 6742 7112 7126
= 1 7123
* 1232 1
* 206 67
= 7129 7130
all 5980
spec 83 119 1337
spec 7132 5 7133
spec 7131 5 7134
subst 7128 7122 7098 7135 7126
subst 7106 7122 7116 7127 7136
subst 7106 7116 7107 7121 7137
subst 7106 7107 6744 7115 7138
refl 7103
law 7140
subst 7105 7098 6744 7139 7141
+ 1 7100
= 7101 7143
= 7090 1
* 1 1100
* 5 1232
= 7147 56
refl 7146
law 7149
subst 7148 1100 6742 7112 7150
* 6541 5
* 5851 1
* 5 1101
= 7153 7154
spec 82 119 5967
spec 7155 5 7156
* 1095 5
* 1094 17
= 7159 4737
spec 7110 1 7111
refl 7158
law 7162
subst 7160 1095 6541 7161 7163
= 1 7159
* 1094 1
* 206 56
= 7166 7167
spec 7132 1 7133
spec 7168 5 7169
subst 7165 7158 7087 7170 7163
subst 7145 7158 7152 7164 7171
subst 7145 7152 7146 7157 7172
subst 7145 7146 6743 7151 7173
refl 7099
law 7175
subst 7144 7087 6743 7174 7176
subst 7102 7103 6759 7142 7177
* 206 5991
+ 7090 1101
= 7179 7180
* 205 8
+ 1233 5911
= 7182 7183
all 7184
spec 71 119 1337
spec 7185 61 7186
spec 7181 991 7187
subst 7097 7099 6759 7178 7188
refl 7094
law 7190
subst 7096 7088 6759 7189 7191
+ 1 7091
= 7092 7193
refl 7089
law 7195
subst 7194 7087 6743 7174 7196
subst 7093 7094 6760 7192 7197
spec 7181 5862 7187
subst 7086 7089 6760 7198 7199
refl 7083
law 7201
subst 7085 7078 6760 7200 7202
+ 1 7080
= 7081 7204
= 5899 1
* 1 1095
= 5908 56
refl 7207
law 7209
subst 7208 1095 6541 7161 7210
* 6541 1
spec 7155 1 7156
* 1095 1
= 5930 61
refl 7214
law 7216
subst 7215 1095 6541 7161 7217
= 1 5930
spec 7168 1 7169
subst 7219 7214 7077 7220 7217
subst 7206 7214 7212 7218 7221
subst 7206 7212 7207 7213 7222
subst 7206 7207 6741 7211 7223
refl 7079
law 7225
subst 7205 7077 6741 7224 7226
subst 7082 7083 6761 7203 7227
* 206 6045
+ 5899 1101
= 7229 7230
spec 7185 992 7186
spec 7231 5863 7232
subst 7076 7079 6761 7228 7233
= 5828 1101
refl 1133
law 7236
subst 7235 283 5864 6138 7237
subst 7073 7074 6761 7234 7238
refl 5832
law 7240
subst 7072 1133 6761 7239 7241
subst 7058 7062 7059 7070 7242
subst 7058 7059 6761 7061 7243
refl 7055
law 7245
subst 7057 5832 6761 7244 7246
+ 1 5836
= 5837 7248
= 211 1
+ 17 104
* 7251 7251
+ 104 119
* 7253 7253
= 7254 1
+ 989 1000
+ 7256 6745
+ 988 4743
+ 7258 1
+ 988 6875
= 7259 7260
spec 7049 1000 7050
spec 7261 6745 7262
* 17 7251
* 104 7251
+ 7264 7265
* 104 7253
* 119 7253
+ 7267 7268
= 7269 1
+ 7256 7265
+ 7258 7268
= 7272 7259
= 7268 1
+ 289 988
+ 4135 4733
= 7276 6982
= 1095 6541
spec 63 104 1337
spec 7278 17 7279
refl 7275
law 7281
subst 7277 289 1000 7280 7282
* 119 105
+ 4135 1095
= 7284 7285
* 206 8
+ 1094 1101
= 7287 7288
all 7289
spec 71 104 1337
spec 7290 17 7291
spec 7286 104 7292
subst 7274 7275 6745 7283 7293
refl 7271
law 7295
subst 7273 7265 6745 7294 7296
+ 1 7268
= 7269 7298
* 104 105
+ 988 1097
= 7300 7301
* 119 8
+ 1100 1095
= 7303 7304
all 7305
spec 71 17 1337
spec 7306 17 7307
spec 7302 104 7308
refl 7266
law 7310
subst 7299 7264 7256 7309 7311
subst 7270 7271 7257 7297 7312
* 7253 1
+ 1097 1095
= 7314 7315
* 1046 1
+ 1095 56
= 7317 7318
all 7319
spec 77 17 1337
spec 7320 104 7321
spec 7316 7251 7322
subst 7255 7266 7257 7313 7323
subst 7255 7257 6747 7263 7324
* 7251 280
* 7253 210
= 7327 7314
+ 1 119
= 120 7329
spec 15 104 1337
spec 7330 17 7331
refl 7326
law 7333
subst 7328 280 7251 7332 7334
* 1 210
= 211 7336
refl 281
law 7338
subst 7337 280 7251 7332 7339
subst 7250 7326 7252 7335 7340
subst 7250 7252 6747 7325 7341
refl 5833
law 7343
subst 7249 281 6747 7342 7344
subst 6758 7055 6762 7247 7345
subst 6758 6762 6751 7054 7346
refl 5834
law 7348
subst 6757 5833 6751 7347 7349
subst 5839 6753 6751 6755 7350
subst 6752 5834 6751 7351 7349
+ 6747 1133
+ 6765 5828
= 7354 7043
refl 7353
law 7356
subst 7355 1133 6761 7239 7357
+ 1 5828
= 5829 7359
refl 1134
law 7361
subst 7360 281 6747 7342 7362
subst 5830 7353 6762 7358 7363
subst 5830 6762 6751 7054 7364
subst 5830 6751 5834 7352 7365
subst 5830 5834 1136 6740 7366
intro 7367
intro 7368
intro 7369
gen 7370
gen 7371
gen 7372
gen 7373
gen 7374
gen 7375
mp 1146 5827 7376
intro 7377
+ 1285 4206
+ 7379 1102
+ 4135 1232
+ 7381 1096
= 7380 7382
+ 1116 7381
+ 1120 7379
= 7384 7385
+ 1241 1277
+ 1229 1286
= 7387 7388
+ 1286 1
+ 1277 1230
= 7390 7391
+ 1241 1
+ 1229 1230
= 7393 7394
imp 7392 7395
imp 7389 7396
* 267 206
+ 7398 1240
+ 4235 1227
+ 7399 7400
* 279 206
+ 7402 4345
* 268 206
+ 7404 1284
+ 7403 7405
= 7401 7406
+ 7405 1
+ 7400 5
= 7408 7409
+ 7399 1
+ 7403 5
= 7411 7412
imp 7410 7413
imp 7407 7414
all 7415
+ 2658 7398
+ 7417 17
* 267 205
* 436 206
+ 7419 7420
* 279 205
+ 7422 7404
+ 7421 7423
= 7418 7424
+ 7423 1
= 7426 18
+ 7417 1
+ 7421 5
= 7428 7429
imp 7427 7430
imp 7425 7431
all 7432
all 7433
* 528 268
+ 7435 2658
+ 7436 17
* 436 268
* 528 205
+ 7438 7439
+ 7440 104
= 7437 7441
+ 7436 1
+ 7440 5
= 7443 7444
imp 1044 7445
imp 7442 7446
all 7447
all 7448
all 7449
* 653 279
+ 7451 7435
+ 7452 17
= 7453 210
+ 7452 1
= 7455 1046
imp 1044 7456
imp 7454 7457
all 7458
all 7459
all 7460
all 7461
spec 1054 1116 1337
spec 7462 1120 7463
spec 7450 7379 7464
spec 7434 7381 7465
spec 7416 1096 7466
spec 7397 1102 7467
+ 279 206
= 7469 269
+ 1240 5996
+ 678 5911
+ 7471 7472
+ 1227 6609
+ 1284 1101
+ 7474 7475
= 7473 7476
imp 7470 7477
+ 267 205
= 7479 736
+ 6629 6596
+ 6624 6598
= 7481 7482
imp 7480 7483
all 7484
+ 436 17
= 7486 4370
+ 6646 6623
+ 66 6609
+ 7488 7489
+ 6628 6641
+ 1275 67
+ 7491 7492
= 7490 7493
imp 7487 7494
all 7495
all 7496
+ 528 17
+ 436 104
= 7498 7499
* 528 5
+ 7501 6641
+ 7502 1098
+ 6646 4140
+ 7504 1104
= 7503 7505
imp 7500 7506
all 7507
all 7508
all 7509
+ 653 17
= 7511 210
* 653 5
+ 7513 1095
+ 7514 1098
* 653 1
+ 1100 7516
+ 7517 1104
= 7515 7518
imp 7512 7519
all 7520
all 7521
all 7522
all 7523
spec 1112 268 1337
spec 7524 205 7525
spec 7510 206 7526
spec 7497 119 7527
spec 7485 104 7528
spec 7478 17 7529
mp 1057 7530 1337
mp 7386 7468 7531
* 104 206
* 17 119
+ 7533 7534
+ 7535 1102
+ 6766 4743
+ 7537 1096
= 7536 7538
+ 7379 7537
+ 7381 7535
= 7540 7541
* 104 205
+ 7543 4764
+ 1286 7544
* 119 205
+ 7546 7533
+ 1277 7547
= 7545 7548
+ 7547 1
+ 7544 1230
= 7550 7551
imp 7552 7392
imp 7549 7553
* 119 268
+ 7555 6424
+ 7405 7556
* 206 268
+ 7558 7546
+ 7400 7559
= 7557 7560
+ 7559 1
+ 7556 5
= 7562 7563
imp 7564 7410
imp 7561 7565
all 7566
+ 7423 17
+ 651 7402
* 205 279
+ 7570 7558
+ 7569 7571
= 7568 7572
+ 7571 1
= 7574 18
+ 7569 5
= 7426 7576
imp 7575 7577
imp 7573 7578
all 7579
all 7580
* 267 268
+ 7582 7422
+ 7583 17
+ 2281 7419
+ 7585 104
= 7584 7586
+ 7583 1
+ 7585 5
= 7588 7589
imp 1044 7590
imp 7587 7591
all 7592
all 7593
all 7594
* 436 279
+ 7596 7582
+ 7597 17
= 7598 210
+ 7597 1
= 7600 1046
imp 1044 7601
imp 7599 7602
all 7603
all 7604
all 7605
all 7606
spec 1054 7379 1337
spec 7607 7381 7608
spec 7595 7535 7609
spec 7581 7537 7610
spec 7567 1096 7611
spec 7554 1102 7612
= 7545 1
+ 4743 7533
+ 6766 7615
+ 7534 7616
= 1 7548
= 7548 1
+ 7534 7533
+ 7537 7620
+ 7533 7546
+ 7544 7622
= 7623 1
+ 7534 7615
+ 6766 7625
+ 7533 1
+ 7543 7627
+ 7543 1
+ 7533 7629
= 7628 7630
+ 7555 8
+ 7555 1
+ 5 7633
= 7632 7634
all 7635
spec 34 6766 1337
spec 7636 7534 7637
spec 7631 7615 7638
+ 4743 7620
+ 6766 7640
+ 4764 7622
+ 7543 7642
= 7643 7629
+ 4764 7627
+ 7533 6879
= 7645 7646
+ 6424 8
+ 6424 1
+ 5 7649
= 7648 7650
all 7651
spec 34 4743 1337
spec 7652 7534 7653
spec 7647 7533 7654
refl 7641
law 7656
subst 7644 7640 7625 7655 7657
+ 7544 1
+ 7543 6879
= 7659 7660
+ 7555 5
+ 7662 1
= 7663 7632
all 7664
spec 23 6766 1337
spec 7665 4743 7666
spec 7661 7620 7667
subst 7624 7641 7626 7658 7668
subst 7624 7626 7617 7639 7669
+ 7537 7535
+ 7544 7547
= 7672 7659
+ 7546 1
+ 1 7546
= 7674 7675
spec 15 7533 1337
spec 7676 7534 7677
refl 7671
law 7679
subst 7673 7535 7620 7678 7680
+ 1 7547
= 7548 7682
= 1277 1
+ 4743 6766
+ 1 4764
= 6879 7686
spec 15 4743 1337
spec 7687 6766 7688
+ 4743 1232
+ 4764 1118
= 7691 6879
spec 5913 17 5914
refl 7690
law 7694
subst 7692 1232 6766 7693 7695
+ 1 1118
= 1277 7697
spec 7110 104 7111
refl 7381
law 7700
subst 7698 4135 4743 7699 7701
subst 7684 7690 7685 7696 7702
subst 7684 7685 7537 7689 7703
refl 7541
law 7705
subst 7683 7381 7537 7704 7706
subst 7619 7671 7621 7681 7707
subst 7619 7621 7617 7670 7708
subst 7618 7541 7617 7709 7706
+ 7620 7537
+ 7622 7544
= 7712 1
+ 7533 7537
+ 7534 7714
+ 7546 7544
+ 7533 7716
= 7717 7627
= 7716 1
+ 7533 4743
+ 6766 7720
+ 7546 4764
+ 7543 7722
= 7723 7629
spec 7676 4743 7677
refl 7721
law 7726
subst 7724 7720 7615 7725 7727
+ 7546 7629
+ 7543 7674
= 7729 7730
+ 7558 8
+ 7558 1
+ 5 7733
= 7732 7734
all 7735
spec 34 7533 1337
spec 7736 6766 7737
spec 7731 4743 7738
subst 7719 7721 7616 7728 7739
refl 7715
law 7741
subst 7718 7714 7616 7740 7742
+ 7622 1
+ 7533 7674
= 7744 7745
+ 7546 5
+ 7747 1
+ 7546 8
= 7748 7749
all 7750
spec 23 7534 1337
spec 7751 7533 7752
spec 7746 7537 7753
subst 7713 7715 7617 7743 7754
+ 1 7544
= 7545 7756
= 1286 1
+ 7533 4206
+ 7546 1285
= 7760 7674
spec 7110 17 7111
refl 7759
law 7763
subst 7761 4206 7534 7762 7764
+ 1 1285
= 1286 7766
spec 5913 104 5914
refl 7379
law 7769
subst 7767 1285 7533 7768 7770
subst 7758 7759 7535 7765 7771
subst 7758 7535 7620 7678 7772
refl 7540
law 7774
subst 7757 7379 7620 7773 7775
subst 7614 7711 7617 7755 7776
subst 7614 7617 7541 7710 7777
mp 7542 7613 7778
+ 5851 6541
+ 7780 1102
+ 5849 6742
+ 7782 1096
= 7781 7783
+ 7535 7782
+ 7537 7780
= 7785 7786
+ 5880 6766
+ 7547 7788
+ 4780 5851
+ 7544 7790
= 7789 7791
+ 7790 1
+ 7788 1230
= 7793 7794
imp 7795 7552
imp 7792 7796
+ 6159 7543
+ 7559 7798
+ 6180 4780
+ 7556 7800
= 7799 7801
+ 7800 1
+ 7798 5
= 7803 7804
imp 7805 7564
imp 7802 7806
all 7807
+ 7571 17
* 206 279
+ 7810 6441
* 119 279
+ 7812 6180
+ 7811 7813
= 7809 7814
+ 7813 1
= 7816 18
+ 7811 5
= 7574 7818
imp 7817 7819
imp 7815 7820
all 7821
all 7822
+ 799 7570
+ 7824 17
* 268 279
+ 791 7826
+ 7827 104
= 7825 7828
+ 7824 1
+ 7827 5
= 7830 7831
imp 1044 7832
imp 7829 7833
all 7834
all 7835
all 7836
* 279 436
+ 7838 799
+ 7839 17
= 7840 210
+ 7839 1
= 7842 1046
imp 1044 7843
imp 7841 7844
all 7845
all 7846
all 7847
all 7848
spec 1054 7535 1337
spec 7849 7537 7850
spec 7837 7780 7851
spec 7823 7782 7852
spec 7808 1096 7853
spec 7797 1102 7854
= 1046 280
+ 7546 1097
+ 5880 67
+ 7857 7858
+ 7543 1095
+ 4780 56
+ 7860 7861
= 7859 7862
imp 7856 7863
= 1060 272
+ 1233 1101
+ 66 1095
+ 7866 7867
+ 1094 5911
+ 1100 67
+ 7869 7870
= 7868 7871
imp 7865 7872
all 7873
all 7874
+ 268 17
+ 205 104
= 7876 7877
+ 6598 1098
+ 6596 1104
= 7879 7880
imp 7878 7881
all 7882
all 7883
all 7884
+ 279 17
= 7886 210
+ 1275 1095
+ 7888 1098
+ 1100 6609
+ 7890 1104
= 7889 7891
imp 7887 7892
all 7893
all 7894
all 7895
all 7896
spec 1112 104 1337
spec 7897 17 7898
spec 7885 5 7899
spec 7875 1 7900
spec 1108 206 7901
spec 7864 119 7902
mp 1044 7903 1337
mp 7787 7855 7904
+ 7790 1234
= 7906 1
+ 6742 5851
+ 5849 7908
+ 6541 7909
= 1 7794
= 7794 1
+ 6541 5851
+ 7782 7913
+ 5851 4780
+ 7788 7915
= 7916 1
+ 6541 7908
+ 5849 7918
+ 5851 1
+ 5880 7920
+ 5880 1
+ 5851 7922
= 7921 7923
+ 6159 8
+ 6159 1
+ 5 7926
= 7925 7927
all 7928
spec 34 5849 1337
spec 7929 6541 7930
spec 7924 7908 7931
+ 6742 7913
+ 5849 7933
+ 6766 7915
+ 5880 7935
= 7936 7922
+ 6766 7920
+ 6766 1
+ 5851 7939
= 7938 7940
+ 7543 8
+ 5 7629
= 7942 7943
all 7944
spec 34 6742 1337
spec 7945 6541 7946
spec 7941 5851 7947
refl 7934
law 7949
subst 7937 7933 7918 7948 7950
+ 7788 1
+ 5880 7939
= 7952 7953
+ 6159 5
+ 7955 1
= 7956 7925
all 7957
spec 23 5849 1337
spec 7958 6742 7959
spec 7954 7913 7960
subst 7917 7934 7919 7951 7961
subst 7917 7919 7910 7932 7962
= 7794 7952
= 1230 1
+ 4780 1
+ 1 4780
= 7966 7967
spec 15 5851 1337
spec 7968 6541 7969
+ 5851 1095
+ 4780 1094
= 7972 7966
refl 7971
law 7974
subst 7973 1095 6541 7161 7975
+ 1 1094
= 1230 7977
refl 1096
law 7979
subst 7978 1094 5851 5915 7980
subst 7965 7971 7780 7976 7981
subst 7965 7780 7913 7970 7982
refl 7783
law 7984
subst 7964 1096 7913 7983 7985
subst 7912 7914 7910 7963 7986
subst 7911 7783 7910 7987 7985
+ 7913 7782
+ 7915 7788
= 7990 1
+ 5851 7782
+ 6541 7992
+ 4780 7788
+ 5851 7994
= 7995 7920
= 7994 1
+ 5851 6742
+ 5849 7998
+ 4780 6766
+ 5880 8000
= 8001 7922
spec 7968 6742 7969
refl 7999
law 8004
subst 8002 7998 7908 8003 8005
+ 4780 7922
+ 5880 7966
= 8007 8008
+ 6180 8
+ 6180 1
+ 5 8011
= 8010 8012
all 8013
spec 34 5851 1337
spec 8014 5849 8015
spec 8009 6742 8016
subst 7997 7999 7909 8006 8017
refl 7993
law 8019
subst 7996 7992 7909 8018 8020
+ 7915 1
+ 5851 7966
= 8022 8023
+ 4780 5
+ 8025 1
+ 4780 8
= 8026 8027
all 8028
spec 23 6541 1337
spec 8029 5851 8030
spec 8024 7782 8031
subst 7991 7993 7910 8021 8032
+ 7913 1102
+ 7915 1234
= 8035 8022
= 1234 1
+ 6742 5849
+ 1 6766
= 7939 8039
spec 15 6742 1337
spec 8040 5849 8041
+ 6742 1101
+ 6766 1233
= 8044 7939
refl 8043
law 8046
subst 8045 1101 5849 5973 8047
+ 1 1233
= 1234 8049
refl 1102
law 8051
subst 8050 1100 6742 7112 8052
subst 8037 8043 8038 8048 8053
subst 8037 8038 7782 8042 8054
refl 8034
law 8056
subst 8036 1102 7782 8055 8057
+ 1 1234
= 7906 8059
refl 7781
law 8061
subst 8060 7780 7913 7970 8062
subst 7907 8034 7989 8058 8063
subst 7907 7989 7910 8033 8064
subst 7907 7910 7783 7988 8065
mp 7784 7905 8066
mp 7539 7779 8067
mp 7383 7532 8068
intro 8069
intro 8070
gen 8071
gen 8072
gen 8073
gen 8074
gen 8075
gen 8076
gen 8077
gen 8078
mp 1132 7378 8079
intro 8080
+ 1230 4209
= 8082 1
* 1042 5
* 210 1
+ 8084 8085
* 7877 17
* 272 5
+ 8087 8088
= 8089 1
* 210 5
+ 8091 8085
* 272 17
+ 8093 8088
= 8094 1
* 1042 1
+ 8091 8096
* 7877 5
+ 8093 8098
= 8099 1
* 5 104
+ 8101 6742
+ 5849 8102
+ 4737 8103
+ 1234 4207
= 1 8105
= 8105 1
+ 4737 8101
+ 7782 8108
+ 8101 7534
+ 7788 8110
= 8111 1
+ 4737 8102
+ 5849 8113
+ 8101 1
+ 5880 8115
+ 8101 7922
= 8116 8117
spec 7929 4737 7930
spec 8118 8102 8119
+ 6742 8108
+ 5849 8121
+ 6766 8110
+ 5880 8123
= 8124 7922
= 8123 1
+ 6742 8101
+ 4737 8127
+ 6766 7534
+ 8101 8129
= 8130 8115
spec 8040 8101 8041
refl 8128
law 8133
subst 8131 8127 8102 8132 8134
+ 6766 8115
+ 8101 7939
= 8136 8137
spec 7945 4737 7946
spec 8138 8101 8139
subst 8126 8128 8113 8135 8140
refl 8122
law 8142
subst 8125 8121 8113 8141 8143
spec 7954 8108 7960
subst 8112 8122 8114 8144 8145
subst 8112 8114 8104 8120 8146
+ 7782 1104
+ 7788 4207
= 8149 7952
= 4207 1
+ 8101 4737
+ 7534 1
+ 1 7534
= 8153 8154
spec 15 8101 1337
spec 8155 4737 8156
+ 8101 67
+ 7534 1103
= 8159 8153
* 1 104
= 1097 8161
spec 63 17 1337
spec 8162 1 8163
refl 8158
law 8165
subst 8160 67 4737 8164 8166
+ 1 1103
= 4207 8168
spec 7278 5 7279
refl 1104
law 8171
subst 8169 1103 8101 8170 8172
subst 8151 8158 8152 8167 8173
subst 8151 8152 8108 8157 8174
refl 8148
law 8176
subst 8150 1104 8108 8175 8177
+ 1 4207
= 8105 8179
refl 1105
law 8181
subst 8180 1102 7782 8055 8182
subst 8107 8148 8109 8178 8183
subst 8107 8109 8104 8147 8184
subst 8106 1105 8104 8185 8182
+ 4737 5849
+ 8102 8187
+ 7534 6766
+ 8101 5880
+ 8189 8190
= 8191 1
+ 4737 7782
+ 8101 8193
+ 8101 7788
+ 7534 8195
= 8196 1
+ 8101 7782
+ 4737 8198
+ 7534 7788
+ 8101 8200
= 8201 8115
+ 7534 7922
+ 5880 8153
= 8203 8204
+ 7533 8
+ 5 7627
= 8206 8207
all 8208
spec 34 8101 1337
spec 8209 5849 8210
spec 8205 6742 8211
refl 8199
law 8213
subst 8202 8198 8103 8212 8214
+ 7534 8115
+ 8101 8153
= 8216 8217
spec 8209 4737 8210
spec 8218 7782 8219
subst 8197 8199 8104 8215 8220
+ 6742 8187
+ 8101 8222
+ 6766 8190
+ 7534 8224
= 8225 8153
= 8224 1
+ 4737 8038
+ 6766 5880
+ 8101 8229
= 8230 8115
refl 8228
law 8232
subst 8231 8038 7782 8042 8233
spec 8138 5849 8139
subst 8227 8228 8193 8234 8235
refl 8223
law 8237
subst 8226 8222 8193 8236 8238
+ 8189 1
+ 7534 7939
= 8240 8241
+ 7533 5
+ 8243 1
= 8244 8206
all 8245
spec 23 8101 1337
spec 8246 6742 8247
spec 8242 8187 8248
subst 8192 8223 8194 8239 8249
subst 8192 8194 8104 8221 8250
+ 8102 8096
+ 8189 8098
= 8253 8240
= 8098 1
+ 17 206
* 8256 1
+ 104 205
* 8258 5
= 8259 1
+ 67 1101
+ 1103 1233
= 8262 1
+ 4737 1101
+ 8101 1233
= 8265 8115
refl 8264
law 8267
subst 8266 1101 5849 5973 8268
= 8262 8049
refl 8261
law 8271
subst 8270 67 4737 8164 8272
subst 8263 8264 8187 8269 8273
* 8258 1
+ 1097 5911
= 8275 8276
spec 7320 206 7321
spec 8277 1 8278
subst 8260 8261 8187 8274 8279
= 8098 61
spec 6699 17 6700
refl 8096
law 8283
subst 8281 1042 8256 8282 8284
subst 8255 8257 8187 8280 8285
refl 8252
law 8287
subst 8254 8096 8187 8286 8288
+ 1 8098
= 8099 8290
= 8093 1
* 7253 5
* 6577 17
= 8294 1
+ 1103 1100
+ 4206 1232
= 8297 1
+ 8101 1100
+ 7534 1232
= 8300 8153
refl 8299
law 8302
subst 8301 1100 6742 7112 8303
+ 1 1232
= 8297 8305
refl 8296
law 8307
subst 8306 1103 8101 8170 8308
subst 8298 8299 8102 8304 8309
* 6577 1
+ 1095 1101
= 8311 8312
* 1061 1
+ 1101 56
= 8314 8315
all 8316
spec 77 104 1337
spec 8317 119 8318
spec 8313 5 8319
subst 8295 8296 8102 8310 8320
= 8093 4737
+ 1 206
= 1045 8323
spec 15 119 1337
spec 8324 104 8325
refl 8091
law 8327
subst 8322 210 7253 8326 8328
subst 8292 8293 8102 8321 8329
refl 8097
law 8331
subst 8291 8091 8102 8330 8332
subst 8100 8252 8188 8289 8333
subst 8100 8188 8104 8251 8334
subst 8100 8104 1105 8186 8335
+ 8093 61
= 8094 8337
= 1 7877
refl 1042
law 8340
subst 8339 1042 210 1337 8341
refl 8092
law 8343
subst 8338 210 1042 8342 8344
subst 8095 8097 1105 8336 8345
+ 4737 8088
= 8089 8347
refl 8086
law 8349
subst 8348 1042 210 1337 8350
subst 8090 8092 1105 8346 8351
+ 5866 5851
+ 6541 8353
+ 8161 8354
= 1 8089
+ 8161 6541
+ 8353 8357
+ 1000 4780
+ 8359 7908
= 8360 1
+ 8161 7913
+ 5866 8362
+ 6742 7915
+ 1000 8364
= 8365 1
+ 5866 7913
+ 8161 8367
+ 1000 7915
+ 6742 8369
+ 6742 1
= 8370 8371
+ 1000 7920
+ 1000 1
+ 5851 8374
= 8373 8375
+ 4743 8
+ 5 6875
= 8377 8378
all 8379
spec 34 5866 1337
spec 8380 6541 8381
spec 8376 5851 8382
refl 8368
law 8384
subst 8372 8367 8354 8383 8385
+ 1000 8371
+ 6742 8374
= 8387 8388
spec 8380 8161 8381
spec 8389 7913 8390
subst 8366 8368 8355 8386 8391
+ 5851 8357
+ 5866 8393
+ 4780 7908
+ 1000 8395
= 8396 8374
= 8395 1
+ 8161 7780
+ 6742 7790
= 8400 8371
refl 8399
law 8402
subst 8401 7780 7913 7970 8403
+ 4780 8371
+ 6742 7966
= 8405 8406
spec 8014 8161 8015
spec 8407 6541 8408
subst 8398 8399 8362 8404 8409
refl 8394
law 8411
subst 8397 8393 8362 8410 8412
+ 8359 1
+ 1000 7966
= 8414 8415
+ 4743 5
+ 8417 1
= 8418 8377
all 8419
spec 23 5866 1337
spec 8420 5851 8421
spec 8416 8357 8422
subst 8361 8394 8363 8413 8423
subst 8361 8363 8355 8392 8424
+ 8353 8085
+ 8359 8088
= 8427 8414
= 8088 1
* 6577 5
= 8430 1
+ 1100 1094
= 8432 1
+ 8161 1095
+ 6742 1094
= 8435 8371
refl 8434
law 8437
subst 8436 1095 6541 7161 8438
= 8432 7977
spec 7278 1 7279
refl 7315
law 8442
subst 8440 1097 8161 8441 8443
subst 8433 8434 8357 8439 8444
spec 8313 1 8319
subst 8431 7315 8357 8445 8446
= 8088 61
refl 8085
law 8449
subst 8448 210 7253 8326 8450
subst 8429 7314 8357 8447 8451
refl 8426
law 8453
subst 8428 8085 8357 8452 8454
+ 1 8088
= 8089 8456
= 8087 1
* 8256 5
* 8258 17
= 8460 1
+ 66 1094
+ 289 1115
= 8463 1
+ 5866 1094
+ 1000 1115
= 8466 8374
refl 8465
law 8468
subst 8467 1094 5851 5915 8469
+ 1 1115
= 8463 8471
spec 8162 5 8163
refl 8462
law 8474
subst 8472 66 5866 8473 8475
subst 8464 8465 8353 8470 8476
spec 8277 5 8278
subst 8461 8462 8353 8477 8478
= 8087 4737
refl 8084
law 8481
subst 8480 1042 8256 8282 8482
subst 8458 8459 8353 8479 8483
subst 8457 8084 8353 8484 8350
subst 8090 8426 8358 8455 8485
subst 8090 8358 8355 8425 8486
subst 8356 8086 8355 8487 8350
+ 8161 5866
+ 7913 8489
+ 6742 1000
+ 7915 8491
= 8492 1
+ 8161 8353
+ 6541 8494
+ 5851 8371
+ 6742 7920
= 8496 8497
+ 5 7966
= 8027 8499
all 8500
spec 34 6541 1337
spec 8501 8161 8502
spec 8498 8353 8503
+ 5851 8489
+ 6541 8505
+ 4780 8491
+ 5851 8507
= 8508 7920
= 8507 1
+ 5851 5866
+ 8161 8511
+ 4780 1000
+ 6742 8513
= 8514 8371
spec 7968 5866 7969
refl 8512
law 8517
subst 8515 8511 8353 8516 8518
spec 8407 5866 8408
subst 8510 8512 8494 8519 8520
refl 8506
law 8522
subst 8509 8505 8494 8521 8523
spec 8024 8489 8031
subst 8493 8506 8495 8524 8525
subst 8493 8495 8355 8504 8526
+ 7913 1098
+ 7915 4209
= 8529 8022
= 4209 1
+ 5866 8161
+ 1 1000
= 8374 8533
spec 15 5866 1337
spec 8534 8161 8535
+ 5866 1097
+ 1000 1100
= 8538 8374
refl 8537
law 8540
subst 8539 1097 8161 8441 8541
+ 1 1100
= 4209 8543
refl 1098
law 8545
subst 8544 66 5866 8473 8546
subst 8531 8537 8532 8542 8547
subst 8531 8532 8489 8536 8548
refl 8528
law 8550
subst 8530 1098 8489 8549 8551
+ 1 4209
= 8082 8553
refl 1099
law 8555
subst 8554 1096 7913 7983 8556
subst 8083 8528 8490 8552 8557
subst 8083 8490 8355 8527 8558
subst 8083 8355 8086 8488 8559
subst 8083 8086 1105 8352 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
gen 8566
gen 8567
mp 1113 8081 8568
intro 8569
= 280 1
refl 105
law 8572
= 1 1046
subst 8574 105 18 1337 8573
subst 8571 105 105 8573 8575
refl 18
law 8577
subst 8571 18 105 8576 8578
intro 8579
gen 8580
gen 8581
gen 8582
gen 8583
mp 1093 8570 8584
intro 8585
+ 6286 0
= 8587 1
= 6286 1
s 51
s 8590
s 8591
* 8592 56
+ 993 8593
* 8592 66
+ 6286 8595
= 8596 1
+ 61 5863
+ 61 8598
+ 992 8599
= 1 6704
= 6704 1
+ 61 61
+ 8603 5864
+ 5866 5866
+ 8605 5869
= 8606 1
+ 992 8598
+ 61 8608
+ 5866 6045
= 8610 6061
+ 1000 8
+ 5 8374
= 8612 8613
all 8614
spec 34 61 1337
spec 8615 992 8616
spec 8611 8598 8617
+ 61 5864
+ 61 8619
+ 5866 5869
+ 5866 8621
= 8622 5991
spec 8611 5863 8617
refl 8620
law 8625
subst 8623 8619 8608 8624 8626
+ 8605 1
+ 5866 5991
= 8628 8629
+ 1000 5
+ 8631 1
= 8632 8612
all 8633
spec 23 61 1337
spec 8634 61 8635
spec 8630 5864 8636
subst 8607 8620 8609 8627 8637
subst 8607 8609 8600 8618 8638
+ 8603 283
+ 8605 4142
= 8641 8628
refl 8640
law 8643
subst 8642 283 5864 6138 8644
+ 1 4142
= 6704 8646
= 6288 5991
refl 995
law 8649
subst 8648 56 61 6088 8650
refl 1083
law 8652
subst 8647 995 8603 8651 8653
subst 8602 8640 8604 8645 8654
subst 8602 8604 8600 8639 8655
subst 8601 1083 8600 8656 8653
+ 992 991
+ 61 8603
+ 61 8659
+ 8658 8660
+ 991 989
+ 5866 8605
+ 5866 8663
+ 8662 8664
= 8665 1
+ 991 8660
+ 992 8667
+ 989 8664
+ 991 8669
= 8670 6045
= 8669 1
+ 991 8659
+ 61 8673
+ 989 8663
+ 5866 8675
= 8676 5991
= 8675 1
+ 991 8603
+ 61 8679
+ 989 8605
+ 5866 8681
= 8682 5991
= 8681 1
+ 991 61
+ 61 8685
+ 989 5866
+ 5866 8687
= 8688 5991
+ 989 1
= 8690 6084
spec 15 991 1337
spec 8691 61 8692
refl 8686
law 8694
subst 8689 8685 5862 8693 8695
+ 989 5991
+ 5866 8690
= 8697 8698
+ 988 8
+ 5 6806
= 8700 8701
all 8702
spec 34 991 1337
spec 8703 61 8704
spec 8699 61 8705
subst 8684 8686 5863 8696 8706
refl 8680
law 8708
subst 8683 8679 5863 8707 8709
spec 8699 8603 8705
subst 8678 8680 8598 8710 8711
refl 8674
law 8713
subst 8677 8673 8598 8712 8714
spec 8699 8659 8705
subst 8672 8674 8599 8715 8716
refl 8668
law 8718
subst 8671 8667 8599 8717 8719
+ 8662 1
+ 991 8690
= 8721 8722
spec 6067 991 6068
spec 8723 8660 8724
subst 8666 8668 8600 8720 8725
+ 8658 8593
+ 8662 8595
= 8728 8721
= 8595 1
+ 51 51
+ 51 8731
+ 51 8732
* 8733 61
* 8733 5866
= 8735 1
* 51 61
* 8732 61
+ 8737 8738
* 51 5866
* 8732 5866
+ 8740 8741
= 8742 1
+ 61 8738
+ 5866 8741
= 8745 5991
= 8741 1
* 8731 61
+ 8737 8748
* 8731 5866
+ 8740 8750
= 8751 1
+ 61 8748
+ 5866 8750
= 8754 5991
= 8750 1
+ 8737 8737
+ 8740 8740
= 8758 1
+ 61 8737
+ 5866 8740
= 8761 5991
spec 53 61 1337
refl 8760
law 8764
subst 8762 8737 61 8763 8765
+ 1 8740
= 8758 8767
refl 8757
law 8769
subst 8768 8737 61 8763 8770
subst 8759 8760 8603 8766 8771
* 8731 1
+ 52 52
= 8773 8774
+ 51 5
* 8776 1
+ 52 56
= 8777 8778
all 8779
spec 77 51 1337
spec 8780 51 8781
spec 8775 61 8782
subst 8756 8757 8603 8772 8783
refl 8753
law 8785
subst 8755 8748 8603 8784 8786
+ 1 8750
= 8751 8788
refl 8749
law 8790
subst 8789 8737 61 8763 8791
subst 8752 8753 8659 8787 8792
* 8732 1
+ 52 8773
= 8794 8795
spec 8780 8731 8781
spec 8796 61 8797
subst 8747 8749 8659 8793 8798
refl 8744
law 8800
subst 8746 8738 8659 8799 8801
+ 1 8741
= 8742 8803
refl 8739
law 8805
subst 8804 8737 61 8763 8806
subst 8743 8744 8660 8802 8807
* 8733 1
+ 52 8794
= 8809 8810
spec 8780 8732 8781
spec 8811 61 8812
subst 8736 8739 8660 8808 8813
* 8733 56
* 8733 66
= 8816 8809
refl 8815
law 8818
subst 8817 56 61 6088 8819
* 1 66
= 8595 8821
= 8592 1
+ 8732 51
= 8824 1
+ 8731 51
+ 51 8826
= 8827 1342
+ 8731 1
+ 51 1342
= 8829 8830
+ 8776 1
+ 51 8
= 8832 8833
all 8834
spec 23 51 1337
spec 8835 51 8836
spec 8831 51 8837
refl 8827
law 8839
subst 8828 8826 8732 8838 8840
+ 8732 1
+ 51 8829
= 8842 8843
spec 8835 8731 8836
spec 8844 51 8845
subst 8825 8827 8733 8841 8846
s 8732
= 1 8824
+ 8732 0
s 8850
= 8851 155
add0 8732
law 8853
refl 8851
law 8855
subst 8852 8850 8732 8854 8856
addS 8732 0
law 8858
subst 8825 8851 8848 8857 8859
refl 8824
law 8861
subst 8849 8824 8848 8860 8862
= 8592 155
= 8591 1
s 8731
= 1 8826
= 8826 1
+ 8731 0
s 8869
= 8870 155
add0 8731
law 8872
refl 8870
law 8874
subst 8871 8869 8731 8873 8875
addS 8731 0
law 8877
subst 8868 8870 8866 8876 8878
refl 8826
law 8880
subst 8867 8826 8866 8879 8881
= 8591 155
= 1 8731
= 8731 1
s 179
= 8886 155
add0 51
law 8888
refl 8886
law 8890
subst 8887 179 51 8889 8891
addS 51 0
law 8893
subst 8885 8886 8590 8892 8894
refl 8731
law 8896
subst 8884 8731 8590 8895 8897
refl 8591
law 8899
subst 8883 8590 8731 8898 8900
subst 8865 8866 8826 8882 8901
subst 8865 8826 8732 8838 8902
refl 8592
law 8904
subst 8864 8591 8732 8903 8905
subst 8823 8848 8824 8863 8906
subst 8823 8824 8733 8847 8907
refl 8593
law 8909
subst 8822 8592 8733 8908 8910
subst 8730 8815 8734 8820 8911
subst 8730 8734 8660 8814 8912
refl 8727
law 8914
subst 8729 8593 8660 8913 8915
+ 1 8595
= 8596 8917
spec 8691 992 8692
refl 8594
law 8920
subst 8918 993 8658 8919 8921
subst 8597 8727 8661 8916 8922
subst 8597 8661 8600 8726 8923
subst 8597 8600 1083 8657 8924
* 8592 1
+ 6286 8926
= 6286 8927
= 1 66
refl 56
law 8930
subst 8929 56 0 1337 8931
* 8592 0
+ 993 8933
+ 6286 8933
= 1 8935
= 8935 1
+ 8658 0
add0 8658
law 8939
+ 8658 8933
+ 8662 8933
= 8942 8721
= 8933 1
* 8733 0
mul0 8733
law 8946
* 1 0
= 8933 8948
refl 8933
law 8950
subst 8949 8592 8733 8908 8951
subst 8944 8945 0 8947 8952
refl 8941
law 8954
subst 8943 8933 0 8953 8955
+ 1 8933
= 8935 8957
refl 8934
law 8959
subst 8958 993 8658 8919 8960
subst 8937 8941 8938 8956 8961
subst 8937 8938 8658 8940 8962
subst 8936 8934 8658 8963 8960
subst 8589 8658 8934 8964 8919
subst 8928 0 56 8932 8965
subst 8589 8594 1083 8925 8966
= 1 6286
refl 993
law 8969
subst 8968 993 8658 8919 8970
= 8587 6756
refl 1082
law 8973
subst 8972 993 8658 8919 8974
subst 8588 8938 8658 8940 8975
subst 8588 8658 993 8971 8976
subst 8588 993 1083 8967 8977
intro 8978
gen 8979
gen 8980
mp 1087 8586 8981
intro 8982
= 7251 1
spec 7330 1 7331
subst 8571 105 1075 8985 8575
= 1 280
= 105 1075
spec 15 17 1337
spec 8988 5 8989
subst 8987 18 1074 8990 8578
subst 8984 18 1075 8986 8991
intro 8992
gen 8993
gen 8994
gen 8995
gen 8996
mp 1081 8983 8997
intro 8998
+ 279 119
+ 9000 1061
= 9001 1
+ 1056 105
+ 7469 1046
= 9004 1
+ 207 105
+ 269 1046
= 9007 1
+ 207 18
+ 269 280
= 9010 1
+ 17 6579
+ 5 9012
+ 1058 1060
= 1 9014
= 9014 1
+ 17 205
+ 5 206
+ 9017 9018
+ 104 268
+ 9020 9017
= 9021 1
+ 5 6579
+ 17 9023
+ 104 25
+ 17 105
= 9025 9026
+ 119 8
+ 5 120
= 9028 9029
all 9030
spec 34 17 1337
spec 9031 5 9032
spec 9027 6579 9033
+ 205 9018
+ 17 9035
+ 268 9017
+ 104 9037
= 9038 105
= 9037 1
+ 5 207
+ 17 269
= 9042 25
+ 268 1
+ 1 268
= 9044 9045
spec 15 205 1337
spec 9046 206 9047
refl 9041
law 9049
subst 9043 207 6579 9048 9050
+ 268 25
+ 17 9044
= 9052 9053
+ 279 8
+ 279 1
+ 5 9056
= 9055 9057
all 9058
spec 34 205 1337
spec 9059 5 9060
spec 9054 206 9061
subst 9040 9041 9023 9051 9062
refl 9036
law 9064
subst 9039 9035 9023 9063 9065
+ 9020 1
+ 104 9044
= 9067 9068
= 5589 9028
all 9070
spec 23 17 1337
spec 9071 205 9072
spec 9069 9018 9073
subst 9022 9036 9024 9066 9074
subst 9022 9024 9013 9034 9075
+ 9017 1061
+ 9020 1060
= 9078 9067
spec 6699 5 6700
refl 9077
law 9081
subst 9079 1061 9018 9080 9082
+ 1 1060
= 9014 9084
spec 9046 17 9047
refl 1062
law 9087
subst 9085 1060 9017 9086 9088
subst 9016 9077 9019 9083 9089
subst 9016 9019 9013 9076 9090
subst 9015 1062 9013 9091 9088
+ 6579 1074
+ 6591 7251
= 9094 1
+ 5 9017
+ 206 9096
+ 17 9020
+ 205 9098
= 9099 1
+ 206 9017
+ 5 9101
+ 205 9020
+ 17 9103
= 9104 25
+ 205 105
+ 104 6697
= 9106 9107
+ 268 8
+ 5 9044
= 9109 9110
all 9111
spec 34 206 1337
spec 9112 17 9113
spec 9108 205 9114
refl 9102
law 9116
subst 9105 9101 9012 9115 9117
+ 205 25
+ 17 6697
= 9119 9120
spec 9112 5 9113
spec 9121 9017 9122
subst 9100 9102 9013 9118 9123
+ 205 1074
+ 206 9125
+ 268 7251
+ 205 9127
= 9128 6697
= 9127 1
+ 5 1060
+ 17 1058
= 9132 25
refl 9131
law 9134
subst 9133 1060 9017 9086 9135
spec 9054 17 9061
subst 9130 9131 9096 9136 9137
refl 9126
law 9139
subst 9129 9125 9096 9138 9140
+ 6591 1
+ 205 9044
= 9142 9143
+ 268 5
+ 9145 1
= 9146 9109
all 9147
spec 23 206 1337
spec 9148 205 9149
spec 9144 1074 9150
subst 9095 9126 9097 9141 9151
subst 9095 9097 9013 9124 9152
+ 6579 18
+ 6591 280
= 9155 9142
refl 9154
law 9157
subst 9156 18 1074 8990 9158
+ 1 280
= 9010 9160
refl 9009
law 9162
subst 9161 207 6579 9048 9163
subst 9011 9154 9093 9159 9164
subst 9011 9093 9013 9153 9165
subst 9011 9013 1062 9092 9166
+ 269 1
= 9168 9010
subst 9169 18 105 8575 9163
subst 9008 9009 1062 9167 9170
+ 1 1046
= 9172 9007
= 1 7469
refl 1056
law 9175
subst 9174 1056 207 1337 9176
refl 9006
law 9178
subst 9173 207 1056 9177 9179
subst 9005 9006 1062 9171 9180
+ 119 268
+ 104 9182
+ 1 9183
= 1 9004
+ 9182 1075
+ 206 279
+ 5 119
+ 9187 9188
= 9189 1
+ 1 9020
+ 119 9191
+ 119 279
+ 5 9193
+ 206 9194
= 9195 1
+ 119 9020
+ 1 9197
+ 206 9193
+ 5 9199
= 9200 8
+ 206 120
+ 119 1045
= 9202 9203
+ 205 8
+ 5 6697
= 9205 9206
all 9207
spec 34 119 1337
spec 9208 104 9209
spec 9204 268 9210
refl 9198
law 9212
subst 9201 9197 9183 9211 9213
+ 206 8
+ 5 1045
= 9215 9216
spec 9208 1 9209
spec 9217 9020 9218
subst 9196 9198 9184 9214 9219
+ 268 1075
+ 119 9221
+ 279 9188
+ 206 9223
= 9224 1045
= 9223 1
+ 1 1058
+ 5 9000
= 9228 8
+ 1 279
= 9056 9230
spec 15 268 1337
spec 9231 104 9232
refl 9227
law 9234
subst 9229 1058 9020 9233 9235
+ 267 8
+ 267 1
+ 5 9238
= 9237 9239
all 9240
spec 34 268 1337
spec 9241 1 9242
spec 9058 104 9243
subst 9226 9227 9191 9236 9244
refl 9222
law 9246
subst 9225 9221 9191 9245 9247
+ 9187 1
+ 206 9056
= 9249 9250
+ 5640 1
= 9252 9205
all 9253
spec 23 119 1337
spec 9254 268 9255
spec 9251 1075 9256
subst 9190 9222 9192 9248 9257
subst 9190 9192 9184 9220 9258
+ 9182 105
+ 9187 1046
= 9261 9249
refl 9260
law 9263
subst 9262 105 1075 8985 9264
= 9004 9172
spec 9231 119 9232
refl 9003
law 9268
subst 9266 1056 9182 9267 9269
subst 9005 9260 9186 9265 9270
subst 9005 9186 9184 9259 9271
subst 9185 9003 9184 9272 9269
+ 9020 7329
+ 9193 9018
= 9275 1
+ 1 9182
+ 104 9277
all 9217
spec 34 104 1337
spec 9279 1 9280
spec 9030 9182 9281
+ 268 7329
+ 104 9283
+ 279 9018
+ 119 9285
= 9286 120
= 9285 1
+ 1 1056
+ 5 7469
= 9290 8
refl 9289
law 9292
subst 9291 1056 9182 9267 9293
spec 9058 119 9243
subst 9288 9289 9277 9294 9295
refl 9284
law 9297
subst 9287 9283 9277 9296 9298
+ 9193 1
+ 119 9056
= 9300 9301
+ 1061 1
= 9303 9215
all 9304
spec 23 104 1337
spec 9305 268 9306
spec 9302 7329 9307
subst 9276 9284 9278 9299 9308
subst 9276 9278 9184 9282 9309
+ 9020 120
+ 9193 1061
= 9312 9300
spec 8324 1 8325
refl 9311
law 9315
subst 9313 120 7329 9314 9316
+ 1 1061
= 9001 9318
refl 1059
law 9320
subst 9319 1058 9020 9233 9321
subst 9002 9311 9274 9317 9322
subst 9002 9274 9184 9310 9323
subst 9002 9184 9003 9273 9324
subst 9002 9003 1062 9181 9325
intro 9326
intro 9327
gen 9328
gen 9329
gen 9330
gen 9331
gen 9332
gen 9333
gen 9334
gen 9335
mp 1073 8999 9336
intro 9337
+ 1045 280
+ 1046 280
= 9339 9340
= 9252 5604
= 5640 1042
imp 9342 9343
+ 7876 1
= 9345 8
= 7876 5
imp 9346 9347
all 9348
spec 40 1045 1337
spec 9349 1046 9350
spec 9344 280 9351
mp 9341 9352 1337
intro 9353
+ 5640 210
= 9355 1
+ 1042 105
+ 7877 1046
= 9358 1
+ 210 18
+ 272 280
= 9361 1
+ 17 7253
+ 5 9363
+ 1042 210
= 1 9365
= 9365 1
+ 9188 7251
+ 8256 7253
= 9369 1
+ 119 7251
+ 5 9371
+ 206 7253
+ 17 9373
= 9374 25
= 9373 1
+ 17 210
+ 104 272
= 9378 105
refl 9377
law 9380
subst 9379 210 7253 8326 9381
+ 206 105
+ 104 1045
= 9383 9384
spec 9208 17 9209
spec 9385 104 9386
subst 9376 9377 9363 9382 9387
refl 9372
law 9389
subst 9375 9371 9363 9388 9390
+ 8256 1
+ 17 1045
= 9392 9393
+ 127 1
+ 104 8
= 9395 9396
all 9397
spec 23 5 1337
spec 9398 119 9399
spec 9394 7251 9400
subst 9370 9372 9364 9391 9401
+ 9188 280
+ 8256 210
= 9404 9392
refl 9403
law 9406
subst 9405 280 7251 7332 9407
+ 1 210
= 9365 9409
spec 8324 5 8325
refl 9340
law 9412
subst 9410 1046 9188 9411 9413
subst 9367 9403 9368 9408 9414
subst 9367 9368 9364 9402 9415
subst 9366 9340 9364 9416 9413
+ 7253 1074
+ 6577 7251
= 9419 1
+ 17 119
+ 5 9421
+ 104 9422
+ 104 206
+ 17 9424
+ 119 9425
= 9426 1
+ 104 9421
+ 5 9428
+ 119 9424
+ 17 9430
= 9431 25
+ 119 105
+ 104 120
= 9433 9434
spec 9279 17 9280
spec 9435 119 9436
refl 9429
law 9438
subst 9432 9428 9363 9437 9439
+ 119 25
+ 17 120
= 9441 9442
spec 9279 5 9280
spec 9443 9421 9444
subst 9427 9429 9364 9440 9445
+ 119 1074
+ 104 9447
+ 206 7251
+ 119 9449
= 9450 120
= 9449 1
+ 5 125
+ 17 1401
= 9454 25
spec 8324 17 8325
refl 9453
law 9457
subst 9455 125 9421 9456 9458
+ 206 25
= 9460 9393
spec 9208 5 9209
spec 9461 17 9462
subst 9452 9453 9422 9459 9463
refl 9448
law 9465
subst 9451 9447 9422 9464 9466
+ 6577 1
= 9468 9203
spec 9305 119 9306
spec 9469 1074 9470
subst 9420 9448 9423 9467 9471
subst 9420 9423 9364 9446 9472
+ 7253 18
+ 6577 280
= 9475 9468
refl 9474
law 9477
subst 9476 18 1074 8990 9478
= 9361 9160
refl 9360
law 9481
subst 9480 210 7253 8326 9482
subst 9362 9474 9418 9479 9483
subst 9362 9418 9364 9473 9484
subst 9362 9364 9340 9417 9485
= 9172 9361
+ 272 1
= 9488 9361
subst 9489 18 105 8575 9482
subst 9487 210 1042 8342 9490
subst 9359 9360 9340 9486 9491
+ 1 9425
= 1 9358
+ 8256 1075
+ 8258 9188
= 9496 1
+ 1 9424
+ 17 9498
+ 5 105
= 9396 9500
spec 9031 1 9032
spec 9501 9424 9502
+ 206 1075
+ 17 9504
+ 205 9188
+ 104 9506
= 9507 105
= 9506 1
+ 1 1401
+ 5 4319
= 9511 8
spec 6699 104 6700
refl 9510
law 9514
subst 9512 1401 9424 9513 9515
spec 9112 1 9113
spec 9207 104 9517
subst 9509 9510 9498 9516 9518
refl 9505
law 9520
subst 9508 9504 9498 9519 9521
+ 8258 1
= 9523 9107
spec 9071 206 9072
spec 9524 1075 9525
subst 9497 9505 9499 9522 9526
subst 9497 9499 9493 9503 9527
+ 8256 105
+ 8258 1046
= 9530 9523
refl 9529
law 9532
subst 9531 105 1075 8985 9533
= 9358 9172
refl 9357
law 9536
subst 9535 1042 8256 8282 9537
subst 9359 9529 9495 9534 9538
subst 9359 9495 9493 9528 9539
subst 9494 9357 9493 9540 9537
+ 8323 7251
+ 5 205
+ 9543 7253
= 9544 1
+ 1 9449
+ 205 7253
+ 5 9547
= 9548 8
= 9547 1
+ 104 4319
= 9551 105
refl 9454
law 9553
subst 9552 1401 9424 9513 9554
spec 9108 104 9114
subst 9550 9454 9425 9555 9556
refl 9546
law 9558
subst 9549 9449 9425 9557 9559
+ 9543 1
= 9561 9206
spec 23 1 1337
spec 22 206 9563
spec 9562 7251 9564
subst 9545 9546 9493 9560 9565
+ 8323 280
+ 9543 210
= 9568 9561
refl 9567
law 9570
subst 9569 280 7251 7332 9571
= 9355 9409
spec 6699 1 6700
refl 9339
law 9575
subst 9573 1045 8323 9574 9576
subst 9356 9567 9542 9572 9577
subst 9356 9542 9493 9566 9578
subst 9356 9493 9357 9541 9579
subst 9356 9357 9340 9492 9580
mp 9341 9354 9581
intro 9582
intro 9583
gen 9584
gen 9585
gen 9586
gen 9587
gen 9588
gen 9589
mp 1055 9338 9590
intro 9591
intro 1337
mp 1041 9592 9593
intro 9594
mp 982 1337 1337
intro 9596
intro 9597
mp 984 1337 9598
intro 9599
dne 9600
mp 732 1337 1337
intro 9602
intro 9603
mp 981 9601 9604
intro 9605
dne 9606
intro 9607
mp 987 9595 9608
intro 9609
mp 418 1337 1337
intro 9611
intro 9612
mp 984 1337 9613
intro 9614
dne 9615
intro 9616
mp 986 9610 9617
intro 9618
= 231 17
imp 9620 86
all 9621
imp 9622 86
spec 160 1 1337
mp 154 9624 1337
spec 1157 1 1337
+ 1154 5
= 9627 1
= 1 104
= 1 125
refl 127
law 9631
subst 9630 127 17 1337 9632
refl 17
law 9634
subst 9629 17 127 9633 9635
= 9627 120
= 1 17
refl 5
law 9639
subst 9638 5 155 1337 9640
+ 51 1075
+ 104 155
+ 119 6
= 1 9644
= 9644 1
+ 104 1342
+ 119 8776
= 9648 1
+ 51 105
+ 51 1046
= 9651 1342
refl 9650
law 9653
subst 9652 105 1075 8985 9654
+ 119 1342
+ 51 120
= 9656 9657
spec 9279 51 9280
spec 9658 1 9659
subst 9649 9650 9642 9655 9660
= 9644 120
= 6 1
spec 15 1 1337
spec 14 51 9664
+ 5 51
= 1 9666
= 9666 1
s 6756
+ 5 0
s 9670
= 9671 155
add0 1
law 9673
refl 9669
law 9675
subst 9672 6756 1 9674 9676
addS 1 0
law 9678
subst 9668 9669 155 9677 9679
refl 6249
law 9681
subst 9667 6249 155 9680 9682
subst 9663 6249 1342 9665 9683
refl 9643
law 9685
subst 9662 155 1342 9684 9686
subst 9646 9647 9642 9661 9687
subst 9645 9643 9642 9688 9686
+ 51 104
+ 9690 1
+ 51 119
+ 9692 5
= 9693 1
+ 9692 1
= 9695 9657
spec 8835 104 8836
spec 9696 1 9697
subst 9694 9650 9642 9655 9698
= 9627 13
= 1154 1
+ 104 51
spec 7330 51 7331
+ 119 51
= 1 9704
= 9704 1
+ 104 0
s 9707
+ 119 0
s 9709
= 9710 155
add0 104
law 9712
refl 9708
law 9714
subst 9711 9707 104 9713 9715
addS 104 0
law 9717
subst 9706 9708 230 9716 9718
refl 9702
law 9720
subst 9705 9702 230 9719 9721
subst 9701 9702 9690 9703 9722
refl 231
law 9724
subst 9700 230 9690 9723 9725
subst 9628 9691 9642 9699 9726
subst 9628 9642 9643 9689 9727
subst 9637 155 5 9641 9728
subst 9628 127 17 9636 9729
mp 9620 9626 9730
intro 9731
mp 1159 1337 9732
intro 9733
gen 9734
mp 158 9625 9735
intro 9736
dne 9737
mp 9623 1337 9738
intro 9739
= 104 1
= 104 105
subst 5799 1 0 1337 5817
= 1 9707
+ 17 0
add0 17
law 9746
refl 9745
law 9748
subst 9744 9745 17 9747 9749
subst 9742 0 1 9743 9750
subst 9741 25 5 1337 9751
mp 37 1337 9752
intro 9753
dne 9754
mp 9623 1337 9755
intro 9756
mp 154 9740 9757
intro 9758
dne 9759
mp 9623 1337 9760
intro 9761
gen 9762
mp 99 1337 9763
intro 9764
dne 9765
intro 9766
intro 9767
gen 9768
gen 9769
mp 178 9619 9770
intro 9771
imp 174 86
= 8 138
imp 9774 86
all 9775
imp 9776 86
imp 9773 9777
all 9778
imp 168 9779
all 9780
imp 94 86
= 8 0
imp 9783 86
all 9784
imp 9785 86
imp 9782 9786
all 9787
ind 168
spec 94 1 1337
mp 94 1337 9790
intro 9791
dne 9792
intro 9793
gen 9794
mp 9788 9789 9795
= 25 230
imp 9797 86
all 9798
imp 9799 86
= 8 1154
imp 9801 86
all 9802
imp 9803 86
spec 145 1 1337
spec 144 17 9805
= 120 5
imp 9807 86
all 9808
imp 9809 86
imp 9810 86
= 8 119
imp 9812 86
all 9813
imp 9814 86
imp 9811 9815
spec 9816 1 1337
= 1155 5
imp 9818 86
all 9819
imp 9820 86
= 1155 6
imp 9822 86
all 9823
imp 9824 86
imp 9810 9825
spec 145 17 1337
spec 9826 1 9827
mp 113 9828 1337
subst 9821 155 5 9641 9829
mp 9623 1337 9830
intro 9831
mp 5574 9817 9832
mp 5806 9806 9833
subst 9804 155 5 9641 9834
mp 9800 1337 9835
intro 9836
gen 9837
mp 158 9625 9838
intro 9839
dne 9840
mp 9777 1337 9841
intro 9842
= 8 230
imp 9844 86
all 9845
imp 9846 86
spec 94 6 1337
subst 9847 0 1 9743 9848
mp 9777 1337 9849
intro 9850
mp 154 9843 9851
intro 9852
dne 9853
intro 9854
gen 9855
intro 9856
gen 9857
mp 9781 9796 9858
mp 169 9772 9859
intro 9860
= 155 0
imp 9862 86
= 6 155
imp 9864 86
all 9865
imp 9866 86
imp 9863 9867
imp 160 9868
all 9869
= 0 0
imp 9871 86
= 0 155
imp 9873 86
all 9874
imp 9875 86
imp 9872 9876
ind 160
refl 0
law 9879
mp 9871 1337 9880
intro 9881
dne 9882
intro 9883
mp 9877 9878 9884
= 155 155
spec 9865 1 1337
refl 155
law 9888
mp 9886 9887 9889
intro 9890
intro 9891
intro 9892
gen 9893
mp 9870 9885 9894
mp 161 9861 9895
intro 9896
nz 1
law 9898
+ 5 155
= 9900 9670
+ 1 6
= 9902 6756
= 6 0
imp 9903 9904
+ 1 138
= 9906 13
= 138 5
imp 9907 9908
all 9909
spec 46 155 1337
spec 9910 0 9911
spec 9905 5 9912
+ 17 6
= 9914 1
+ 138 5
= 9916 1
= 1 9745
add0 5
law 9919
refl 9670
law 9921
subst 9918 9670 5 9920 9922
subst 9917 5 9670 9923 1337
+ 51 13
= 1 9916
+ 51 17
+ 9927 5
= 9928 1
+ 51 18
= 9930 1342
refl 8833
law 9932
subst 9931 8 13 6128 9933
+ 9927 1
+ 51 25
= 9935 9936
spec 8835 5 8836
spec 9937 1 9938
subst 9929 8833 9925 9934 9939
= 9916 13
= 138 1
spec 6126 51 6127
+ 17 51
= 1 9944
= 9944 1
s 9745
= 9947 155
refl 9671
law 9949
subst 9948 9670 5 9920 9950
addS 5 0
law 9952
subst 9946 9671 6 9951 9953
refl 9666
law 9955
subst 9945 9666 6 9954 9956
subst 9942 9666 8776 9943 9957
refl 7
law 9959
subst 9941 6 8776 9958 9960
subst 9917 8832 9925 9940 9961
subst 9926 7 9925 9962 9960
+ 5 1342
+ 17 8776
= 9965 1
+ 17 1342
= 9967 9936
all 9501
spec 34 5 1337
spec 9969 51 9970
spec 9968 1 9971
subst 9966 8833 9925 9934 9972
= 9914 25
refl 9900
law 9975
subst 9974 155 1342 9684 9976
subst 9915 9964 9925 9973 9977
subst 9915 9925 7 9963 9978
subst 9915 7 9670 9924 9979
mp 9901 9913 9980
mp 9862 9899 9981
mp 86 1337 9982
intro 9983
gen 9984
mp 149 1337 9985
intro 9986
dne 9987
intro 9988
gen 9989
mp 152 9897 9990
intro 9991
= 231 138
imp 9993 86
all 9994
imp 9995 86
spec 9994 1 1337
= 5727 155
= 1 127
refl 25
law 10000
subst 9999 25 5 1337 10001
subst 9638 5 25 10002 9640
= 5727 1
+ 51 42
s 25
= 1 5728
= 5728 1
+ 42 51
+ 5 104
+ 10010 51
= 10011 1
+ 1 9927
= 9964 8833
spec 34 1 1337
spec 33 51 10015
spec 10014 17 10016
+ 1 9944
+ 5 9702
= 10019 8
spec 8988 51 8989
refl 10018
law 10022
subst 10020 9944 9927 10021 10023
+ 10010 1
= 10025 9500
spec 22 17 9563
spec 10026 51 10027
subst 10012 10018 10013 10024 10028
subst 10012 10013 10005 10017 10029
s 42
= 1 10011
+ 42 0
s 10033
+ 10010 0
s 10035
= 10036 155
add0 42
law 10038
refl 10034
law 10040
subst 10037 10033 42 10039 10041
addS 42 0
law 10043
subst 10012 10034 10031 10042 10044
refl 10009
law 10046
subst 10032 10009 10031 10045 10047
= 5728 155
spec 8988 1 8989
refl 10006
law 10051
subst 10049 25 42 10050 10052
subst 10008 10031 10009 10048 10053
subst 10008 10009 10005 10030 10054
subst 10007 10006 10005 10055 10052
+ 9690 5
= 10057 1
+ 51 127
= 10059 1342
refl 9936
law 10061
subst 10060 25 42 10050 10062
= 9691 9650
spec 8835 17 8836
spec 10064 1 10065
subst 10058 9936 10005 10063 10066
= 5727 13
= 230 1
= 1 9702
= 9702 1
= 9708 155
refl 9947
law 10073
subst 10072 9745 17 9747 10074
addS 17 0
law 10076
subst 10071 9947 138 10075 10077
refl 9944
law 10079
subst 10070 9944 138 10078 10080
subst 10069 9944 9927 10021 10081
refl 139
law 10083
subst 10068 138 9927 10082 10084
subst 10004 9935 10005 10067 10085
subst 10004 10005 10006 10056 10086
subst 9998 25 5 10003 10087
mp 140 9997 10088
intro 10089
mp 9996 1337 10090
intro 10091
gen 10092
mp 99 1337 10093
intro 10094
dne 10095
intro 10096
gen 10097
gen 10098
mp 146 9992 10099
intro 10100
+ 1401 1
= 10102 125
imp 10103 86
all 10104
imp 10105 86
+ 4319 1
= 10107 1401
imp 10108 86
all 10109
imp 10110 86
+ 1401 8
= 10112 125
spec 10109 8 1337
+ 4319 18
= 10115 1075
= 1 206
= 1 1060
refl 1061
law 10119
subst 10118 1061 119 1337 10120
refl 119
law 10122
subst 10117 119 1061 10121 10123
+ 1060 1
= 10115 10125
subst 8574 105 17 1337 8573
subst 9629 17 105 10127 9635
= 10115 1
+ 5 9424
+ 1 10130
+ 1061 105
+ 1060 1046
= 1 10133
= 10133 1
+ 9018 1075
+ 9017 9188
= 10137 1
+ 5 9498
spec 9969 1 9970
spec 32 9424 10140
+ 5 9504
+ 17 9506
= 10143 25
refl 10142
law 10145
subst 10144 9504 9498 9519 10146
+ 9017 1
= 10148 9120
spec 9398 206 9399
spec 10149 1075 10150
subst 10138 10142 10139 10147 10151
subst 10138 10139 10131 10141 10152
+ 9018 105
+ 9017 1046
= 10155 10148
refl 10154
law 10157
subst 10156 105 1075 8985 10158
= 10133 9172
refl 10132
law 10161
subst 10160 1061 9018 9080 10162
subst 10135 10154 10136 10159 10163
subst 10135 10136 10131 10153 10164
subst 10134 10132 10131 10165 10162
+ 9424 13
+ 119 205
+ 10168 1074
= 10169 1
+ 1 9018
+ 104 10171
+ 119 9096
= 10173 1
+ 104 9018
+ 1 10175
+ 119 9017
+ 5 10177
= 10178 8
spec 9443 206 9444
refl 10176
law 10181
subst 10179 10175 10130 10180 10182
spec 9030 9018 9281
subst 10174 10176 10131 10183 10184
+ 206 13
+ 104 10186
+ 119 9125
= 10188 120
= 9125 1
= 9131 8
refl 9318
law 10192
subst 10191 1061 9018 9080 10193
spec 9207 5 9517
subst 10190 9318 10171 10194 10195
refl 10187
law 10197
subst 10189 10186 10171 10196 10198
+ 10168 1
+ 119 6697
= 10200 10201
spec 9305 206 9306
spec 10202 13 10203
subst 10170 10187 10172 10199 10204
subst 10170 10172 10131 10185 10205
+ 9424 8
+ 10168 18
= 10208 10200
refl 10207
law 10210
subst 10209 8 13 6128 10211
+ 1 18
= 10115 10213
refl 10112
law 10215
subst 10214 1401 9424 9513 10216
subst 10129 10207 10167 10212 10217
subst 10129 10167 10131 10206 10218
subst 10129 10131 10132 10166 10219
subst 10126 105 17 10128 10220
subst 10116 1061 119 10124 10221
mp 10113 10114 10222
intro 10223
mp 10111 1337 10224
intro 10225
gen 10226
mp 108 1337 10227
intro 10228
dne 10229
mp 10106 1337 10230
intro 10231
gen 10232
mp 123 1337 10233
intro 10234
dne 10235
intro 10236
intro 10237
gen 10238
gen 10239
gen 10240
gen 10241
mp 137 10101 10242
intro 10243
= 120 17
imp 10245 86
all 10246
imp 10247 86
= 1045 104
imp 10249 86
all 10250
imp 10251 86
= 9028 17
spec 10250 8 1337
+ 206 18
= 10255 1
= 10255 13
= 1 119
= 1 1042
refl 1046
law 10260
subst 10259 1046 104 1337 10261
refl 104
law 10263
subst 10258 104 1046 10262 10264
+ 1 9188
+ 1042 5
= 1 10267
= 10267 1
+ 9188 1
+ 8256 5
= 10271 1
+ 5 7329
spec 32 119 10140
+ 17 1061
= 10275 25
refl 9029
law 10277
subst 10276 120 7329 9314 10278
spec 9394 1 9400
subst 10272 9029 10273 10279 10280
subst 10272 10273 10266 10274 10281
= 10267 13
refl 5589
law 10284
subst 10283 1046 9188 9411 10285
subst 10269 10270 10266 10282 10286
subst 10268 5589 10266 10287 10285
+ 119 13
+ 206 1074
= 10290 1
+ 5 1042
= 10292 8
refl 9172
law 10294
subst 10293 1046 9188 9411 10295
spec 9217 5 9218
subst 10291 9172 10266 10296 10297
= 10255 1045
refl 9028
law 10300
subst 10299 8 13 6128 10301
subst 10256 10289 10266 10298 10302
subst 10256 10266 5589 10288 10303
subst 10257 1046 104 10265 10304
subst 10256 105 17 10128 10305
mp 10253 10254 10306
intro 10307
mp 10252 1337 10308
intro 10309
gen 10310
mp 108 1337 10311
intro 10312
dne 10313
mp 10248 1337 10314
intro 10315
gen 10316
mp 108 1337 10317
intro 10318
dne 10319
intro 10320
intro 10321
gen 10322
gen 10323
gen 10324
mp 118 10244 10325
intro 10326
= 9670 1
spec 98 0 1337
= 9745 1
subst 10330 5 1 1337 9920
mp 10328 10329 10331
intro 10332
intro 10333
gen 10334
gen 10335
mp 103 10327 10336
intro 10337
spec 92 1 1337
spec 3 1 1337
mp 3 10339 10340
intro 10341
gen 10342
mp 95 10338 10343
intro 10344
= 6756 1
spec 87 0 1337
mp 10346 10347 9674
intro 10348
gen 10349
mp 90 10345 10350
intro 10351
* 66 155
* 5 155
* 17 10354
= 10353 10355
imp 81 10356
all 10357
* 56 0
* 5 8948
= 10359 10360
ind 81
* 66 0
= 10363 1
* 5 0
* 17 0
= 10366 67
= 1 10365
mul0 1
law 10369
refl 8948
law 10371
subst 10368 8948 0 10370 10372
refl 10365
law 10374
subst 10367 0 8948 10373 10375
= 1 10366
mul0 5
law 10378
subst 10377 10365 0 10379 10375
subst 398 10365 10360 10376 10380
mul0 56
law 10382
subst 10364 0 10360 10381 10383
mp 10361 10362 10384
* 289 6
= 10386 1
+ 79 66
* 289 5
+ 10389 289
= 10390 1
+ 80 66
* 104 66
+ 10393 289
= 10394 1
+ 56 5
* 17 10396
+ 66 17
* 104 10398
= 10399 1097
* 17 6
= 1 10401
mulS 5 1
law 10403
refl 10354
law 10405
subst 10402 10354 10396 10404 10406
refl 10397
law 10408
subst 10400 10396 10354 10407 10409
= 1 10399
+ 66 1
* 104 10412
+ 10393 1097
= 10413 10414
spec 7306 56 7307
spec 10415 5 10416
subst 10411 10397 10392 10417 10409
subst 10395 10397 10355 10410 10418
+ 1 289
= 10390 10420
refl 10388
law 10422
subst 10421 79 80 1337 10423
subst 10391 10392 10355 10419 10424
mulS 66 1
law 10426
subst 10387 10388 10355 10425 10427
intro 10428
gen 10429
mp 10358 10385 10430
gen 10431
gen 10432
mp 84 10352 10433
intro 10434
* 280 5
= 10436 1
* 5 280
= 10438 1
+ 4737 61
+ 8101 5866
= 10441 1
+ 67 61
+ 1103 5866
+ 1103 1
= 10444 10445
spec 63 1 1337
spec 62 5 10447
refl 10443
law 10449
subst 10446 61 56 10448 10450
+ 1 5866
= 10441 10452
spec 62 17 10447
refl 10440
law 10455
subst 10453 4737 67 10454 10456
subst 10442 10443 74 10451 10457
* 5 105
+ 8101 56
= 10459 10460
spec 70 17 6108
spec 10461 5 10462
subst 10439 10440 74 10458 10463
* 280 1
* 1 280
= 10465 10466
spec 63 18 1337
spec 10467 1 10468
subst 10437 6132 74 10464 10469
gen 10470
gen 10471
gen 10472
mp 78 10435 10473
intro 10474
* 17 9900
* 17 155
+ 66 10477
= 10476 10478
imp 69 10479
all 10480
* 5 6756
+ 56 10365
= 10482 10483
ind 69
* 17 9670
= 10486 1
= 66 1
+ 56 0
+ 66 0
= 10490 10412
refl 10489
law 10492
subst 10491 0 10365 10380 10493
= 1 10490
add0 56
law 10496
subst 10495 10489 56 10497 10493
subst 10488 10489 10483 10494 10498
= 10486 67
refl 10482
law 10501
subst 10500 6756 1 9674 10502
subst 10487 56 10483 10499 10503
mp 10484 10485 10504
* 104 9914
= 10506 1
* 17 9
* 104 5628
= 10509 1
+ 65 17
* 104 18
+ 10512 104
= 10513 1
+ 68 17
+ 289 1103
+ 10516 104
= 10517 1
+ 67 17
+ 66 10519
+ 1103 104
+ 289 10521
+ 289 1
= 10522 10523
* 104 6
= 1 10525
mulS 17 1
law 10527
refl 10477
law 10529
subst 10526 10477 10519 10528 10530
refl 10520
law 10532
subst 10524 10519 10477 10531 10533
+ 10516 1
+ 289 10445
= 10535 10536
+ 4135 5
+ 10538 1
+ 4135 8
= 10539 10540
all 10541
spec 23 66 1337
spec 10542 67 10543
spec 10537 17 10544
subst 10518 10520 10478 10534 10545
= 10513 1075
refl 10511
law 10548
subst 10547 65 68 1337 10549
subst 10514 10515 10478 10546 10550
mulS 17 8
law 10552
subst 10510 10511 10478 10551 10553
= 10506 1097
addS 5 1
law 10556
refl 10476
law 10558
subst 10555 9900 9 10557 10559
subst 10507 10508 10478 10554 10560
intro 10561
gen 10562
mp 10481 10505 10563
gen 10564
gen 10565
mp 72 10475 10566
intro 10567
* 155 5
= 10354 10569
imp 62 10570
all 10571
= 8948 48
ind 62
= 10365 1
* 0 5
= 1 10576
spec 49 1 1337
refl 48
law 10579
subst 10577 48 0 10578 10580
subst 10575 0 48 10581 10370
mp 10573 10574 10582
= 10401 1
= 10398 1
+ 61 5
* 6 17
= 1 10587
spec 59 1 1337
spec 58 5 10589
refl 10569
law 10591
subst 10588 10569 10586 10590 10592
= 10398 42
refl 10396
law 10595
subst 10594 56 61 1337 10596
subst 10585 10586 10569 10593 10597
subst 10584 10396 10569 10598 10404
intro 10599
gen 10600
mp 10572 10583 10601
gen 10602
mp 64 10568 10603
intro 10604
* 6 155
+ 10354 155
= 10606 10607
imp 58 10608
all 10609
* 155 0
+ 8948 0
= 10611 10612
ind 58
* 6 0
= 10615 1
+ 10365 0
= 1 10617
add0 8948
law 10619
refl 10612
law 10621
subst 10618 10612 8948 10620 10622
subst 398 8948 10612 10623 10373
mul0 155
law 10625
subst 10616 0 10612 10624 10626
mp 10613 10614 10627
* 138 6
= 10629 1
+ 55 6
* 138 5
+ 10632 138
= 10633 1
+ 57 6
+ 66 5
+ 10636 138
= 10637 1
+ 57 5
s 10639
+ 10636 17
s 10641
= 10642 1
+ 10396 1
s 10644
+ 10398 5
s 10646
= 10647 1
+ 10396 155
+ 10398 6
= 10650 9902
refl 10649
law 10652
subst 10651 10396 10354 10407 10653
= 1 10650
addS 10396 1
law 10656
subst 10655 10649 10645 10657 10653
subst 10648 10649 10607 10654 10658
= 10642 155
+ 10636 1
+ 10412 5
= 10661 10662
+ 289 5
+ 10664 1
+ 10523 5
= 10665 10666
all 10667
spec 29 56 1337
spec 10668 1 10669
spec 10663 5 10670
refl 10640
law 10672
subst 10660 10639 10644 10671 10673
subst 10643 10645 10607 10659 10674
addS 57 5
law 10676
subst 10638 10640 10607 10675 10677
= 10633 9906
refl 10631
law 10680
subst 10679 55 57 1337 10681
subst 10634 10635 10607 10678 10682
mulS 6 1
law 10684
subst 10630 10631 10607 10683 10685
intro 10686
gen 10687
mp 10610 10628 10688
gen 10689
mp 60 10605 10690
intro 10691
* 51 155
= 10693 155
imp 53 10694
all 10695
* 51 0
= 10697 0
ind 53
mul0 51
law 10700
mp 10698 10699 10701
* 51 6
= 10703 1
+ 52 51
+ 190 51
= 10706 1
+ 52 0
s 10708
+ 190 0
s 10710
= 10711 1
s 52
= 191 155
refl 10713
law 10715
subst 10714 52 1 1337 10716
= 10711 155
add0 52
law 10719
refl 10709
law 10721
subst 10718 10708 52 10720 10722
subst 10712 10713 155 10717 10723
addS 52 0
law 10725
subst 10707 10709 155 10724 10726
mulS 51 1
law 10728
subst 10704 10705 155 10727 10729
intro 10730
gen 10731
mp 10696 10702 10732
mp 54 10692 10733
intro 10734
* 0 155
= 10736 0
imp 49 10737
all 10738
* 0 0
= 10740 0
ind 49
mul0 0
law 10743
mp 10741 10742 10744
* 0 6
= 10746 1
+ 48 0
+ 10576 0
= 10749 1
add0 48
law 10751
subst 10750 48 0 1337 10752
mulS 0 1
law 10754
subst 10747 10748 0 10753 10755
intro 10756
gen 10757
mp 10739 10745 10758
mp 50 10735 10759
intro 10760
= 105 25
= 104 17
imp 10762 10763
= 120 8
= 119 5
imp 10765 10766
all 10767
spec 40 17 1337
spec 10768 5 10769
spec 10764 1 10770
= 127 1
= 10010 1
spec 14 5 9664
subst 10773 13 8 10774 1337
subst 10772 42 8 10775 10050
mp 36 10771 10776
intro 10777
gen 10778
gen 10779
gen 10780
mp 47 10761 10781
intro 10782
+ 17 155
= 10784 9900
imp 10785 37
imp 38 10786
all 10787
= 9670 6756
imp 10789 96
ind 38
subst 10330 6756 1 9674 1337
subst 5812 9670 1 10792 9923
intro 10793
mp 10790 10791 10794
= 10006 9
inj 25 8
law 10797
+ 104 6
= 10799 1
subst 10800 9900 9 10557 1337
= 1 10799
addS 17 1
law 10803
refl 10784
law 10805
subst 10802 10784 10006 10804 10806
subst 10008 10784 9 10801 10807
mp 10796 10798 10808
mp 36 1337 10809
intro 10810
intro 10811
gen 10812
mp 10788 10795 10813
gen 10814
gen 10815
mp 41 10783 10816
intro 10817
+ 104 18
= 10819 1
+ 280 5
= 10821 1
+ 1074 1
+ 7251 1
= 10824 9026
spec 9398 17 9399
spec 10825 1 10826
= 10821 13
refl 19
law 10829
subst 10828 18 1074 8990 10830
subst 10822 10823 31 10827 10831
= 1 10821
+ 280 1
= 10834 9025
spec 9071 5 9072
spec 10835 1 10836
subst 10833 19 20 10837 10830
subst 10820 19 31 10832 10838
gen 10839
gen 10840
gen 10841
mp 35 10818 10842
intro 10843
+ 17 13
+ 127 17
= 1 10846
spec 9071 1 9072
spec 9397 5 10848
refl 26
law 10850
subst 10847 26 10845 10849 10851
= 10819 105
refl 20
law 10854
subst 10853 8 13 6128 10855
subst 10820 10845 26 10852 10856
subst 10822 20 26 10857 10837
gen 10858
gen 10859
gen 10860
mp 30 10844 10861
intro 10862
+ 18 155
+ 17 9900
= 10864 10865
imp 21 10866
all 10867
+ 8 0
+ 5 6756
= 10869 10870
ind 21
+ 18 0
= 10873 1
= 18 25
= 1 9670
refl 6756
law 10877
subst 10876 6756 1 9674 10878
refl 8
law 10880
subst 10875 1 6756 10879 10881
add0 8
law 10883
subst 10874 8 10870 10882 10884
mp 10871 10872 10885
+ 280 6
= 10887 1
s 19
s 10821
= 10890 1
s 20
s 10819
= 10893 1
+ 17 9
+ 104 5628
= 10896 105
= 1 9914
subst 10898 9900 9 10557 9976
refl 10895
law 10900
subst 10897 9 9900 10899 10901
= 1 10896
addS 17 8
law 10904
subst 10903 10895 10892 10905 10901
subst 10894 10895 10865 10902 10906
= 10890 155
refl 10889
law 10909
subst 10908 19 20 1337 10910
subst 10891 10892 10865 10907 10911
addS 18 1
law 10913
subst 10888 10889 10865 10912 10914
intro 10915
gen 10916
mp 10868 10886 10917
gen 10918
gen 10919
mp 24 10863 10920
intro 10921
+ 155 5
= 9900 10923
imp 14 10924
all 10925
= 6756 2
ind 14
= 1 6594
refl 2
law 10930
subst 10929 2 1 10340 10931
subst 10328 1 2 10932 9674
mp 10927 10928 10933
= 5628 1
s 13
+ 6 17
= 1 10937
spec 11 1 1337
spec 10 5 10939
refl 10923
law 10941
subst 10938 10923 10936 10940 10942
= 5628 155
refl 9
law 10945
subst 10944 8 13 1337 10946
subst 10935 10936 10923 10943 10947
subst 9915 9 10923 10948 10557
intro 10949
gen 10950
mp 10926 10934 10951
gen 10952
mp 16 10922 10953
intro 10954
+ 6 155
s 9900
= 10956 10957
imp 10 10958
all 10959
+ 155 0
= 10961 9669
ind 10
+ 6 0
= 10964 1
subst 9864 1 6756 10879 9889
add0 155
law 10967
subst 10965 155 9669 10966 10968
mp 10962 10963 10969
+ 138 6
= 10971 1
s 7
s 9916
= 10974 1
s 9
s 5628
= 10977 155
refl 10976
law 10979
subst 10978 9 9900 10899 10980
= 10974 155
refl 10973
law 10983
subst 10982 7 9 1337 10984
subst 10975 10976 10957 10981 10985
addS 6 1
law 10987
subst 10972 10973 10957 10986 10988
intro 10989
gen 10990
mp 10960 10970 10991
gen 10992
mp 12 10955 10993
intro 10994
+ 0 155
= 10996 155
imp 3 10997
all 10998
= 182 0
ind 3
add0 0
law 11002
mp 11000 11001 11003
+ 0 6
= 11005 1
s 2
s 6594
= 11008 155
refl 11007
law 11010
subst 11009 2 1 1337 11011
addS 0 1
law 11013
subst 11006 11007 155 11012 11014
intro 11015
gen 11016
mp 10999 11004 11017
mp 4 10995 11018"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) → False)) → False)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5)))) → False)) → False))))))))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)))))))))))))))))))))) :=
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
