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
= 60 37
imp 875 18
all 876
imp 877 18
imp 739 878
all 879
all 880
all 881
all 882
all 883
imp 878 884
imp 841 885
imp 155 886
imp 124 887
imp 514 888
all 889
all 890
all 891
all 892
all 893
all 894
* 100 112
= 896 0
* 112 106
+ 103 898
* 100 106
+ 1 900
= 899 901
* 112 117
+ 114 903
* 100 117
+ 1 905
= 904 906
+ 254 12
= 908 112
imp 909 18
all 910
imp 911 18
+ 22 14
* 34 913
* 568 914
s 915
+ 916 12
* 571 39
= 917 918
imp 919 18
all 920
imp 921 18
imp 878 922
imp 912 923
imp 907 924
imp 902 925
imp 155 926
imp 124 927
imp 514 928
imp 487 929
imp 897 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
all 938
all 939
all 940
* 101 37
* 112 38
+ 942 943
* 32 22
* 33 14
+ 945 946
* 100 947
* 33 22
* 32 14
+ 949 950
* 271 951
+ 948 952
+ 944 953
s 954
+ 955 12
* 112 37
* 101 38
+ 957 958
* 271 947
* 100 951
+ 960 961
+ 959 962
= 956 963
imp 964 18
all 965
imp 966 18
imp 878 967
imp 912 968
imp 907 969
imp 902 970
imp 155 971
imp 124 972
imp 514 973
imp 487 974
imp 897 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
all 984
all 985
s 33
+ 987 12
= 988 32
imp 989 18
all 990
imp 991 18
= 83 22
imp 993 18
all 994
imp 995 18
* 101 22
* 112 14
+ 997 998
* 32 38
+ 513 1000
+ 999 1001
s 1002
+ 1003 12
* 112 22
* 101 14
+ 1005 1006
* 32 37
* 33 38
+ 1008 1009
+ 1007 1010
= 1004 1011
imp 1012 18
all 1013
imp 1014 18
imp 996 1015
imp 878 1016
imp 992 1017
imp 912 1018
imp 155 1019
imp 124 1020
imp 514 1021
imp 487 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
imp 1031 18
imp 986 1032
imp 1033 18
imp 1034 18
imp 941 1035
imp 1036 18
imp 362 996
all 1038
all 1039
all 1040
all 1041
all 1042
imp 996 1043
imp 878 1044
imp 841 1045
imp 155 1046
imp 124 1047
imp 514 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 1037 1055
imp 895 1056
imp 874 1057
imp 820 1058"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
s 0
* 46 1
= 47 1
all 48
= 2 5
bot
imp 50 51
all 52
imp 53 51
all 54
= 5 1
= 25 5
imp 57 51
all 58
imp 59 51
imp 56 60
all 61
all 62
v n3
+ 64 1
= 65 17
imp 66 51
all 67
imp 68 51
= 65 5
imp 70 51
all 71
imp 72 51
imp 60 73
imp 69 74
all 75
all 76
all 77
v n4
+ 79 1
= 80 64
imp 81 51
all 82
imp 83 51
+ 79 17
+ 85 1
+ 64 5
= 86 87
imp 88 51
all 89
imp 90 51
imp 60 91
imp 84 92
all 93
all 94
all 95
all 96
s 17
+ 98 1
= 99 6
imp 100 51
all 101
imp 102 51
imp 60 103
all 104
all 105
= 7 5
imp 107 51
all 108
imp 109 51
imp 110 51
all 111
= 1 0
imp 113 51
s 1
= 5 115
imp 116 51
all 117
imp 118 51
imp 114 119
all 120
imp 60 51
= 8 17
imp 123 51
all 124
imp 125 51
imp 122 126
all 127
all 128
imp 56 51
= 99 5
imp 131 51
all 132
imp 133 51
imp 130 134
imp 60 135
all 136
all 137
+ 46 0
* 139 139
+ 140 46
+ 0 0
* 142 142
+ 143 0
+ 141 144
* 145 145
+ 146 141
s 147
+ 148 1
* 46 5
s 150
= 149 151
imp 152 51
all 153
imp 154 51
* 1 151
+ 156 147
= 17 157
imp 158 51
all 159
imp 160 51
imp 161 51
imp 155 162
imp 163 51
v n6
v n5
+ 165 166
* 167 167
+ 168 165
+ 79 64
* 170 170
+ 171 79
+ 169 172
* 173 173
+ 174 169
s 175
+ 176 1
= 177 151
imp 178 51
all 179
imp 180 51
+ 156 175
= 17 182
imp 183 51
all 184
imp 185 51
imp 186 51
imp 181 187
imp 188 51
s 64
+ 190 1
= 191 0
imp 192 51
all 193
imp 194 51
* 190 79
s 196
= 99 197
imp 198 51
all 199
imp 200 51
* 1 197
+ 202 17
= 166 203
imp 204 51
all 205
imp 206 51
imp 207 51
imp 201 208
imp 209 51
s 190
* 211 79
s 212
= 7 213
imp 214 51
all 215
imp 216 51
* 1 213
+ 218 5
= 166 219
imp 220 51
all 221
imp 222 51
imp 223 51
imp 217 224
imp 225 51
v n9
v n7
+ 228 165
* 229 229
+ 230 228
+ 166 79
* 232 232
+ 233 166
+ 231 234
* 235 235
+ 236 231
= 227 237
v n8
+ 64 17
* 240 240
+ 241 64
* 8 8
+ 243 5
+ 242 244
* 245 245
+ 246 242
= 239 247
* 64 17
= 249 0
v n20
* 228 251
v n19
* 165 253
+ 252 254
v n22
v n18
* 166 257
v n17
* 79 259
+ 258 260
* 256 261
v n21
* 79 257
* 166 259
+ 264 265
* 263 266
+ 262 267
+ 255 268
+ 269 17
* 165 251
* 228 253
+ 271 272
* 263 261
* 256 266
+ 274 275
+ 273 276
+ 277 64
= 270 278
* 5 1
= 280 0
* 228 257
* 165 259
+ 282 283
* 166 251
* 79 253
+ 285 286
+ 284 287
+ 288 1
* 165 257
* 228 259
+ 290 291
* 79 251
* 166 253
+ 293 294
+ 292 295
+ 296 5
= 289 297
imp 298 51
imp 281 299
imp 300 51
imp 301 51
imp 279 302
imp 303 51
imp 304 51
imp 250 305
imp 306 51
imp 307 51
imp 248 308
imp 309 51
imp 310 51
imp 238 311
imp 312 51
imp 313 51
all 314
imp 315 51
imp 316 51
all 317
imp 318 51
imp 319 51
all 320
imp 321 51
imp 322 51
all 323
imp 324 51
imp 325 51
all 326
imp 327 51
imp 328 51
all 329
imp 330 51
imp 331 51
all 332
imp 333 51
imp 334 51
all 335
imp 336 51
imp 226 337
imp 210 338
imp 195 339
all 340
all 341
all 342
imp 343 51
imp 189 344
imp 345 51
imp 346 51
imp 164 347
imp 348 51
imp 349 51
all 350
imp 351 51
imp 352 51
all 353
imp 354 51
= 46 64
= 0 17
= 0 5
= 0 1
imp 359 51
imp 358 360
imp 361 51
imp 362 51
imp 357 363
imp 364 51
imp 365 51
imp 356 366
imp 367 51
imp 355 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
s 228
s 380
* 381 5
s 382
= 177 383
imp 384 51
all 385
imp 386 51
* 1 383
+ 388 175
= 17 389
imp 390 51
all 391
imp 392 51
imp 393 51
imp 387 394
imp 395 51
v n10
s 397
= 191 398
imp 399 51
all 400
imp 401 51
* 228 263
+ 403 271
v n23
+ 294 264
* 405 406
+ 286 258
* 256 408
+ 407 409
+ 404 410
+ 411 17
* 165 263
+ 413 252
* 256 406
* 405 408
+ 415 416
+ 414 417
+ 418 64
= 412 419
+ 272 290
* 166 263
+ 422 293
+ 421 423
+ 424 1
+ 254 282
* 79 263
+ 427 285
+ 426 428
+ 429 5
= 425 430
imp 431 51
imp 281 432
imp 433 51
imp 434 51
imp 420 435
imp 436 51
imp 437 51
imp 250 438
imp 439 51
imp 440 51
imp 248 441
imp 442 51
imp 443 51
imp 238 444
imp 445 51
imp 446 51
all 447
imp 448 51
imp 449 51
all 450
imp 451 51
imp 452 51
all 453
imp 454 51
imp 455 51
all 456
imp 457 51
imp 458 51
all 459
imp 460 51
imp 461 51
all 462
imp 463 51
imp 464 51
all 465
imp 466 51
imp 467 51
all 468
imp 469 51
imp 226 470
imp 210 471
imp 402 472
all 473
all 474
all 475
imp 476 51
imp 396 477
imp 478 51
imp 479 51
imp 164 480
imp 481 51
imp 482 51
all 483
imp 484 51
imp 485 51
all 486
imp 487 51
v n11
s 489
* 490 5
s 491
= 177 492
imp 493 51
all 494
imp 495 51
* 1 492
+ 497 175
= 17 498
imp 499 51
all 500
imp 501 51
imp 502 51
imp 496 503
imp 504 51
v n14
= 191 506
imp 507 51
all 508
imp 509 51
v n25
* 228 511
v n24
* 165 513
+ 512 514
v n27
* 166 405
* 79 256
+ 517 518
* 516 519
v n26
* 79 405
* 166 256
+ 522 523
* 521 524
+ 520 525
+ 515 526
+ 527 17
* 165 511
* 228 513
+ 529 530
* 521 519
* 516 524
+ 532 533
+ 531 534
+ 535 64
= 528 536
* 228 405
* 165 256
+ 538 539
* 166 511
* 79 513
+ 541 542
+ 540 543
+ 544 1
* 165 405
* 228 256
+ 546 547
* 79 511
* 166 513
+ 549 550
+ 548 551
+ 552 5
= 545 553
imp 554 51
imp 281 555
imp 556 51
imp 557 51
imp 537 558
imp 559 51
imp 560 51
imp 250 561
imp 562 51
imp 563 51
imp 248 564
imp 565 51
imp 566 51
imp 238 567
imp 568 51
imp 569 51
all 570
imp 571 51
imp 572 51
all 573
imp 574 51
imp 575 51
all 576
imp 577 51
imp 578 51
all 579
imp 580 51
imp 581 51
all 582
imp 583 51
imp 584 51
all 585
imp 586 51
imp 587 51
all 588
imp 589 51
imp 590 51
all 591
imp 592 51
imp 226 593
imp 210 594
imp 510 595
all 596
all 597
all 598
imp 599 51
imp 505 600
imp 601 51
imp 602 51
imp 164 603
imp 604 51
imp 605 51
all 606
imp 607 51
imp 608 51
all 609
imp 610 51
* 228 165
= 612 0
v n12
* 64 614
* 17 489
+ 615 616
* 5 397
* 1 227
+ 618 619
* 506 620
v n13
* 1 397
* 5 227
+ 623 624
* 622 625
+ 621 626
+ 617 627
+ 628 165
* 17 614
* 64 489
+ 630 631
* 622 620
* 506 625
+ 633 634
+ 632 635
+ 636 228
= 629 637
* 166 79
= 639 0
* 64 397
* 17 227
+ 641 642
* 5 614
* 1 489
+ 644 645
+ 643 646
+ 647 79
* 17 397
* 64 227
+ 649 650
* 1 614
* 5 489
+ 652 653
+ 651 654
+ 655 166
= 648 656
imp 657 51
imp 640 658
imp 659 51
imp 660 51
imp 638 661
imp 662 51
imp 663 51
imp 613 664
imp 665 51
imp 666 51
imp 611 667
imp 668 51
imp 669 51
all 670
imp 671 51
imp 672 51
all 673
imp 674 51
imp 675 51
all 676
imp 677 51
imp 678 51
all 679
imp 680 51
imp 488 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
+ 397 227
* 694 694
+ 695 397
+ 239 228
* 697 697
+ 698 239
+ 696 699
* 700 700
+ 701 696
s 702
+ 703 1
= 704 492
imp 705 51
all 706
imp 707 51
+ 497 702
= 17 709
imp 710 51
all 711
imp 712 51
imp 713 51
imp 708 714
imp 715 51
imp 716 600
imp 717 51
imp 718 51
imp 164 719
imp 720 51
imp 721 51
all 722
imp 723 51
imp 724 51
all 725
imp 726 51
* 228 614
* 165 489
+ 728 729
* 166 397
* 79 227
+ 731 732
* 506 733
* 79 397
* 166 227
+ 735 736
* 622 737
+ 734 738
+ 730 739
+ 740 17
* 165 614
* 228 489
+ 742 743
* 622 733
* 506 737
+ 745 746
+ 744 747
+ 748 64
= 741 749
* 228 397
* 165 227
+ 751 752
* 166 614
* 79 489
+ 754 755
+ 753 756
+ 757 1
* 165 397
* 228 227
+ 759 760
* 79 614
* 166 489
+ 762 763
+ 761 764
+ 765 5
= 758 766
imp 767 51
imp 281 768
imp 769 51
imp 770 51
imp 750 771
imp 772 51
imp 773 51
imp 250 774
imp 775 51
s 490
* 777 5
s 778
= 177 779
imp 780 51
all 781
imp 782 51
* 1 779
+ 784 175
= 17 785
imp 786 51
all 787
imp 788 51
imp 789 51
imp 783 790
imp 791 51
s 506
= 191 793
imp 794 51
all 795
imp 796 51
imp 797 595
all 798
all 799
all 800
imp 801 51
imp 792 802
imp 803 51
imp 804 51
imp 164 805
imp 806 51
imp 807 51
all 808
imp 809 51
imp 810 51
all 811
imp 812 51
imp 776 813
imp 727 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
all 829
* 380 5
s 831
= 177 832
imp 833 51
all 834
imp 835 51
* 1 832
+ 837 175
= 17 838
imp 839 51
all 840
imp 841 51
imp 842 51
imp 836 843
imp 844 51
= 191 397
imp 846 51
all 847
imp 848 51
imp 849 472
all 850
all 851
all 852
imp 853 51
imp 845 854
imp 855 51
imp 856 51
imp 164 857
imp 858 51
imp 859 51
all 860
imp 861 51
imp 862 51
all 863
imp 864 51
imp 865 51
all 866
imp 867 51
imp 868 51
all 869
imp 870 51
imp 871 51
all 872
imp 873 51
imp 874 51
all 875
imp 876 51
all 877
all 878
all 879
all 880
all 881
all 882
all 883
= 228 64
= 165 17
= 166 5
= 79 1
imp 888 51
imp 887 889
imp 890 51
imp 891 51
imp 886 892
imp 893 51
imp 894 51
imp 885 895
imp 896 51
imp 611 897
imp 727 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 813 776
imp 727 915
all 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
all 925
all 926
all 927
all 928
all 929
all 930
imp 931 51
imp 914 932
imp 933 51
imp 934 51
imp 884 935
imp 936 51
imp 937 51
imp 830 938
imp 939 51
imp 940 51
imp 693 941
imp 942 51
imp 943 51
imp 379 944
imp 945 51
imp 946 693
imp 946 379
= 7 17
imp 949 51
all 950
imp 951 51
imp 122 952
all 953
all 954
s 79
+ 956 1
= 957 64
imp 958 51
all 959
imp 960 51
s 85
+ 962 1
= 963 87
imp 964 51
all 965
imp 966 51
imp 60 967
imp 961 968
all 969
all 970
all 971
all 972
= 65 18
= 191 79
imp 975 51
all 976
imp 977 51
imp 978 952
imp 974 979
all 980
all 981
all 982
all 983
+ 166 17
= 985 170
+ 166 1
+ 79 5
= 987 988
imp 974 989
imp 986 990
all 991
all 992
all 993
all 994
all 995
all 996
* 64 64
* 17 17
+ 998 999
* 5 5
* 1 1
+ 1001 1002
* 79 1003
* 1 5
+ 1005 280
* 166 1006
+ 1004 1007
+ 1000 1008
+ 1009 0
* 17 64
+ 1011 249
* 166 1003
* 79 1006
+ 1013 1014
+ 1012 1015
+ 1016 46
= 1010 1017
imp 865 978
all 1019
all 1020
all 1021
all 1022
all 1023
imp 978 1024
imp 1018 1025
imp 281 1026
imp 250 1027
imp 640 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
imp 1035 1035
* 227 1003
* 397 1006
+ 1037 1038
+ 1000 1039
+ 1040 0
* 397 1003
* 227 1006
+ 1042 1043
+ 1012 1044
+ 1045 46
= 1041 1046
imp 1047 51
imp 281 1048
imp 1049 51
imp 1050 51
imp 250 1051
imp 1052 51
imp 865 1053
all 1054
all 1055
all 1056
all 1057
all 1058
imp 1018 1059
imp 281 1060
imp 250 1061
imp 640 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 1069 1069
* 227 239
= 1071 0
* 239 233
+ 230 1073
* 227 233
+ 46 1075
= 1074 1076
* 239 243
+ 241 1078
* 227 243
+ 46 1080
= 1079 1081
+ 380 1
= 1083 239
imp 1084 51
all 1085
imp 1086 51
* 167 18
* 694 1088
s 1089
+ 1090 1
* 697 170
= 1091 1092
imp 1093 51
all 1094
imp 1095 51
imp 978 1096
imp 1087 1097
imp 1082 1098
imp 1077 1099
imp 281 1100
imp 250 1101
imp 640 1102
imp 613 1103
imp 1072 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
* 228 79
* 239 64
+ 1116 1117
* 165 17
* 166 5
+ 1119 1120
* 227 1121
* 166 17
* 165 5
+ 1123 1124
* 397 1125
+ 1122 1126
+ 1118 1127
s 1128
+ 1129 1
* 239 79
* 228 64
+ 1131 1132
* 397 1121
* 227 1125
+ 1134 1135
+ 1133 1136
= 1130 1137
imp 1138 51
all 1139
imp 1140 51
imp 978 1141
imp 1087 1142
imp 1082 1143
imp 1077 1144
imp 281 1145
imp 250 1146
imp 640 1147
imp 613 1148
imp 1072 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
s 166
+ 1161 1
= 1162 165
imp 1163 51
all 1164
imp 1165 51
* 228 17
* 239 5
+ 1167 1168
* 165 64
+ 639 1170
+ 1169 1171
s 1172
+ 1173 1
* 239 17
* 228 5
+ 1175 1176
* 165 79
* 166 64
+ 1178 1179
+ 1177 1180
= 1174 1181
imp 1182 51
all 1183
imp 1184 51
imp 952 1185
imp 978 1186
imp 1166 1187
imp 1087 1188
imp 281 1189
imp 250 1190
imp 640 1191
imp 613 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
imp 1201 51
imp 1160 1202
imp 1203 51
imp 1204 51
imp 1115 1205
imp 1206 51
imp 1207 1201
imp 488 952
all 1209
all 1210
all 1211
all 1212
s 381
* 1214 5
s 1215
= 177 1216
imp 1217 51
all 1218
imp 1219 51
* 1 1216
+ 1221 175
= 17 1222
imp 1223 51
all 1224
imp 1225 51
imp 1226 51
imp 1220 1227
imp 1228 51
s 398
= 191 1230
imp 1231 51
all 1232
imp 1233 51
imp 1234 472
all 1235
all 1236
all 1237
imp 1238 51
imp 1229 1239
imp 1240 51
imp 1241 51
imp 164 1242
imp 1243 51
imp 1244 51
all 1245
imp 1246 51
imp 1247 51
all 1248
imp 1249 51
imp 1250 952
all 1251
all 1252
all 1253
all 1254
imp 1213 1255
all 1256
s 46
* 1258 5
s 1259
= 177 1260
imp 1261 51
all 1262
imp 1263 51
* 1 1260
+ 1265 175
= 17 1266
imp 1267 51
all 1268
imp 1269 51
imp 1270 51
imp 1264 1271
imp 1272 51
= 191 46
imp 1274 51
all 1275
imp 1276 51
imp 1277 339
all 1278
all 1279
all 1280
imp 1281 51
imp 1273 1282
imp 1283 51
imp 1284 51
imp 164 1285
imp 1286 51
imp 1287 51
all 1288
imp 1289 51
imp 1290 51
all 1291
imp 1292 51
imp 1293 952
all 1294
all 1295
all 1296
all 1297
ind 1213
+ 530 546
+ 523 427
* 521 1301
+ 518 422
* 511 1303
+ 1302 1304
+ 1300 1305
+ 1306 17
+ 514 538
* 511 1301
* 521 1303
+ 1309 1310
+ 1308 1311
+ 1312 64
= 1307 1313
+ 547 413
+ 550 522
+ 1315 1316
+ 1317 1
+ 539 403
+ 542 517
+ 1319 1320
+ 1321 5
= 1318 1322
imp 1323 51
imp 281 1324
imp 1325 51
imp 1326 51
imp 1314 1327
imp 1328 51
imp 1329 51
imp 250 1330
imp 1331 51
imp 1332 51
imp 248 1333
imp 1334 51
imp 1335 51
imp 238 1336
imp 1337 51
imp 1338 51
all 1339
imp 1340 51
imp 1341 51
all 1342
imp 1343 51
imp 1344 51
all 1345
imp 1346 51
imp 1347 51
all 1348
imp 1349 51
imp 1350 51
all 1351
imp 1352 51
imp 1353 51
all 1354
imp 1355 51
imp 1356 51
all 1357
imp 1358 51
imp 1359 51
all 1360
imp 1361 51
imp 226 1362
imp 210 1363
imp 195 1364
all 1365
all 1366
all 1367
imp 1368 51
imp 189 1369
imp 1370 51
imp 1371 51
imp 164 1372
imp 1373 51
imp 1374 51
all 1375
imp 1376 51
imp 1377 51
all 1378
imp 1379 51
+ 631 649
* 1 239
+ 624 1382
* 622 1383
* 5 239
+ 619 1385
* 614 1386
+ 1384 1387
+ 1381 1388
+ 1389 165
+ 616 641
* 614 1383
* 622 1386
+ 1392 1393
+ 1391 1394
+ 1395 228
= 1390 1396
* 17 239
+ 650 1398
+ 653 623
+ 1399 1400
+ 1401 79
* 64 239
+ 642 1403
+ 645 618
+ 1404 1405
+ 1406 166
= 1402 1407
imp 1408 51
imp 640 1409
imp 1410 51
imp 1411 51
imp 1397 1412
imp 1413 51
imp 1414 51
imp 613 1415
imp 1416 51
imp 1417 51
imp 1380 1418
imp 1419 51
imp 1420 51
all 1421
imp 1422 51
imp 1423 51
all 1424
imp 1425 51
imp 1426 51
all 1427
imp 1428 51
imp 1429 51
all 1430
+ 166 64
* 1432 1432
+ 1433 166
+ 231 1434
* 1435 1435
+ 1436 231
s 1437
+ 1438 1
= 1439 1260
imp 1440 51
all 1441
imp 1442 51
+ 1265 1437
= 17 1444
imp 1445 51
all 1446
imp 1447 51
imp 1448 51
imp 1443 1449
imp 1450 51
imp 1277 472
all 1452
all 1453
all 1454
imp 1455 51
imp 1451 1456
imp 1457 51
imp 1458 51
imp 164 1459
imp 1460 51
imp 1461 51
all 1462
imp 1463 51
imp 1464 51
all 1465
imp 1466 51
imp 195 595
all 1468
all 1469
all 1470
imp 1471 51
imp 189 1472
imp 1473 51
imp 1474 51
imp 164 1475
imp 1476 51
imp 1477 51
all 1478
imp 1479 51
imp 1480 51
all 1481
imp 1482 51
* 239 228
= 1484 0
+ 628 228
+ 636 239
= 1486 1487
= 1178 0
+ 655 165
= 648 1490
imp 1491 51
imp 1489 1492
imp 1493 51
imp 1494 51
imp 1488 1495
imp 1496 51
imp 1497 51
imp 1485 1498
imp 1499 51
imp 1500 51
imp 1483 1501
imp 1502 51
imp 1503 51
all 1504
imp 1505 51
imp 1506 51
all 1507
imp 1508 51
imp 1509 51
all 1510
imp 1511 51
imp 1512 51
all 1513
imp 1514 51
imp 1467 1515
+ 699 172
* 1517 1517
+ 1518 699
s 1519
+ 1520 1
= 1521 1260
imp 1522 51
all 1523
imp 1524 51
+ 1265 1519
= 17 1526
imp 1527 51
all 1528
imp 1529 51
imp 1530 51
imp 1525 1531
imp 1532 51
* 513 287
* 405 295
+ 1534 1535
+ 1315 1536
+ 1537 17
* 405 287
* 513 295
+ 1539 1540
+ 1319 1541
+ 1542 64
= 1538 1543
+ 255 1301
+ 1545 1
+ 273 1303
+ 1547 5
= 1546 1548
imp 1549 51
imp 281 1550
imp 1551 51
imp 1552 51
imp 1544 1553
imp 1554 51
imp 1555 51
imp 250 1556
imp 1557 51
imp 1558 51
imp 248 1559
imp 1560 51
imp 1561 51
imp 238 1562
imp 1563 51
imp 1564 51
all 1565
imp 1566 51
imp 1567 51
all 1568
imp 1569 51
imp 1570 51
all 1571
imp 1572 51
imp 1573 51
all 1574
imp 1575 51
imp 1576 51
all 1577
imp 1578 51
imp 1579 51
all 1580
imp 1581 51
imp 1582 51
all 1583
imp 1584 51
imp 1585 51
all 1586
imp 1587 51
imp 226 1588
imp 210 1589
imp 1277 1590
all 1591
all 1592
all 1593
imp 1594 51
imp 1533 1595
imp 1596 51
imp 1597 51
imp 164 1598
imp 1599 51
imp 1600 51
all 1601
imp 1602 51
imp 1603 51
all 1604
imp 1605 51
* 228 521
+ 1607 529
v n28
* 1609 1316
* 516 1320
+ 1610 1611
+ 1608 1612
+ 1613 17
* 165 521
+ 1615 512
* 516 1316
* 1609 1320
+ 1617 1618
+ 1616 1619
+ 1620 64
= 1614 1621
* 166 521
+ 1623 549
+ 1300 1624
+ 1625 1
* 79 521
+ 1627 541
+ 1308 1628
+ 1629 5
= 1626 1630
imp 1631 51
imp 281 1632
imp 1633 51
imp 1634 51
imp 1622 1635
imp 1636 51
imp 1637 51
imp 250 1638
imp 1639 51
imp 1640 51
imp 248 1641
imp 1642 51
imp 1643 51
imp 238 1644
imp 1645 51
imp 1646 51
all 1647
imp 1648 51
imp 1649 51
all 1650
imp 1651 51
imp 1652 51
all 1653
imp 1654 51
imp 1655 51
all 1656
imp 1657 51
imp 1658 51
all 1659
imp 1660 51
imp 1661 51
all 1662
imp 1663 51
imp 1664 51
all 1665
imp 1666 51
imp 1667 51
all 1668
imp 1669 51
imp 226 1670
imp 210 1671
imp 195 1672
all 1673
all 1674
all 1675
imp 1676 51
imp 189 1677
imp 1678 51
imp 1679 51
imp 164 1680
imp 1681 51
imp 1682 51
all 1683
imp 1684 51
imp 1685 51
all 1686
imp 1687 51
* 64 622
+ 1689 630
v n15
* 1691 1400
* 506 1405
+ 1692 1693
+ 1690 1694
+ 1695 239
* 17 622
+ 1697 615
* 506 1400
* 1691 1405
+ 1699 1700
+ 1698 1701
+ 1702 227
= 1696 1703
* 5 622
+ 1705 652
+ 1381 1706
+ 1707 79
* 1 622
+ 1709 644
+ 1391 1710
+ 1711 166
= 1708 1712
imp 1713 51
imp 640 1714
imp 1715 51
imp 1716 51
imp 1704 1717
imp 1718 51
imp 1719 51
imp 1072 1720
imp 1721 51
imp 1722 51
imp 1688 1723
imp 1724 51
imp 1725 51
all 1726
imp 1727 51
imp 1728 51
all 1729
imp 1730 51
imp 1731 51
all 1732
imp 1733 51
imp 1734 51
all 1735
imp 1736 51
imp 1606 1737
all 1738
+ 227 166
* 1740 1740
+ 1741 227
+ 1742 172
* 1743 1743
+ 1744 1742
s 1745
+ 1746 1
= 1747 1260
imp 1748 51
all 1749
imp 1750 51
+ 1265 1745
= 17 1752
imp 1753 51
all 1754
imp 1755 51
imp 1756 51
imp 1751 1757
imp 1758 51
* 511 423
* 513 428
+ 1760 1761
+ 540 1762
+ 1763 17
* 513 423
* 511 428
+ 1765 1766
+ 548 1767
+ 1768 64
= 1764 1769
+ 404 519
+ 1771 1
+ 414 524
+ 1773 5
= 1772 1774
imp 1775 51
imp 281 1776
imp 1777 51
imp 1778 51
imp 1770 1779
imp 1780 51
imp 1781 51
imp 250 1782
imp 1783 51
imp 1784 51
imp 248 1785
imp 1786 51
imp 1787 51
imp 238 1788
imp 1789 51
imp 1790 51
all 1791
imp 1792 51
imp 1793 51
all 1794
imp 1795 51
imp 1796 51
all 1797
imp 1798 51
imp 1799 51
all 1800
imp 1801 51
imp 1802 51
all 1803
imp 1804 51
imp 1805 51
all 1806
imp 1807 51
imp 1808 51
all 1809
imp 1810 51
imp 1811 51
all 1812
imp 1813 51
imp 226 1814
imp 210 1815
imp 1277 1816
all 1817
all 1818
all 1819
imp 1820 51
imp 1759 1821
imp 1822 51
imp 1823 51
imp 164 1824
imp 1825 51
imp 1826 51
all 1827
imp 1828 51
imp 1829 51
all 1830
imp 1831 51
* 228 516
+ 1833 1615
v n29
* 1835 543
* 1609 551
+ 1836 1837
+ 1834 1838
+ 1839 17
* 165 516
+ 1841 1607
* 1609 543
* 1835 551
+ 1843 1844
+ 1842 1845
+ 1846 64
= 1840 1847
* 166 516
+ 1849 1627
+ 515 1850
+ 1851 1
* 79 516
+ 1853 1623
+ 531 1854
+ 1855 5
= 1852 1856
imp 1857 51
imp 281 1858
imp 1859 51
imp 1860 51
imp 1848 1861
imp 1862 51
imp 1863 51
imp 250 1864
imp 1865 51
imp 1866 51
imp 248 1867
imp 1868 51
imp 1869 51
imp 238 1870
imp 1871 51
imp 1872 51
all 1873
imp 1874 51
imp 1875 51
all 1876
imp 1877 51
imp 1878 51
all 1879
imp 1880 51
imp 1881 51
all 1882
imp 1883 51
imp 1884 51
all 1885
imp 1886 51
imp 1887 51
all 1888
imp 1889 51
imp 1890 51
all 1891
imp 1892 51
imp 1893 51
all 1894
imp 1895 51
imp 226 1896
imp 210 1897
imp 195 1898
all 1899
all 1900
all 1901
imp 1902 51
imp 189 1903
imp 1904 51
imp 1905 51
imp 164 1906
imp 1907 51
imp 1908 51
all 1909
imp 1910 51
imp 1911 51
all 1912
imp 1913 51
* 397 165
= 1915 0
* 64 506
+ 1917 1697
v n16
* 1919 646
* 1691 654
+ 1920 1921
+ 1918 1922
+ 1923 165
* 17 506
+ 1925 1689
* 1691 646
* 1919 654
+ 1927 1928
+ 1926 1929
+ 1930 397
= 1924 1931
* 5 506
+ 1933 1709
+ 617 1934
+ 1935 79
* 1 506
+ 1937 1705
+ 632 1938
+ 1939 166
= 1936 1940
imp 1941 51
imp 640 1942
imp 1943 51
imp 1944 51
imp 1932 1945
imp 1946 51
imp 1947 51
imp 1916 1948
imp 1949 51
imp 1950 51
imp 1914 1951
imp 1952 51
imp 1953 51
all 1954
imp 1955 51
imp 1956 51
all 1957
imp 1958 51
imp 1959 51
all 1960
imp 1961 51
imp 1962 51
all 1963
imp 1964 51
imp 1832 1965
all 1966
all 1967
imp 1277 1364
all 1969
all 1970
all 1971
imp 1972 51
imp 1273 1973
imp 1974 51
imp 1975 51
imp 164 1976
imp 1977 51
imp 1978 51
all 1979
imp 1980 51
imp 1981 51
all 1982
imp 1983 51
* 228 1609
+ 1985 1841
v n30
* 1987 1624
* 1835 1628
+ 1988 1989
+ 1986 1990
+ 1991 17
* 165 1609
+ 1993 1833
* 1835 1624
* 1987 1628
+ 1995 1996
+ 1994 1997
+ 1998 64
= 1992 1999
* 166 1609
+ 2001 1853
+ 1608 2002
+ 2003 1
* 79 1609
+ 2005 1849
+ 1616 2006
+ 2007 5
= 2004 2008
imp 2009 51
imp 281 2010
imp 2011 51
imp 2012 51
imp 2000 2013
imp 2014 51
imp 2015 51
imp 250 2016
imp 2017 51
imp 2018 51
imp 248 2019
imp 2020 51
imp 2021 51
imp 238 2022
imp 2023 51
imp 2024 51
all 2025
imp 2026 51
imp 2027 51
all 2028
imp 2029 51
imp 2030 51
all 2031
imp 2032 51
imp 2033 51
all 2034
imp 2035 51
imp 2036 51
all 2037
imp 2038 51
imp 2039 51
all 2040
imp 2041 51
imp 2042 51
all 2043
imp 2044 51
imp 2045 51
all 2046
imp 2047 51
imp 226 2048
imp 210 2049
imp 195 2050
all 2051
all 2052
all 2053
imp 2054 51
imp 189 2055
imp 2056 51
imp 2057 51
imp 164 2058
imp 2059 51
imp 2060 51
all 2061
imp 2062 51
imp 2063 51
all 2064
imp 2065 51
* 64 1691
+ 2067 1925
* 259 1706
* 1919 1710
+ 2069 2070
+ 2068 2071
+ 2072 165
* 17 1691
+ 2074 1917
* 1919 1706
* 259 1710
+ 2076 2077
+ 2075 2078
+ 2079 228
= 2073 2080
* 5 1691
+ 2082 1937
+ 1690 2083
+ 2084 79
* 1 1691
+ 2086 1933
+ 1698 2087
+ 2088 166
= 2085 2089
imp 2090 51
imp 640 2091
imp 2092 51
imp 2093 51
imp 2081 2094
imp 2095 51
imp 2096 51
imp 613 2097
imp 2098 51
imp 2099 51
imp 2066 2100
imp 2101 51
imp 2102 51
all 2103
imp 2104 51
imp 2105 51
all 2106
imp 2107 51
imp 2108 51
all 2109
imp 2110 51
imp 2111 51
all 2112
imp 2113 51
imp 1984 2114
all 2115
all 2116
all 2117
imp 402 595
all 2119
all 2120
all 2121
imp 2122 51
imp 396 2123
imp 2124 51
imp 2125 51
imp 164 2126
imp 2127 51
imp 2128 51
all 2129
imp 2130 51
imp 2131 51
all 2132
imp 2133 51
* 228 1835
+ 2135 1993
v n31
* 2137 1850
* 1987 1854
+ 2138 2139
+ 2136 2140
+ 2141 17
* 165 1835
+ 2143 1985
* 1987 1850
* 2137 1854
+ 2145 2146
+ 2144 2147
+ 2148 64
= 2142 2149
* 166 1835
+ 2151 2005
+ 1834 2152
+ 2153 1
* 79 1835
+ 2155 2001
+ 1842 2156
+ 2157 5
= 2154 2158
imp 2159 51
imp 281 2160
imp 2161 51
imp 2162 51
imp 2150 2163
imp 2164 51
imp 2165 51
imp 250 2166
imp 2167 51
imp 2168 51
imp 248 2169
imp 2170 51
imp 2171 51
imp 238 2172
imp 2173 51
imp 2174 51
all 2175
imp 2176 51
imp 2177 51
all 2178
imp 2179 51
imp 2180 51
all 2181
imp 2182 51
imp 2183 51
all 2184
imp 2185 51
imp 2186 51
all 2187
imp 2188 51
imp 2189 51
all 2190
imp 2191 51
imp 2192 51
all 2193
imp 2194 51
imp 2195 51
all 2196
imp 2197 51
imp 226 2198
imp 210 2199
imp 510 2200
all 2201
all 2202
all 2203
imp 2204 51
imp 505 2205
imp 2206 51
imp 2207 51
imp 164 2208
imp 2209 51
imp 2210 51
all 2211
imp 2212 51
imp 2213 51
all 2214
imp 2215 51
* 64 1919
+ 2217 2074
* 257 1934
* 259 1938
+ 2219 2220
+ 2218 2221
+ 2222 165
* 17 1919
+ 2224 2067
* 259 1934
* 257 1938
+ 2226 2227
+ 2225 2228
+ 2229 228
= 2223 2230
* 5 1919
+ 2232 2086
+ 1918 2233
+ 2234 79
* 1 1919
+ 2236 2082
+ 1926 2237
+ 2238 166
= 2235 2239
imp 2240 51
imp 640 2241
imp 2242 51
imp 2243 51
imp 2231 2244
imp 2245 51
imp 2246 51
imp 613 2247
imp 2248 51
imp 2249 51
imp 2216 2250
imp 2251 51
imp 2252 51
all 2253
imp 2254 51
imp 2255 51
all 2256
imp 2257 51
imp 2258 51
all 2259
imp 2260 51
imp 2261 51
all 2262
imp 2263 51
imp 2134 2264
all 2265
all 2266
all 2267
all 2268
+ 550 264
* 1609 2270
+ 542 258
* 516 2272
+ 2271 2273
+ 1608 2274
+ 2275 17
* 516 2270
* 1609 2272
+ 2277 2278
+ 1616 2279
+ 2280 64
= 2276 2281
+ 530 290
+ 2283 1624
+ 2284 1
+ 514 282
+ 2286 1628
+ 2287 5
= 2285 2288
imp 2289 51
imp 281 2290
imp 2291 51
imp 2292 51
imp 2282 2293
imp 2294 51
imp 2295 51
imp 250 2296
imp 2297 51
imp 2298 51
imp 248 2299
imp 2300 51
imp 2301 51
imp 238 2302
imp 2303 51
imp 2304 51
all 2305
imp 2306 51
imp 2307 51
all 2308
imp 2309 51
imp 2310 51
all 2311
imp 2312 51
imp 2313 51
all 2314
imp 2315 51
imp 2316 51
all 2317
imp 2318 51
imp 2319 51
all 2320
imp 2321 51
imp 2322 51
all 2323
imp 2324 51
imp 2325 51
all 2326
imp 2327 51
imp 226 2328
imp 210 2329
imp 402 2330
all 2331
all 2332
all 2333
imp 2334 51
imp 396 2335
imp 2336 51
imp 2337 51
imp 164 2338
imp 2339 51
imp 2340 51
all 2341
imp 2342 51
imp 2343 51
all 2344
imp 2345 51
* 228 1987
+ 2347 2143
v n32
+ 2001 518
* 2349 2350
+ 2005 523
* 2137 2352
+ 2351 2353
+ 2348 2354
+ 2355 17
* 165 1987
+ 2357 2135
* 2137 2350
* 2349 2352
+ 2359 2360
+ 2358 2361
+ 2362 64
= 2356 2363
+ 1985 539
* 166 1987
+ 2366 2155
+ 2365 2367
+ 2368 1
+ 1993 547
* 79 1987
+ 2371 2151
+ 2370 2372
+ 2373 5
= 2369 2374
imp 2375 51
imp 281 2376
imp 2377 51
imp 2378 51
imp 2364 2379
imp 2380 51
imp 2381 51
imp 250 2382
imp 2383 51
imp 2384 51
imp 248 2385
imp 2386 51
imp 2387 51
imp 238 2388
imp 2389 51
imp 2390 51
all 2391
imp 2392 51
imp 2393 51
all 2394
imp 2395 51
imp 2396 51
all 2397
imp 2398 51
imp 2399 51
all 2400
imp 2401 51
imp 2402 51
all 2403
imp 2404 51
imp 2405 51
all 2406
imp 2407 51
imp 2408 51
all 2409
imp 2410 51
imp 2411 51
all 2412
imp 2413 51
imp 226 2414
imp 210 2415
imp 510 2416
all 2417
all 2418
all 2419
imp 2420 51
imp 505 2421
imp 2422 51
imp 2423 51
imp 164 2424
imp 2425 51
imp 2426 51
all 2427
imp 2428 51
imp 2429 51
all 2430
imp 2431 51
* 64 259
+ 2433 2224
+ 2082 619
* 253 2435
+ 2086 624
* 257 2437
+ 2436 2438
+ 2434 2439
+ 2440 165
* 17 259
+ 2442 2217
* 257 2435
* 253 2437
+ 2444 2445
+ 2443 2446
+ 2447 228
= 2441 2448
+ 2067 642
* 5 259
+ 2451 2236
+ 2450 2452
+ 2453 79
+ 2074 650
* 1 259
+ 2456 2232
+ 2455 2457
+ 2458 166
= 2454 2459
imp 2460 51
imp 640 2461
imp 2462 51
imp 2463 51
imp 2449 2464
imp 2465 51
imp 2466 51
imp 613 2467
imp 2468 51
imp 2469 51
imp 2432 2470
imp 2471 51
imp 2472 51
all 2473
imp 2474 51
imp 2475 51
all 2476
imp 2477 51
imp 2478 51
all 2479
imp 2480 51
imp 2481 51
all 2482
imp 2483 51
imp 2346 2484
all 2485
all 2486
all 2487
all 2488
all 2489
* 1835 406
* 1609 408
+ 2491 2492
+ 1834 2493
+ 2494 17
* 1609 406
* 1835 408
+ 2496 2497
+ 1842 2498
+ 2499 64
= 2495 2500
+ 421 1850
+ 2502 1
+ 426 1854
+ 2504 5
= 2503 2505
imp 2506 51
imp 281 2507
imp 2508 51
imp 2509 51
imp 2501 2510
imp 2511 51
imp 2512 51
imp 250 2513
imp 2514 51
imp 2515 51
imp 248 2516
imp 2517 51
imp 2518 51
imp 238 2519
imp 2520 51
imp 2521 51
all 2522
imp 2523 51
imp 2524 51
all 2525
imp 2526 51
imp 2527 51
all 2528
imp 2529 51
imp 2530 51
all 2531
imp 2532 51
imp 2533 51
all 2534
imp 2535 51
imp 2536 51
all 2537
imp 2538 51
imp 2539 51
all 2540
imp 2541 51
imp 2542 51
all 2543
imp 2544 51
imp 226 2545
imp 210 2546
imp 402 2547
all 2548
all 2549
all 2550
imp 2551 51
imp 396 2552
imp 2553 51
imp 2554 51
imp 164 2555
imp 2556 51
imp 2557 51
all 2558
imp 2559 51
imp 2560 51
all 2561
imp 2562 51
* 228 2137
+ 2564 2357
v n33
* 2566 519
* 2349 524
+ 2567 2568
+ 2565 2569
+ 2570 17
* 165 2137
+ 2572 2347
* 2349 519
* 2566 524
+ 2574 2575
+ 2573 2576
+ 2577 64
= 2571 2578
* 166 2137
+ 2580 2371
+ 540 2581
+ 2582 1
* 79 2137
+ 2584 2366
+ 548 2585
+ 2586 5
= 2583 2587
imp 2588 51
imp 281 2589
imp 2590 51
imp 2591 51
imp 2579 2592
imp 2593 51
imp 2594 51
imp 250 2595
imp 2596 51
imp 2597 51
imp 248 2598
imp 2599 51
imp 2600 51
imp 238 2601
imp 2602 51
imp 2603 51
all 2604
imp 2605 51
imp 2606 51
all 2607
imp 2608 51
imp 2609 51
all 2610
imp 2611 51
imp 2612 51
all 2613
imp 2614 51
imp 2615 51
all 2616
imp 2617 51
imp 2618 51
all 2619
imp 2620 51
imp 2621 51
all 2622
imp 2623 51
imp 2624 51
all 2625
imp 2626 51
imp 226 2627
imp 210 2628
imp 510 2629
all 2630
all 2631
all 2632
imp 2633 51
imp 505 2634
imp 2635 51
imp 2636 51
imp 164 2637
imp 2638 51
imp 2639 51
all 2640
imp 2641 51
imp 2642 51
all 2643
imp 2644 51
* 64 257
+ 2646 2442
* 251 620
* 253 625
+ 2648 2649
+ 2647 2650
+ 2651 165
* 17 257
+ 2653 2433
* 253 620
* 251 625
+ 2655 2656
+ 2654 2657
+ 2658 228
= 2652 2659
* 5 257
+ 2661 2456
+ 643 2662
+ 2663 79
* 1 257
+ 2665 2451
+ 651 2666
+ 2667 166
= 2664 2668
imp 2669 51
imp 640 2670
imp 2671 51
imp 2672 51
imp 2660 2673
imp 2674 51
imp 2675 51
imp 613 2676
imp 2677 51
imp 2678 51
imp 2645 2679
imp 2680 51
imp 2681 51
all 2682
imp 2683 51
imp 2684 51
all 2685
imp 2686 51
imp 2687 51
all 2688
imp 2689 51
imp 2690 51
all 2691
imp 2692 51
imp 2563 2693
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
+ 1985 271
* 1987 406
+ 2702 2497
+ 2701 2703
+ 2704 17
+ 1993 252
* 1987 408
+ 2491 2707
+ 2706 2708
+ 2709 64
= 2705 2710
+ 2001 293
+ 421 2712
+ 2713 1
+ 2005 285
+ 426 2715
+ 2716 5
= 2714 2717
imp 2718 51
imp 281 2719
imp 2720 51
imp 2721 51
imp 2711 2722
imp 2723 51
imp 2724 51
imp 250 2725
imp 2726 51
imp 2727 51
imp 248 2728
imp 2729 51
imp 2730 51
imp 238 2731
imp 2732 51
imp 2733 51
all 2734
imp 2735 51
imp 2736 51
all 2737
imp 2738 51
imp 2739 51
all 2740
imp 2741 51
imp 2742 51
all 2743
imp 2744 51
imp 2745 51
all 2746
imp 2747 51
imp 2748 51
all 2749
imp 2750 51
imp 2751 51
all 2752
imp 2753 51
imp 2754 51
all 2755
imp 2756 51
imp 226 2757
imp 210 2758
imp 402 2759
all 2760
all 2761
all 2762
imp 2763 51
imp 396 2764
imp 2765 51
imp 2766 51
imp 164 2767
imp 2768 51
imp 2769 51
all 2770
imp 2771 51
imp 2772 51
all 2773
imp 2774 51
* 228 2349
+ 2776 514
v n34
* 2778 519
+ 2779 2575
+ 2777 2780
+ 2781 17
* 165 2349
+ 2783 530
* 2778 524
+ 2567 2785
+ 2784 2786
+ 2787 64
= 2782 2788
* 166 2349
+ 2790 542
+ 540 2791
+ 2792 1
* 79 2349
+ 2794 550
+ 548 2795
+ 2796 5
= 2793 2797
imp 2798 51
imp 281 2799
imp 2800 51
imp 2801 51
imp 2789 2802
imp 2803 51
imp 2804 51
imp 250 2805
imp 2806 51
imp 2807 51
imp 248 2808
imp 2809 51
imp 2810 51
imp 238 2811
imp 2812 51
imp 2813 51
all 2814
imp 2815 51
imp 2816 51
all 2817
imp 2818 51
imp 2819 51
all 2820
imp 2821 51
imp 2822 51
all 2823
imp 2824 51
imp 2825 51
all 2826
imp 2827 51
imp 2828 51
all 2829
imp 2830 51
imp 2831 51
all 2832
imp 2833 51
imp 2834 51
all 2835
imp 2836 51
imp 226 2837
imp 210 2838
imp 510 2839
all 2840
all 2841
all 2842
imp 2843 51
imp 505 2844
imp 2845 51
imp 2846 51
imp 164 2847
imp 2848 51
imp 2849 51
all 2850
imp 2851 51
imp 2852 51
all 2853
imp 2854 51
* 64 253
+ 2856 616
* 263 620
+ 2858 2656
+ 2857 2859
+ 2860 165
* 17 253
+ 2862 631
* 263 625
+ 2648 2864
+ 2863 2865
+ 2866 228
= 2861 2867
* 5 253
+ 2869 645
+ 643 2870
+ 2871 79
* 1 253
+ 2873 653
+ 651 2874
+ 2875 166
= 2872 2876
imp 2877 51
imp 640 2878
imp 2879 51
imp 2880 51
imp 2868 2881
imp 2882 51
imp 2883 51
imp 613 2884
imp 2885 51
imp 2886 51
imp 2855 2887
imp 2888 51
imp 2889 51
all 2890
imp 2891 51
imp 2892 51
all 2893
imp 2894 51
imp 2895 51
all 2896
imp 2897 51
imp 2898 51
all 2899
imp 2900 51
imp 2775 2901
all 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
* 2137 406
+ 2910 2707
+ 404 2911
+ 2912 17
* 2137 408
+ 2702 2914
+ 414 2915
+ 2916 64
= 2913 2917
imp 2918 435
imp 2919 51
imp 2920 51
imp 250 2921
imp 2922 51
imp 2923 51
imp 248 2924
imp 2925 51
imp 2926 51
imp 238 2927
imp 2928 51
imp 2929 51
all 2930
imp 2931 51
imp 2932 51
all 2933
imp 2934 51
imp 2935 51
all 2936
imp 2937 51
imp 2938 51
all 2939
imp 2940 51
imp 2941 51
all 2942
imp 2943 51
imp 2944 51
all 2945
imp 2946 51
imp 2947 51
all 2948
imp 2949 51
imp 2950 51
all 2951
imp 2952 51
imp 226 2953
imp 210 2954
imp 402 2955
all 2956
all 2957
all 2958
imp 2959 51
imp 396 2960
imp 2961 51
imp 2962 51
imp 164 2963
imp 2964 51
imp 2965 51
all 2966
imp 2967 51
imp 2968 51
all 2969
imp 2970 51
v n35
* 2972 519
+ 2973 2785
+ 515 2974
+ 2975 17
* 2972 524
+ 2779 2977
+ 531 2978
+ 2979 64
= 2976 2980
imp 2981 558
imp 2982 51
imp 2983 51
imp 250 2984
imp 2985 51
imp 2986 51
imp 248 2987
imp 2988 51
imp 2989 51
imp 238 2990
imp 2991 51
imp 2992 51
all 2993
imp 2994 51
imp 2995 51
all 2996
imp 2997 51
imp 2998 51
all 2999
imp 3000 51
imp 3001 51
all 3002
imp 3003 51
imp 3004 51
all 3005
imp 3006 51
imp 3007 51
all 3008
imp 3009 51
imp 3010 51
all 3011
imp 3012 51
imp 3013 51
all 3014
imp 3015 51
imp 226 3016
imp 210 3017
imp 510 3018
all 3019
all 3020
all 3021
imp 3022 51
imp 505 3023
imp 3024 51
imp 3025 51
imp 164 3026
imp 3027 51
imp 3028 51
all 3029
imp 3030 51
imp 3031 51
all 3032
imp 3033 51
* 256 620
+ 3035 2864
+ 617 3036
+ 3037 165
* 256 625
+ 2858 3039
+ 632 3040
+ 3041 228
= 3038 3042
imp 3043 661
imp 3044 51
imp 3045 51
imp 613 3046
imp 3047 51
imp 3048 51
imp 3034 3049
imp 3050 51
imp 3051 51
all 3052
imp 3053 51
imp 3054 51
all 3055
imp 3056 51
imp 3057 51
all 3058
imp 3059 51
imp 3060 51
all 3061
imp 3062 51
imp 2971 3063
all 3064
all 3065
all 3066
all 3067
all 3068
all 3069
all 3070
all 3071
* 2349 406
+ 3073 409
+ 404 3074
+ 3075 17
* 2349 408
+ 415 3077
+ 414 3078
+ 3079 64
= 3076 3080
imp 3081 435
imp 3082 51
imp 3083 51
imp 250 3084
imp 3085 51
imp 3086 51
imp 248 3087
imp 3088 51
imp 3089 51
imp 238 3090
imp 3091 51
imp 3092 51
all 3093
imp 3094 51
imp 3095 51
all 3096
imp 3097 51
imp 3098 51
all 3099
imp 3100 51
imp 3101 51
all 3102
imp 3103 51
imp 3104 51
all 3105
imp 3106 51
imp 3107 51
all 3108
imp 3109 51
imp 3110 51
all 3111
imp 3112 51
imp 3113 51
all 3114
imp 3115 51
imp 226 3116
imp 210 3117
imp 402 3118
all 3119
all 3120
all 3121
imp 3122 51
imp 396 3123
imp 3124 51
imp 3125 51
imp 164 3126
imp 3127 51
imp 3128 51
all 3129
imp 3130 51
imp 3131 51
all 3132
imp 3133 51
v n36
* 3135 519
+ 3136 525
+ 515 3137
+ 3138 17
* 3135 524
+ 532 3140
+ 531 3141
+ 3142 64
= 3139 3143
imp 3144 558
imp 3145 51
imp 3146 51
imp 250 3147
imp 3148 51
imp 3149 51
imp 248 3150
imp 3151 51
imp 3152 51
imp 238 3153
imp 3154 51
imp 3155 51
all 3156
imp 3157 51
imp 3158 51
all 3159
imp 3160 51
imp 3161 51
all 3162
imp 3163 51
imp 3164 51
all 3165
imp 3166 51
imp 3167 51
all 3168
imp 3169 51
imp 3170 51
all 3171
imp 3172 51
imp 3173 51
all 3174
imp 3175 51
imp 3176 51
all 3177
imp 3178 51
imp 226 3179
imp 210 3180
imp 510 3181
all 3182
all 3183
all 3184
imp 3185 51
imp 505 3186
imp 3187 51
imp 3188 51
imp 164 3189
imp 3190 51
imp 3191 51
all 3192
imp 3193 51
imp 3194 51
all 3195
imp 3196 51
* 405 620
+ 3198 626
+ 617 3199
+ 3200 165
* 405 625
+ 633 3202
+ 632 3203
+ 3204 228
= 3201 3205
imp 3206 661
imp 3207 51
imp 3208 51
imp 613 3209
imp 3210 51
imp 3211 51
imp 3197 3212
imp 3213 51
imp 3214 51
all 3215
imp 3216 51
imp 3217 51
all 3218
imp 3219 51
imp 3220 51
all 3221
imp 3222 51
imp 3223 51
all 3224
imp 3225 51
imp 3134 3226
all 3227
all 3228
all 3229
all 3230
all 3231
all 3232
all 3233
all 3234
all 3235
hyp
mp 946 3237 3237
spec 692 227 3238
spec 3236 239 3239
spec 3072 228 3240
spec 2909 165 3241
spec 2700 166 3242
spec 2490 79 3243
spec 2269 0 3244
spec 2118 64 3245
spec 1968 17 3246
spec 1739 5 3247
spec 1516 1 3248
mp 1293 3249 3237
= 99 64
imp 3251 51
all 3252
imp 3253 51
= 957 166
imp 3255 51
all 3256
imp 3257 51
* 46 489
* 0 397
+ 3259 3260
* 0 227
* 0 239
+ 3262 3263
* 622 3264
* 614 3264
+ 3265 3266
+ 3261 3267
+ 3268 165
* 0 489
* 46 397
+ 3270 3271
+ 3266 3265
+ 3272 3273
+ 3274 228
= 3269 3275
* 46 227
+ 3277 3263
+ 3270 3260
+ 3278 3279
+ 3280 79
* 46 239
+ 3262 3282
+ 3283 3279
+ 3284 166
= 3281 3285
imp 3286 51
imp 640 3287
imp 3288 51
imp 3289 51
imp 3276 3290
imp 3291 51
imp 3292 51
imp 613 3293
imp 3294 51
s 227
+ 3296 1
= 3297 397
imp 3298 51
all 3299
imp 3300 51
+ 227 79
+ 239 166
= 3302 3303
+ 397 1
+ 227 165
= 3305 3306
+ 398 1
= 3308 489
imp 3309 51
all 3310
imp 3311 51
= 7 228
imp 3313 51
all 3314
imp 3315 51
imp 3312 3316
imp 3307 3317
+ 489 1
+ 397 5
= 3319 3320
+ 490 1
= 3322 614
imp 3323 51
all 3324
imp 3325 51
imp 3326 952
imp 3321 3327
all 3328
+ 614 1
= 3330 18
= 191 622
imp 3332 51
all 3333
imp 3334 51
imp 3335 952
imp 3331 3336
all 3337
all 3338
spec 983 227 3237
spec 3339 239 3340
spec 3329 166 3341
spec 3318 79 3342
+ 227 3284
+ 239 3280
= 3344 3345
+ 3260 3277
* 0 614
+ 3348 3270
+ 3347 3349
+ 397 3350
+ 3271 3262
+ 3352 3349
+ 227 3353
= 3351 3354
+ 3353 1
+ 3350 165
= 3356 3357
imp 3358 3307
imp 3355 3359
* 0 622
+ 3361 3348
+ 3272 3362
+ 489 3363
+ 3261 3362
+ 397 3365
= 3364 3366
+ 3365 1
+ 3363 5
= 3368 3369
imp 3370 3321
imp 3367 3371
all 3372
+ 614 17
* 46 614
+ 3375 3270
* 0 506
+ 3377 3361
+ 3376 3378
+ 489 3379
= 3374 3380
+ 3379 1
= 3382 18
+ 489 5
= 3330 3384
imp 3383 3385
imp 3381 3386
all 3387
all 3388
+ 622 17
+ 614 64
= 3390 3391
+ 622 1
+ 614 5
= 3393 3394
imp 974 3395
imp 3392 3396
all 3397
all 3398
all 3399
+ 506 17
= 3401 170
+ 506 1
= 3403 988
imp 974 3404
imp 3402 3405
all 3406
all 3407
all 3408
all 3409
spec 996 227 3237
spec 3410 239 3411
spec 3400 3280 3412
spec 3389 3284 3413
spec 3373 166 3414
spec 3360 79 3415
= 3351 1
+ 239 227
= 1 3354
+ 227 1
= 3354 3420
= 3353 1
+ 227 0
add0 227
law 3424
+ 227 3279
+ 397 3349
= 3427 3305
= 3349 1
add0 0
law 3430
+ 0 3260
+ 0 3270
= 3433 2
spec 44 397 3237
refl 3432
law 3436
subst 3434 3260 0 3435 3437
+ 1 3270
= 3349 3439
spec 44 489 3237
refl 3279
law 3442
subst 3440 3270 0 3441 3443
subst 3429 3432 142 3438 3444
subst 3429 142 0 3431 3445
refl 3426
law 3447
subst 3428 3279 0 3446 3448
+ 1 3349
= 3353 3450
= 3352 1
+ 227 3263
+ 397 3262
= 3454 3305
spec 44 239 3237
refl 3453
law 3457
subst 3455 3263 0 3456 3458
+ 1 3262
= 3352 3460
spec 48 227 3237
refl 3278
law 3463
subst 3461 3277 227 3462 3464
subst 3452 3453 3423 3459 3465
subst 3452 3423 227 3425 3466
refl 3280
law 3468
subst 3451 3278 227 3467 3469
subst 3422 3426 3423 3449 3470
subst 3422 3423 227 3425 3471
refl 3345
law 3473
subst 3421 3280 227 3472 3474
subst 3419 3345 3418 3475 3474
+ 227 239
+ 1 397
= 3305 3478
spec 15 227 3237
spec 3479 239 3480
= 3351 3305
= 3350 1
+ 239 0
add0 239
law 3485
+ 239 3279
+ 227 3349
= 3488 3420
refl 3487
law 3490
subst 3489 3279 0 3446 3491
= 3350 3450
= 3347 1
+ 0 239
spec 3 239 3237
+ 0 3282
+ 0 3277
= 3498 2
spec 48 239 3237
refl 3497
law 3501
subst 3499 3282 239 3500 3502
+ 1 3277
= 3347 3504
spec 44 227 3237
refl 3283
law 3507
subst 3505 3262 0 3506 3508
subst 3494 3497 3495 3503 3509
subst 3494 3495 239 3496 3510
refl 3284
law 3512
subst 3493 3283 239 3511 3513
subst 3483 3487 3484 3492 3514
subst 3483 3484 239 3486 3515
refl 3344
law 3517
subst 3482 3284 239 3516 3518
subst 3417 3477 3418 3481 3519
subst 3417 3418 3345 3476 3520
mp 3346 3416 3521
mp 3286 3522 3237
mp 3304 3343 3523
mp 3301 3524 3237
intro 3525
mp 3286 3237 3237
intro 3527
intro 3528
mp 3288 3237 3529
intro 3530
dne 3531
mp 3286 3526 3532
intro 3533
mp 640 3237 3237
intro 3535
intro 3536
mp 3288 3237 3537
intro 3538
dne 3539
mp 640 3534 3540
intro 3541
mp 3289 3237 3237
intro 3543
intro 3544
mp 3291 3237 3545
intro 3546
dne 3547
mp 3289 3542 3548
intro 3549
mp 3276 3237 3237
intro 3551
intro 3552
mp 3291 3237 3553
intro 3554
dne 3555
mp 3276 3550 3556
intro 3557
mp 3292 3237 3237
intro 3559
intro 3560
mp 3294 3237 3561
intro 3562
dne 3563
mp 3292 3558 3564
intro 3565
mp 613 3237 3237
intro 3567
intro 3568
mp 3294 3237 3569
intro 3570
dne 3571
mp 613 3566 3572
intro 3573
+ 3260 619
* 506 3575
+ 623 3262
* 622 3577
+ 3576 3578
+ 3376 3579
+ 3580 228
+ 3348 3259
* 622 3575
* 506 3577
+ 3583 3584
+ 3582 3585
+ 3586 239
= 3581 3587
* 165 166
= 3589 0
+ 3348 645
+ 3352 3591
+ 3592 166
+ 652 3270
+ 3347 3594
+ 3595 165
= 3593 3596
imp 3597 51
imp 3590 3598
imp 3599 51
imp 3600 51
imp 3588 3601
imp 3602 51
imp 3603 51
imp 1485 3604
imp 3605 51
refl 0
law 3607
subst 113 0 1 3237 3608
+ 634 633
+ 3376 3610
+ 3611 228
+ 626 621
+ 3582 3613
+ 3614 239
= 3612 3615
+ 3352 654
+ 3617 166
+ 3347 646
+ 3619 165
= 3618 3620
imp 3621 51
imp 3590 3622
imp 3623 51
imp 3624 51
imp 3616 3625
imp 3626 51
imp 3627 51
imp 1485 3628
imp 3629 51
subst 113 0 5 3237 3608
+ 3375 645
+ 649 624
* 506 3633
+ 618 642
* 622 3635
+ 3634 3636
+ 3632 3637
+ 3638 228
+ 652 3259
* 622 3633
* 506 3635
+ 3641 3642
+ 3640 3643
+ 3644 239
= 3639 3645
+ 3271 619
+ 630 653
+ 3647 3648
+ 3649 166
+ 623 3277
+ 644 616
+ 3651 3652
+ 3653 165
= 3650 3654
imp 3655 51
imp 3590 3656
imp 3657 51
imp 3658 51
imp 3646 3659
imp 3660 51
imp 3661 51
imp 1485 3662
imp 3663 51
subst 113 0 17 3237 3608
+ 652 631
+ 3666 3637
+ 3667 228
+ 615 645
+ 3669 3643
+ 3670 239
= 3668 3671
+ 623 650
+ 3673 3648
+ 3674 166
+ 641 619
+ 3676 3652
+ 3677 165
= 3675 3678
imp 3679 51
imp 3590 3680
imp 3681 51
imp 3682 51
imp 3672 3683
imp 3684 51
imp 3685 51
imp 1485 3686
imp 3687 51
= 1 46
refl 46
law 3690
subst 3689 46 64 3237 3691
subst 3688 64 46 3692 3237
subst 3664 17 0 3665 3693
subst 3630 5 0 3631 3694
subst 3606 1 0 3609 3695
mp 3295 3574 3696
intro 3697
mp 359 3237 3237
intro 3699
intro 3700
mp 361 3237 3701
intro 3702
dne 3703
mp 359 3698 3704
intro 3705
mp 358 3237 3237
intro 3707
intro 3708
mp 361 3237 3709
intro 3710
dne 3711
mp 358 3706 3712
intro 3713
mp 362 3237 3237
intro 3715
intro 3716
mp 364 3237 3717
intro 3718
dne 3719
mp 362 3714 3720
intro 3721
mp 357 3237 3237
intro 3723
intro 3724
mp 364 3237 3725
intro 3726
dne 3727
mp 357 3722 3728
intro 3729
mp 365 3237 3237
intro 3731
intro 3732
mp 367 3237 3733
intro 3734
dne 3735
mp 365 3730 3736
intro 3737
mp 356 3237 3237
intro 3739
intro 3740
mp 367 3237 3741
intro 3742
dne 3743
mp 356 3738 3744
intro 3745
= 1439 151
imp 3747 51
all 3748
imp 3749 51
+ 156 1437
= 17 3751
imp 3752 51
all 3753
imp 3754 51
imp 3755 51
imp 3750 3756
imp 3757 51
imp 3758 1472
imp 3759 51
imp 3760 51
imp 164 3761
imp 3762 51
imp 3763 51
all 3764
imp 3765 51
imp 3766 51
all 3767
imp 3768 51
= 46 79
= 0 64
imp 357 360
imp 3772 51
imp 3773 51
imp 3771 3774
imp 3775 51
imp 3776 51
imp 3770 3777
imp 3778 51
imp 3769 3779
= 1521 151
imp 3781 51
all 3782
imp 3783 51
+ 156 1519
= 17 3785
imp 3786 51
all 3787
imp 3788 51
imp 3789 51
imp 3784 3790
imp 3791 51
imp 3792 1677
imp 3793 51
imp 3794 51
imp 164 3795
imp 3796 51
imp 3797 51
all 3798
imp 3799 51
imp 3800 51
all 3801
imp 3802 51
= 46 166
= 0 79
imp 3805 363
imp 3806 51
imp 3807 51
imp 3804 3808
imp 3809 51
imp 3803 3810
all 3811
= 1747 151
imp 3813 51
all 3814
imp 3815 51
+ 156 1745
= 17 3817
imp 3818 51
all 3819
imp 3820 51
imp 3821 51
imp 3816 3822
imp 3823 51
imp 3824 1903
imp 3825 51
imp 3826 51
imp 164 3827
imp 3828 51
imp 3829 51
all 3830
imp 3831 51
imp 3832 51
all 3833
imp 3834 51
= 46 165
imp 3836 366
imp 3837 51
imp 3835 3838
all 3839
all 3840
imp 2066 368
all 3842
all 3843
all 3844
+ 1849 260
* 2137 3846
+ 1853 265
* 1987 3848
+ 3847 3849
+ 2136 3850
+ 3851 17
* 1987 3846
* 2137 3848
+ 3853 3854
+ 2144 3855
+ 3856 64
= 3852 3857
+ 1833 283
+ 3859 2152
+ 3860 1
+ 1841 291
+ 3862 2156
+ 3863 5
= 3861 3864
imp 3865 51
imp 281 3866
imp 3867 51
imp 3868 51
imp 3858 3869
imp 3870 51
imp 3871 51
imp 250 3872
imp 3873 51
imp 3874 51
imp 248 3875
imp 3876 51
imp 3877 51
imp 238 3878
imp 3879 51
imp 3880 51
all 3881
imp 3882 51
imp 3883 51
all 3884
imp 3885 51
imp 3886 51
all 3887
imp 3888 51
imp 3889 51
all 3890
imp 3891 51
imp 3892 51
all 3893
imp 3894 51
imp 3895 51
all 3896
imp 3897 51
imp 3898 51
all 3899
imp 3900 51
imp 3901 51
all 3902
imp 3903 51
imp 226 3904
imp 210 3905
imp 195 3906
all 3907
all 3908
all 3909
imp 3910 51
imp 189 3911
imp 3912 51
imp 3913 51
imp 164 3914
imp 3915 51
imp 3916 51
all 3917
imp 3918 51
imp 3919 51
all 3920
imp 3921 51
imp 3922 368
all 3923
all 3924
all 3925
all 3926
* 2349 261
* 2137 266
+ 3928 3929
+ 2348 3930
+ 3931 17
* 2137 261
* 2349 266
+ 3933 3934
+ 2358 3935
+ 3936 64
= 3932 3937
+ 284 2367
+ 3939 1
+ 292 2372
+ 3941 5
= 3940 3942
imp 3943 51
imp 281 3944
imp 3945 51
imp 3946 51
imp 3938 3947
imp 3948 51
imp 3949 51
imp 250 3950
imp 3951 51
imp 3952 51
imp 248 3953
imp 3954 51
imp 3955 51
imp 238 3956
imp 3957 51
imp 3958 51
all 3959
imp 3960 51
imp 3961 51
all 3962
imp 3963 51
imp 3964 51
all 3965
imp 3966 51
imp 3967 51
all 3968
imp 3969 51
imp 3970 51
all 3971
imp 3972 51
imp 3973 51
all 3974
imp 3975 51
imp 3976 51
all 3977
imp 3978 51
imp 3979 51
all 3980
imp 3981 51
imp 226 3982
imp 210 3983
imp 195 3984
all 3985
all 3986
all 3987
imp 3988 51
imp 189 3989
imp 3990 51
imp 3991 51
imp 164 3992
imp 3993 51
imp 3994 51
all 3995
imp 3996 51
imp 3997 51
all 3998
imp 3999 51
imp 4000 368
all 4001
all 4002
all 4003
all 4004
all 4005
+ 2564 254
* 2566 261
+ 4008 3934
+ 4007 4009
+ 4010 17
+ 2572 272
* 2566 266
+ 3928 4013
+ 4012 4014
+ 4015 64
= 4011 4016
+ 2580 286
+ 284 4018
+ 4019 1
+ 2584 294
+ 292 4021
+ 4022 5
= 4020 4023
imp 4024 51
imp 281 4025
imp 4026 51
imp 4027 51
imp 4017 4028
imp 4029 51
imp 4030 51
imp 250 4031
imp 4032 51
imp 4033 51
imp 248 4034
imp 4035 51
imp 4036 51
imp 238 4037
imp 4038 51
imp 4039 51
all 4040
imp 4041 51
imp 4042 51
all 4043
imp 4044 51
imp 4045 51
all 4046
imp 4047 51
imp 4048 51
all 4049
imp 4050 51
imp 4051 51
all 4052
imp 4053 51
imp 4054 51
all 4055
imp 4056 51
imp 4057 51
all 4058
imp 4059 51
imp 4060 51
all 4061
imp 4062 51
imp 226 4063
imp 210 4064
imp 195 4065
all 4066
all 4067
all 4068
imp 4069 51
imp 189 4070
imp 4071 51
imp 4072 51
imp 164 4073
imp 4074 51
imp 4075 51
all 4076
imp 4077 51
imp 4078 51
all 4079
imp 4080 51
imp 4081 368
all 4082
all 4083
all 4084
all 4085
all 4086
all 4087
* 2778 261
+ 4089 4013
+ 255 4090
+ 4091 17
* 2778 266
+ 4008 4093
+ 273 4094
+ 4095 64
= 4092 4096
imp 4097 302
imp 4098 51
imp 4099 51
imp 250 4100
imp 4101 51
imp 4102 51
imp 248 4103
imp 4104 51
imp 4105 51
imp 238 4106
imp 4107 51
imp 4108 51
all 4109
imp 4110 51
imp 4111 51
all 4112
imp 4113 51
imp 4114 51
all 4115
imp 4116 51
imp 4117 51
all 4118
imp 4119 51
imp 4120 51
all 4121
imp 4122 51
imp 4123 51
all 4124
imp 4125 51
imp 4126 51
all 4127
imp 4128 51
imp 4129 51
all 4130
imp 4131 51
imp 226 4132
imp 210 4133
imp 195 4134
all 4135
all 4136
all 4137
imp 4138 51
imp 189 4139
imp 4140 51
imp 4141 51
imp 164 4142
imp 4143 51
imp 4144 51
all 4145
imp 4146 51
imp 4147 51
all 4148
imp 4149 51
imp 4150 368
all 4151
all 4152
all 4153
all 4154
all 4155
all 4156
all 4157
* 2972 261
+ 4159 267
+ 255 4160
+ 4161 17
* 2972 266
+ 274 4163
+ 273 4164
+ 4165 64
= 4162 4166
imp 4167 302
imp 4168 51
imp 4169 51
imp 250 4170
imp 4171 51
imp 4172 51
imp 248 4173
imp 4174 51
imp 4175 51
imp 238 4176
imp 4177 51
imp 4178 51
all 4179
imp 4180 51
imp 4181 51
all 4182
imp 4183 51
imp 4184 51
all 4185
imp 4186 51
imp 4187 51
all 4188
imp 4189 51
imp 4190 51
all 4191
imp 4192 51
imp 4193 51
all 4194
imp 4195 51
imp 4196 51
all 4197
imp 4198 51
imp 4199 51
all 4200
imp 4201 51
imp 226 4202
imp 210 4203
imp 195 4204
all 4205
all 4206
all 4207
imp 4208 51
imp 189 4209
imp 4210 51
imp 4211 51
imp 164 4212
imp 4213 51
imp 4214 51
all 4215
imp 4216 51
imp 4217 51
all 4218
imp 4219 51
imp 4220 368
all 4221
all 4222
all 4223
all 4224
all 4225
all 4226
all 4227
all 4228
spec 378 622 3238
spec 4229 614 4230
spec 4158 489 4231
spec 4088 397 4232
spec 4006 227 4233
spec 3927 239 4234
spec 3845 64 4235
spec 3841 17 4236
spec 3812 5 4237
spec 3780 1 4238
mp 1380 4239 3237
mp 368 3746 4240
intro 4241
mp 1417 3237 3237
intro 4243
intro 4244
mp 1419 3237 4245
intro 4246
dne 4247
mp 1417 4242 4248
intro 4249
mp 1380 3237 3237
intro 4251
intro 4252
mp 1419 3237 4253
intro 4254
dne 4255
mp 1380 4250 4256
intro 4257
mp 1420 4258 3237
mp 1166 3237 4259
intro 4260
gen 4261
mp 1422 3237 4262
intro 4263
dne 4264
mp 3258 3237 4265
intro 4266
gen 4267
mp 1425 3237 4268
intro 4269
dne 4270
mp 978 3237 4271
intro 4272
gen 4273
mp 1428 3237 4274
intro 4275
dne 4276
mp 3254 3237 4277
intro 4278
gen 4279
mp 1431 3250 4280
intro 4281
dne 4282
intro 4283
gen 4284
gen 4285
gen 4286
gen 4287
mp 1298 1299 4288
imp 813 667
imp 4290 51
imp 4291 51
all 4292
imp 4293 51
imp 4294 51
all 4295
imp 4296 51
imp 4297 51
all 4298
imp 4299 51
imp 4300 51
all 4301
s 239
s 4303
s 4304
* 4305 5
s 4306
= 1439 4307
imp 4308 51
all 4309
imp 4310 51
* 1 4307
+ 4312 1437
= 17 4313
imp 4314 51
all 4315
imp 4316 51
imp 4317 51
imp 4311 4318
imp 4319 51
= 191 777
imp 4321 51
all 4322
imp 4323 51
imp 4324 1590
all 4325
all 4326
all 4327
imp 4328 51
imp 4320 4329
imp 4330 51
imp 4331 51
imp 164 4332
imp 4333 51
imp 4334 51
all 4335
imp 4336 51
imp 4337 51
all 4338
imp 4339 51
s 614
s 4341
* 4342 5
s 4343
= 177 4344
imp 4345 51
all 4346
imp 4347 51
* 1 4344
+ 4349 175
= 17 4350
imp 4351 51
all 4352
imp 4353 51
imp 4354 51
imp 4348 4355
imp 4356 51
s 1691
= 191 4358
imp 4359 51
all 4360
imp 4361 51
imp 4362 1672
all 4363
all 4364
all 4365
imp 4366 51
imp 4357 4367
imp 4368 51
imp 4369 51
imp 164 4370
imp 4371 51
imp 4372 51
all 4373
imp 4374 51
imp 4375 51
all 4376
imp 4377 51
+ 1695 228
+ 1702 239
= 4379 4380
+ 1711 165
= 1708 4382
imp 4383 51
imp 1489 4384
imp 4385 51
imp 4386 51
imp 4381 4387
imp 4388 51
imp 4389 51
imp 1485 4390
imp 4391 51
imp 4392 51
imp 4378 4393
imp 4394 51
imp 4395 51
all 4396
imp 4397 51
imp 4398 51
all 4399
imp 4400 51
imp 4401 51
all 4402
imp 4403 51
imp 4404 51
all 4405
imp 4406 51
imp 4340 4407
s 3296
s 4409
* 4410 5
s 4411
= 1521 4412
imp 4413 51
all 4414
imp 4415 51
* 1 4412
+ 4417 1519
= 17 4418
imp 4419 51
all 4420
imp 4421 51
imp 4422 51
imp 4416 4423
imp 4424 51
= 191 4342
imp 4426 51
all 4427
imp 4428 51
imp 4429 1816
all 4430
all 4431
all 4432
imp 4433 51
imp 4425 4434
imp 4435 51
imp 4436 51
imp 164 4437
imp 4438 51
imp 4439 51
all 4440
imp 4441 51
imp 4442 51
all 4443
imp 4444 51
s 622
s 4446
* 4447 5
s 4448
= 177 4449
imp 4450 51
all 4451
imp 4452 51
* 1 4449
+ 4454 175
= 17 4455
imp 4456 51
all 4457
imp 4458 51
imp 4459 51
imp 4453 4460
imp 4461 51
s 1919
= 191 4463
imp 4464 51
all 4465
imp 4466 51
imp 4467 1898
all 4468
all 4469
all 4470
imp 4471 51
imp 4462 4472
imp 4473 51
imp 4474 51
imp 164 4475
imp 4476 51
imp 4477 51
all 4478
imp 4479 51
imp 4480 51
all 4481
imp 4482 51
+ 1923 239
+ 1930 227
= 4484 4485
imp 4486 1945
imp 4487 51
imp 4488 51
imp 1072 4489
imp 4490 51
imp 4491 51
imp 4483 4492
imp 4493 51
imp 4494 51
all 4495
imp 4496 51
imp 4497 51
all 4498
imp 4499 51
imp 4500 51
all 4501
imp 4502 51
imp 4503 51
all 4504
imp 4505 51
imp 4445 4506
all 4507
s 1230
* 4509 5
s 4510
= 1747 4511
imp 4512 51
all 4513
imp 4514 51
* 1 4511
+ 4516 1745
= 17 4517
imp 4518 51
all 4519
imp 4520 51
imp 4521 51
imp 4515 4522
imp 4523 51
= 191 4447
imp 4525 51
all 4526
imp 4527 51
imp 4528 1364
all 4529
all 4530
all 4531
imp 4532 51
imp 4524 4533
imp 4534 51
imp 4535 51
imp 164 4536
imp 4537 51
imp 4538 51
all 4539
imp 4540 51
imp 4541 51
all 4542
imp 4543 51
s 793
* 4545 5
s 4546
= 177 4547
imp 4548 51
all 4549
imp 4550 51
* 1 4547
+ 4552 175
= 17 4553
imp 4554 51
all 4555
imp 4556 51
imp 4557 51
imp 4551 4558
imp 4559 51
s 259
= 191 4561
imp 4562 51
all 4563
imp 4564 51
imp 4565 2050
all 4566
all 4567
all 4568
imp 4569 51
imp 4560 4570
imp 4571 51
imp 4572 51
imp 164 4573
imp 4574 51
imp 4575 51
all 4576
imp 4577 51
imp 4578 51
all 4579
imp 4580 51
+ 2079 397
= 2073 4582
imp 4583 2094
imp 4584 51
imp 4585 51
imp 1916 4586
imp 4587 51
imp 4588 51
imp 4581 4589
imp 4590 51
imp 4591 51
all 4592
imp 4593 51
imp 4594 51
all 4595
imp 4596 51
imp 4597 51
all 4598
imp 4599 51
imp 4600 51
all 4601
imp 4602 51
imp 4544 4603
all 4604
all 4605
s 777
* 4607 5
s 4608
= 177 4609
imp 4610 51
all 4611
imp 4612 51
* 1 4609
+ 4614 175
= 17 4615
imp 4616 51
all 4617
imp 4618 51
imp 4619 51
imp 4613 4620
imp 4621 51
= 191 4545
imp 4623 51
all 4624
imp 4625 51
imp 4626 595
all 4627
all 4628
all 4629
imp 4630 51
imp 4622 4631
imp 4632 51
imp 4633 51
imp 164 4634
imp 4635 51
imp 4636 51
all 4637
imp 4638 51
imp 4639 51
all 4640
imp 4641 51
s 4358
* 4643 5
s 4644
= 177 4645
imp 4646 51
all 4647
imp 4648 51
* 1 4645
+ 4650 175
= 17 4651
imp 4652 51
all 4653
imp 4654 51
imp 4655 51
imp 4649 4656
imp 4657 51
s 257
= 191 4659
imp 4660 51
all 4661
imp 4662 51
imp 4663 2200
all 4664
all 4665
all 4666
imp 4667 51
imp 4658 4668
imp 4669 51
imp 4670 51
imp 164 4671
imp 4672 51
imp 4673 51
all 4674
imp 4675 51
imp 4676 51
all 4677
imp 4678 51
imp 4679 2250
imp 4680 51
imp 4681 51
all 4682
imp 4683 51
imp 4684 51
all 4685
imp 4686 51
imp 4687 51
all 4688
imp 4689 51
imp 4690 51
all 4691
imp 4692 51
imp 4642 4693
all 4694
all 4695
all 4696
imp 402 1672
all 4698
all 4699
all 4700
imp 4701 51
imp 396 4702
imp 4703 51
imp 4704 51
imp 164 4705
imp 4706 51
imp 4707 51
all 4708
imp 4709 51
imp 4710 51
all 4711
imp 4712 51
* 2349 2002
* 2137 2006
+ 4714 4715
+ 2348 4716
+ 4717 17
* 2137 2002
* 2349 2006
+ 4719 4720
+ 2358 4721
+ 4722 64
= 4718 4723
+ 1986 2367
+ 4725 1
+ 1994 2372
+ 4727 5
= 4726 4728
imp 4729 51
imp 281 4730
imp 4731 51
imp 4732 51
imp 4724 4733
imp 4734 51
imp 4735 51
imp 250 4736
imp 4737 51
imp 4738 51
imp 248 4739
imp 4740 51
imp 4741 51
imp 238 4742
imp 4743 51
imp 4744 51
all 4745
imp 4746 51
imp 4747 51
all 4748
imp 4749 51
imp 4750 51
all 4751
imp 4752 51
imp 4753 51
all 4754
imp 4755 51
imp 4756 51
all 4757
imp 4758 51
imp 4759 51
all 4760
imp 4761 51
imp 4762 51
all 4763
imp 4764 51
imp 4765 51
all 4766
imp 4767 51
imp 226 4768
imp 210 4769
imp 510 4770
all 4771
all 4772
all 4773
imp 4774 51
imp 505 4775
imp 4776 51
imp 4777 51
imp 164 4778
imp 4779 51
imp 4780 51
all 4781
imp 4782 51
imp 4783 51
all 4784
imp 4785 51
* 253 2083
* 257 2087
+ 4787 4788
+ 2434 4789
+ 4790 165
* 257 2083
* 253 2087
+ 4792 4793
+ 2443 4794
+ 4795 228
= 4791 4796
+ 2068 2452
+ 4798 79
+ 2075 2457
+ 4800 166
= 4799 4801
imp 4802 51
imp 640 4803
imp 4804 51
imp 4805 51
imp 4797 4806
imp 4807 51
imp 4808 51
imp 613 4809
imp 4810 51
imp 4811 51
imp 4786 4812
imp 4813 51
imp 4814 51
all 4815
imp 4816 51
imp 4817 51
all 4818
imp 4819 51
imp 4820 51
all 4821
imp 4822 51
imp 4823 51
all 4824
imp 4825 51
imp 4713 4826
all 4827
all 4828
all 4829
all 4830
+ 541 264
* 1835 4832
+ 549 258
* 1609 4834
+ 4833 4835
+ 1834 4836
+ 4837 17
* 1609 4832
* 1835 4834
+ 4839 4840
+ 1842 4841
+ 4842 64
= 4838 4843
+ 512 290
+ 4845 1850
+ 4846 1
+ 529 282
+ 4848 1854
+ 4849 5
= 4847 4850
imp 4851 51
imp 281 4852
imp 4853 51
imp 4854 51
imp 4844 4855
imp 4856 51
imp 4857 51
imp 250 4858
imp 4859 51
imp 4860 51
imp 248 4861
imp 4862 51
imp 4863 51
imp 238 4864
imp 4865 51
imp 4866 51
all 4867
imp 4868 51
imp 4869 51
all 4870
imp 4871 51
imp 4872 51
all 4873
imp 4874 51
imp 4875 51
all 4876
imp 4877 51
imp 4878 51
all 4879
imp 4880 51
imp 4881 51
all 4882
imp 4883 51
imp 4884 51
all 4885
imp 4886 51
imp 4887 51
all 4888
imp 4889 51
imp 226 4890
imp 210 4891
imp 402 4892
all 4893
all 4894
all 4895
imp 4896 51
imp 396 4897
imp 4898 51
imp 4899 51
imp 164 4900
imp 4901 51
imp 4902 51
all 4903
imp 4904 51
imp 4905 51
all 4906
imp 4907 51
+ 2151 518
* 2566 4909
+ 2155 523
* 2349 4911
+ 4910 4912
+ 2565 4913
+ 4914 17
* 2349 4909
* 2566 4911
+ 4916 4917
+ 2573 4918
+ 4919 64
= 4915 4920
+ 2135 539
+ 4922 2581
+ 4923 1
+ 2143 547
+ 4925 2585
+ 4926 5
= 4924 4927
imp 4928 51
imp 281 4929
imp 4930 51
imp 4931 51
imp 4921 4932
imp 4933 51
imp 4934 51
imp 250 4935
imp 4936 51
imp 4937 51
imp 248 4938
imp 4939 51
imp 4940 51
imp 238 4941
imp 4942 51
imp 4943 51
all 4944
imp 4945 51
imp 4946 51
all 4947
imp 4948 51
imp 4949 51
all 4950
imp 4951 51
imp 4952 51
all 4953
imp 4954 51
imp 4955 51
all 4956
imp 4957 51
imp 4958 51
all 4959
imp 4960 51
imp 4961 51
all 4962
imp 4963 51
imp 4964 51
all 4965
imp 4966 51
imp 226 4967
imp 210 4968
imp 510 4969
all 4970
all 4971
all 4972
imp 4973 51
imp 505 4974
imp 4975 51
imp 4976 51
imp 164 4977
imp 4978 51
imp 4979 51
all 4980
imp 4981 51
imp 4982 51
all 4983
imp 4984 51
+ 2232 619
* 251 4986
+ 2236 624
* 253 4988
+ 4987 4989
+ 2647 4990
+ 4991 165
* 253 4986
* 251 4988
+ 4993 4994
+ 2654 4995
+ 4996 228
= 4992 4997
+ 2217 642
+ 4999 2662
+ 5000 79
+ 2224 650
+ 5002 2666
+ 5003 166
= 5001 5004
imp 5005 51
imp 640 5006
imp 5007 51
imp 5008 51
imp 4998 5009
imp 5010 51
imp 5011 51
imp 613 5012
imp 5013 51
imp 5014 51
imp 4985 5015
imp 5016 51
imp 5017 51
all 5018
imp 5019 51
imp 5020 51
all 5021
imp 5022 51
imp 5023 51
all 5024
imp 5025 51
imp 5026 51
all 5027
imp 5028 51
imp 4908 5029
all 5030
all 5031
all 5032
all 5033
all 5034
+ 1986 2703
+ 5036 17
+ 1994 2708
+ 5038 64
= 5037 5039
+ 421 2002
+ 5041 1
+ 426 2006
+ 5043 5
= 5042 5044
imp 5045 51
imp 281 5046
imp 5047 51
imp 5048 51
imp 5040 5049
imp 5050 51
imp 5051 51
imp 250 5052
imp 5053 51
imp 5054 51
imp 248 5055
imp 5056 51
imp 5057 51
imp 238 5058
imp 5059 51
imp 5060 51
all 5061
imp 5062 51
imp 5063 51
all 5064
imp 5065 51
imp 5066 51
all 5067
imp 5068 51
imp 5069 51
all 5070
imp 5071 51
imp 5072 51
all 5073
imp 5074 51
imp 5075 51
all 5076
imp 5077 51
imp 5078 51
all 5079
imp 5080 51
imp 5081 51
all 5082
imp 5083 51
imp 226 5084
imp 210 5085
imp 402 5086
all 5087
all 5088
all 5089
imp 5090 51
imp 396 5091
imp 5092 51
imp 5093 51
imp 164 5094
imp 5095 51
imp 5096 51
all 5097
imp 5098 51
imp 5099 51
all 5100
imp 5101 51
+ 2776 2572
+ 5103 2780
+ 5104 17
+ 2783 2564
+ 5106 2786
+ 5107 64
= 5105 5108
+ 2790 2584
+ 540 5110
+ 5111 1
+ 2794 2580
+ 548 5113
+ 5114 5
= 5112 5115
imp 5116 51
imp 281 5117
imp 5118 51
imp 5119 51
imp 5109 5120
imp 5121 51
imp 5122 51
imp 250 5123
imp 5124 51
imp 5125 51
imp 248 5126
imp 5127 51
imp 5128 51
imp 238 5129
imp 5130 51
imp 5131 51
all 5132
imp 5133 51
imp 5134 51
all 5135
imp 5136 51
imp 5137 51
all 5138
imp 5139 51
imp 5140 51
all 5141
imp 5142 51
imp 5143 51
all 5144
imp 5145 51
imp 5146 51
all 5147
imp 5148 51
imp 5149 51
all 5150
imp 5151 51
imp 5152 51
all 5153
imp 5154 51
imp 226 5155
imp 210 5156
imp 510 5157
all 5158
all 5159
all 5160
imp 5161 51
imp 505 5162
imp 5163 51
imp 5164 51
imp 164 5165
imp 5166 51
imp 5167 51
all 5168
imp 5169 51
imp 5170 51
all 5171
imp 5172 51
+ 2856 2653
+ 5174 2859
+ 5175 165
+ 2862 2646
+ 5177 2865
+ 5178 228
= 5176 5179
+ 2869 2665
+ 643 5181
+ 5182 79
+ 2873 2661
+ 651 5184
+ 5185 166
= 5183 5186
imp 5187 51
imp 640 5188
imp 5189 51
imp 5190 51
imp 5180 5191
imp 5192 51
imp 5193 51
imp 613 5194
imp 5195 51
imp 5196 51
imp 5173 5197
imp 5198 51
imp 5199 51
all 5200
imp 5201 51
imp 5202 51
all 5203
imp 5204 51
imp 5205 51
all 5206
imp 5207 51
imp 5208 51
all 5209
imp 5210 51
imp 5102 5211
all 5212
all 5213
all 5214
all 5215
all 5216
all 5217
+ 2135 271
+ 5219 2911
+ 5220 17
+ 2143 252
+ 5222 2915
+ 5223 64
= 5221 5224
+ 2151 293
+ 421 5226
+ 5227 1
+ 2155 285
+ 426 5229
+ 5230 5
= 5228 5231
imp 5232 51
imp 281 5233
imp 5234 51
imp 5235 51
imp 5225 5236
imp 5237 51
imp 5238 51
imp 250 5239
imp 5240 51
imp 5241 51
imp 248 5242
imp 5243 51
imp 5244 51
imp 238 5245
imp 5246 51
imp 5247 51
all 5248
imp 5249 51
imp 5250 51
all 5251
imp 5252 51
imp 5253 51
all 5254
imp 5255 51
imp 5256 51
all 5257
imp 5258 51
imp 5259 51
all 5260
imp 5261 51
imp 5262 51
all 5263
imp 5264 51
imp 5265 51
all 5266
imp 5267 51
imp 5268 51
all 5269
imp 5270 51
imp 226 5271
imp 210 5272
imp 402 5273
all 5274
all 5275
all 5276
imp 5277 51
imp 396 5278
imp 5279 51
imp 5280 51
imp 164 5281
imp 5282 51
imp 5283 51
all 5284
imp 5285 51
imp 5286 51
all 5287
imp 5288 51
* 228 2566
+ 5290 514
+ 5291 2974
+ 5292 17
* 165 2566
+ 5294 530
+ 5295 2978
+ 5296 64
= 5293 5297
* 166 2566
+ 5299 542
+ 540 5300
+ 5301 1
* 79 2566
+ 5303 550
+ 548 5304
+ 5305 5
= 5302 5306
imp 5307 51
imp 281 5308
imp 5309 51
imp 5310 51
imp 5298 5311
imp 5312 51
imp 5313 51
imp 250 5314
imp 5315 51
imp 5316 51
imp 248 5317
imp 5318 51
imp 5319 51
imp 238 5320
imp 5321 51
imp 5322 51
all 5323
imp 5324 51
imp 5325 51
all 5326
imp 5327 51
imp 5328 51
all 5329
imp 5330 51
imp 5331 51
all 5332
imp 5333 51
imp 5334 51
all 5335
imp 5336 51
imp 5337 51
all 5338
imp 5339 51
imp 5340 51
all 5341
imp 5342 51
imp 5343 51
all 5344
imp 5345 51
imp 226 5346
imp 210 5347
imp 510 5348
all 5349
all 5350
all 5351
imp 5352 51
imp 505 5353
imp 5354 51
imp 5355 51
imp 164 5356
imp 5357 51
imp 5358 51
all 5359
imp 5360 51
imp 5361 51
all 5362
imp 5363 51
* 64 251
+ 5365 616
+ 5366 3036
+ 5367 165
* 17 251
+ 5369 631
+ 5370 3040
+ 5371 228
= 5368 5372
* 5 251
+ 5374 645
+ 643 5375
+ 5376 79
* 1 251
+ 5378 653
+ 651 5379
+ 5380 166
= 5377 5381
imp 5382 51
imp 640 5383
imp 5384 51
imp 5385 51
imp 5373 5386
imp 5387 51
imp 5388 51
imp 613 5389
imp 5390 51
imp 5391 51
imp 5364 5392
imp 5393 51
imp 5394 51
all 5395
imp 5396 51
imp 5397 51
all 5398
imp 5399 51
imp 5400 51
all 5401
imp 5402 51
imp 5403 51
all 5404
imp 5405 51
imp 5289 5406
all 5407
all 5408
all 5409
all 5410
all 5411
all 5412
all 5413
+ 3073 2914
+ 404 5415
+ 5416 17
+ 2910 3077
+ 414 5418
+ 5419 64
= 5417 5420
imp 5421 435
imp 5422 51
imp 5423 51
imp 250 5424
imp 5425 51
imp 5426 51
imp 248 5427
imp 5428 51
imp 5429 51
imp 238 5430
imp 5431 51
imp 5432 51
all 5433
imp 5434 51
imp 5435 51
all 5436
imp 5437 51
imp 5438 51
all 5439
imp 5440 51
imp 5441 51
all 5442
imp 5443 51
imp 5444 51
all 5445
imp 5446 51
imp 5447 51
all 5448
imp 5449 51
imp 5450 51
all 5451
imp 5452 51
imp 5453 51
all 5454
imp 5455 51
imp 226 5456
imp 210 5457
imp 402 5458
all 5459
all 5460
all 5461
imp 5462 51
imp 396 5463
imp 5464 51
imp 5465 51
imp 164 5466
imp 5467 51
imp 5468 51
all 5469
imp 5470 51
imp 5471 51
all 5472
imp 5473 51
+ 3136 2977
+ 515 5475
+ 5476 17
+ 2973 3140
+ 531 5478
+ 5479 64
= 5477 5480
imp 5481 558
imp 5482 51
imp 5483 51
imp 250 5484
imp 5485 51
imp 5486 51
imp 248 5487
imp 5488 51
imp 5489 51
imp 238 5490
imp 5491 51
imp 5492 51
all 5493
imp 5494 51
imp 5495 51
all 5496
imp 5497 51
imp 5498 51
all 5499
imp 5500 51
imp 5501 51
all 5502
imp 5503 51
imp 5504 51
all 5505
imp 5506 51
imp 5507 51
all 5508
imp 5509 51
imp 5510 51
all 5511
imp 5512 51
imp 5513 51
all 5514
imp 5515 51
imp 226 5516
imp 210 5517
imp 510 5518
all 5519
all 5520
all 5521
imp 5522 51
imp 505 5523
imp 5524 51
imp 5525 51
imp 164 5526
imp 5527 51
imp 5528 51
all 5529
imp 5530 51
imp 5531 51
all 5532
imp 5533 51
+ 3198 3039
+ 617 5535
+ 5536 165
+ 3035 3202
+ 632 5538
+ 5539 228
= 5537 5540
imp 5541 661
imp 5542 51
imp 5543 51
imp 613 5544
imp 5545 51
imp 5546 51
imp 5534 5547
imp 5548 51
imp 5549 51
all 5550
imp 5551 51
imp 5552 51
all 5553
imp 5554 51
imp 5555 51
all 5556
imp 5557 51
imp 5558 51
all 5559
imp 5560 51
imp 5474 5561
all 5562
all 5563
all 5564
all 5565
all 5566
all 5567
all 5568
all 5569
* 2566 406
+ 5571 409
+ 404 5572
+ 5573 17
* 2566 408
+ 415 5575
+ 414 5576
+ 5577 64
= 5574 5578
imp 5579 435
imp 5580 51
imp 5581 51
imp 250 5582
imp 5583 51
imp 5584 51
imp 248 5585
imp 5586 51
imp 5587 51
imp 238 5588
imp 5589 51
imp 5590 51
all 5591
imp 5592 51
imp 5593 51
all 5594
imp 5595 51
imp 5596 51
all 5597
imp 5598 51
imp 5599 51
all 5600
imp 5601 51
imp 5602 51
all 5603
imp 5604 51
imp 5605 51
all 5606
imp 5607 51
imp 5608 51
all 5609
imp 5610 51
imp 5611 51
all 5612
imp 5613 51
imp 226 5614
imp 210 5615
imp 402 5616
all 5617
all 5618
all 5619
imp 5620 51
imp 396 5621
imp 5622 51
imp 5623 51
imp 164 5624
imp 5625 51
imp 5626 51
all 5627
imp 5628 51
imp 5629 51
all 5630
imp 5631 51
v n37
* 5633 519
+ 5634 525
+ 515 5635
+ 5636 17
* 5633 524
+ 532 5638
+ 531 5639
+ 5640 64
= 5637 5641
imp 5642 558
imp 5643 51
imp 5644 51
imp 250 5645
imp 5646 51
imp 5647 51
imp 248 5648
imp 5649 51
imp 5650 51
imp 238 5651
imp 5652 51
imp 5653 51
all 5654
imp 5655 51
imp 5656 51
all 5657
imp 5658 51
imp 5659 51
all 5660
imp 5661 51
imp 5662 51
all 5663
imp 5664 51
imp 5665 51
all 5666
imp 5667 51
imp 5668 51
all 5669
imp 5670 51
imp 5671 51
all 5672
imp 5673 51
imp 5674 51
all 5675
imp 5676 51
imp 226 5677
imp 210 5678
imp 510 5679
all 5680
all 5681
all 5682
imp 5683 51
imp 505 5684
imp 5685 51
imp 5686 51
imp 164 5687
imp 5688 51
imp 5689 51
all 5690
imp 5691 51
imp 5692 51
all 5693
imp 5694 51
* 513 620
+ 5696 626
+ 617 5697
+ 5698 165
* 513 625
+ 633 5700
+ 632 5701
+ 5702 228
= 5699 5703
imp 5704 661
imp 5705 51
imp 5706 51
imp 613 5707
imp 5708 51
imp 5709 51
imp 5695 5710
imp 5711 51
imp 5712 51
all 5713
imp 5714 51
imp 5715 51
all 5716
imp 5717 51
imp 5718 51
all 5719
imp 5720 51
imp 5721 51
all 5722
imp 5723 51
imp 5632 5724
all 5725
all 5726
all 5727
all 5728
all 5729
all 5730
all 5731
all 5732
all 5733
spec 692 397 3238
spec 5734 227 5735
spec 5570 239 5736
spec 5414 228 5737
spec 5218 165 5738
spec 5035 166 5739
spec 4831 956 5740
spec 4697 64 5741
spec 4606 17 5742
spec 4508 5 5743
spec 4408 1 5744
mp 1250 5745 3237
* 622 1003
* 506 1006
+ 5747 5748
+ 1000 5749
+ 5750 0
* 506 1003
* 622 1006
+ 5752 5753
+ 1012 5754
+ 5755 46
= 5751 5756
imp 5757 51
imp 281 5758
imp 5759 51
imp 5760 51
imp 250 5761
imp 5762 51
+ 631 735
+ 1705 630
+ 5764 5765
s 5766
+ 5767 1
+ 755 641
+ 1697 644
+ 5769 5770
= 5768 5771
imp 5772 51
all 5773
imp 5774 51
+ 5771 1
+ 5766 165
= 5776 5777
+ 764 1926
s 5779
+ 5780 1
+ 756 1918
= 5781 5782
imp 5783 51
all 5784
imp 5785 51
imp 5786 3316
imp 5778 5787
+ 5782 1
+ 5779 5
= 5789 5790
* 166 622
+ 5792 742
* 79 506
+ 2067 5794
+ 5793 5795
s 5796
+ 5797 1
* 165 622
+ 5799 754
* 79 1691
+ 5801 1917
+ 5800 5802
= 5798 5803
imp 5804 51
all 5805
imp 5806 51
imp 5807 952
imp 5791 5808
all 5809
+ 5803 1
= 5811 18
* 228 506
+ 5813 5799
* 166 1919
+ 5815 5801
+ 5814 5816
= 191 5817
imp 5818 51
all 5819
imp 5820 51
imp 5821 952
imp 5812 5822
all 5823
all 5824
spec 983 647 3237
spec 5825 655 5826
spec 5810 166 5827
spec 5788 79 5828
mp 657 5829 3237
+ 4341 1
= 5831 622
imp 5832 51
all 5833
imp 5834 51
* 397 227
= 5836 0
* 614 489
= 5838 0
* 79 64
= 5840 0
* 17 5
= 5842 0
* 622 614
= 5844 0
* 489 1
= 5846 0
+ 4446 1
= 5848 506
imp 5849 51
all 5850
imp 5851 51
= 7 614
imp 5853 51
all 5854
imp 5855 51
+ 762 1120
+ 5857 1926
s 5858
+ 5859 1
* 79 5
+ 754 5861
+ 5862 1918
= 5860 5863
imp 5864 51
all 5865
imp 5866 51
imp 5856 5867
imp 5852 5868
imp 3254 5869
imp 3258 5870
imp 5847 5871
imp 5845 5872
imp 5843 5873
imp 5841 5874
* 506 622
= 5876 0
+ 793 1
= 5878 1691
imp 5879 51
all 5880
imp 5881 51
+ 1125 5795
s 5883
+ 5884 1
+ 1121 5802
= 5885 5886
imp 5887 51
all 5888
imp 5889 51
imp 952 5890
imp 5882 5891
imp 978 5892
imp 1166 5893
imp 281 5894
imp 5877 5895
imp 250 5896
imp 640 5897
all 5898
* 1691 17
= 5900 0
s 165
+ 5902 1
= 5903 228
imp 5904 51
all 5905
imp 5906 51
= 191 1919
imp 5908 51
all 5909
imp 5910 51
+ 1119 1176
* 79 1919
+ 5913 1179
+ 5912 5914
s 5915
+ 5916 1
+ 1167 1124
+ 5815 5840
+ 5918 5919
= 5917 5920
imp 5921 51
all 5922
imp 5923 51
imp 952 5924
imp 5911 5925
imp 3258 5926
imp 5907 5927
imp 281 5928
imp 5901 5929
imp 5841 5930
imp 3590 5931
all 5932
all 5933
+ 4303 1
= 5935 227
imp 5936 51
all 5937
imp 5938 51
= 1162 228
imp 5940 51
all 5941
imp 5942 51
* 227 5
+ 1175 5944
+ 639 1132
+ 5945 5946
s 5947
+ 5948 1
* 227 17
+ 5950 1168
+ 1116 1179
+ 5951 5952
= 5949 5953
imp 5954 51
all 5955
imp 5956 51
imp 952 5957
imp 978 5958
imp 5943 5959
imp 5939 5960
imp 281 5961
imp 250 5962
imp 1489 5963
imp 1485 5964
all 5965
all 5966
all 5967
all 5968
* 397 5
+ 5950 5970
+ 5971 1171
s 5972
+ 5973 1
* 397 17
+ 5975 5944
+ 5976 1180
= 5974 5977
imp 5978 51
all 5979
imp 5980 51
imp 952 5981
imp 978 5982
imp 1166 5983
imp 3301 5984
imp 281 5985
imp 250 5986
imp 640 5987
imp 1072 5988
all 5989
all 5990
all 5991
all 5992
all 5993
= 1083 489
imp 5995 51
all 5996
imp 5997 51
* 489 5
+ 1167 5999
+ 6000 1171
s 6001
+ 6002 1
* 489 17
+ 6004 1176
+ 6005 1180
= 6003 6006
imp 6007 51
all 6008
imp 6009 51
imp 952 6010
imp 978 6011
imp 1166 6012
imp 5998 6013
imp 281 6014
imp 250 6015
imp 640 6016
imp 1916 6017
all 6018
all 6019
all 6020
all 6021
all 6022
all 6023
mp 1207 3237 3237
spec 1200 64 6025
spec 6024 17 6026
spec 5994 5 6027
spec 5969 1 6028
spec 1196 614 6029
spec 5934 489 6030
spec 5899 397 6031
spec 5875 227 6032
mp 250 6033 3237
mp 281 6034 3237
mp 5839 6035 3237
mp 5837 6036 3237
mp 978 6037 3237
mp 952 6038 3237
mp 5835 6039 3237
mp 3312 6040 3237
mp 5775 5830 6041
intro 6042
mp 657 3237 3237
intro 6044
intro 6045
mp 659 3237 6046
intro 6047
dne 6048
mp 657 6043 6049
intro 6050
mp 659 3237 3537
intro 6052
dne 6053
mp 640 6051 6054
intro 6055
mp 660 3237 3237
intro 6057
intro 6058
mp 662 3237 6059
intro 6060
dne 6061
mp 660 6056 6062
intro 6063
mp 638 3237 3237
intro 6065
intro 6066
mp 662 3237 6067
intro 6068
dne 6069
mp 638 6064 6070
intro 6071
mp 663 3237 3237
intro 6073
intro 6074
mp 665 3237 6075
intro 6076
dne 6077
mp 663 6072 6078
intro 6079
mp 665 3237 3569
intro 6081
dne 6082
mp 613 6080 6083
intro 6084
mp 666 6085 3237
intro 6086
mp 5757 3237 3237
intro 6088
intro 6089
mp 5759 3237 6090
intro 6091
dne 6092
mp 5757 6087 6093
intro 6094
mp 281 3237 3237
intro 6096
intro 6097
mp 5759 3237 6098
intro 6099
dne 6100
mp 281 6095 6101
intro 6102
mp 5760 3237 3237
intro 6104
intro 6105
mp 5762 3237 6106
intro 6107
dne 6108
mp 5760 6103 6109
intro 6110
mp 250 3237 3237
intro 6112
intro 6113
mp 5762 3237 6114
intro 6115
dne 6116
mp 250 6111 6117
intro 6118
= 1439 4344
imp 6120 51
all 6121
imp 6122 51
+ 4349 1437
= 17 6124
imp 6125 51
all 6126
imp 6127 51
imp 6128 51
imp 6123 6129
imp 6130 51
imp 6131 4367
imp 6132 51
imp 6133 51
imp 164 6134
imp 6135 51
imp 6136 51
all 6137
imp 6138 51
imp 6139 51
all 6140
imp 6141 51
* 17 1
= 6143 0
* 79 79
+ 6145 998
+ 999 1002
* 506 6147
* 1 17
+ 6149 6143
* 1691 6150
+ 6148 6151
+ 6146 6152
+ 6153 0
* 64 79
+ 6155 5840
* 1691 6147
* 506 6150
+ 6157 6158
+ 6156 6159
+ 6160 46
= 6154 6161
imp 6162 51
imp 6144 6163
imp 6164 51
imp 6165 51
imp 5841 6166
imp 6167 51
imp 6142 6168
= 1521 4449
imp 6170 51
all 6171
imp 6172 51
+ 4454 1519
= 17 6174
imp 6175 51
all 6176
imp 6177 51
imp 6178 51
imp 6173 6179
imp 6180 51
imp 6181 4472
imp 6182 51
imp 6183 51
imp 164 6184
imp 6185 51
imp 6186 51
all 6187
imp 6188 51
imp 6189 51
all 6190
imp 6191 51
* 166 166
+ 6193 6145
* 1691 1003
* 1919 1006
+ 6195 6196
+ 6194 6197
+ 6198 0
* 79 166
+ 6200 639
* 1919 1003
* 1691 1006
+ 6202 6203
+ 6201 6204
+ 6205 46
= 6199 6206
imp 6207 51
imp 281 6208
imp 6209 51
imp 6210 51
imp 640 6211
imp 6212 51
imp 6192 6213
all 6214
= 1747 4547
imp 6216 51
all 6217
imp 6218 51
+ 4552 1745
= 17 6220
imp 6221 51
all 6222
imp 6223 51
imp 6224 51
imp 6219 6225
imp 6226 51
imp 6227 4570
imp 6228 51
imp 6229 51
imp 164 6230
imp 6231 51
imp 6232 51
all 6233
imp 6234 51
imp 6235 51
all 6236
imp 6237 51
= 1119 0
* 165 165
+ 6240 999
* 259 1006
+ 6202 6242
+ 6241 6243
+ 6244 0
* 17 165
+ 6246 1119
* 259 1003
+ 6248 6196
+ 6247 6249
+ 6250 46
= 6245 6251
imp 6252 51
imp 281 6253
imp 6254 51
imp 6255 51
imp 6239 6256
imp 6257 51
imp 6238 6258
all 6259
all 6260
* 257 1006
+ 6248 6262
+ 1000 6263
+ 6264 0
* 257 1003
+ 6266 6242
+ 1012 6267
+ 6268 46
= 6265 6269
imp 6270 51
imp 281 6271
imp 6272 51
imp 6273 51
imp 250 6274
imp 6275 51
imp 4679 6276
all 6277
all 6278
all 6279
imp 849 4770
all 6281
all 6282
all 6283
imp 6284 51
imp 845 6285
imp 6286 51
imp 6287 51
imp 164 6288
imp 6289 51
imp 6290 51
all 6291
imp 6292 51
imp 6293 51
all 6294
imp 6295 51
* 253 1006
+ 6266 6297
+ 1000 6298
+ 6299 0
* 253 1003
+ 6301 6262
+ 1012 6302
+ 6303 46
= 6300 6304
imp 6305 51
imp 281 6306
imp 6307 51
imp 6308 51
imp 250 6309
imp 6310 51
imp 6296 6311
all 6312
all 6313
all 6314
all 6315
* 614 614
* 489 489
+ 6317 6318
* 397 397
* 227 227
+ 6320 6321
* 622 6322
* 227 397
+ 6324 5836
* 506 6325
+ 6323 6326
+ 6319 6327
+ 6328 0
* 489 614
+ 6330 5838
* 506 6322
* 622 6325
+ 6332 6333
+ 6331 6334
+ 6335 46
= 6329 6336
* 1691 506
= 6338 0
* 622 622
+ 6340 6317
+ 6318 1002
* 506 6342
+ 645 5846
* 1691 6344
+ 6343 6345
+ 6341 6346
+ 6347 0
* 614 622
+ 6349 5844
* 1691 6342
* 506 6344
+ 6351 6352
+ 6350 6353
+ 6354 46
= 6348 6355
+ 2151 264
* 2566 6357
+ 2155 258
* 2349 6359
+ 6358 6360
+ 2565 6361
+ 6362 17
* 2349 6357
* 2566 6359
+ 6364 6365
+ 2573 6366
+ 6367 64
= 6363 6368
+ 2135 290
+ 6370 2581
+ 6371 1
+ 2143 282
+ 6373 2585
+ 6374 5
= 6372 6375
imp 6376 51
imp 281 6377
imp 6378 51
imp 6379 51
imp 6369 6380
imp 6381 51
imp 6382 51
imp 250 6383
imp 6384 51
imp 6385 51
imp 248 6386
imp 6387 51
imp 6388 51
imp 238 6389
imp 6390 51
imp 6391 51
all 6392
imp 6393 51
imp 6394 51
all 6395
imp 6396 51
imp 6397 51
all 6398
imp 6399 51
imp 6400 51
all 6401
imp 6402 51
imp 6403 51
all 6404
imp 6405 51
imp 6406 51
all 6407
imp 6408 51
imp 6409 51
all 6410
imp 6411 51
imp 6412 51
all 6413
imp 6414 51
imp 226 6415
imp 210 6416
imp 849 6417
all 6418
all 6419
all 6420
imp 6421 51
imp 845 6422
imp 6423 51
imp 6424 51
imp 164 6425
imp 6426 51
imp 6427 51
all 6428
imp 6429 51
imp 6430 51
all 6431
imp 6432 51
* 251 1006
+ 6301 6434
+ 1000 6435
+ 6436 0
* 251 1003
+ 6438 6297
+ 1012 6439
+ 6440 46
= 6437 6441
imp 6442 51
imp 281 6443
imp 6444 51
imp 6445 51
imp 250 6446
imp 6447 51
imp 6433 6448
all 6449
all 6450
all 6451
all 6452
all 6453
imp 6356 6454
imp 5847 6455
imp 5845 6456
imp 6339 6457
* 1919 1691
= 6459 0
* 506 506
+ 6461 6340
+ 6462 6197
+ 6463 0
* 622 506
+ 6465 5876
+ 6466 6204
+ 6467 46
= 6464 6468
* 2778 406
+ 6470 5575
+ 5103 6471
+ 6472 17
* 2778 408
+ 5571 6474
+ 5106 6475
+ 6476 64
= 6473 6477
+ 421 5110
+ 6479 1
+ 426 5113
+ 6481 5
= 6480 6482
imp 6483 51
imp 281 6484
imp 6485 51
imp 6486 51
imp 6478 6487
imp 6488 51
imp 6489 51
imp 250 6490
imp 6491 51
imp 6492 51
imp 248 6493
imp 6494 51
imp 6495 51
imp 238 6496
imp 6497 51
imp 6498 51
all 6499
imp 6500 51
imp 6501 51
all 6502
imp 6503 51
imp 6504 51
all 6505
imp 6506 51
imp 6507 51
all 6508
imp 6509 51
imp 6510 51
all 6511
imp 6512 51
imp 6513 51
all 6514
imp 6515 51
imp 6516 51
all 6517
imp 6518 51
imp 6519 51
all 6520
imp 6521 51
imp 226 6522
imp 210 6523
imp 849 6524
all 6525
all 6526
all 6527
imp 6528 51
imp 845 6529
imp 6530 51
imp 6531 51
imp 164 6532
imp 6533 51
imp 6534 51
all 6535
imp 6536 51
imp 6537 51
all 6538
imp 6539 51
* 263 1006
+ 6438 6541
+ 1000 6542
+ 6543 0
* 263 1003
+ 6545 6434
+ 1012 6546
+ 6547 46
= 6544 6548
imp 6549 51
imp 281 6550
imp 6551 51
imp 6552 51
imp 250 6553
imp 6554 51
imp 6540 6555
all 6556
all 6557
all 6558
all 6559
all 6560
imp 6469 6561
imp 281 6562
imp 5877 6563
imp 6460 6564
all 6565
* 259 1919
= 6567 0
* 1691 1691
+ 6569 999
+ 6570 6243
+ 6571 0
+ 2074 5900
+ 6573 6249
+ 6574 46
= 6572 6575
+ 5290 271
* 2972 406
+ 6578 6474
+ 6577 6579
+ 6580 17
+ 5294 252
* 2972 408
+ 6470 6583
+ 6582 6584
+ 6585 64
= 6581 6586
+ 5299 293
+ 421 6588
+ 6589 1
+ 5303 285
+ 426 6591
+ 6592 5
= 6590 6593
imp 6594 51
imp 281 6595
imp 6596 51
imp 6597 51
imp 6587 6598
imp 6599 51
imp 6600 51
imp 250 6601
imp 6602 51
imp 6603 51
imp 248 6604
imp 6605 51
imp 6606 51
imp 238 6607
imp 6608 51
imp 6609 51
all 6610
imp 6611 51
imp 6612 51
all 6613
imp 6614 51
imp 6615 51
all 6616
imp 6617 51
imp 6618 51
all 6619
imp 6620 51
imp 6621 51
all 6622
imp 6623 51
imp 6624 51
all 6625
imp 6626 51
imp 6627 51
all 6628
imp 6629 51
imp 6630 51
all 6631
imp 6632 51
imp 226 6633
imp 210 6634
imp 849 6635
all 6636
all 6637
all 6638
imp 6639 51
imp 845 6640
imp 6641 51
imp 6642 51
imp 164 6643
imp 6644 51
imp 6645 51
all 6646
imp 6647 51
imp 6648 51
all 6649
imp 6650 51
* 256 1006
+ 6545 6652
+ 1000 6653
+ 6654 0
* 256 1003
+ 6656 6541
+ 1012 6657
+ 6658 46
= 6655 6659
imp 6660 51
imp 281 6661
imp 6662 51
imp 6663 51
imp 250 6664
imp 6665 51
imp 6651 6666
all 6667
all 6668
all 6669
all 6670
all 6671
imp 6576 6672
imp 281 6673
imp 5901 6674
imp 6568 6675
all 6676
all 6677
* 257 259
= 6679 0
* 3135 406
+ 6681 6583
+ 404 6682
+ 6683 17
* 3135 408
+ 6578 6685
+ 414 6686
+ 6687 64
= 6684 6688
imp 6689 435
imp 6690 51
imp 6691 51
imp 250 6692
imp 6693 51
imp 6694 51
imp 248 6695
imp 6696 51
imp 6697 51
imp 238 6698
imp 6699 51
imp 6700 51
all 6701
imp 6702 51
imp 6703 51
all 6704
imp 6705 51
imp 6706 51
all 6707
imp 6708 51
imp 6709 51
all 6710
imp 6711 51
imp 6712 51
all 6713
imp 6714 51
imp 6715 51
all 6716
imp 6717 51
imp 6718 51
all 6719
imp 6720 51
imp 6721 51
all 6722
imp 6723 51
imp 226 6724
imp 210 6725
imp 849 6726
all 6727
all 6728
all 6729
imp 6730 51
imp 845 6731
imp 6732 51
imp 6733 51
imp 164 6734
imp 6735 51
imp 6736 51
all 6737
imp 6738 51
imp 6739 51
all 6740
imp 6741 51
* 405 1006
+ 6656 6743
+ 1000 6744
+ 6745 0
* 405 1003
+ 6747 6652
+ 1012 6748
+ 6749 46
= 6746 6750
imp 6751 51
imp 281 6752
imp 6753 51
imp 6754 51
imp 250 6755
imp 6756 51
imp 6742 6757
all 6758
all 6759
all 6760
all 6761
all 6762
imp 6270 6763
imp 281 6764
imp 250 6765
imp 6680 6766
all 6767
all 6768
all 6769
* 253 79
= 6771 0
+ 1004 6297
+ 1000 6773
+ 6774 0
+ 6301 1014
+ 1012 6776
+ 6777 46
= 6775 6778
* 5633 406
+ 6780 409
+ 404 6781
+ 6782 17
* 5633 408
+ 415 6784
+ 414 6785
+ 6786 64
= 6783 6787
imp 6788 435
imp 6789 51
imp 6790 51
imp 250 6791
imp 6792 51
imp 6793 51
imp 248 6794
imp 6795 51
imp 6796 51
imp 238 6797
imp 6798 51
imp 6799 51
all 6800
imp 6801 51
imp 6802 51
all 6803
imp 6804 51
imp 6805 51
all 6806
imp 6807 51
imp 6808 51
all 6809
imp 6810 51
imp 6811 51
all 6812
imp 6813 51
imp 6814 51
all 6815
imp 6816 51
imp 6817 51
all 6818
imp 6819 51
imp 6820 51
all 6821
imp 6822 51
imp 226 6823
imp 210 6824
imp 849 6825
all 6826
all 6827
all 6828
imp 6829 51
imp 845 6830
imp 6831 51
imp 6832 51
imp 164 6833
imp 6834 51
imp 6835 51
all 6836
imp 6837 51
imp 6838 51
all 6839
imp 6840 51
* 513 1006
+ 1037 6842
+ 1000 6843
+ 6844 0
* 513 1003
+ 6846 1043
+ 1012 6847
+ 6848 46
= 6845 6849
imp 6850 51
imp 281 6851
imp 6852 51
imp 6853 51
imp 250 6854
imp 6855 51
imp 6841 6856
all 6857
all 6858
all 6859
all 6860
all 6861
imp 6779 6862
imp 281 6863
imp 250 6864
imp 6772 6865
all 6866
all 6867
all 6868
all 6869
mp 1069 3237 3237
spec 1068 506 6871
spec 6870 622 6872
spec 6770 614 6873
spec 6678 489 6874
spec 6566 397 6875
spec 6458 227 6876
mp 5877 6877 3237
mp 5839 6878 3237
mp 5837 6879 3237
mp 6337 6880 3237
spec 6316 4303 6881
spec 6280 64 6882
spec 6261 17 6883
spec 6215 5 6884
spec 6169 1 6885
mp 813 6886 3237
mp 5763 6119 6887
intro 6888
= 7 64
imp 6890 51
all 6891
imp 6892 51
imp 6142 6893
imp 6192 952
all 6895
imp 6238 952
all 6897
all 6898
imp 4679 952
all 6900
all 6901
all 6902
spec 6903 64 3237
spec 6899 17 6904
spec 6896 5 6905
spec 6894 1 6906
mp 813 6907 3237
mp 952 6889 6908
intro 6909
imp 6142 3258
imp 6192 1166
all 6912
= 191 228
imp 6914 51
all 6915
imp 6916 51
imp 6238 6917
all 6918
all 6919
imp 4679 978
all 6921
all 6922
all 6923
imp 6296 978
all 6925
all 6926
all 6927
all 6928
imp 6433 978
all 6930
all 6931
all 6932
all 6933
all 6934
imp 5852 6935
imp 6356 6936
imp 5847 6937
imp 5845 6938
imp 6339 6939
imp 6540 978
all 6941
all 6942
all 6943
all 6944
all 6945
imp 5882 6946
imp 6469 6947
imp 281 6948
imp 5877 6949
imp 6460 6950
all 6951
imp 6651 978
all 6953
all 6954
all 6955
all 6956
all 6957
imp 5911 6958
imp 6576 6959
imp 281 6960
imp 5901 6961
imp 6568 6962
all 6963
all 6964
imp 6742 978
all 6966
all 6967
all 6968
all 6969
all 6970
imp 978 6971
imp 6270 6972
imp 281 6973
imp 250 6974
imp 6680 6975
all 6976
all 6977
all 6978
imp 6841 978
all 6980
all 6981
all 6982
all 6983
all 6984
imp 978 6985
imp 6779 6986
imp 281 6987
imp 250 6988
imp 6772 6989
all 6990
all 6991
all 6992
all 6993
mp 1035 3237 3237
spec 1034 506 6995
spec 6994 622 6996
spec 6979 614 6997
spec 6965 489 6998
spec 6952 397 6999
spec 6940 227 7000
mp 5877 7001 3237
mp 5839 7002 3237
mp 5837 7003 3237
mp 6337 7004 3237
mp 5835 7005 3237
spec 6929 4303 7006
spec 6924 64 7007
spec 6920 17 7008
spec 6913 5 7009
spec 6911 1 7010
mp 813 7011 3237
mp 978 6910 7012
intro 7013
mp 666 3237 3237
intro 7015
intro 7016
mp 4290 3237 7017
intro 7018
dne 7019
mp 666 7014 7020
intro 7021
mp 813 3237 3237
intro 7023
intro 7024
mp 4290 3237 7025
intro 7026
dne 7027
mp 813 7022 7028
intro 7029
mp 4291 7030 3237
mp 1166 3237 7031
intro 7032
gen 7033
mp 4293 3237 7034
intro 7035
dne 7036
mp 3258 3237 7037
intro 7038
gen 7039
mp 4296 3237 7040
intro 7041
dne 7042
mp 978 3237 7043
intro 7044
gen 7045
mp 4299 3237 7046
intro 7047
dne 7048
mp 3254 3237 7049
intro 7050
gen 7051
mp 4302 5746 7052
intro 7053
dne 7054
intro 7055
gen 7056
gen 7057
gen 7058
gen 7059
intro 7060
gen 7061
mp 1257 4289 7062
intro 7063
intro 7064
intro 7065
intro 7066
intro 7067
intro 7068
gen 7069
gen 7070
gen 7071
gen 7072
gen 7073
gen 7074
intro 7075
intro 7076
intro 7077
intro 7078
intro 7079
mp 1204 3237 3237
intro 7081
intro 7082
mp 1206 3237 7083
intro 7084
dne 7085
mp 1201 3237 3237
intro 7087
intro 7088
mp 1203 7086 7089
intro 7090
dne 7091
intro 7092
mp 1208 7080 7093
intro 7094
intro 3237
mp 1070 7095 7096
intro 7097
mp 1036 7098 7096
intro 7099
+ 987 240
+ 988 240
= 7101 7102
+ 165 5
+ 7104 1
+ 985 1
= 7105 7106
= 7104 985
imp 7107 7108
+ 228 17
+ 7110 1
= 7111 8
= 7110 5
imp 7112 7113
all 7114
spec 35 987 3237
spec 7115 988 7116
spec 7109 240 7117
mp 7103 7118 3237
intro 7119
+ 7104 170
= 7121 1
+ 985 65
+ 165 64
+ 7124 988
= 7125 1
+ 170 18
+ 232 240
= 7128 1
+ 64 79
+ 17 7130
+ 5 7131
+ 985 170
= 1 7133
= 7133 1
+ 5 79
+ 17 64
+ 7136 7137
+ 17 166
+ 7139 7130
= 7140 1
+ 79 7137
+ 5 7142
+ 166 7130
+ 17 7144
= 7145 25
= 7144 1
+ 17 170
+ 64 232
= 7149 65
+ 1 166
= 987 7151
spec 15 79 3237
spec 7152 64 7153
refl 7148
law 7155
subst 7150 170 7130 7154 7156
+ 166 65
+ 64 987
= 7158 7159
+ 165 8
+ 165 1
+ 5 7162
= 7161 7163
all 7164
spec 29 79 3237
spec 7165 17 7166
spec 7160 64 7167
subst 7147 7148 7131 7157 7168
refl 7143
law 7170
subst 7146 7142 7131 7169 7171
+ 7139 1
+ 17 987
= 7173 7174
+ 87 1
+ 64 8
= 7176 7177
all 7178
spec 23 5 3237
spec 7179 79 7180
spec 7175 7137 7181
subst 7141 7143 7132 7172 7182
+ 7136 240
+ 7139 170
= 7185 7173
+ 1 79
= 80 7187
spec 15 64 3237
spec 7188 17 7189
refl 7184
law 7191
subst 7186 240 7137 7190 7192
+ 1 170
= 7133 7194
spec 7152 5 7153
refl 7102
law 7197
subst 7195 988 7136 7196 7198
subst 7135 7184 7138 7193 7199
subst 7135 7138 7132 7183 7200
subst 7134 7102 7132 7201 7198
+ 5 17
+ 7130 7203
+ 79 166
+ 7205 7137
= 7206 1
+ 17 79
+ 5 7208
+ 64 7209
+ 64 166
+ 17 7211
+ 79 7212
= 7213 1
+ 64 7208
+ 5 7215
+ 79 7211
+ 17 7217
= 7218 25
+ 79 65
+ 64 80
= 7220 7221
+ 166 8
+ 5 987
= 7223 7224
all 7225
spec 29 64 3237
spec 7226 17 7227
spec 7222 79 7228
refl 7216
law 7230
subst 7219 7215 7131 7229 7231
+ 79 25
+ 17 80
= 7233 7234
spec 7226 5 7227
spec 7235 7208 7236
subst 7214 7216 7132 7232 7237
+ 79 7203
+ 64 7239
+ 166 7137
+ 79 7241
= 7242 80
= 7241 1
+ 5 85
+ 17 1432
= 7246 25
spec 7152 17 7153
refl 7245
law 7249
subst 7247 85 7208 7248 7250
+ 166 25
= 7252 7174
spec 7165 5 7166
spec 7253 17 7254
subst 7244 7245 7209 7251 7255
refl 7240
law 7257
subst 7243 7239 7209 7256 7258
+ 7205 1
+ 79 987
= 7260 7261
+ 166 5
+ 7263 1
= 7264 7223
all 7265
spec 23 64 3237
spec 7266 79 7267
spec 7262 7203 7268
subst 7207 7240 7210 7259 7269
subst 7207 7210 7132 7238 7270
+ 7130 18
+ 7205 240
= 7273 7260
+ 1 64
= 65 7275
spec 15 17 3237
spec 7276 5 7277
refl 7272
law 7279
subst 7274 18 7203 7278 7280
+ 1 240
= 7128 7282
refl 7127
law 7284
subst 7283 170 7130 7154 7285
subst 7129 7272 7204 7281 7286
subst 7129 7204 7132 7271 7287
subst 7129 7132 7102 7202 7288
+ 1 988
= 7290 7128
= 1 7124
refl 985
law 7293
subst 7292 985 170 3237 7294
+ 232 1
= 7296 7128
= 1 988
refl 65
law 7299
subst 7298 65 18 3237 7300
subst 7297 18 65 7301 7285
subst 7291 170 985 7295 7302
subst 7126 7127 7102 7289 7303
+ 1 7212
= 1 7125
+ 7139 7275
+ 64 165
+ 7308 7136
= 7309 1
+ 1 7211
+ 17 7311
+ 5 65
= 7177 7313
+ 79 8
+ 5 80
= 7315 7316
all 7317
spec 29 17 3237
spec 7318 1 7319
spec 7314 7211 7320
+ 166 7275
+ 17 7322
+ 165 7136
+ 64 7324
= 7325 65
= 7324 1
+ 1 1432
+ 165 79
+ 5 7329
= 7330 8
+ 1 165
= 7162 7332
spec 15 166 3237
spec 7333 64 7334
refl 7328
law 7336
subst 7331 1432 7211 7335 7337
+ 228 8
+ 228 1
+ 5 7340
= 7339 7341
all 7342
spec 29 166 3237
spec 7343 1 7344
spec 7164 64 7345
subst 7327 7328 7311 7338 7346
refl 7323
law 7348
subst 7326 7322 7311 7347 7349
+ 7308 1
+ 64 7162
= 7351 7352
+ 988 1
= 7354 7315
all 7355
spec 23 17 3237
spec 7356 166 7357
spec 7353 7275 7358
subst 7310 7323 7312 7350 7359
subst 7310 7312 7305 7321 7360
+ 7139 65
+ 7308 988
= 7363 7351
spec 7188 1 7189
refl 7362
law 7366
subst 7364 65 7275 7365 7367
= 7125 7290
spec 7333 17 7334
refl 7123
law 7371
subst 7369 985 7139 7370 7372
subst 7126 7362 7307 7368 7373
subst 7126 7307 7305 7361 7374
subst 7306 7123 7305 7375 7372
+ 7151 7137
+ 5 165
+ 7378 7130
= 7379 1
+ 1 7241
+ 165 7130
+ 5 7382
= 7383 8
= 7382 1
+ 64 7329
= 7386 65
refl 7246
law 7388
subst 7387 1432 7211 7335 7389
+ 165 65
= 7391 7352
spec 7343 17 7344
spec 7392 64 7393
subst 7385 7246 7212 7390 7394
refl 7381
law 7396
subst 7384 7241 7212 7395 7397
+ 7378 1
= 7399 7163
spec 23 1 3237
spec 22 166 7401
spec 7400 7137 7402
subst 7380 7381 7305 7398 7403
+ 7151 240
+ 7378 170
= 7406 7399
refl 7405
law 7408
subst 7407 240 7137 7190 7409
= 7121 7194
spec 7333 1 7334
refl 7101
law 7413
subst 7411 987 7151 7412 7414
subst 7122 7405 7377 7410 7415
subst 7122 7377 7305 7404 7416
subst 7122 7305 7123 7376 7417
subst 7122 7123 7102 7304 7418
mp 7103 7120 7419
intro 7420
intro 7421
gen 7422
gen 7423
gen 7424
gen 7425
gen 7426
gen 7427
mp 997 7100 7428
intro 7429
imp 73 51
imp 7431 6893
spec 954 5 3237
spec 7432 1 7433
s 240
+ 7435 1
= 7436 240
imp 7437 51
all 7438
imp 7439 51
spec 111 18 3237
= 7354 240
imp 7442 51
all 7443
imp 7444 51
= 7436 988
imp 7446 51
all 7447
imp 7448 51
s 170
+ 7450 1
= 7451 985
imp 7452 51
all 7453
imp 7454 51
= 7106 5
imp 7456 51
all 7457
imp 7458 51
= 7451 5
imp 7460 51
all 7461
imp 7462 51
imp 7459 7463
imp 7455 7464
s 232
+ 7466 1
= 7467 17
imp 7468 51
all 7469
imp 7470 51
= 7467 5
imp 7472 51
all 7473
imp 7474 51
imp 60 7475
imp 7471 7476
all 7477
s 18
spec 77 7479 3237
spec 7478 65 7480
spec 7465 18 7481
= 7451 7263
imp 7483 51
all 7484
imp 7485 51
imp 73 7486
imp 3258 7487
s 985
+ 7489 1
= 7490 7104
imp 7491 51
all 7492
imp 7493 51
imp 60 7494
imp 1166 7495
all 7496
= 5903 64
imp 7498 51
all 7499
imp 7500 51
+ 165 17
s 7502
+ 7503 1
= 7504 87
imp 7505 51
all 7506
imp 7507 51
imp 60 7508
imp 7501 7509
all 7510
all 7511
spec 972 17 3237
spec 7512 64 7513
spec 7497 5 7514
spec 7488 1 7515
mp 978 7516 3237
mp 60 7517 3237
mp 7449 7482 7518
= 988 1
imp 7520 7459
spec 62 65 3237
spec 7521 18 7522
mp 974 7523 3237
mp 7445 7519 7524
mp 7440 7441 7525
intro 7526
mp 122 7434 7527
intro 7528
intro 7529
gen 7530
gen 7531
gen 7532
gen 7533
mp 984 7430 7534
intro 7535
+ 956 17
+ 7537 1
= 7538 87
imp 7539 51
all 7540
imp 7541 51
= 963 7537
imp 7543 51
all 7544
imp 7545 51
s 1432
+ 7547 1
+ 1161 64
= 7548 7549
imp 7550 51
all 7551
imp 7552 51
+ 7549 1
= 7554 5
imp 7555 51
all 7556
imp 7557 51
= 7548 5
imp 7559 51
all 7560
imp 7561 51
imp 7558 7562
imp 7553 7563
s 7329
+ 7565 1
= 7566 17
imp 7567 51
all 7568
imp 7569 51
= 7566 5
imp 7571 51
all 7572
imp 7573 51
imp 60 7574
imp 7570 7575
all 7576
+ 190 5
s 87
spec 77 7579 3237
spec 7577 7578 7580
spec 7564 25 7581
= 7579 7578
= 962 1
imp 7584 7562
spec 62 7579 3237
spec 7585 7578 7586
= 1 7537
s 80
= 957 7589
spec 11 64 3237
spec 7590 5 7591
refl 7578
law 7593
subst 7588 7578 7579 7592 7594
mp 7583 7587 7595
mp 7546 7582 7596
= 1162 79
imp 7598 51
all 7599
imp 7600 51
= 7554 988
imp 7602 51
all 7603
imp 7604 51
imp 73 7605
imp 7601 7606
= 5903 166
imp 7608 51
all 7609
imp 7610 51
+ 5902 17
+ 7612 1
= 7613 7263
imp 7614 51
all 7615
imp 7616 51
imp 60 7617
imp 7611 7618
all 7619
= 1083 64
imp 7621 51
all 7622
imp 7623 51
+ 380 17
+ 7625 1
= 7626 87
imp 7627 51
all 7628
imp 7629 51
imp 60 7630
imp 7624 7631
all 7632
all 7633
spec 96 190 3237
spec 7634 17 7635
spec 7620 5 7636
spec 7607 1 7637
mp 961 7638 3237
mp 60 7639 3237
mp 7542 7597 7640
intro 7641
intro 7642
gen 7643
gen 7644
gen 7645
gen 7646
mp 973 7536 7647
intro 7648
= 1 5
imp 7650 51
spec 137 1 3237
spec 136 5 7652
= 8 64
imp 7654 51
all 7655
imp 7656 51
imp 7431 7657
spec 128 5 3237
spec 7658 1 7659
mp 122 7660 3237
mp 126 7653 7661
= 17 1
imp 7663 73
spec 62 5 3237
spec 7664 1 7665
refl 1
law 7667
subst 7650 1 5 3237 7668
mp 56 7666 7669
mp 60 3237 7670
intro 7671
mp 7651 7662 7672
intro 7673
gen 7674
gen 7675
mp 955 7649 7676
intro 7677
mp 379 3237 3237
intro 7679
intro 7680
mp 945 3237 7681
intro 7682
dne 7683
intro 7684
mp 948 7678 7685
intro 7686
mp 943 3237 3237
intro 7688
intro 7689
mp 945 3237 7690
intro 7691
dne 7692
mp 693 3237 3237
intro 7694
intro 7695
mp 942 7693 7696
intro 7697
dne 7698
intro 7699
mp 947 7687 7700
intro 7701
= 191 17
imp 7703 51
all 7704
imp 7705 51
spec 120 1 3237
mp 114 7707 3237
spec 959 1 3237
+ 956 5
= 7710 1
= 1 64
= 1 85
refl 87
law 7714
subst 7713 87 17 3237 7715
refl 17
law 7717
subst 7712 17 87 7716 7718
= 7710 80
= 1 17
refl 5
law 7722
subst 7721 5 115 3237 7723
+ 46 7275
+ 64 115
+ 79 6
= 1 7727
= 7727 1
+ 46 1
+ 64 7730
+ 46 5
+ 79 7732
= 7733 1
+ 46 65
+ 46 988
= 7736 7730
refl 7735
law 7738
subst 7737 65 7275 7365 7739
+ 79 7730
+ 46 80
= 7741 7742
spec 7226 46 7227
spec 7743 1 7744
subst 7734 7735 7725 7740 7745
= 7727 80
= 6 1
+ 1 46
spec 15 1 3237
spec 14 46 7750
+ 5 46
= 1 7752
= 7752 1
+ 1 0
s 7755
+ 5 0
s 7757
= 7758 115
add0 1
law 7760
refl 7756
law 7762
subst 7759 7755 1 7761 7763
addS 1 0
law 7765
subst 7754 7756 115 7764 7766
refl 7749
law 7768
subst 7753 7749 115 7767 7769
subst 7748 7749 7730 7751 7770
refl 7726
law 7772
subst 7747 115 7730 7771 7773
subst 7729 7731 7725 7746 7774
subst 7728 7726 7725 7775 7773
+ 46 64
+ 7777 1
+ 46 79
+ 7779 5
= 7780 1
+ 7779 1
= 7782 7742
+ 7732 1
+ 46 8
= 7784 7785
all 7786
spec 23 46 3237
spec 7787 64 7788
spec 7783 1 7789
subst 7781 7735 7725 7740 7790
= 7710 13
= 956 1
+ 64 46
spec 7188 46 7189
+ 79 46
= 1 7796
= 7796 1
+ 64 0
s 7799
+ 79 0
s 7801
= 7802 115
add0 64
law 7804
refl 7800
law 7806
subst 7803 7799 64 7805 7807
addS 64 0
law 7809
subst 7798 7800 190 7808 7810
refl 7794
law 7812
subst 7797 7794 190 7811 7813
subst 7793 7794 7777 7795 7814
refl 191
law 7816
subst 7792 190 7777 7815 7817
subst 7711 7778 7725 7791 7818
subst 7711 7725 7726 7776 7819
subst 7720 115 5 7724 7820
subst 7711 87 17 7719 7821
mp 7703 7709 7822
intro 7823
mp 961 3237 7824
intro 7825
gen 7826
mp 118 7708 7827
intro 7828
dne 7829
mp 7706 3237 7830
intro 7831
= 64 1
= 64 65
subst 7650 1 0 3237 7668
= 1 7799
+ 17 0
add0 17
law 7838
refl 7837
law 7840
subst 7836 7837 17 7839 7841
subst 7834 0 1 7835 7842
subst 7833 25 5 3237 7843
mp 32 3237 7844
intro 7845
dne 7846
mp 7706 3237 7847
intro 7848
mp 114 7832 7849
intro 7850
dne 7851
mp 7706 3237 7852
intro 7853
gen 7854
mp 59 3237 7855
intro 7856
dne 7857
intro 7858
intro 7859
gen 7860
gen 7861
mp 138 7702 7862
intro 7863
imp 134 51
= 8 98
imp 7866 51
all 7867
imp 7868 51
imp 7865 7869
all 7870
imp 128 7871
all 7872
imp 54 51
= 8 0
imp 7875 51
all 7876
imp 7877 51
imp 7874 7878
all 7879
ind 128
spec 54 1 3237
mp 54 3237 7882
intro 7883
dne 7884
intro 7885
gen 7886
mp 7880 7881 7887
= 25 190
imp 7889 51
all 7890
imp 7891 51
= 8 956
imp 7893 51
all 7894
imp 7895 51
spec 105 1 3237
spec 104 17 7897
= 80 5
imp 7899 51
all 7900
imp 7901 51
imp 7902 51
= 8 79
imp 7904 51
all 7905
imp 7906 51
imp 7903 7907
spec 7908 1 3237
= 957 5
imp 7910 51
all 7911
imp 7912 51
= 957 6
imp 7914 51
all 7915
imp 7916 51
imp 7902 7917
spec 105 17 3237
spec 7918 1 7919
mp 73 7920 3237
subst 7913 115 5 7724 7921
mp 7706 3237 7922
intro 7923
mp 7431 7909 7924
mp 7657 7898 7925
subst 7896 115 5 7724 7926
mp 7892 3237 7927
intro 7928
gen 7929
mp 118 7708 7930
intro 7931
dne 7932
mp 7869 3237 7933
intro 7934
= 8 190
imp 7936 51
all 7937
imp 7938 51
spec 54 6 3237
subst 7939 0 1 7835 7940
mp 7869 3237 7941
intro 7942
mp 114 7935 7943
intro 7944
dne 7945
intro 7946
gen 7947
intro 7948
gen 7949
mp 7873 7888 7950
mp 129 7864 7951
intro 7952
= 115 0
imp 7954 51
= 6 115
imp 7956 51
all 7957
imp 7958 51
imp 7955 7959
imp 120 7960
all 7961
= 0 0
imp 7963 51
= 0 115
imp 7965 51
all 7966
imp 7967 51
imp 7964 7968
ind 120
mp 7963 3237 3608
intro 7971
dne 7972
intro 7973
mp 7969 7970 7974
= 115 115
spec 7957 1 3237
refl 115
law 7978
mp 7976 7977 7979
intro 7980
intro 7981
intro 7982
gen 7983
mp 7962 7975 7984
mp 121 7953 7985
intro 7986
nz 1
law 7988
+ 5 115
= 7990 7757
+ 1 6
= 7992 7755
= 6 0
imp 7993 7994
+ 1 98
= 7996 13
= 98 5
imp 7997 7998
all 7999
spec 41 115 3237
spec 8000 0 8001
spec 7995 5 8002
+ 17 6
= 8004 1
+ 98 5
= 8006 1
= 1 7837
add0 5
law 8009
refl 7757
law 8011
subst 8008 7757 5 8010 8012
subst 8007 5 7757 8013 3237
+ 46 13
= 1 8006
+ 46 17
+ 8017 5
= 8018 1
+ 46 18
= 8020 7730
= 25 37
spec 15 5 3237
spec 8022 1 8023
refl 7785
law 8025
subst 8021 8 13 8024 8026
+ 8017 1
+ 46 25
= 8028 8029
spec 7787 5 7788
spec 8030 1 8031
subst 8019 7785 8015 8027 8032
= 8006 13
= 98 1
spec 8022 46 8023
+ 17 46
= 1 8037
= 8037 1
s 7837
= 8040 115
refl 7758
law 8042
subst 8041 7757 5 8010 8043
addS 5 0
law 8045
subst 8039 7758 6 8044 8046
refl 7752
law 8048
subst 8038 7752 6 8047 8049
subst 8035 7752 7732 8036 8050
refl 7
law 8052
subst 8034 6 7732 8051 8053
subst 8007 7784 8015 8033 8054
subst 8016 7 8015 8055 8053
+ 5 7730
+ 17 7732
= 8058 1
+ 17 7730
= 8060 8029
all 7314
spec 29 5 3237
spec 8062 46 8063
spec 8061 1 8064
subst 8059 7785 8015 8027 8065
= 8004 25
refl 7990
law 8068
subst 8067 115 7730 7771 8069
subst 8005 8057 8015 8066 8070
subst 8005 8015 7 8056 8071
subst 8005 7 7757 8014 8072
mp 7991 8003 8073
mp 7954 7989 8074
mp 51 3237 8075
intro 8076
gen 8077
mp 109 3237 8078
intro 8079
dne 8080
intro 8081
gen 8082
mp 112 7987 8083
intro 8084
= 191 98
imp 8086 51
all 8087
imp 8088 51
spec 8087 1 3237
= 7578 115
= 1 87
refl 25
law 8093
subst 8092 25 5 3237 8094
subst 7721 5 25 8095 7723
= 7578 1
+ 46 37
s 25
= 1 7579
= 7579 1
+ 37 46
+ 5 64
+ 8103 46
= 8104 1
+ 1 8017
= 8057 7785
spec 29 1 3237
spec 28 46 8108
spec 8107 17 8109
+ 1 8037
+ 5 7794
= 8112 8
spec 7276 46 7277
refl 8111
law 8115
subst 8113 8037 8017 8114 8116
+ 8103 1
= 8118 7313
spec 22 17 7401
spec 8119 46 8120
subst 8105 8111 8106 8117 8121
subst 8105 8106 8098 8110 8122
s 37
= 1 8104
+ 37 0
s 8126
+ 8103 0
s 8128
= 8129 115
add0 37
law 8131
refl 8127
law 8133
subst 8130 8126 37 8132 8134
addS 37 0
law 8136
subst 8105 8127 8124 8135 8137
refl 8102
law 8139
subst 8125 8102 8124 8138 8140
= 7579 115
spec 7276 1 7277
refl 8099
law 8144
subst 8142 25 37 8143 8145
subst 8101 8124 8102 8141 8146
subst 8101 8102 8098 8123 8147
subst 8100 8099 8098 8148 8145
+ 7777 5
= 8150 1
+ 46 87
= 8152 7730
refl 8029
law 8154
subst 8153 25 37 8143 8155
= 7778 7735
spec 7787 17 7788
spec 8157 1 8158
subst 8151 8029 8098 8156 8159
= 7578 13
= 190 1
= 1 7794
= 7794 1
= 7800 115
refl 8040
law 8166
subst 8165 7837 17 7839 8167
addS 17 0
law 8169
subst 8164 8040 98 8168 8170
refl 8037
law 8172
subst 8163 8037 98 8171 8173
subst 8162 8037 8017 8114 8174
refl 99
law 8176
subst 8161 98 8017 8175 8177
subst 8097 8028 8098 8160 8178
subst 8097 8098 8099 8149 8179
subst 8091 25 5 8096 8180
mp 100 8090 8181
intro 8182
mp 8089 3237 8183
intro 8184
gen 8185
mp 59 3237 8186
intro 8187
dne 8188
intro 8189
gen 8190
gen 8191
mp 106 8085 8192
intro 8193
+ 1432 1
= 8195 85
imp 8196 51
all 8197
imp 8198 51
+ 7329 1
= 8200 1432
imp 8201 51
all 8202
imp 8203 51
+ 1432 8
= 8205 85
spec 8202 8 3237
+ 7329 18
= 8208 7275
= 1 166
= 1 7502
refl 7263
law 8212
subst 8211 7263 79 3237 8213
refl 79
law 8215
subst 8210 79 7263 8214 8216
+ 7502 1
= 8208 8218
subst 7298 65 17 3237 7300
subst 7712 17 65 8220 7718
= 8208 1
+ 5 7211
+ 1 8223
+ 7263 65
+ 7502 988
= 1 8226
= 8226 1
+ 5 166
+ 8229 7275
+ 17 165
+ 8231 7136
= 8232 1
+ 5 7311
spec 8062 1 8063
spec 27 7211 8235
+ 5 7322
+ 17 7324
= 8238 25
refl 8237
law 8240
subst 8239 7322 7311 7347 8241
+ 8231 1
+ 17 7162
= 8243 8244
spec 7179 166 7180
spec 8245 7275 8246
subst 8233 8237 8234 8242 8247
subst 8233 8234 8224 8236 8248
+ 8229 65
+ 8231 988
= 8251 8243
refl 8250
law 8253
subst 8252 65 7275 7365 8254
= 8226 7290
spec 7333 5 7334
refl 8225
law 8258
subst 8256 7263 8229 8257 8259
subst 8228 8250 8230 8255 8260
subst 8228 8230 8224 8249 8261
subst 8227 8225 8224 8262 8259
+ 7211 13
+ 79 165
+ 8265 7203
= 8266 1
+ 1 8229
+ 64 8268
+ 5 8231
+ 79 8270
= 8271 1
+ 64 8229
+ 1 8273
+ 79 8231
+ 5 8275
= 8276 8
spec 7235 166 7236
refl 8274
law 8279
subst 8277 8273 8223 8278 8280
spec 7226 1 7227
spec 7317 8229 8282
subst 8272 8274 8224 8281 8283
+ 166 13
+ 64 8285
+ 165 7203
+ 79 8287
= 8288 80
= 8287 1
+ 1 7263
+ 5 7502
= 8292 8
refl 8291
law 8294
subst 8293 7263 8229 8257 8295
spec 7164 5 7345
subst 8290 8291 8268 8296 8297
refl 8286
law 8299
subst 8289 8285 8268 8298 8300
+ 8265 1
+ 79 7162
= 8302 8303
spec 7266 166 7267
spec 8304 13 8305
subst 8267 8286 8269 8301 8306
subst 8267 8269 8224 8284 8307
+ 7211 8
+ 8265 18
= 8310 8302
refl 8309
law 8312
subst 8311 8 13 8024 8313
+ 1 18
= 8208 8315
refl 8205
law 8317
subst 8316 1432 7211 7335 8318
subst 8222 8309 8264 8314 8319
subst 8222 8264 8224 8308 8320
subst 8222 8224 8225 8263 8321
subst 8219 65 17 8221 8322
subst 8209 7263 79 8217 8323
mp 8206 8207 8324
intro 8325
mp 8204 3237 8326
intro 8327
gen 8328
mp 68 3237 8329
intro 8330
dne 8331
mp 8199 3237 8332
intro 8333
gen 8334
mp 83 3237 8335
intro 8336
dne 8337
intro 8338
intro 8339
gen 8340
gen 8341
gen 8342
gen 8343
mp 97 8194 8344
intro 8345
= 80 17
imp 8347 51
all 8348
imp 8349 51
= 987 64
imp 8351 51
all 8352
imp 8353 51
= 7315 17
spec 8352 8 3237
+ 166 18
= 8357 1
= 8357 13
= 1 79
= 1 985
refl 988
law 8362
subst 8361 988 64 3237 8363
refl 64
law 8365
subst 8360 64 988 8364 8366
+ 1 7136
+ 985 5
= 1 8369
= 8369 1
+ 7136 1
+ 7139 5
= 8373 1
+ 5 7187
spec 27 79 8235
+ 17 7263
= 8377 25
spec 7152 1 7153
refl 7316
law 8380
subst 8378 80 7187 8379 8381
spec 7175 1 7181
subst 8374 7316 8375 8382 8383
subst 8374 8375 8368 8376 8384
= 8369 13
refl 7354
law 8387
subst 8386 988 7136 7196 8388
subst 8371 8372 8368 8385 8389
subst 8370 7354 8368 8390 8388
+ 79 13
+ 166 7203
= 8393 1
+ 5 985
= 8395 8
refl 7290
law 8397
subst 8396 988 7136 7196 8398
spec 7165 1 7166
spec 7225 5 8400
subst 8394 7290 8368 8399 8401
= 8357 987
refl 7315
law 8404
subst 8403 8 13 8024 8405
subst 8358 8392 8368 8402 8406
subst 8358 8368 7354 8391 8407
subst 8359 988 64 8367 8408
subst 8358 65 17 8221 8409
mp 8355 8356 8410
intro 8411
mp 8354 3237 8412
intro 8413
gen 8414
mp 68 3237 8415
intro 8416
dne 8417
mp 8350 3237 8418
intro 8419
gen 8420
mp 68 3237 8421
intro 8422
dne 8423
intro 8424
intro 8425
gen 8426
gen 8427
gen 8428
mp 78 8346 8429
intro 8430
= 7757 1
spec 58 0 3237
= 7837 1
subst 8434 5 1 3237 8010
mp 8432 8433 8435
intro 8436
intro 8437
gen 8438
gen 8439
mp 63 8431 8440
intro 8441
spec 52 1 3237
spec 3 1 3237
mp 3 8443 8444
intro 8445
gen 8446
mp 55 8442 8447
intro 8448
* 46 115
= 8450 115
imp 48 8451
all 8452
* 46 0
= 8454 0
ind 48
mul0 46
law 8457
mp 8455 8456 8458
* 46 6
= 8460 1
+ 47 46
+ 150 46
= 8463 1
+ 47 0
s 8465
+ 150 0
s 8467
= 8468 1
s 47
= 151 115
refl 8470
law 8472
subst 8471 47 1 3237 8473
= 8468 115
add0 47
law 8476
refl 8466
law 8478
subst 8475 8465 47 8477 8479
subst 8469 8470 115 8474 8480
addS 47 0
law 8482
subst 8464 8466 115 8481 8483
mulS 46 1
law 8485
subst 8461 8462 115 8484 8486
intro 8487
gen 8488
mp 8453 8459 8489
mp 49 8449 8490
intro 8491
* 0 115
= 8493 0
imp 44 8494
all 8495
* 0 0
= 8497 0
ind 44
mul0 0
law 8500
mp 8498 8499 8501
* 0 6
= 8503 1
+ 43 0
* 0 5
+ 8506 0
= 8507 1
add0 43
law 8509
subst 8508 43 0 3237 8510
mulS 0 1
law 8512
subst 8504 8505 0 8511 8513
intro 8514
gen 8515
mp 8496 8502 8516
mp 45 8492 8517
intro 8518
= 65 25
= 64 17
imp 8520 8521
= 80 8
= 79 5
imp 8523 8524
all 8525
spec 35 17 3237
spec 8526 5 8527
spec 8522 1 8528
= 87 1
= 8103 1
spec 14 5 7750
subst 8531 13 8 8532 3237
subst 8530 37 8 8533 8143
mp 31 8529 8534
intro 8535
gen 8536
gen 8537
gen 8538
mp 42 8519 8539
intro 8540
+ 17 115
= 8542 7990
imp 8543 32
imp 33 8544
all 8545
= 7757 7755
imp 8547 56
ind 33
subst 8434 7755 1 7761 3237
subst 7663 7757 1 8550 8013
intro 8551
mp 8548 8549 8552
= 8099 9
inj 25 8
law 8555
+ 64 6
= 8557 1
addS 5 1
law 8559
subst 8558 7990 9 8560 3237
= 1 8557
addS 17 1
law 8563
refl 8542
law 8565
subst 8562 8542 8099 8564 8566
subst 8101 8542 9 8561 8567
mp 8554 8556 8568
mp 31 3237 8569
intro 8570
intro 8571
gen 8572
mp 8546 8553 8573
gen 8574
gen 8575
mp 36 8541 8576
intro 8577
+ 64 18
= 8579 1
+ 240 5
= 8581 1
+ 7203 1
+ 7137 1
+ 17 65
= 8584 8585
spec 7179 17 7180
spec 8586 1 8587
= 8581 13
refl 19
law 8590
subst 8589 18 7203 7278 8591
subst 8582 8583 26 8588 8592
= 1 8581
+ 240 1
+ 64 25
= 8595 8596
spec 7356 5 7357
spec 8597 1 8598
subst 8594 19 20 8599 8591
subst 8580 19 26 8593 8600
gen 8601
gen 8602
gen 8603
mp 30 8578 8604
intro 8605
+ 18 115
+ 17 7990
= 8607 8608
imp 21 8609
all 8610
+ 8 0
+ 5 7755
= 8612 8613
ind 21
+ 18 0
= 8616 1
= 18 25
= 1 7757
refl 7755
law 8620
subst 8619 7755 1 7761 8621
refl 8
law 8623
subst 8618 1 7755 8622 8624
add0 8
law 8626
subst 8617 8 8613 8625 8627
mp 8614 8615 8628
+ 240 6
= 8630 1
s 19
s 8581
= 8633 1
s 20
s 8579
= 8636 1
+ 17 9
+ 64 7479
= 8639 65
= 1 8004
subst 8641 7990 9 8560 8069
refl 8638
law 8643
subst 8640 9 7990 8642 8644
= 1 8639
addS 17 8
law 8647
subst 8646 8638 8635 8648 8644
subst 8637 8638 8608 8645 8649
= 8633 115
refl 8632
law 8652
subst 8651 19 20 3237 8653
subst 8634 8635 8608 8650 8654
addS 18 1
law 8656
subst 8631 8632 8608 8655 8657
intro 8658
gen 8659
mp 8611 8629 8660
gen 8661
gen 8662
mp 24 8606 8663
intro 8664
+ 115 5
= 7990 8666
imp 14 8667
all 8668
= 7755 2
ind 14
+ 0 5
= 1 8672
refl 2
law 8674
subst 8673 2 1 8444 8675
subst 8432 1 2 8676 7761
mp 8670 8671 8677
= 7479 1
s 13
+ 6 17
= 1 8681
spec 11 1 3237
spec 10 5 8683
refl 8666
law 8685
subst 8682 8666 8680 8684 8686
= 7479 115
refl 9
law 8689
subst 8688 8 13 3237 8690
subst 8679 8680 8666 8687 8691
subst 8005 9 8666 8692 8560
intro 8693
gen 8694
mp 8669 8678 8695
gen 8696
mp 16 8665 8697
intro 8698
+ 6 115
s 7990
= 8700 8701
imp 10 8702
all 8703
+ 115 0
= 8705 7756
ind 10
+ 6 0
= 8708 1
subst 7956 1 7755 8622 7979
add0 115
law 8711
subst 8709 115 7756 8710 8712
mp 8706 8707 8713
+ 98 6
= 8715 1
s 7
s 8006
= 8718 1
s 9
s 7479
= 8721 115
refl 8720
law 8723
subst 8722 9 7990 8642 8724
= 8718 115
refl 8717
law 8727
subst 8726 7 9 3237 8728
subst 8719 8720 8701 8725 8729
addS 6 1
law 8731
subst 8716 8717 8701 8730 8732
intro 8733
gen 8734
mp 8704 8714 8735
gen 8736
mp 12 8699 8737
intro 8738
+ 0 115
= 8740 115
imp 3 8741
all 8742
= 142 0
ind 3
mp 8744 8745 3431
+ 0 6
= 8747 1
s 2
s 8672
= 8750 115
refl 8749
law 8752
subst 8751 2 1 3237 8753
addS 0 1
law 8755
subst 8748 8749 115 8754 8756
intro 8757
gen 8758
mp 8743 8746 8759
mp 4 8739 8760"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → (((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) → False)) → False)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5)))) → False)) → False))))))))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n8) + n11) = n7))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ ((n0 + n1) * ((n4 + n5) * (n8 + n9)))) + n10) = ((n2 + n3) * (n6 + n7))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((((n6 + n7) * (n6 + n7)) + (n1 * ((n8 + n9) * (n8 + n9)))) = ((Nat.succ 0) + (n0 * ((n8 + n9) * (n8 + n9))))) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (∃ n10 : Nat, (((Nat.succ (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9)))))) + n10) = (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ (((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5)))) + n8) = (((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)))))))))))))))))))))))) :=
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
