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
= 60 37
imp 842 18
all 843
imp 844 18
= 83 22
imp 846 18
all 847
imp 848 18
imp 362 849
all 850
all 851
all 852
all 853
all 854
imp 849 855
imp 845 856
imp 841 857
imp 155 858
imp 124 859
imp 514 860
all 861
all 862
all 863
all 864
all 865
all 866
* 363 271
= 868 0
* 100 112
= 870 0
* 100 100
* 112 112
+ 872 873
* 101 101
* 32 32
+ 875 876
* 271 877
* 32 101
+ 879 486
* 363 880
+ 878 881
+ 874 882
+ 883 0
* 112 100
+ 885 870
* 363 877
* 271 880
+ 887 888
+ 886 889
+ 890 1
= 884 891
= 37 0
s 112
* 894 14
s 895
= 46 896
imp 897 18
all 898
imp 899 18
* 12 896
+ 901 44
= 22 902
imp 903 18
all 904
imp 905 18
imp 906 18
imp 900 907
imp 908 18
= 60 363
imp 910 18
all 911
imp 912 18
+ 421 287
* 387 161
* 279 169
+ 915 916
+ 914 917
+ 918 22
+ 413 277
* 279 161
* 387 169
+ 921 922
+ 920 923
+ 924 38
= 919 925
+ 397 301
+ 129 927
+ 928 12
+ 392 296
+ 147 930
+ 931 14
= 929 932
imp 933 18
imp 155 934
imp 935 18
imp 936 18
imp 926 937
imp 938 18
imp 939 18
imp 124 940
imp 941 18
imp 942 18
imp 122 943
imp 944 18
imp 945 18
imp 111 946
imp 947 18
imp 948 18
all 949
imp 950 18
imp 951 18
all 952
imp 953 18
imp 954 18
all 955
imp 956 18
imp 957 18
all 958
imp 959 18
imp 960 18
all 961
imp 962 18
imp 963 18
all 964
imp 965 18
imp 966 18
all 967
imp 968 18
imp 969 18
all 970
imp 971 18
imp 99 972
imp 81 973
imp 913 974
all 975
all 976
all 977
imp 978 18
imp 909 979
imp 980 18
imp 981 18
imp 31 982
imp 983 18
imp 984 18
all 985
imp 986 18
imp 987 18
all 988
imp 989 18
imp 893 990
= 33 0
+ 1 12
= 993 33
imp 994 18
all 995
imp 996 18
* 101 395
+ 998 403
v n28
+ 424 396
* 1000 1001
+ 416 391
* 390 1003
+ 1002 1004
+ 999 1005
+ 1006 22
* 32 395
+ 1008 386
* 390 1001
* 1000 1003
+ 1010 1011
+ 1009 1012
+ 1013 38
= 1007 1014
+ 404 420
* 33 395
+ 1017 423
+ 1016 1018
+ 1019 12
+ 388 412
* 37 395
+ 1022 415
+ 1021 1023
+ 1024 14
= 1020 1025
imp 1026 18
imp 155 1027
imp 1028 18
imp 1029 18
imp 1015 1030
imp 1031 18
imp 1032 18
imp 124 1033
imp 1034 18
imp 1035 18
imp 122 1036
imp 1037 18
imp 1038 18
imp 111 1039
imp 1040 18
imp 1041 18
all 1042
imp 1043 18
imp 1044 18
all 1045
imp 1046 18
imp 1047 18
all 1048
imp 1049 18
imp 1050 18
all 1051
imp 1052 18
imp 1053 18
all 1054
imp 1055 18
imp 1056 18
all 1057
imp 1058 18
imp 1059 18
all 1060
imp 1061 18
imp 1062 18
all 1063
imp 1064 18
imp 99 1065
imp 81 1066
imp 384 1067
all 1068
all 1069
all 1070
imp 1071 18
imp 379 1072
imp 1073 18
imp 1074 18
imp 31 1075
imp 1076 18
imp 1077 18
all 1078
imp 1079 18
imp 1080 18
all 1081
imp 1082 18
= 33 12
= 37 14
imp 1085 18
imp 1084 1086
imp 1087 18
imp 1088 18
imp 760 1089
imp 1090 18
imp 1091 18
imp 759 1092
imp 1093 18
imp 1083 1094
all 1095
all 1096
all 1097
all 1098
imp 997 1099
imp 992 1100
imp 1101 18
imp 991 1102
imp 1103 18
s 100
+ 1105 12
= 1106 271
imp 1107 18
all 1108
imp 1109 18
+ 254 12
= 1111 112
imp 1112 18
all 1113
imp 1114 18
s 32
+ 1116 12
= 1117 33
imp 1118 18
all 1119
imp 1120 18
= 66 14
imp 1122 18
all 1123
imp 1124 18
imp 1121 1125
imp 1115 1126
imp 1110 1127
imp 1104 1128
imp 514 1129
imp 892 1130
imp 487 1131
imp 871 1132
imp 869 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
imp 867 1146
imp 820 1147"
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
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 98 89
= 8 17
imp 150 89
all 151
imp 152 89
imp 149 153
all 154
all 155
= 8 0
imp 157 140
all 158
all 159
* 17 142
* 5 142
= 161 162
imp 163 37
imp 107 164
all 165
all 166
all 167
all 164
all 169
all 170
= 59 0
= 5 0
imp 141 173
imp 172 174
all 175
all 176
imp 135 173
imp 172 178
all 179
all 180
+ 51 1
= 182 5
imp 183 89
all 184
imp 185 89
imp 186 146
all 187
+ 51 0
* 189 189
+ 190 51
+ 0 0
* 192 192
+ 193 0
+ 191 194
* 195 195
+ 196 191
s 197
+ 198 1
* 51 5
s 200
= 199 201
imp 202 89
all 203
imp 204 89
* 1 201
+ 206 197
= 17 207
imp 208 89
all 209
imp 210 89
imp 211 89
imp 205 212
imp 213 89
v n6
v n5
+ 215 216
* 217 217
+ 218 215
v n4
+ 220 102
* 221 221
+ 222 220
+ 219 223
* 224 224
+ 225 219
s 226
+ 227 1
= 228 201
imp 229 89
all 230
imp 231 89
+ 206 226
= 17 233
imp 234 89
all 235
imp 236 89
imp 237 89
imp 232 238
imp 239 89
s 102
+ 241 1
= 242 0
imp 243 89
all 244
imp 245 89
* 241 220
s 247
= 118 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 17
= 216 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
s 241
* 262 220
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 216 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
v n9
v n7
+ 279 215
* 280 280
+ 281 279
+ 216 220
* 283 283
+ 284 216
+ 282 285
* 286 286
+ 287 282
= 278 288
v n8
+ 102 17
* 291 291
+ 292 102
* 8 8
+ 294 5
+ 293 295
* 296 296
+ 297 293
= 290 298
* 102 17
= 300 0
v n20
* 279 302
v n19
* 215 304
+ 303 305
v n22
v n18
* 216 308
v n17
* 220 310
+ 309 311
* 307 312
v n21
* 220 308
* 216 310
+ 315 316
* 314 317
+ 313 318
+ 306 319
+ 320 17
* 215 302
* 279 304
+ 322 323
* 314 312
* 307 317
+ 325 326
+ 324 327
+ 328 102
= 321 329
* 279 308
* 215 310
+ 331 332
* 216 302
* 220 304
+ 334 335
+ 333 336
+ 337 1
* 215 308
* 279 310
+ 339 340
* 220 302
* 216 304
+ 342 343
+ 341 344
+ 345 5
= 338 346
imp 347 89
imp 172 348
imp 349 89
imp 350 89
imp 330 351
imp 352 89
imp 353 89
imp 301 354
imp 355 89
imp 356 89
imp 299 357
imp 358 89
imp 359 89
imp 289 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 277 386
imp 261 387
imp 246 388
all 389
all 390
all 391
imp 392 89
imp 240 393
imp 394 89
imp 395 89
imp 214 396
imp 397 89
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
= 51 102
= 0 17
= 0 5
= 0 1
imp 408 89
imp 407 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 414 89
imp 405 415
imp 416 89
imp 404 417
all 418
all 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426
all 427
s 279
s 429
* 430 5
s 431
= 228 432
imp 433 89
all 434
imp 435 89
* 1 432
+ 437 226
= 17 438
imp 439 89
all 440
imp 441 89
imp 442 89
imp 436 443
imp 444 89
v n10
s 446
= 242 447
imp 448 89
all 449
imp 450 89
* 279 314
+ 452 322
v n23
+ 343 315
* 454 455
+ 335 309
* 307 457
+ 456 458
+ 453 459
+ 460 17
* 215 314
+ 462 303
* 307 455
* 454 457
+ 464 465
+ 463 466
+ 467 102
= 461 468
+ 323 339
* 216 314
+ 471 342
+ 470 472
+ 473 1
+ 305 331
* 220 314
+ 476 334
+ 475 477
+ 478 5
= 474 479
imp 480 89
imp 172 481
imp 482 89
imp 483 89
imp 469 484
imp 485 89
imp 486 89
imp 301 487
imp 488 89
imp 489 89
imp 299 490
imp 491 89
imp 492 89
imp 289 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 277 519
imp 261 520
imp 451 521
all 522
all 523
all 524
imp 525 89
imp 445 526
imp 527 89
imp 528 89
imp 214 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
v n11
s 538
* 539 5
s 540
= 228 541
imp 542 89
all 543
imp 544 89
* 1 541
+ 546 226
= 17 547
imp 548 89
all 549
imp 550 89
imp 551 89
imp 545 552
imp 553 89
v n14
= 242 555
imp 556 89
all 557
imp 558 89
v n25
* 279 560
v n24
* 215 562
+ 561 563
v n27
* 216 454
* 220 307
+ 566 567
* 565 568
v n26
* 220 454
* 216 307
+ 571 572
* 570 573
+ 569 574
+ 564 575
+ 576 17
* 215 560
* 279 562
+ 578 579
* 570 568
* 565 573
+ 581 582
+ 580 583
+ 584 102
= 577 585
* 279 454
* 215 307
+ 587 588
* 216 560
* 220 562
+ 590 591
+ 589 592
+ 593 1
* 215 454
* 279 307
+ 595 596
* 220 560
* 216 562
+ 598 599
+ 597 600
+ 601 5
= 594 602
imp 603 89
imp 172 604
imp 605 89
imp 606 89
imp 586 607
imp 608 89
imp 609 89
imp 301 610
imp 611 89
imp 612 89
imp 299 613
imp 614 89
imp 615 89
imp 289 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 277 642
imp 261 643
imp 559 644
all 645
all 646
all 647
imp 648 89
imp 554 649
imp 650 89
imp 651 89
imp 214 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
* 279 215
= 661 0
v n12
* 102 663
* 17 538
+ 664 665
* 5 446
* 1 278
+ 667 668
* 555 669
v n13
* 1 446
* 5 278
+ 672 673
* 671 674
+ 670 675
+ 666 676
+ 677 215
* 17 663
* 102 538
+ 679 680
* 671 669
* 555 674
+ 682 683
+ 681 684
+ 685 279
= 678 686
* 216 220
= 688 0
* 102 446
* 17 278
+ 690 691
* 5 663
* 1 538
+ 693 694
+ 692 695
+ 696 220
* 17 446
* 102 278
+ 698 699
* 1 663
* 5 538
+ 701 702
+ 700 703
+ 704 216
= 697 705
imp 706 89
imp 689 707
imp 708 89
imp 709 89
imp 687 710
imp 711 89
imp 712 89
imp 662 713
imp 714 89
imp 715 89
imp 660 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 537 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
+ 446 278
* 743 743
+ 744 446
+ 290 279
* 746 746
+ 747 290
+ 745 748
* 749 749
+ 750 745
s 751
+ 752 1
= 753 541
imp 754 89
all 755
imp 756 89
+ 546 751
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
imp 765 649
imp 766 89
imp 767 89
imp 214 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
* 279 663
* 215 538
+ 777 778
* 216 446
* 220 278
+ 780 781
* 555 782
* 220 446
* 216 278
+ 784 785
* 671 786
+ 783 787
+ 779 788
+ 789 17
* 215 663
* 279 538
+ 791 792
* 671 782
* 555 786
+ 794 795
+ 793 796
+ 797 102
= 790 798
* 279 446
* 215 278
+ 800 801
* 216 663
* 220 538
+ 803 804
+ 802 805
+ 806 1
* 215 446
* 279 278
+ 808 809
* 220 663
* 216 538
+ 811 812
+ 810 813
+ 814 5
= 807 815
imp 816 89
imp 172 817
imp 818 89
imp 819 89
imp 799 820
imp 821 89
imp 822 89
imp 301 823
imp 824 89
s 539
* 826 5
s 827
= 228 828
imp 829 89
all 830
imp 831 89
* 1 828
+ 833 226
= 17 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 832 839
imp 840 89
s 555
= 242 842
imp 843 89
all 844
imp 845 89
imp 846 644
all 847
all 848
all 849
imp 850 89
imp 841 851
imp 852 89
imp 853 89
imp 214 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 825 862
imp 776 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
all 878
* 429 5
s 880
= 228 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 226
= 17 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
= 242 446
imp 895 89
all 896
imp 897 89
imp 898 521
all 899
all 900
all 901
imp 902 89
imp 894 903
imp 904 89
imp 905 89
imp 214 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
all 926
all 927
all 928
all 929
all 930
all 931
all 932
= 279 102
= 215 17
= 216 5
= 220 1
imp 937 89
imp 936 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 943 89
imp 934 944
imp 945 89
imp 660 946
imp 776 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
imp 862 825
imp 776 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
imp 980 89
imp 963 981
imp 982 89
imp 983 89
imp 933 984
imp 985 89
imp 986 89
imp 879 987
imp 988 89
imp 989 89
imp 742 990
imp 991 89
imp 992 89
imp 428 993
imp 994 89
imp 995 933
* 102 102
* 17 17
+ 997 998
* 5 5
* 1 1
+ 1000 1001
* 220 1002
+ 64 59
* 216 1004
+ 1003 1005
+ 999 1006
+ 1007 0
* 17 102
+ 1009 300
* 216 1002
* 220 1004
+ 1011 1012
+ 1010 1013
+ 1014 51
= 1008 1015
= 242 220
imp 1017 89
all 1018
imp 1019 89
= 7 17
imp 1021 89
all 1022
imp 1023 89
imp 537 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 1024 1030
imp 1020 1031
imp 1016 1032
imp 172 1033
imp 301 1034
imp 689 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
imp 1042 1042
= 216 0
= 182 216
imp 1045 89
all 1046
imp 1047 89
= 216 142
imp 1049 89
all 1050
hyp
spec 187 220 1052
mp 1048 1053 1052
= 242 17
imp 1055 89
all 1056
imp 1057 89
s 663
* 1059 5
s 1060
= 228 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 226
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
v n15
= 242 1075
imp 1076 89
all 1077
imp 1078 89
* 279 565
* 215 570
+ 1080 1081
v n29
* 1083 592
v n28
* 1085 600
+ 1084 1086
+ 1082 1087
+ 1088 17
* 215 565
* 279 570
+ 1090 1091
* 1085 592
* 1083 600
+ 1093 1094
+ 1092 1095
+ 1096 102
= 1089 1097
* 216 565
* 220 570
+ 1099 1100
+ 564 1101
+ 1102 1
* 220 565
* 216 570
+ 1104 1105
+ 580 1106
+ 1107 5
= 1103 1108
imp 1109 89
imp 172 1110
imp 1111 89
imp 1112 89
imp 1098 1113
imp 1114 89
imp 1115 89
imp 301 1116
imp 1117 89
imp 1118 89
imp 299 1119
imp 1120 89
imp 1121 89
imp 289 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 277 1148
imp 261 1149
imp 1079 1150
all 1151
all 1152
all 1153
imp 1154 89
imp 1074 1155
imp 1156 89
imp 1157 89
imp 214 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
* 279 1085
+ 1178 1090
v n30
+ 1105 598
* 1180 1181
+ 1100 590
* 1083 1183
+ 1182 1184
+ 1179 1185
+ 1186 17
* 215 1085
+ 1188 1080
* 1083 1181
* 1180 1183
+ 1190 1191
+ 1189 1192
+ 1193 102
= 1187 1194
+ 1091 578
* 216 1085
+ 1197 1104
+ 1196 1198
+ 1199 1
+ 1081 561
* 220 1085
+ 1202 1099
+ 1201 1203
+ 1204 5
= 1200 1205
imp 1206 89
imp 172 1207
imp 1208 89
imp 1209 89
imp 1195 1210
imp 1211 89
imp 1212 89
imp 301 1213
imp 1214 89
imp 1215 89
imp 299 1216
imp 1217 89
imp 1218 89
imp 289 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 277 1245
imp 261 1246
imp 898 1247
all 1248
all 1249
all 1250
imp 1251 89
imp 894 1252
imp 1253 89
imp 1254 89
imp 214 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
* 279 1083
+ 1276 1188
v n31
+ 1099 315
* 1278 1279
+ 1104 309
* 1180 1281
+ 1280 1282
+ 1277 1283
+ 1284 17
* 215 1083
+ 1286 1178
* 1180 1279
* 1278 1281
+ 1288 1289
+ 1287 1290
+ 1291 102
= 1285 1292
+ 1080 339
* 216 1083
+ 1295 1202
+ 1294 1296
+ 1297 1
+ 1090 331
* 220 1083
+ 1300 1197
+ 1299 1301
+ 1302 5
= 1298 1303
imp 1304 89
imp 172 1305
imp 1306 89
imp 1307 89
imp 1293 1308
imp 1309 89
imp 1310 89
imp 301 1311
imp 1312 89
imp 1313 89
imp 299 1314
imp 1315 89
imp 1316 89
imp 289 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 277 1343
imp 261 1344
imp 898 1345
all 1346
all 1347
all 1348
imp 1349 89
imp 894 1350
imp 1351 89
imp 1352 89
imp 214 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
all 1373
* 279 1180
+ 1375 1286
v n32
* 1377 455
* 1278 457
+ 1378 1379
+ 1376 1380
+ 1381 17
* 215 1180
+ 1383 1276
* 1278 455
* 1377 457
+ 1385 1386
+ 1384 1387
+ 1388 102
= 1382 1389
* 216 1180
+ 1391 1300
+ 470 1392
+ 1393 1
* 220 1180
+ 1395 1295
+ 475 1396
+ 1397 5
= 1394 1398
imp 1399 89
imp 172 1400
imp 1401 89
imp 1402 89
imp 1390 1403
imp 1404 89
imp 1405 89
imp 301 1406
imp 1407 89
imp 1408 89
imp 299 1409
imp 1410 89
imp 1411 89
imp 289 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 277 1438
imp 261 1439
imp 898 1440
all 1441
all 1442
all 1443
imp 1444 89
imp 894 1445
imp 1446 89
imp 1447 89
imp 214 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
* 279 1278
+ 1471 322
v n33
* 1473 455
+ 1474 1386
+ 1472 1475
+ 1476 17
* 215 1278
+ 1478 303
* 1473 457
+ 1378 1480
+ 1479 1481
+ 1482 102
= 1477 1483
* 216 1278
+ 1485 342
+ 470 1486
+ 1487 1
* 220 1278
+ 1489 334
+ 475 1490
+ 1491 5
= 1488 1492
imp 1493 89
imp 172 1494
imp 1495 89
imp 1496 89
imp 1484 1497
imp 1498 89
imp 1499 89
imp 301 1500
imp 1501 89
imp 1502 89
imp 299 1503
imp 1504 89
imp 1505 89
imp 289 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 277 1532
imp 261 1533
imp 898 1534
all 1535
all 1536
all 1537
imp 1538 89
imp 894 1539
imp 1540 89
imp 1541 89
imp 214 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
all 1562
all 1563
all 1564
v n34
* 1566 455
+ 1567 1480
+ 453 1568
+ 1569 17
* 1566 457
+ 1474 1571
+ 463 1572
+ 1573 102
= 1570 1574
imp 1575 484
imp 1576 89
imp 1577 89
imp 301 1578
imp 1579 89
imp 1580 89
imp 299 1581
imp 1582 89
imp 1583 89
imp 289 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 277 1610
imp 261 1611
imp 898 1612
all 1613
all 1614
all 1615
imp 1616 89
imp 894 1617
imp 1618 89
imp 1619 89
imp 214 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
all 1640
all 1641
all 1642
all 1643
v n35
* 1645 455
+ 1646 458
+ 453 1647
+ 1648 17
* 1645 457
+ 464 1650
+ 463 1651
+ 1652 102
= 1649 1653
imp 1654 484
imp 1655 89
imp 1656 89
imp 301 1657
imp 1658 89
imp 1659 89
imp 299 1660
imp 1661 89
imp 1662 89
imp 289 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 277 1689
imp 261 1690
imp 898 1691
all 1692
all 1693
all 1694
imp 1695 89
imp 894 1696
imp 1697 89
imp 1698 89
imp 214 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
all 1719
all 1720
all 1721
all 1722
all 1723
mp 995 1052 1052
spec 932 663 1725
spec 1724 538 1726
spec 1644 446 1727
spec 1565 278 1728
spec 1470 290 1729
spec 1374 279 1730
spec 1275 216 1731
s 220
+ 1733 1
= 1734 102
imp 1735 89
all 1736
imp 1737 89
s 216
+ 1739 1
= 1740 220
imp 1741 89
all 1742
imp 1743 89
s 215
+ 1745 1
= 1746 216
imp 1747 89
all 1748
imp 1749 89
+ 429 1
= 1751 215
imp 1752 89
all 1753
imp 1754 89
= 290 102
= 279 17
= 215 1
imp 936 89
imp 1758 1759
imp 1760 89
imp 1761 89
imp 1757 1762
imp 1763 89
imp 1764 89
imp 1756 1765
imp 1766 89
= 7 279
imp 1768 89
all 1769
imp 1770 89
= 1 279
refl 215
law 1773
subst 1772 215 1 1052 1774
= 1 215
refl 216
law 1777
subst 1776 216 5 1052 1778
imp 451 1150
all 1780
all 1781
all 1782
imp 1783 89
imp 445 1784
imp 1785 89
imp 1786 89
imp 214 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 216 102
* 1796 1796
+ 1797 216
+ 282 1798
* 1799 1799
+ 1800 282
s 1801
+ 1802 1
s 290
s 1804
* 1805 5
s 1806
= 1803 1807
imp 1808 89
all 1809
imp 1810 89
* 1 1807
+ 1812 1801
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1811 1818
imp 1819 89
= 242 539
imp 1821 89
all 1822
imp 1823 89
imp 1824 1247
all 1825
all 1826
all 1827
imp 1828 89
imp 1820 1829
imp 1830 89
imp 1831 89
imp 214 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
= 7 102
imp 1841 89
all 1842
imp 1843 89
imp 1840 1844
+ 748 223
* 1846 1846
+ 1847 748
s 1848
+ 1849 1
s 278
s 1851
* 1852 5
s 1853
= 1850 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 1848
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
= 242 1059
imp 1868 89
all 1869
imp 1870 89
* 1278 1101
* 1180 1106
+ 1872 1873
+ 1277 1874
+ 1875 17
* 1180 1101
* 1278 1106
+ 1877 1878
+ 1287 1879
+ 1880 102
= 1876 1881
+ 1082 1296
+ 1883 1
+ 1092 1301
+ 1885 5
= 1884 1886
imp 1887 89
imp 172 1888
imp 1889 89
imp 1890 89
imp 1882 1891
imp 1892 89
imp 1893 89
imp 301 1894
imp 1895 89
imp 1896 89
imp 299 1897
imp 1898 89
imp 1899 89
imp 289 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 277 1926
imp 261 1927
imp 1871 1928
all 1929
all 1930
all 1931
imp 1932 89
imp 1867 1933
imp 1934 89
imp 1935 89
imp 214 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 1024
all 1945
+ 278 216
* 1947 1947
+ 1948 278
+ 1949 223
* 1950 1950
+ 1951 1949
s 1952
+ 1953 1
s 447
* 1955 5
s 1956
= 1954 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 1952
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
s 671
= 242 1971
imp 1972 89
all 1973
imp 1974 89
* 1377 1198
* 1278 1203
+ 1976 1977
+ 1376 1978
+ 1979 17
* 1278 1198
* 1377 1203
+ 1981 1982
+ 1384 1983
+ 1984 102
= 1980 1985
+ 1179 1392
+ 1987 1
+ 1189 1396
+ 1989 5
= 1988 1990
imp 1991 89
imp 172 1992
imp 1993 89
imp 1994 89
imp 1986 1995
imp 1996 89
imp 1997 89
imp 301 1998
imp 1999 89
imp 2000 89
imp 299 2001
imp 2002 89
imp 2003 89
imp 289 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 277 2030
imp 261 2031
imp 1975 2032
all 2033
all 2034
all 2035
imp 2036 89
imp 1970 2037
imp 2038 89
imp 2039 89
imp 214 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1024
all 2049
all 2050
+ 1471 1383
* 1473 1296
* 1377 1301
+ 2053 2054
+ 2052 2055
+ 2056 17
+ 1478 1375
* 1377 1296
* 1473 1301
+ 2059 2060
+ 2058 2061
+ 2062 102
= 2057 2063
+ 1485 1395
+ 1277 2065
+ 2066 1
+ 1489 1391
+ 1287 2068
+ 2069 5
= 2067 2070
imp 2071 89
imp 172 2072
imp 2073 89
imp 2074 89
imp 2064 2075
imp 2076 89
imp 2077 89
imp 301 2078
imp 2079 89
imp 2080 89
imp 299 2081
imp 2082 89
imp 2083 89
imp 289 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 277 2110
imp 261 2111
imp 846 2112
all 2113
all 2114
all 2115
imp 2116 89
imp 841 2117
imp 2118 89
imp 2119 89
imp 214 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 1024
all 2129
all 2130
all 2131
* 279 1377
+ 2133 1478
* 1566 1392
* 1473 1396
+ 2135 2136
+ 2134 2137
+ 2138 17
* 215 1377
+ 2140 1471
* 1473 1392
* 1566 1396
+ 2142 2143
+ 2141 2144
+ 2145 102
= 2139 2146
* 216 1377
+ 2148 1489
+ 1376 2149
+ 2150 1
* 220 1377
+ 2152 1485
+ 1384 2153
+ 2154 5
= 2151 2155
imp 2156 89
imp 172 2157
imp 2158 89
imp 2159 89
imp 2147 2160
imp 2161 89
imp 2162 89
imp 301 2163
imp 2164 89
imp 2165 89
imp 299 2166
imp 2167 89
imp 2168 89
imp 289 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 277 2195
imp 261 2196
imp 451 2197
all 2198
all 2199
all 2200
imp 2201 89
imp 445 2202
imp 2203 89
imp 2204 89
imp 214 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 1024
all 2214
all 2215
all 2216
all 2217
+ 1059 1
= 2219 671
imp 2220 89
all 2221
imp 2222 89
+ 842 1
= 2224 1075
imp 2225 89
all 2226
imp 2227 89
* 555 555
* 671 671
+ 2229 2230
* 663 663
* 538 538
+ 2232 2233
* 1075 2234
v n16
* 538 663
* 663 538
+ 2237 2238
* 2236 2239
+ 2235 2240
+ 2231 2241
+ 2242 0
* 671 555
* 555 671
+ 2244 2245
* 2236 2234
* 1075 2239
+ 2247 2248
+ 2246 2249
+ 2250 51
= 2243 2251
= 2238 0
= 2245 0
* 2236 1075
= 2255 0
* 310 2236
= 2257 0
* 1075 555
= 2259 0
* 671 1
= 2261 0
* 1075 1075
+ 2263 2229
+ 2230 1001
* 2236 2265
* 1 671
+ 2267 2261
* 310 2268
+ 2266 2269
+ 2264 2270
+ 2271 0
* 555 1075
+ 2273 2259
* 310 2265
* 2236 2268
+ 2275 2276
+ 2274 2277
+ 2278 51
= 2272 2279
s 1075
+ 2281 1
= 2282 2236
imp 2283 89
all 2284
imp 2285 89
= 7 555
imp 2287 89
all 2288
imp 2289 89
* 279 1473
+ 2291 2140
+ 1485 315
* 1645 2293
+ 1489 309
* 1566 2295
+ 2294 2296
+ 2292 2297
+ 2298 17
* 215 1473
+ 2300 2133
* 1566 2293
* 1645 2295
+ 2302 2303
+ 2301 2304
+ 2305 102
= 2299 2306
+ 1471 339
* 216 1473
+ 2309 2152
+ 2308 2310
+ 2311 1
+ 1478 331
* 220 1473
+ 2314 2148
+ 2313 2315
+ 2316 5
= 2312 2317
imp 2318 89
imp 172 2319
imp 2320 89
imp 2321 89
imp 2307 2322
imp 2323 89
imp 2324 89
imp 301 2325
imp 2326 89
imp 2327 89
imp 299 2328
imp 2329 89
imp 2330 89
imp 289 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 277 2357
imp 261 2358
imp 451 2359
all 2360
all 2361
all 2362
imp 2363 89
imp 445 2364
imp 2365 89
imp 2366 89
imp 214 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 1024
all 2376
all 2377
all 2378
all 2379
all 2380
imp 2290 2381
imp 2286 2382
imp 2280 2383
imp 2262 2384
imp 2260 2385
imp 2258 2386
* 308 310
= 2388 0
* 2236 2236
+ 2390 2263
* 310 1002
* 308 1004
+ 2392 2393
+ 2391 2394
+ 2395 0
* 1075 2236
+ 2397 2255
* 308 1002
* 310 1004
+ 2399 2400
+ 2398 2401
+ 2402 51
= 2396 2403
s 2236
+ 2405 1
= 2406 310
imp 2407 89
all 2408
imp 2409 89
* 279 1566
+ 2411 2300
v n36
* 2413 455
+ 2414 1650
+ 2412 2415
+ 2416 17
* 215 1566
+ 2418 2291
* 2413 457
+ 1646 2420
+ 2419 2421
+ 2422 102
= 2417 2423
* 216 1566
+ 2425 2314
+ 470 2426
+ 2427 1
* 220 1566
+ 2429 2309
+ 475 2430
+ 2431 5
= 2428 2432
imp 2433 89
imp 172 2434
imp 2435 89
imp 2436 89
imp 2424 2437
imp 2438 89
imp 2439 89
imp 301 2440
imp 2441 89
imp 2442 89
imp 299 2443
imp 2444 89
imp 2445 89
imp 289 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 277 2472
imp 261 2473
imp 451 2474
all 2475
all 2476
all 2477
imp 2478 89
imp 445 2479
imp 2480 89
imp 2481 89
imp 214 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 1024
all 2491
all 2492
all 2493
all 2494
all 2495
imp 1024 2496
imp 2410 2497
imp 2404 2498
imp 172 2499
imp 2256 2500
imp 2389 2501
all 2502
* 304 308
= 2504 0
* 310 17
= 2506 0
* 310 310
+ 2508 998
* 304 1004
+ 2399 2510
+ 2509 2511
+ 2512 0
* 17 310
+ 2514 2506
* 304 1002
+ 2516 2393
+ 2515 2517
+ 2518 51
= 2513 2519
= 242 308
imp 2521 89
all 2522
imp 2523 89
* 279 1645
+ 2525 322
v n37
* 2527 455
+ 2528 2420
+ 2526 2529
+ 2530 17
* 215 1645
+ 2532 303
* 2527 457
+ 2414 2534
+ 2533 2535
+ 2536 102
= 2531 2537
* 216 1645
+ 2539 342
+ 470 2540
+ 2541 1
* 220 1645
+ 2543 334
+ 475 2544
+ 2545 5
= 2542 2546
imp 2547 89
imp 172 2548
imp 2549 89
imp 2550 89
imp 2538 2551
imp 2552 89
imp 2553 89
imp 301 2554
imp 2555 89
imp 2556 89
imp 299 2557
imp 2558 89
imp 2559 89
imp 289 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 277 2586
imp 261 2587
imp 451 2588
all 2589
all 2590
all 2591
imp 2592 89
imp 445 2593
imp 2594 89
imp 2595 89
imp 214 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 1024
all 2605
all 2606
all 2607
all 2608
all 2609
imp 1024 2610
imp 2524 2611
imp 2520 2612
imp 172 2613
imp 2507 2614
imp 2505 2615
all 2616
all 2617
* 302 304
= 2619 0
* 302 1004
+ 2516 2621
+ 999 2622
+ 2623 0
* 302 1002
+ 2625 2510
+ 1010 2626
+ 2627 51
= 2624 2628
v n38
* 2630 455
+ 2631 2534
+ 453 2632
+ 2633 17
* 2630 457
+ 2528 2635
+ 463 2636
+ 2637 102
= 2634 2638
imp 2639 484
imp 2640 89
imp 2641 89
imp 301 2642
imp 2643 89
imp 2644 89
imp 299 2645
imp 2646 89
imp 2647 89
imp 289 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 277 2674
imp 261 2675
imp 451 2676
all 2677
all 2678
all 2679
imp 2680 89
imp 445 2681
imp 2682 89
imp 2683 89
imp 214 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 1024
all 2693
all 2694
all 2695
all 2696
all 2697
imp 1024 2698
imp 1020 2699
imp 2629 2700
imp 172 2701
imp 301 2702
imp 2620 2703
all 2704
all 2705
all 2706
* 314 220
= 2708 0
* 314 1004
+ 1003 2710
+ 999 2711
+ 2712 0
* 314 1002
+ 2714 1012
+ 1010 2715
+ 2716 51
= 2713 2717
v n39
* 2719 455
+ 2720 458
+ 453 2721
+ 2722 17
* 2719 457
+ 464 2724
+ 463 2725
+ 2726 102
= 2723 2727
imp 2728 484
imp 2729 89
imp 2730 89
imp 301 2731
imp 2732 89
imp 2733 89
imp 299 2734
imp 2735 89
imp 2736 89
imp 289 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 277 2763
imp 261 2764
imp 451 2765
all 2766
all 2767
all 2768
imp 2769 89
imp 445 2770
imp 2771 89
imp 2772 89
imp 214 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 1024
all 2782
all 2783
all 2784
all 2785
all 2786
imp 1024 2787
imp 1020 2788
imp 2718 2789
imp 172 2790
imp 301 2791
imp 2709 2792
all 2793
all 2794
all 2795
all 2796
mp 1042 1052 1052
spec 1041 2236 2798
spec 2797 1075 2799
spec 2707 555 2800
spec 2618 671 2801
spec 2503 663 2802
spec 2387 538 2803
mp 2256 2804 1052
mp 2254 2805 1052
mp 2253 2806 1052
mp 2252 2807 1052
mp 2228 2808 1052
mp 2223 2809 1052
spec 2218 220 2810
spec 2132 102 2811
spec 2051 17 2812
spec 1946 5 2813
spec 1845 1 2814
s 288
+ 2816 1
* 241 5
s 2818
= 2817 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 288
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
= 242 215
imp 2833 89
all 2834
imp 2835 89
imp 2836 1247
all 2837
all 2838
all 2839
imp 2840 89
imp 2832 2841
imp 2842 89
imp 2843 89
imp 214 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
subst 2852 278 1733 1052 1052
mp 1795 2815 2853
subst 135 5 216 1779 2854
subst 1771 1 215 1775 2855
intro 2856
mp 936 1052 1052
intro 2858
intro 2859
mp 1760 1052 2860
intro 2861
dne 2862
mp 936 2857 2863
intro 2864
mp 1758 1052 1052
intro 2866
intro 2867
mp 1760 1052 2868
intro 2869
dne 2870
mp 1758 2865 2871
intro 2872
mp 1761 1052 1052
intro 2874
intro 2875
mp 1763 1052 2876
intro 2877
dne 2878
mp 1761 2873 2879
intro 2880
mp 1757 1052 1052
intro 2882
intro 2883
mp 1763 1052 2884
intro 2885
dne 2886
mp 1757 2881 2887
intro 2888
mp 1764 1052 1052
intro 2890
intro 2891
mp 1766 1052 2892
intro 2893
dne 2894
mp 1764 2889 2895
intro 2896
mp 1756 1052 1052
intro 2898
intro 2899
mp 1766 1052 2900
intro 2901
dne 2902
mp 1756 2897 2903
intro 2904
* 1971 5
s 2906
= 1803 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 1801
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
= 242 2236
imp 2921 89
all 2922
imp 2923 89
imp 2924 1247
all 2925
all 2926
all 2927
imp 2928 89
imp 2920 2929
imp 2930 89
imp 2931 89
imp 214 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
= 278 220
= 279 1
imp 935 89
imp 2942 2943
imp 2944 89
imp 2945 89
imp 1756 2946
imp 2947 89
imp 2948 89
imp 2941 2949
imp 2950 89
imp 2940 2951
* 842 5
s 2953
= 1850 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 1848
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
= 242 310
imp 2968 89
all 2969
imp 2970 89
imp 2971 1928
all 2972
all 2973
all 2974
imp 2975 89
imp 2967 2976
imp 2977 89
imp 2978 89
imp 214 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
= 446 216
= 290 1
= 279 5
imp 2990 89
imp 2989 2991
imp 2992 89
imp 2993 89
imp 2941 2994
imp 2995 89
imp 2996 89
imp 2988 2997
imp 2998 89
imp 2987 2999
all 3000
* 2281 5
s 3002
= 1954 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 1952
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
imp 2524 2032
all 3017
all 3018
all 3019
imp 3020 89
imp 3016 3021
imp 3022 89
imp 3023 89
imp 214 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
= 538 215
= 446 17
= 278 1
= 290 5
imp 3036 89
imp 3035 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 3033 3043
imp 3044 89
imp 3032 3045
all 3046
all 3047
* 2405 5
s 3049
= 228 3050
imp 3051 89
all 3052
imp 3053 89
* 1 3050
+ 3055 226
= 17 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3054 3061
imp 3062 89
= 242 304
imp 3064 89
all 3065
imp 3066 89
imp 3067 2112
all 3068
all 3069
all 3070
imp 3071 89
imp 3063 3072
imp 3073 89
imp 3074 89
imp 214 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
= 663 102
= 538 17
= 446 1
= 278 5
imp 3087 89
imp 3086 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 3084 3094
imp 3095 89
imp 3083 3096
all 3097
all 3098
all 3099
= 182 446
imp 3101 89
all 3102
imp 3103 89
= 446 0
= 278 0
+ 538 446
* 3107 3107
+ 3108 538
+ 278 290
* 3110 3110
+ 3111 278
+ 3109 3112
* 3113 3113
+ 3114 3109
s 3115
+ 3116 1
= 3117 2907
imp 3118 89
all 3119
imp 3120 89
+ 2912 3115
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 2924 1150
all 3130
all 3131
all 3132
imp 3133 89
imp 3129 3134
imp 3135 89
imp 3136 89
imp 214 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3106 3145
all 3100
imp 3104 3147
imp 3105 3148
imp 3149 89
imp 3146 3150
mp 3149 1052 1052
intro 3152
intro 3153
mp 3151 1052 3154
intro 3155
dne 3156
mp 3105 3157 1052
mp 3104 3158 1052
spec 3100 102 3159
spec 3048 17 3160
spec 3001 5 3161
spec 2952 1 3162
mp 1166 3163 1052
mp 1767 2905 3164
mp 1755 1052 3165
intro 3166
gen 3167
mp 1168 1052 3168
intro 3169
dne 3170
mp 1750 1052 3171
intro 3172
gen 3173
mp 1171 1052 3174
intro 3175
dne 3176
mp 1744 1052 3177
intro 3178
gen 3179
mp 1174 1052 3180
intro 3181
dne 3182
mp 1738 1052 3183
intro 3184
gen 3185
mp 1177 1732 3186
intro 3187
dne 3188
mp 1058 1052 3189
intro 3190
gen 3191
mp 1051 1054 3192
intro 3193
dne 3194
intro 3195
= 182 1745
imp 3197 89
all 3198
imp 3199 89
= 182 429
imp 3201 89
all 3202
imp 3203 89
= 1751 5
imp 3205 89
all 3206
imp 3207 89
imp 3208 186
imp 3204 3209
= 182 17
imp 3211 89
all 3212
imp 3213 89
imp 98 186
imp 3214 3215
all 3216
spec 115 51 1052
spec 3217 1739 3218
spec 3210 220 3219
= 2 215
imp 3221 89
all 3222
imp 3223 89
= 182 6
imp 3225 89
all 3226
imp 3227 89
imp 92 3228
spec 124 0 1052
spec 3229 216 3230
spec 92 216 1052
mp 3224 3231 3232
mp 3200 3220 3233
mp 1750 3234 1052
mp 1048 3196 3235
intro 3236
* 215 1
= 3238 0
= 215 0
imp 3208 3240
imp 3239 3241
spec 180 216 1052
spec 3242 220 3243
mp 689 3244 1052
mp 1750 3245 1052
mp 1044 3237 3246
intro 3247
intro 3248
intro 3249
intro 3250
intro 3251
intro 3252
intro 3253
intro 3254
intro 3255
gen 3256
gen 3257
gen 3258
gen 3259
gen 3260
gen 3261
gen 3262
gen 3263
gen 3264
gen 3265
gen 3266
gen 3267
intro 3268
intro 3269
intro 3270
intro 1052
mp 1043 3271 3272
intro 3273
mp 992 1052 1052
intro 3275
intro 3276
mp 994 1052 3277
intro 3278
dne 3279
mp 989 1052 1052
intro 3281
intro 3282
mp 991 3280 3283
intro 3284
dne 3285
mp 986 1052 1052
intro 3287
intro 3288
mp 988 3286 3289
intro 3290
dne 3291
mp 933 1052 1052
intro 3293
intro 3294
mp 985 3292 3295
intro 3296
dne 3297
intro 3298
mp 996 3274 3299
intro 3300
spec 147 1 1052
imp 186 409
spec 138 0 1052
spec 3303 1 3304
mp 186 3305 1052
= 1 5
refl 1
law 3308
subst 3307 1 0 1052 3309
mp 408 3306 3310
intro 3311
mp 141 3302 3312
intro 3313
gen 3314
mp 188 3301 3315
intro 3316
= 70 0
= 17 0
imp 141 3319
imp 3318 3320
spec 176 5 1052
spec 3321 1 3322
mp 172 3323 1052
= 182 117
imp 3325 89
all 3326
imp 3327 89
= 182 241
imp 3329 89
all 3330
imp 3331 89
= 242 5
imp 3333 89
all 3334
imp 3335 89
imp 3336 186
imp 3332 3337
spec 3217 6 3218
spec 3338 1 3339
= 2 17
imp 3341 89
all 3342
imp 3343 89
spec 3229 5 3230
spec 92 5 1052
mp 3344 3345 3346
mp 3328 3340 3347
mp 135 3348 1052
mp 186 3305 3349
mp 408 3350 3310
intro 3351
mp 141 3324 3352
intro 3353
intro 3354
gen 3355
gen 3356
mp 181 3317 3357
intro 3358
mp 141 3302 1052
* 0 142
= 161 3361
* 102 142
= 3363 3361
= 102 0
imp 3364 3365
* 220 142
= 3367 162
= 220 5
imp 3368 3369
all 3370
spec 170 17 1052
spec 3371 0 3372
spec 3366 1 3373
mp 3362 3374 1052
intro 3375
* 102 6
= 3377 1
= 300 1
* 0 6
= 1 3380
spec 49 142 1052
refl 3361
law 3383
subst 3381 3361 0 3382 3384
subst 3379 0 3361 3385 1052
* 102 1
= 3377 3387
= 1 17
refl 5
law 3390
subst 3389 5 142 1052 3391
refl 161
law 3393
subst 3388 142 5 3392 3394
subst 3378 69 3361 3386 3395
mp 3362 3376 3396
mp 3319 1052 3397
intro 3398
gen 3399
mp 145 3360 3400
intro 3401
dne 3402
intro 3403
intro 3404
gen 3405
gen 3406
mp 177 3359 3407
intro 3408
imp 107 89
= 162 161
= 25 102
imp 3412 89
all 3413
imp 3414 89
= 103 220
imp 3416 89
all 3417
imp 3418 89
= 161 3363
= 17 102
imp 3420 3421
imp 3419 3422
+ 220 1
= 3424 17
imp 3425 89
all 3426
imp 3427 89
= 3363 162
= 102 5
imp 3429 3430
imp 3428 3431
all 3432
spec 167 5 1052
spec 3433 17 3434
spec 3423 1 3435
= 3424 5
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
= 8 220
imp 3442 89
all 3443
imp 3444 89
imp 3441 3445
spec 155 17 1052
spec 3446 5 3447
mp 3410 3448 1052
mp 3415 3436 3449
= 1 3377
subst 3451 161 162 1052 3394
mp 3411 3450 3452
subst 3389 5 17 3453 3391
mp 37 1052 3454
intro 3455
= 3424 102
imp 3457 89
all 3458
imp 3459 89
= 3363 161
= 102 17
imp 3461 3462
imp 3460 3463
+ 216 1
= 3465 17
imp 3466 89
all 3467
imp 3468 89
imp 3469 3370
all 3470
spec 167 17 1052
spec 3471 5 3472
spec 3464 1 3473
mp 107 3474 1052
mp 163 3475 1052
mp 37 1052 3476
intro 3477
mp 3410 3456 3478
intro 3479
dne 3480
intro 3481
gen 3482
gen 3483
gen 3484
mp 171 3409 3485
intro 3486
* 1 6
= 3488 0
= 220 3424
+ 220 0
= 1 3491
+ 102 0
add0 102
law 3494
refl 3493
law 3496
subst 3492 3493 102 3495 3497
subst 3490 0 1 3310 3498
subst 937 103 17 1052 3499
intro 3500
+ 64 1
= 3502 0
* 5 17
+ 3504 1
= 3505 0
imp 3506 140
spec 159 64 1052
spec 3507 1 3508
+ 3504 5
= 3510 1
* 5 117
= 1 3512
mulS 1 5
law 3514
refl 3488
law 3516
subst 3513 3488 3502 3515 3517
subst 3511 3488 0 1052 3518
mp 3503 3509 3519
mp 140 3501 3520
intro 3521
+ 3377 3488
+ 3377 0
= 3523 3524
+ 1 3512
+ 1 0
= 3526 3527
= 3512 0
imp 3528 3529
* 17 241
+ 1 3531
= 3532 13
= 3531 5
imp 3533 3534
all 3535
spec 46 3488 1052
spec 3536 0 3537
spec 3530 3377 3538
* 220 117
+ 3540 3512
= 3541 1
* 103 6
+ 220 5
* 3544 117
= 3545 1
* 17 6
* 102 117
= 3548 1
+ 3540 0
= 1 3550
add0 3377
law 3552
refl 3524
law 3554
subst 3551 3524 3377 3553 3555
= 1 3540
refl 3377
law 3558
subst 3557 3377 3547 1052 3559
subst 3549 3377 3524 3556 3560
* 1 117
= 3545 3562
refl 3543
law 3564
subst 3563 103 17 1052 3565
subst 3546 3547 3524 3561 3566
* 5 102
+ 3568 102
+ 64 3569
+ 1 3570
= 1 3545
+ 1 102
+ 51 5
* 3573 3574
+ 5 220
+ 51 17
* 3576 3577
= 3578 1
+ 1 64
+ 3580 3569
+ 5 3504
+ 3582 1
+ 5 3505
= 3583 3584
spec 23 1 1052
spec 22 64 3586
spec 3585 3569 3587
* 1 3574
* 102 3574
+ 3589 3590
* 5 3577
* 220 3577
+ 3592 3593
= 3594 1
+ 3580 3590
+ 3582 3593
= 3597 3583
= 3593 1
+ 102 3568
+ 1 220
= 3424 3601
spec 15 102 1052
spec 3602 3568 3603
* 102 51
* 102 5
+ 3605 3606
* 220 51
* 220 17
+ 3608 3609
= 3610 1
+ 102 3606
+ 220 3609
= 3613 3424
* 220 1
* 1 220
= 3615 3616
spec 66 102 1052
spec 3617 5 3618
refl 3612
law 3620
subst 3614 3606 3568 3619 3621
+ 1 3609
= 3610 3623
spec 53 102 1052
refl 3607
law 3626
subst 3624 3605 102 3625 3627
subst 3611 3612 3600 3622 3628
* 220 182
+ 3608 3615
= 3630 3631
* 216 8
* 216 5
* 216 1
+ 3634 3635
= 3633 3636
all 3637
spec 74 102 1052
spec 3638 51 3639
spec 3632 5 3640
subst 3599 3607 3600 3629 3641
subst 3599 3600 3569 3604 3642
refl 3596
law 3644
subst 3598 3590 3569 3643 3645
+ 1 3593
= 3594 3647
= 3592 1
+ 52 64
* 5 51
+ 3651 3504
+ 1 3504
= 3652 3653
spec 53 1 1052
refl 3650
law 3656
subst 3654 52 1 3655 3657
* 5 182
+ 3651 59
= 3659 3660
spec 74 1 1052
spec 73 51 3662
spec 3661 5 3663
subst 3649 3650 3580 3658 3664
refl 3591
law 3666
subst 3648 3589 3580 3665 3667
subst 3595 3596 3581 3646 3668
* 3576 1
+ 59 3615
= 3670 3671
spec 80 1 1052
spec 79 102 3673
spec 3672 3574 3674
subst 3579 3591 3581 3669 3675
subst 3579 3581 3571 3588 3676
* 3573 6
* 3576 117
= 3679 3670
= 117 1
+ 5 51
= 25 42
spec 15 5 1052
spec 3683 51 3684
+ 17 51
= 1 3686
= 3686 1
+ 5 0
s 3689
+ 17 0
s 3691
= 3692 142
add0 5
law 3694
refl 3690
law 3696
subst 3693 3689 5 3695 3697
addS 5 0
law 3699
subst 3688 3690 6 3698 3700
refl 3682
law 3702
subst 3687 3682 6 3701 3703
subst 3681 3682 3574 3685 3704
refl 3678
law 3706
subst 3680 6 3574 3705 3707
spec 3602 1 3603
subst 3563 103 3573 3709 3565
subst 3546 3678 3575 3708 3710
subst 3546 3575 3571 3677 3711
subst 3572 3543 3571 3712 3565
+ 3569 3580
* 17 220
+ 3715 220
+ 3716 3582
= 3717 1
+ 64 102
+ 1 3719
+ 3568 3720
+ 3504 220
+ 5 3722
+ 3715 3723
= 3724 1
+ 3568 3719
+ 1 3726
+ 3715 3722
+ 5 3728
= 3729 8
+ 3715 3505
+ 3715 1
+ 3504 3732
= 3731 3733
* 102 216
+ 3735 8
+ 3735 1
+ 5 3737
= 3736 3738
all 3739
spec 34 3568 1052
spec 3740 64 3741
spec 3734 102 3742
refl 3727
law 3744
subst 3730 3726 3570 3743 3745
+ 3715 8
+ 5 3732
= 3747 3748
spec 3740 1 3741
spec 3749 3719 3750
subst 3725 3727 3571 3746 3751
+ 102 3580
+ 3568 3753
+ 220 3582
+ 3715 3755
= 3756 3732
= 3755 1
+ 102 64
+ 1 3759
+ 220 3504
+ 5 3761
= 3762 8
spec 3602 64 3603
refl 3760
law 3765
subst 3763 3759 3719 3764 3766
+ 220 8
+ 5 3424
= 3768 3769
+ 216 8
+ 5 3465
= 3771 3772
all 3773
spec 34 102 1052
spec 3774 1 3775
spec 3770 64 3776
subst 3758 3760 3720 3767 3777
refl 3754
law 3779
subst 3757 3753 3720 3778 3780
+ 3716 1
+ 3715 3424
= 3782 3783
+ 3735 5
+ 3785 1
= 3786 3736
all 3787
spec 23 3568 1052
spec 3788 102 3789
spec 3784 3580 3790
subst 3718 3754 3721 3781 3791
subst 3718 3721 3571 3752 3792
+ 3569 3488
+ 3716 3512
= 3795 3782
= 3512 1
= 3512 59
subst 3798 6 3574 3705 3517
subst 3797 3589 3580 3665 3799
refl 3794
law 3801
subst 3796 3488 3580 3800 3802
= 3541 3526
= 3540 1
= 3540 3615
subst 3806 6 3574 3705 3559
subst 3805 3590 3569 3643 3807
refl 3523
law 3809
subst 3804 3377 3569 3808 3810
subst 3542 3794 3714 3803 3811
subst 3542 3714 3571 3793 3812
subst 3542 3571 3543 3713 3813
subst 3542 3543 3524 3567 3814
mp 3525 3539 3815
mp 3489 3522 3816
mp 3462 1052 3817
intro 3818
gen 3819
mp 106 1052 3820
intro 3821
dne 3822
intro 3823
intro 3824
gen 3825
gen 3826
gen 3827
mp 168 3487 3828
intro 3829
+ 5 142
= 3831 0
= 142 0
imp 3832 3833
imp 158 3834
all 3835
= 3527 0
= 0 0
imp 3837 3838
ind 158
refl 0
law 3841
intro 3842
mp 3839 3840 3843
= 9 0
nz 8
law 3846
s 18
= 3848 1
+ 17 6
= 1 3850
addS 5 1
law 3852
refl 3831
law 3854
subst 3851 3831 9 3853 3855
subst 3849 3831 0 1052 3856
mp 3845 3847 3857
intro 3858
dne 3859
intro 3860
intro 3861
gen 3862
mp 3836 3844 3863
gen 3864
mp 160 3830 3865
intro 3866
imp 135 89
= 8 117
imp 3869 89
all 3870
imp 3871 89
imp 3868 3872
all 3873
imp 155 3874
all 3875
imp 92 89
imp 157 89
all 3878
imp 3879 89
imp 3877 3880
all 3881
ind 155
spec 92 1 1052
mp 92 1052 3884
intro 3885
dne 3886
intro 3887
gen 3888
mp 3882 3883 3889
= 25 241
imp 3891 89
all 3892
imp 3893 89
= 8 1733
imp 3895 89
all 3896
imp 3897 89
= 8 102
imp 3899 89
all 3900
imp 3901 89
spec 124 1 1052
spec 123 17 3903
imp 111 89
spec 3446 1 1052
= 1734 5
imp 3907 89
all 3908
imp 3909 89
= 1734 6
imp 3911 89
all 3912
imp 3913 89
imp 3440 3914
spec 124 17 1052
spec 3915 1 3916
mp 111 3917 1052
subst 3910 142 5 3392 3918
mp 1058 1052 3919
intro 3920
mp 3905 3906 3921
mp 3902 3904 3922
subst 3898 142 5 3392 3923
mp 3894 1052 3924
intro 3925
gen 3926
mp 145 3360 3927
intro 3928
dne 3929
mp 3872 1052 3930
intro 3931
= 8 241
imp 3933 89
all 3934
imp 3935 89
spec 92 6 1052
subst 3936 0 1 3310 3937
mp 3872 1052 3938
intro 3939
mp 141 3932 3940
intro 3941
dne 3942
intro 3943
gen 3944
intro 3945
gen 3946
mp 3876 3890 3947
mp 156 3867 3948
intro 3949
imp 3833 89
= 6 142
imp 3952 89
all 3953
imp 3954 89
imp 3951 3955
imp 147 3956
all 3957
imp 3838 89
= 0 142
imp 3960 89
all 3961
imp 3962 89
imp 3959 3963
ind 147
mp 3838 1052 3842
intro 3966
dne 3967
intro 3968
mp 3964 3965 3969
= 142 142
spec 3953 1 1052
refl 142
law 3973
mp 3971 3972 3974
intro 3975
intro 3976
intro 3977
gen 3978
mp 3958 3970 3979
mp 148 3950 3980
intro 3981
= 118 17
imp 3983 89
all 3984
imp 3985 89
spec 130 5 1052
imp 98 3336
imp 1058 3988
= 1734 17
imp 3990 89
all 3991
imp 3992 89
imp 98 3910
imp 3993 3994
all 3995
spec 115 6 1052
spec 3996 1 3997
spec 3989 5 3998
mp 135 3999 1052
spec 100 1 1052
spec 99 5 4001
subst 3389 5 1 1052 3391
mp 3307 4002 4003
mp 153 4000 4004
mp 3986 3987 4005
intro 4006
intro 4007
gen 4008
gen 4009
mp 139 3982 4010
intro 4011
nz 1
law 4013
= 3831 3689
+ 1 6
= 4016 3527
= 6 0
imp 4017 4018
+ 1 117
= 4020 13
= 117 5
imp 4021 4022
all 4023
spec 46 142 1052
spec 4024 0 4025
spec 4019 5 4026
= 3850 1
+ 117 5
= 4029 1
= 1 3691
refl 3689
law 4032
subst 4031 3689 5 3695 4033
subst 4030 5 3689 4034 1052
+ 51 13
= 1 4029
+ 3574 1
+ 3577 5
= 4039 1
+ 51 8
+ 51 18
= 4042 182
spec 3683 1 3684
refl 4041
law 4045
subst 4043 8 13 4044 4046
+ 3577 1
+ 51 25
= 4048 4049
= 4038 4041
all 4051
spec 23 51 1052
spec 4052 5 4053
spec 4050 1 4054
subst 4040 4041 4036 4047 4055
= 4029 13
refl 7
law 4058
subst 4057 6 3574 3705 4059
subst 4030 4038 4036 4056 4060
subst 4037 7 4036 4061 4059
+ 5 182
+ 17 3574
= 4064 1
+ 17 182
= 4066 4049
+ 102 8
+ 5 103
= 4068 4069
all 4070
spec 34 5 1052
spec 4071 51 4072
spec 4067 1 4073
subst 4065 4041 4036 4047 4074
= 3850 25
= 6 1
+ 1 51
spec 15 1 1052
spec 14 51 4079
= 1 3682
= 3682 1
s 3527
= 3690 142
add0 1
law 4085
refl 4083
law 4087
subst 4084 3527 1 4086 4088
addS 1 0
law 4090
subst 4082 4083 142 4089 4091
refl 4078
law 4093
subst 4081 4078 142 4092 4094
subst 4077 4078 182 4080 4095
subst 4076 142 182 4096 3855
subst 4028 4063 4036 4075 4097
subst 4028 4036 7 4062 4098
subst 4028 7 3689 4035 4099
mp 4015 4027 4100
mp 3833 4014 4101
mp 89 1052 4102
intro 4103
gen 4104
mp 128 1052 4105
intro 4106
dne 4107
intro 4108
gen 4109
mp 131 4012 4110
intro 4111
= 242 117
imp 4113 89
all 4114
imp 4115 89
spec 4114 1 1052
+ 241 5
= 4118 142
+ 102 5
= 1 4120
refl 25
law 4122
subst 4121 25 5 1052 4123
subst 3389 5 25 4124 3391
= 4118 1
+ 51 42
s 25
s 4120
= 1 4129
= 4129 1
+ 42 51
+ 5 102
+ 4133 51
= 4134 1
+ 1 3577
= 4063 4041
spec 34 1 1052
spec 33 51 4138
spec 4137 17 4139
+ 1 3686
+ 102 51
+ 5 4142
= 4143 8
= 103 3573
spec 15 17 1052
spec 4145 51 4146
refl 4141
law 4148
subst 4144 3686 3577 4147 4149
+ 4133 1
= 4151 4069
spec 22 17 3586
spec 4152 51 4153
subst 4135 4141 4136 4150 4154
subst 4135 4136 4127 4140 4155
s 42
= 1 4134
+ 42 0
s 4159
+ 4133 0
s 4161
= 4162 142
add0 42
law 4164
refl 4160
law 4166
subst 4163 4159 42 4165 4167
addS 42 0
law 4169
subst 4135 4160 4157 4168 4170
refl 4132
law 4172
subst 4158 4132 4157 4171 4173
= 4129 142
spec 4145 1 4146
refl 4128
law 4177
subst 4175 25 42 4176 4178
subst 4131 4157 4132 4174 4179
subst 4131 4132 4127 4156 4180
subst 4130 4128 4127 4181 4178
+ 51 102
+ 4183 5
= 4184 1
+ 51 4120
= 4186 182
refl 4049
law 4188
subst 4187 25 42 4176 4189
+ 4183 1
+ 51 103
= 4191 4192
spec 4052 17 4053
spec 4193 1 4194
subst 4185 4049 4127 4190 4195
= 4118 13
= 241 1
= 1 4142
= 4142 1
s 3493
= 4201 142
add0 17
law 4203
refl 3692
law 4205
subst 4202 3691 17 4204 4206
addS 17 0
law 4208
subst 4200 3692 117 4207 4209
refl 3686
law 4211
subst 4199 3686 117 4210 4212
subst 4198 3686 3577 4147 4213
refl 118
law 4215
subst 4197 117 3577 4214 4216
subst 4126 4048 4127 4196 4217
subst 4126 4127 4128 4182 4218
subst 4119 25 5 4125 4219
mp 119 4117 4220
intro 4221
mp 4116 1052 4222
intro 4223
gen 4224
mp 97 1052 4225
intro 4226
dne 4227
intro 4228
gen 4229
gen 4230
mp 125 4112 4231
intro 4232
= 3465 102
imp 4234 89
all 4235
imp 4236 89
= 3768 17
spec 4235 8 1052
+ 216 18
= 4240 1
= 1 102
= 1 3544
refl 103
law 4244
subst 4243 103 17 1052 4245
refl 17
law 4247
subst 4242 17 103 4246 4248
= 4240 13
= 1 220
+ 216 17
= 1 4252
refl 3544
law 4254
subst 4253 3544 102 1052 4255
refl 102
law 4257
subst 4251 102 3544 4256 4258
+ 1 3576
+ 3544 1
+ 4252 5
= 1 4262
= 4262 1
+ 3576 1
+ 17 216
+ 4266 5
= 4267 1
+ 5 3601
spec 4071 1 4072
spec 32 220 4270
+ 216 5
+ 17 4272
= 4273 25
+ 1 216
= 3465 4275
spec 15 220 1052
spec 4276 1 4277
refl 3769
law 4279
subst 4274 3424 3601 4278 4280
+ 4266 1
+ 17 3465
= 4282 4283
+ 4120 1
= 4285 4068
all 4286
spec 23 5 1052
spec 4287 220 4288
spec 4284 1 4289
subst 4268 3769 4269 4281 4290
subst 4268 4269 4260 4271 4291
= 4262 13
spec 4276 5 4277
refl 4261
law 4295
subst 4293 3544 3576 4294 4296
subst 4264 4265 4260 4292 4297
subst 4263 4261 4260 4298 4296
+ 220 13
+ 5 17
+ 216 4301
= 4302 1
+ 1 3544
+ 5 4252
= 4305 8
refl 4304
law 4307
subst 4306 3544 3576 4294 4308
+ 215 8
+ 215 1
+ 5 4311
= 4310 4312
all 4313
spec 34 220 1052
spec 4314 1 4315
spec 3773 5 4316
subst 4303 4304 4260 4309 4317
= 4240 3465
refl 3768
law 4320
subst 4319 8 13 4044 4321
subst 4241 4300 4260 4318 4322
subst 4241 4260 4261 4299 4323
subst 4250 3544 102 4259 4324
subst 4241 103 17 4249 4325
mp 4238 4239 4326
intro 4327
mp 4237 1052 4328
intro 4329
gen 4330
mp 106 1052 4331
intro 4332
dne 4333
mp 3428 1052 4334
intro 4335
gen 4336
mp 106 1052 4337
intro 4338
dne 4339
intro 4340
intro 4341
gen 4342
gen 4343
gen 4344
mp 116 4233 4345
intro 4346
= 3689 1
spec 96 0 1052
= 3691 1
subst 4350 5 1 1052 3695
mp 4348 4349 4351
intro 4352
intro 4353
gen 4354
gen 4355
mp 101 4347 4356
intro 4357
spec 90 1 1052
spec 3 1 1052
mp 3 4359 4360
intro 4361
gen 4362
mp 93 4358 4363
intro 4364
* 69 142
* 17 162
= 4366 4367
imp 84 4368
all 4369
* 59 0
* 1 0
* 5 4372
= 4371 4373
ind 84
* 69 0
= 4376 1
* 5 0
* 17 0
= 4379 70
= 1 4378
mul0 1
law 4382
refl 4372
law 4384
subst 4381 4372 0 4383 4385
refl 4378
law 4387
subst 4380 0 4372 4386 4388
= 1 4379
mul0 5
law 4391
subst 4390 4378 0 4392 4388
subst 408 4378 4373 4389 4393
mul0 59
law 4395
subst 4377 0 4373 4394 4396
mp 4374 4375 4397
* 300 6
= 4399 1
+ 82 69
* 300 5
+ 4402 300
= 4403 1
+ 83 69
* 102 69
+ 4406 300
= 4407 1
+ 59 5
* 17 4409
+ 69 17
* 102 4411
= 4412 3387
= 1 3547
mulS 5 1
law 4415
refl 162
law 4417
subst 4414 162 4409 4416 4418
refl 4410
law 4420
subst 4413 4409 162 4419 4421
= 1 4412
+ 69 1
* 102 4424
+ 4406 3387
= 4425 4426
* 220 8
* 220 5
+ 4429 3615
= 4428 4430
all 4431
spec 74 17 1052
spec 4432 59 4433
spec 4427 5 4434
subst 4423 4410 4405 4435 4421
subst 4408 4410 4367 4422 4436
+ 1 300
= 4403 4438
refl 4401
law 4440
subst 4439 82 83 1052 4441
subst 4404 4405 4367 4437 4442
mulS 69 1
law 4444
subst 4400 4401 4367 4443 4445
intro 4446
gen 4447
mp 4370 4398 4448
gen 4449
gen 4450
mp 87 4365 4451
intro 4452
* 291 5
= 4454 1
* 1 18
* 5 291
= 4457 1
* 1 17
+ 4459 64
+ 3568 3504
= 4461 1
+ 70 64
+ 3606 3504
+ 3606 1
= 4464 4465
spec 66 1 1052
spec 65 5 4467
refl 4463
law 4469
subst 4466 64 59 4468 4470
= 4461 3653
spec 65 17 4467
refl 4460
law 4474
subst 4472 4459 70 4473 4475
subst 4462 4463 77 4471 4476
* 5 103
+ 3568 59
= 4478 4479
spec 73 17 3662
spec 4480 5 4481
subst 4458 4460 77 4477 4482
* 291 1
* 1 291
= 4484 4485
spec 66 18 1052
spec 4486 1 4487
subst 4455 4456 77 4483 4488
gen 4489
gen 4490
gen 4491
mp 81 4453 4492
intro 4493
* 17 3831
+ 69 161
= 4495 4496
imp 72 4497
all 4498
* 5 3527
+ 59 4378
= 4500 4501
ind 72
* 17 3689
= 4504 1
= 69 1
+ 59 0
+ 69 0
= 4508 4424
refl 4507
law 4510
subst 4509 0 4378 4393 4511
= 1 4508
add0 59
law 4514
subst 4513 4507 59 4515 4511
subst 4506 4507 4501 4512 4516
= 4504 70
refl 4500
law 4519
subst 4518 3527 1 4086 4520
subst 4505 59 4501 4517 4521
mp 4502 4503 4522
* 102 3850
= 4524 1
* 17 9
* 102 3848
= 4527 1
+ 68 17
* 102 18
+ 4530 102
= 4531 1
+ 71 17
+ 300 3606
+ 4534 102
= 4535 1
+ 70 17
+ 69 4537
+ 3606 102
+ 300 4539
+ 300 1
= 4540 4541
mulS 17 1
law 4543
subst 3451 161 4537 4544 3394
refl 4538
law 4546
subst 4542 4537 161 4545 4547
+ 4534 1
+ 300 4465
= 4549 4550
* 220 102
+ 4552 5
+ 4553 1
+ 4552 8
= 4554 4555
all 4556
spec 23 69 1052
spec 4557 70 4558
spec 4551 17 4559
subst 4536 4538 4496 4548 4560
= 4531 3573
refl 4529
law 4563
subst 4562 68 71 1052 4564
subst 4532 4533 4496 4561 4565
mulS 17 8
law 4567
subst 4528 4529 4496 4566 4568
= 4524 3387
refl 4495
law 4571
subst 4570 3831 9 3853 4572
subst 4525 4526 4496 4569 4573
intro 4574
gen 4575
mp 4499 4523 4576
gen 4577
gen 4578
mp 75 4494 4579
intro 4580
* 142 5
= 162 4582
imp 65 4583
all 4584
= 4372 48
ind 65
= 4378 1
* 0 5
= 1 4589
spec 49 1 1052
refl 48
law 4592
subst 4590 48 0 4591 4593
subst 4588 0 48 4594 4383
mp 4586 4587 4595
= 3547 1
= 4411 1
+ 64 5
* 6 17
= 1 4600
spec 62 1 1052
spec 61 5 4602
refl 4582
law 4604
subst 4601 4582 4599 4603 4605
= 4411 42
refl 4409
law 4608
subst 4607 59 64 1052 4609
subst 4598 4599 4582 4606 4610
subst 4597 4409 4582 4611 4416
intro 4612
gen 4613
mp 4585 4596 4614
gen 4615
mp 67 4581 4616
intro 4617
* 6 142
+ 162 142
= 4619 4620
imp 61 4621
all 4622
* 142 0
+ 4372 0
= 4624 4625
ind 61
* 6 0
= 4628 1
+ 4378 0
= 1 4630
add0 4372
law 4632
refl 4625
law 4634
subst 4631 4625 4372 4633 4635
subst 408 4372 4625 4636 4386
mul0 142
law 4638
subst 4629 0 4625 4637 4639
mp 4626 4627 4640
* 117 6
= 4642 1
+ 58 6
* 117 5
+ 4645 117
= 4646 1
+ 60 6
+ 69 5
+ 4649 117
= 4650 1
+ 60 5
s 4652
+ 4649 17
s 4654
= 4655 1
+ 4409 1
s 4657
+ 4411 5
s 4659
= 4660 1
+ 4409 142
+ 4411 6
= 4663 4016
refl 4662
law 4665
subst 4664 4409 162 4419 4666
= 1 4663
addS 4409 1
law 4669
subst 4668 4662 4658 4670 4666
subst 4661 4662 4620 4667 4671
= 4655 142
+ 4649 1
+ 4424 5
= 4674 4675
+ 300 5
+ 4677 1
+ 4541 5
= 4678 4679
all 4680
spec 29 59 1052
spec 4681 1 4682
spec 4676 5 4683
refl 4653
law 4685
subst 4673 4652 4657 4684 4686
subst 4656 4658 4620 4672 4687
addS 60 5
law 4689
subst 4651 4653 4620 4688 4690
= 4646 4020
refl 4644
law 4693
subst 4692 58 60 1052 4694
subst 4647 4648 4620 4691 4695
mulS 6 1
law 4697
subst 4643 4644 4620 4696 4698
intro 4699
gen 4700
mp 4623 4641 4701
gen 4702
mp 63 4618 4703
intro 4704
* 51 142
= 4706 142
imp 56 4707
all 4708
* 51 0
= 4710 0
ind 56
mul0 51
law 4713
mp 4711 4712 4714
* 51 6
= 4716 1
+ 55 51
+ 200 51
= 4719 1
+ 55 0
s 4721
+ 200 0
s 4723
= 4724 1
s 55
= 201 142
refl 4726
law 4728
subst 4727 55 1 1052 4729
= 4724 142
add0 55
law 4732
refl 4722
law 4734
subst 4731 4721 55 4733 4735
subst 4725 4726 142 4730 4736
addS 55 0
law 4738
subst 4720 4722 142 4737 4739
mulS 51 1
law 4741
subst 4717 4718 142 4740 4742
intro 4743
gen 4744
mp 4709 4715 4745
mp 57 4705 4746
intro 4747
= 3651 1
+ 4372 1
+ 4378 5
= 4751 1
= 4751 13
refl 4750
law 4754
subst 4753 4372 0 4383 4755
subst 4752 2 1 4360 4756
mulS 1 0
law 4758
subst 4749 4750 1 4757 4759
gen 4760
mp 54 4748 4761
intro 4762
= 3361 0
imp 49 4764
all 4765
* 0 0
= 4767 0
ind 49
mul0 0
law 4770
mp 4768 4769 4771
= 3380 1
+ 48 0
+ 4589 0
= 4775 1
add0 48
law 4777
subst 4776 48 0 1052 4778
mulS 0 1
law 4780
subst 4773 4774 0 4779 4781
intro 4782
gen 4783
mp 4766 4772 4784
mp 50 4763 4785
intro 4786
= 103 25
imp 4788 3462
= 3424 8
imp 4790 3369
all 4791
spec 40 17 1052
spec 4792 5 4793
spec 4789 1 4794
= 4120 1
= 4133 1
spec 14 5 4079
subst 4797 13 8 4798 1052
subst 4796 42 8 4799 4176
mp 36 4795 4800
intro 4801
gen 4802
gen 4803
gen 4804
mp 47 4787 4805
intro 4806
+ 17 142
= 4808 3831
imp 4809 37
imp 38 4810
all 4811
= 3689 3527
imp 4813 94
ind 38
= 17 1
subst 4350 3527 1 4086 1052
subst 4816 3689 1 4817 4034
intro 4818
mp 4814 4815 4819
= 4128 9
inj 25 8
law 4822
+ 102 6
= 4824 1
subst 4825 3831 9 3853 1052
= 1 4824
addS 17 1
law 4828
refl 4808
law 4830
subst 4827 4808 4128 4829 4831
subst 4131 4808 9 4826 4832
mp 4821 4823 4833
mp 36 1052 4834
intro 4835
intro 4836
gen 4837
mp 4812 4820 4838
gen 4839
gen 4840
mp 41 4807 4841
intro 4842
+ 102 18
= 4844 1
+ 291 5
= 4846 1
+ 4301 1
+ 17 102
+ 4849 1
+ 17 103
= 4850 4851
spec 4287 17 4288
spec 4852 1 4853
= 4846 13
spec 4145 5 4146
refl 19
law 4857
subst 4855 18 4301 4856 4858
subst 4847 4848 31 4854 4859
= 1 4846
+ 291 1
+ 102 25
= 4862 4863
= 4261 3768
all 4865
spec 23 17 1052
spec 4866 5 4867
spec 4864 1 4868
subst 4861 19 20 4869 4858
subst 4845 19 31 4860 4870
gen 4871
gen 4872
gen 4873
mp 35 4843 4874
intro 4875
+ 17 13
+ 4120 17
= 1 4878
spec 4866 1 4867
spec 4286 5 4880
refl 26
law 4882
subst 4879 26 4877 4881 4883
= 4844 103
refl 20
law 4886
subst 4885 8 13 4044 4887
subst 4845 4877 26 4884 4888
subst 4847 20 26 4889 4869
gen 4890
gen 4891
gen 4892
mp 30 4876 4893
intro 4894
+ 18 142
+ 17 3831
= 4896 4897
imp 21 4898
all 4899
+ 8 0
+ 5 3527
= 4901 4902
ind 21
+ 18 0
= 4905 1
= 18 25
= 1 3689
refl 3527
law 4909
subst 4908 3527 1 4086 4910
refl 8
law 4912
subst 4907 1 3527 4911 4913
add0 8
law 4915
subst 4906 8 4902 4914 4916
mp 4903 4904 4917
+ 291 6
= 4919 1
s 19
s 4846
= 4922 1
s 20
s 4844
= 4925 1
+ 17 9
+ 102 3848
= 4928 103
refl 4927
law 4930
subst 4929 9 3831 3856 4931
= 1 4928
addS 17 8
law 4934
subst 4933 4927 4924 4935 4931
subst 4926 4927 4897 4932 4936
= 4922 142
refl 4921
law 4939
subst 4938 19 20 1052 4940
subst 4923 4924 4897 4937 4941
addS 18 1
law 4943
subst 4920 4921 4897 4942 4944
intro 4945
gen 4946
mp 4900 4918 4947
gen 4948
gen 4949
mp 24 4895 4950
intro 4951
+ 142 5
= 3831 4953
imp 14 4954
all 4955
= 3527 2
ind 14
+ 0 5
= 1 4959
refl 2
law 4961
subst 4960 2 1 4360 4962
subst 4348 1 2 4963 4086
mp 4957 4958 4964
s 13
+ 6 17
= 1 4967
spec 11 1 1052
spec 10 5 4969
refl 4953
law 4971
subst 4968 4953 4966 4970 4972
= 3848 142
refl 9
law 4975
subst 4974 8 13 1052 4976
subst 3849 4966 4953 4973 4977
subst 4028 9 4953 4978 3853
intro 4979
gen 4980
mp 4956 4965 4981
gen 4982
mp 16 4952 4983
intro 4984
+ 6 142
s 3831
= 4986 4987
imp 10 4988
all 4989
+ 142 0
= 4991 4083
ind 10
+ 6 0
= 4994 1
subst 3952 1 3527 4911 3974
add0 142
law 4997
subst 4995 142 4083 4996 4998
mp 4992 4993 4999
+ 117 6
= 5001 1
s 7
s 4029
= 5004 1
s 9
s 3848
= 5007 142
refl 5006
law 5009
subst 5008 9 3831 3856 5010
= 5004 142
refl 5003
law 5013
subst 5012 7 9 1052 5014
subst 5005 5006 4987 5011 5015
addS 6 1
law 5017
subst 5002 5003 4987 5016 5018
intro 5019
gen 5020
mp 4990 5000 5021
gen 5022
mp 12 4985 5023
intro 5024
+ 0 142
= 5026 142
imp 3 5027
all 5028
= 192 0
ind 3
add0 0
law 5032
mp 5030 5031 5033
+ 0 6
= 5035 1
s 2
s 4959
= 5038 142
refl 5037
law 5040
subst 5039 2 1 1052 5041
addS 0 1
law 5043
subst 5036 5037 142 5042 5044
intro 5045
gen 5046
mp 5029 5034 5047
mp 4 5025 5048"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n7) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n11) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n6) + n12) = n7)) → (∃ n12 : Nat, (((Nat.succ n10) + n12) = n11))))))))))))))))))))))))) :=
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
