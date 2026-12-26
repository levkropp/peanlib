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
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
= 10 3
+ 32 3
* 81 81
+ 82 32
+ 3 3
* 84 84
+ 85 3
+ 83 86
* 87 87
+ 88 83
s 89
+ 90 37
* 32 54
s 92
= 91 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 89
= 51 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
+ 6 9
* 107 107
+ 108 6
+ 10 50
* 110 110
+ 111 10
+ 109 112
* 113 113
+ 114 109
s 115
+ 116 37
s 1
* 118 54
s 119
= 117 120
imp 121 40
all 122
imp 123 40
* 37 120
+ 125 115
= 51 126
imp 127 40
all 128
imp 129 40
imp 130 40
imp 124 131
imp 132 40
s 50
+ 134 37
v n11
= 135 136
imp 137 40
all 138
imp 139 40
s 51
+ 141 37
* 134 10
s 143
= 142 144
imp 145 40
all 146
imp 147 40
* 37 144
+ 149 51
= 9 150
imp 151 40
all 152
imp 153 40
imp 154 40
imp 148 155
imp 156 40
s 54
+ 158 37
s 134
* 160 10
s 161
= 159 162
imp 163 40
all 164
imp 165 40
* 37 162
+ 167 54
= 9 168
imp 169 40
all 170
imp 171 40
imp 172 40
imp 166 173
imp 174 40
+ 5 6
* 176 176
+ 177 5
+ 9 10
* 179 179
+ 180 9
+ 178 181
* 182 182
+ 183 178
= 0 184
+ 50 51
* 186 186
+ 187 50
+ 54 37
* 189 189
+ 190 54
+ 188 191
* 192 192
+ 193 188
= 1 194
v n30
* 5 196
v n29
* 6 198
+ 197 199
v n32
v n28
* 9 202
v n27
* 10 204
+ 203 205
* 201 206
v n31
* 10 202
* 9 204
+ 209 210
* 208 211
+ 207 212
+ 200 213
+ 214 51
* 6 196
* 5 198
+ 216 217
* 208 206
* 201 211
+ 219 220
+ 218 221
+ 222 50
= 215 223
* 5 202
* 6 204
+ 225 226
* 9 196
* 10 198
+ 228 229
+ 227 230
+ 231 37
* 6 202
* 5 204
+ 233 234
* 10 196
* 9 198
+ 236 237
+ 235 238
+ 239 54
= 232 240
imp 241 40
imp 56 242
imp 243 40
imp 244 40
imp 224 245
imp 246 40
imp 247 40
imp 53 248
imp 249 40
imp 250 40
imp 195 251
imp 252 40
imp 253 40
imp 185 254
imp 255 40
imp 256 40
all 257
imp 258 40
imp 259 40
all 260
imp 261 40
imp 262 40
all 263
imp 264 40
imp 265 40
all 266
imp 267 40
imp 268 40
all 269
imp 270 40
imp 271 40
all 272
imp 273 40
imp 274 40
all 275
imp 276 40
imp 277 40
all 278
imp 279 40
imp 175 280
imp 157 281
imp 140 282
all 283
all 284
all 285
imp 286 40
imp 133 287
imp 288 40
imp 289 40
imp 106 290
imp 291 40
imp 292 40
all 293
imp 294 40
imp 295 40
all 296
imp 297 40
imp 80 298
= 9 3
+ 32 37
= 301 9
imp 302 40
all 303
imp 304 40
s 136
* 306 54
s 307
= 117 308
imp 309 40
all 310
imp 311 40
* 37 308
+ 313 115
= 51 314
imp 315 40
all 316
imp 317 40
imp 318 40
imp 312 319
imp 320 40
v n14
= 135 322
imp 323 40
all 324
imp 325 40
v n34
* 5 327
v n33
* 6 329
+ 328 330
v n36
* 9 201
* 10 208
+ 333 334
* 332 335
v n35
* 10 201
* 9 208
+ 338 339
* 337 340
+ 336 341
+ 331 342
+ 343 51
* 6 327
* 5 329
+ 345 346
* 337 335
* 332 340
+ 348 349
+ 347 350
+ 351 50
= 344 352
* 5 201
* 6 208
+ 354 355
* 9 327
* 10 329
+ 357 358
+ 356 359
+ 360 37
* 6 201
* 5 208
+ 362 363
* 10 327
* 9 329
+ 365 366
+ 364 367
+ 368 54
= 361 369
imp 370 40
imp 56 371
imp 372 40
imp 373 40
imp 353 374
imp 375 40
imp 376 40
imp 53 377
imp 378 40
imp 379 40
imp 195 380
imp 381 40
imp 382 40
imp 185 383
imp 384 40
imp 385 40
all 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 391 40
all 392
imp 393 40
imp 394 40
all 395
imp 396 40
imp 397 40
all 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
imp 406 40
all 407
imp 408 40
imp 175 409
imp 157 410
imp 326 411
all 412
all 413
all 414
imp 415 40
imp 321 416
imp 417 40
imp 418 40
imp 106 419
imp 420 40
imp 421 40
all 422
imp 423 40
imp 424 40
all 425
imp 426 40
= 5 50
= 6 51
= 9 37
= 10 54
imp 431 40
imp 430 432
imp 433 40
imp 434 40
imp 429 435
imp 436 40
imp 437 40
imp 428 438
imp 439 40
imp 427 440
all 441
all 442
all 443
all 444
imp 305 445
imp 300 446
imp 447 40
imp 299 448
imp 449 40
= 0 50
= 1 51
= 5 54
= 6 37
imp 454 40
imp 453 455
imp 456 40
imp 457 40
imp 452 458
imp 459 40
imp 460 40
imp 451 461
imp 462 40
imp 463 40
= 0 51
= 1 50
= 5 37
= 6 54
imp 468 40
imp 467 469
imp 470 40
imp 471 40
imp 466 472
imp 473 40
imp 474 40
imp 465 475
imp 476 40
imp 464 477
imp 478 40
imp 450 479
imp 480 40
imp 481 40
imp 12 482
imp 483 40
imp 484 40
all 485
imp 486 40
imp 487 40
all 488
imp 489 40
imp 490 40
all 491
imp 492 40
imp 493 40
all 494
imp 495 40
imp 496 40
all 497
imp 498 40
imp 499 40
all 500
imp 501 40
imp 79 502
imp 56 503
imp 53 504
all 505
all 506
all 507
all 508
* 1 63
* 0 67
+ 510 511
+ 59 512
+ 513 3
* 0 63
* 1 67
+ 515 516
+ 73 517
+ 518 32
= 514 519
+ 32 50
s 521
+ 522 37
= 523 10
imp 524 40
all 525
imp 526 40
+ 1 5
+ 528 37
= 529 110
imp 530 40
all 531
imp 532 40
imp 527 533
imp 520 534
imp 56 535
imp 53 536
imp 509 537
imp 49 538
imp 43 539
imp 34 540
imp 12 541
imp 8 542
imp 4 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
* 10 63
* 9 67
+ 555 556
+ 59 557
+ 558 3
* 9 63
* 10 67
+ 560 561
+ 73 562
+ 563 32
= 559 564
= 159 51
imp 566 40
all 567
imp 568 40
v n26
* 5 570
v n25
* 6 572
+ 571 573
v n24
* 9 575
v n23
* 10 577
+ 576 578
* 202 579
* 10 575
* 9 577
+ 581 582
* 204 583
+ 580 584
+ 574 585
+ 586 51
* 6 570
* 5 572
+ 588 589
* 204 579
* 202 583
+ 591 592
+ 590 593
+ 594 50
= 587 595
* 5 575
* 6 577
+ 597 598
* 9 570
* 10 572
+ 600 601
+ 599 602
+ 603 37
* 6 575
* 5 577
+ 605 606
* 10 570
* 9 572
+ 608 609
+ 607 610
+ 611 54
= 604 612
imp 613 40
imp 56 614
imp 615 40
imp 616 40
imp 596 617
imp 618 40
imp 619 40
imp 53 620
imp 621 40
imp 622 40
imp 195 623
imp 624 40
imp 625 40
imp 185 626
imp 627 40
imp 628 40
all 629
imp 630 40
imp 631 40
all 632
imp 633 40
imp 634 40
all 635
imp 636 40
imp 637 40
all 638
imp 639 40
imp 640 40
all 641
imp 642 40
imp 643 40
all 644
imp 645 40
imp 646 40
all 647
imp 648 40
imp 649 40
all 650
imp 651 40
imp 175 652
imp 157 653
imp 140 654
all 655
all 656
all 657
imp 658 40
imp 133 659
imp 660 40
imp 661 40
imp 106 662
imp 663 40
imp 664 40
all 665
imp 666 40
imp 667 40
all 668
imp 669 40
imp 80 670
imp 326 282
all 672
all 673
all 674
imp 675 40
imp 321 676
imp 677 40
imp 678 40
imp 106 679
imp 680 40
imp 681 40
all 682
imp 683 40
imp 684 40
all 685
imp 686 40
imp 687 440
all 688
all 689
all 690
all 691
imp 305 692
imp 300 693
imp 694 40
imp 671 695
imp 696 40
imp 697 479
imp 698 40
imp 699 40
imp 12 700
imp 701 40
imp 702 40
all 703
imp 704 40
imp 705 40
all 706
imp 707 40
imp 708 40
all 709
imp 710 40
imp 711 40
all 712
imp 713 40
imp 714 40
all 715
imp 716 40
imp 717 40
all 718
imp 719 40
imp 520 720
imp 56 721
imp 53 722
all 723
all 724
all 725
all 726
imp 727 40
imp 569 728
imp 729 40
imp 730 40
imp 527 731
imp 732 40
all 537
all 734
all 735
all 736
imp 737 40
imp 569 738
imp 739 40
imp 740 40
imp 527 741
imp 742 40
imp 733 743
imp 565 744
imp 56 745
imp 53 746
imp 12 747
all 748
all 749
all 750
all 751
all 752
all 753
imp 554 754"
noncomputable def certificate : Peanis.Proof :=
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
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
= 10 3
+ 32 3
* 81 81
+ 82 32
+ 3 3
* 84 84
+ 85 3
+ 83 86
* 87 87
+ 88 83
s 89
+ 90 37
* 32 54
s 92
= 91 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 89
= 51 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
+ 6 9
* 107 107
+ 108 6
+ 10 50
* 110 110
+ 111 10
+ 109 112
* 113 113
+ 114 109
s 115
+ 116 37
s 1
* 118 54
s 119
= 117 120
imp 121 40
all 122
imp 123 40
* 37 120
+ 125 115
= 51 126
imp 127 40
all 128
imp 129 40
imp 130 40
imp 124 131
imp 132 40
s 50
+ 134 37
v n11
= 135 136
imp 137 40
all 138
imp 139 40
s 51
+ 141 37
* 134 10
s 143
= 142 144
imp 145 40
all 146
imp 147 40
* 37 144
+ 149 51
= 9 150
imp 151 40
all 152
imp 153 40
imp 154 40
imp 148 155
imp 156 40
s 54
+ 158 37
s 134
* 160 10
s 161
= 159 162
imp 163 40
all 164
imp 165 40
* 37 162
+ 167 54
= 9 168
imp 169 40
all 170
imp 171 40
imp 172 40
imp 166 173
imp 174 40
+ 5 6
* 176 176
+ 177 5
+ 9 10
* 179 179
+ 180 9
+ 178 181
* 182 182
+ 183 178
= 0 184
+ 50 51
* 186 186
+ 187 50
+ 54 37
* 189 189
+ 190 54
+ 188 191
* 192 192
+ 193 188
= 1 194
v n30
* 5 196
v n29
* 6 198
+ 197 199
v n32
v n28
* 9 202
v n27
* 10 204
+ 203 205
* 201 206
v n31
* 10 202
* 9 204
+ 209 210
* 208 211
+ 207 212
+ 200 213
+ 214 51
* 6 196
* 5 198
+ 216 217
* 208 206
* 201 211
+ 219 220
+ 218 221
+ 222 50
= 215 223
* 5 202
* 6 204
+ 225 226
* 9 196
* 10 198
+ 228 229
+ 227 230
+ 231 37
* 6 202
* 5 204
+ 233 234
* 10 196
* 9 198
+ 236 237
+ 235 238
+ 239 54
= 232 240
imp 241 40
imp 56 242
imp 243 40
imp 244 40
imp 224 245
imp 246 40
imp 247 40
imp 53 248
imp 249 40
imp 250 40
imp 195 251
imp 252 40
imp 253 40
imp 185 254
imp 255 40
imp 256 40
all 257
imp 258 40
imp 259 40
all 260
imp 261 40
imp 262 40
all 263
imp 264 40
imp 265 40
all 266
imp 267 40
imp 268 40
all 269
imp 270 40
imp 271 40
all 272
imp 273 40
imp 274 40
all 275
imp 276 40
imp 277 40
all 278
imp 279 40
imp 175 280
imp 157 281
imp 140 282
all 283
all 284
all 285
imp 286 40
imp 133 287
imp 288 40
imp 289 40
imp 106 290
imp 291 40
imp 292 40
all 293
imp 294 40
imp 295 40
all 296
imp 297 40
imp 80 298
= 9 3
+ 32 37
= 301 9
imp 302 40
all 303
imp 304 40
s 136
* 306 54
s 307
= 117 308
imp 309 40
all 310
imp 311 40
* 37 308
+ 313 115
= 51 314
imp 315 40
all 316
imp 317 40
imp 318 40
imp 312 319
imp 320 40
v n14
= 135 322
imp 323 40
all 324
imp 325 40
v n34
* 5 327
v n33
* 6 329
+ 328 330
v n36
* 9 201
* 10 208
+ 333 334
* 332 335
v n35
* 10 201
* 9 208
+ 338 339
* 337 340
+ 336 341
+ 331 342
+ 343 51
* 6 327
* 5 329
+ 345 346
* 337 335
* 332 340
+ 348 349
+ 347 350
+ 351 50
= 344 352
* 5 201
* 6 208
+ 354 355
* 9 327
* 10 329
+ 357 358
+ 356 359
+ 360 37
* 6 201
* 5 208
+ 362 363
* 10 327
* 9 329
+ 365 366
+ 364 367
+ 368 54
= 361 369
imp 370 40
imp 56 371
imp 372 40
imp 373 40
imp 353 374
imp 375 40
imp 376 40
imp 53 377
imp 378 40
imp 379 40
imp 195 380
imp 381 40
imp 382 40
imp 185 383
imp 384 40
imp 385 40
all 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 391 40
all 392
imp 393 40
imp 394 40
all 395
imp 396 40
imp 397 40
all 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
imp 406 40
all 407
imp 408 40
imp 175 409
imp 157 410
imp 326 411
all 412
all 413
all 414
imp 415 40
imp 321 416
imp 417 40
imp 418 40
imp 106 419
imp 420 40
imp 421 40
all 422
imp 423 40
imp 424 40
all 425
imp 426 40
= 5 50
= 6 51
= 9 37
= 10 54
imp 431 40
imp 430 432
imp 433 40
imp 434 40
imp 429 435
imp 436 40
imp 437 40
imp 428 438
imp 439 40
imp 427 440
all 441
all 442
all 443
all 444
imp 305 445
imp 300 446
imp 447 40
imp 299 448
imp 449 40
= 0 50
= 1 51
= 5 54
= 6 37
imp 454 40
imp 453 455
imp 456 40
imp 457 40
imp 452 458
imp 459 40
imp 460 40
imp 451 461
imp 462 40
imp 463 40
= 0 51
= 1 50
= 5 37
= 6 54
imp 468 40
imp 467 469
imp 470 40
imp 471 40
imp 466 472
imp 473 40
imp 474 40
imp 465 475
imp 476 40
imp 464 477
imp 478 40
imp 450 479
imp 480 40
imp 481 40
imp 12 482
imp 483 40
imp 484 40
all 485
imp 486 40
imp 487 40
all 488
imp 489 40
imp 490 40
all 491
imp 492 40
imp 493 40
all 494
imp 495 40
imp 496 40
all 497
imp 498 40
imp 499 40
all 500
imp 501 40
imp 79 502
imp 56 503
imp 53 504
all 505
all 506
all 507
all 508
* 1 63
* 0 67
+ 510 511
+ 59 512
+ 513 3
* 0 63
* 1 67
+ 515 516
+ 73 517
+ 518 32
= 514 519
+ 32 50
s 521
+ 522 37
= 523 10
imp 524 40
all 525
imp 526 40
+ 1 5
+ 528 37
= 529 110
imp 530 40
all 531
imp 532 40
imp 527 533
imp 520 534
imp 56 535
imp 53 536
imp 509 537
imp 49 538
imp 43 539
imp 34 540
imp 12 541
imp 8 542
imp 4 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
imp 554 554
= 159 51
imp 556 40
all 557
imp 558 40
v n26
* 5 560
v n25
* 6 562
+ 561 563
v n24
* 9 565
v n23
* 10 567
+ 566 568
* 202 569
* 10 565
* 9 567
+ 571 572
* 204 573
+ 570 574
+ 564 575
+ 576 51
* 6 560
* 5 562
+ 578 579
* 204 569
* 202 573
+ 581 582
+ 580 583
+ 584 50
= 577 585
* 5 565
* 6 567
+ 587 588
* 9 560
* 10 562
+ 590 591
+ 589 592
+ 593 37
* 6 565
* 5 567
+ 595 596
* 10 560
* 9 562
+ 598 599
+ 597 600
+ 601 54
= 594 602
imp 603 40
imp 56 604
imp 605 40
imp 606 40
imp 586 607
imp 608 40
imp 609 40
imp 53 610
imp 611 40
imp 612 40
imp 195 613
imp 614 40
imp 615 40
imp 185 616
imp 617 40
imp 618 40
all 619
imp 620 40
imp 621 40
all 622
imp 623 40
imp 624 40
all 625
imp 626 40
imp 627 40
all 628
imp 629 40
imp 630 40
all 631
imp 632 40
imp 633 40
all 634
imp 635 40
imp 636 40
all 637
imp 638 40
imp 639 40
all 640
imp 641 40
imp 175 642
imp 157 643
imp 140 644
all 645
all 646
all 647
imp 648 40
imp 133 649
imp 650 40
imp 651 40
imp 106 652
imp 653 40
imp 654 40
all 655
imp 656 40
imp 657 40
all 658
imp 659 40
imp 80 660
imp 326 282
all 662
all 663
all 664
imp 665 40
imp 321 666
imp 667 40
imp 668 40
imp 106 669
imp 670 40
imp 671 40
all 672
imp 673 40
imp 674 40
all 675
imp 676 40
imp 677 440
all 678
all 679
all 680
all 681
imp 305 682
imp 300 683
imp 684 40
imp 661 685
imp 686 40
imp 687 479
imp 688 40
imp 689 40
imp 12 690
imp 691 40
imp 692 40
all 693
imp 694 40
imp 695 40
all 696
imp 697 40
imp 698 40
all 699
imp 700 40
imp 701 40
all 702
imp 703 40
imp 704 40
all 705
imp 706 40
imp 707 40
all 708
imp 709 40
imp 520 710
imp 56 711
imp 53 712
all 713
all 714
all 715
all 716
imp 717 40
imp 559 718
imp 719 40
imp 720 40
imp 527 721
imp 722 40
all 537
all 724
all 725
all 726
imp 727 40
imp 559 728
imp 729 40
hyp
mp 527 731 731
mp 559 731 731
v n10
* 734 0
= 735 3
* 1 5
= 737 3
* 6 9
= 739 3
* 1 1
+ 741 13
+ 14 16
* 0 743
* 9 6
+ 745 739
* 734 746
+ 744 747
+ 742 748
+ 749 3
* 5 1
+ 751 737
* 734 743
* 0 746
+ 753 754
+ 752 755
+ 756 32
= 750 757
+ 32 1
s 759
+ 760 37
= 761 0
imp 762 40
all 763
imp 764 40
s 6
+ 766 37
= 767 5
imp 768 40
all 769
imp 770 40
* 322 67
+ 74 772
+ 59 773
+ 774 3
* 322 63
+ 776 68
+ 73 777
+ 778 32
= 775 779
+ 363 216
+ 237 209
* 329 782
+ 229 203
* 201 784
+ 783 785
+ 781 786
+ 787 51
+ 355 197
* 201 782
* 329 784
+ 790 791
+ 789 792
+ 793 50
= 788 794
+ 217 233
+ 339 236
+ 796 797
+ 798 37
+ 199 225
+ 334 228
+ 800 801
+ 802 54
= 799 803
imp 804 40
imp 56 805
imp 806 40
imp 807 40
imp 795 808
imp 809 40
imp 810 40
imp 53 811
imp 812 40
imp 813 40
imp 195 814
imp 815 40
imp 816 40
imp 185 817
imp 818 40
imp 819 40
all 820
imp 821 40
imp 822 40
all 823
imp 824 40
imp 825 40
all 826
imp 827 40
imp 828 40
all 829
imp 830 40
imp 831 40
all 832
imp 833 40
imp 834 40
all 835
imp 836 40
imp 837 40
all 838
imp 839 40
imp 840 40
all 841
imp 842 40
imp 175 843
imp 157 844
imp 140 845
all 846
all 847
all 848
imp 849 40
imp 133 850
imp 851 40
imp 852 40
imp 106 853
imp 854 40
imp 855 40
all 856
imp 857 40
imp 858 40
all 859
imp 860 40
imp 80 861
* 5 337
+ 863 345
v n37
+ 366 338
* 865 866
+ 358 333
* 332 868
+ 867 869
+ 864 870
+ 871 51
* 6 337
+ 873 328
* 332 866
* 865 868
+ 875 876
+ 874 877
+ 878 50
= 872 879
+ 346 362
* 9 337
+ 882 365
+ 881 883
+ 884 37
+ 330 354
* 10 337
+ 887 357
+ 886 888
+ 889 54
= 885 890
imp 891 40
imp 56 892
imp 893 40
imp 894 40
imp 880 895
imp 896 40
imp 897 40
imp 53 898
imp 899 40
imp 900 40
imp 195 901
imp 902 40
imp 903 40
imp 185 904
imp 905 40
imp 906 40
all 907
imp 908 40
imp 909 40
all 910
imp 911 40
imp 912 40
all 913
imp 914 40
imp 915 40
all 916
imp 917 40
imp 918 40
all 919
imp 920 40
imp 921 40
all 922
imp 923 40
imp 924 40
all 925
imp 926 40
imp 927 40
all 928
imp 929 40
imp 175 930
imp 157 931
imp 326 932
all 933
all 934
all 935
imp 936 40
imp 321 937
imp 938 40
imp 939 40
imp 106 940
imp 941 40
imp 942 40
all 943
imp 944 40
imp 945 40
all 946
imp 947 40
imp 948 440
all 949
all 950
all 951
all 952
imp 305 953
imp 300 954
imp 955 40
imp 862 956
imp 957 40
imp 958 479
imp 959 40
imp 960 40
imp 12 961
imp 962 40
imp 963 40
all 964
imp 965 40
imp 966 40
all 967
imp 968 40
imp 969 40
all 970
imp 971 40
imp 972 40
all 973
imp 974 40
imp 975 40
all 976
imp 977 40
imp 978 40
all 979
imp 980 40
imp 780 981
imp 56 982
imp 53 983
all 984
all 985
all 986
all 987
* 10 50
= 989 3
* 51 37
= 991 3
+ 17 57
+ 58 62
* 0 994
* 37 51
+ 996 991
* 734 997
+ 995 998
+ 993 999
+ 1000 3
* 50 10
+ 1002 989
* 734 994
* 0 997
+ 1004 1005
+ 1003 1006
+ 1007 32
= 1001 1008
+ 32 10
s 1010
+ 1011 37
= 1012 9
imp 1013 40
all 1014
imp 1015 40
+ 0 1
+ 1017 37
= 1018 179
imp 1019 40
all 1020
imp 1021 40
imp 1016 1022
imp 1009 1023
imp 992 1024
imp 990 1025
imp 988 1026
imp 771 1027
imp 765 1028
imp 758 1029
imp 740 1030
imp 738 1031
imp 736 1032
* 136 734
= 1034 3
* 0 0
+ 1036 741
* 734 15
* 136 27
+ 1038 1039
+ 1037 1040
+ 1041 3
* 1 0
+ 1043 2
* 136 15
* 734 27
+ 1045 1046
+ 1044 1047
+ 1048 32
= 1042 1049
+ 32 0
s 1051
+ 1052 37
= 1053 734
imp 1054 40
all 1055
imp 1056 40
s 5
+ 1058 37
= 1059 1
imp 1060 40
all 1061
imp 1062 40
v n15
* 1064 67
+ 776 1065
+ 59 1066
+ 1067 3
* 1064 63
+ 1069 772
+ 73 1070
+ 1071 32
= 1068 1072
* 327 230
* 329 238
+ 1074 1075
+ 356 1076
+ 1077 51
* 329 230
* 327 238
+ 1079 1080
+ 364 1081
+ 1082 50
= 1078 1083
+ 200 335
+ 1085 37
+ 218 340
+ 1087 54
= 1086 1088
imp 1089 40
imp 56 1090
imp 1091 40
imp 1092 40
imp 1084 1093
imp 1094 40
imp 1095 40
imp 53 1096
imp 1097 40
imp 1098 40
imp 195 1099
imp 1100 40
imp 1101 40
imp 185 1102
imp 1103 40
imp 1104 40
all 1105
imp 1106 40
imp 1107 40
all 1108
imp 1109 40
imp 1110 40
all 1111
imp 1112 40
imp 1113 40
all 1114
imp 1115 40
imp 1116 40
all 1117
imp 1118 40
imp 1119 40
all 1120
imp 1121 40
imp 1122 40
all 1123
imp 1124 40
imp 1125 40
all 1126
imp 1127 40
imp 175 1128
imp 157 1129
imp 140 1130
all 1131
all 1132
all 1133
imp 1134 40
imp 133 1135
imp 1136 40
imp 1137 40
imp 106 1138
imp 1139 40
imp 1140 40
all 1141
imp 1142 40
imp 1143 40
all 1144
imp 1145 40
imp 80 1146
* 5 332
+ 1148 873
v n38
* 1150 359
* 865 367
+ 1151 1152
+ 1149 1153
+ 1154 51
* 6 332
+ 1156 863
* 865 359
* 1150 367
+ 1158 1159
+ 1157 1160
+ 1161 50
= 1155 1162
* 9 332
+ 1164 887
+ 331 1165
+ 1166 37
* 10 332
+ 1168 882
+ 347 1169
+ 1170 54
= 1167 1171
imp 1172 40
imp 56 1173
imp 1174 40
imp 1175 40
imp 1163 1176
imp 1177 40
imp 1178 40
imp 53 1179
imp 1180 40
imp 1181 40
imp 195 1182
imp 1183 40
imp 1184 40
imp 185 1185
imp 1186 40
imp 1187 40
all 1188
imp 1189 40
imp 1190 40
all 1191
imp 1192 40
imp 1193 40
all 1194
imp 1195 40
imp 1196 40
all 1197
imp 1198 40
imp 1199 40
all 1200
imp 1201 40
imp 1202 40
all 1203
imp 1204 40
imp 1205 40
all 1206
imp 1207 40
imp 1208 40
all 1209
imp 1210 40
imp 175 1211
imp 157 1212
imp 326 1213
all 1214
all 1215
all 1216
imp 1217 40
imp 321 1218
imp 1219 40
imp 1220 40
imp 106 1221
imp 1222 40
imp 1223 40
all 1224
imp 1225 40
imp 1226 40
all 1227
imp 1228 40
imp 1229 440
all 1230
all 1231
all 1232
all 1233
imp 305 1234
imp 300 1235
imp 1236 40
imp 1147 1237
imp 1238 40
imp 1239 479
imp 1240 40
imp 1241 40
imp 12 1242
imp 1243 40
imp 1244 40
all 1245
imp 1246 40
imp 1247 40
all 1248
imp 1249 40
imp 1250 40
all 1251
imp 1252 40
imp 1253 40
all 1254
imp 1255 40
imp 1256 40
all 1257
imp 1258 40
imp 1259 40
all 1260
imp 1261 40
imp 1073 1262
imp 56 1263
imp 53 1264
all 1265
all 1266
all 1267
all 1268
* 734 63
* 136 67
+ 1270 1271
+ 18 1272
+ 1273 3
* 136 63
* 734 67
+ 1275 1276
+ 21 1277
+ 1278 32
= 1274 1279
+ 32 9
s 1281
+ 1282 37
= 1283 6
imp 1284 40
all 1285
imp 1286 40
+ 734 0
+ 1288 37
= 1289 107
imp 1290 40
all 1291
imp 1292 40
imp 1287 1293
imp 1280 1294
imp 56 1295
imp 12 1296
imp 1269 1297
imp 1063 1298
imp 1057 1299
imp 1050 1300
imp 8 1301
imp 4 1302
imp 1035 1303
all 1304
* 60 136
= 1306 3
* 734 734
+ 1308 1036
* 136 742
* 60 752
+ 1310 1311
+ 1309 1312
+ 1313 3
* 0 734
+ 1315 735
* 60 742
* 136 752
+ 1317 1318
+ 1316 1319
+ 1320 32
= 1314 1321
+ 32 734
s 1323
+ 1324 37
= 1325 136
imp 1326 40
all 1327
imp 1328 40
+ 118 37
= 1330 0
imp 1331 40
all 1332
imp 1333 40
v n16
* 1335 67
+ 1069 1336
+ 59 1337
+ 1338 3
* 1335 63
+ 1340 1065
+ 73 1341
+ 1342 32
= 1339 1343
* 337 797
* 327 801
+ 1345 1346
+ 881 1347
+ 1348 51
* 327 797
* 337 801
+ 1350 1351
+ 886 1352
+ 1353 50
= 1349 1354
+ 781 866
+ 1356 37
+ 789 868
+ 1358 54
= 1357 1359
imp 1360 40
imp 56 1361
imp 1362 40
imp 1363 40
imp 1355 1364
imp 1365 40
imp 1366 40
imp 53 1367
imp 1368 40
imp 1369 40
imp 195 1370
imp 1371 40
imp 1372 40
imp 185 1373
imp 1374 40
imp 1375 40
all 1376
imp 1377 40
imp 1378 40
all 1379
imp 1380 40
imp 1381 40
all 1382
imp 1383 40
imp 1384 40
all 1385
imp 1386 40
imp 1387 40
all 1388
imp 1389 40
imp 1390 40
all 1391
imp 1392 40
imp 1393 40
all 1394
imp 1395 40
imp 1396 40
all 1397
imp 1398 40
imp 175 1399
imp 157 1400
imp 140 1401
all 1402
all 1403
all 1404
imp 1405 40
imp 133 1406
imp 1407 40
imp 1408 40
imp 106 1409
imp 1410 40
imp 1411 40
all 1412
imp 1413 40
imp 1414 40
all 1415
imp 1416 40
imp 80 1417
* 5 865
+ 1419 1156
v n39
* 1421 883
* 1150 888
+ 1422 1423
+ 1420 1424
+ 1425 51
* 6 865
+ 1427 1148
* 1150 883
* 1421 888
+ 1429 1430
+ 1428 1431
+ 1432 50
= 1426 1433
* 9 865
+ 1435 1168
+ 864 1436
+ 1437 37
* 10 865
+ 1439 1164
+ 874 1440
+ 1441 54
= 1438 1442
imp 1443 40
imp 56 1444
imp 1445 40
imp 1446 40
imp 1434 1447
imp 1448 40
imp 1449 40
imp 53 1450
imp 1451 40
imp 1452 40
imp 195 1453
imp 1454 40
imp 1455 40
imp 185 1456
imp 1457 40
imp 1458 40
all 1459
imp 1460 40
imp 1461 40
all 1462
imp 1463 40
imp 1464 40
all 1465
imp 1466 40
imp 1467 40
all 1468
imp 1469 40
imp 1470 40
all 1471
imp 1472 40
imp 1473 40
all 1474
imp 1475 40
imp 1476 40
all 1477
imp 1478 40
imp 1479 40
all 1480
imp 1481 40
imp 175 1482
imp 157 1483
imp 326 1484
all 1485
all 1486
all 1487
imp 1488 40
imp 321 1489
imp 1490 40
imp 1491 40
imp 106 1492
imp 1493 40
imp 1494 40
all 1495
imp 1496 40
imp 1497 40
all 1498
imp 1499 40
imp 1500 440
all 1501
all 1502
all 1503
all 1504
imp 305 1505
imp 300 1506
imp 1507 40
imp 1418 1508
imp 1509 40
imp 1510 479
imp 1511 40
imp 1512 40
imp 12 1513
imp 1514 40
imp 1515 40
all 1516
imp 1517 40
imp 1518 40
all 1519
imp 1520 40
imp 1521 40
all 1522
imp 1523 40
imp 1524 40
all 1525
imp 1526 40
imp 1527 40
all 1528
imp 1529 40
imp 1530 40
all 1531
imp 1532 40
imp 1344 1533
imp 56 1534
imp 53 1535
all 1536
all 1537
all 1538
all 1539
* 6 51
= 1541 3
+ 14 58
+ 1275 75
+ 1543 1544
+ 1545 3
* 51 6
+ 1547 1541
+ 64 1271
+ 1548 1549
+ 1550 32
= 1546 1551
= 523 5
imp 1553 40
all 1554
imp 1555 40
+ 136 734
+ 1557 37
+ 5 50
= 1558 1559
imp 1560 40
all 1561
imp 1562 40
imp 1556 1563
imp 1552 1564
imp 56 1565
imp 1542 1566
imp 1540 1567
imp 1334 1568
imp 1329 1569
imp 1322 1570
imp 738 1571
imp 736 1572
imp 1307 1573
all 1574
all 1575
* 65 60
= 1577 3
* 136 136
+ 1579 1308
* 60 1037
* 65 1044
+ 1581 1582
+ 1580 1583
+ 1584 3
* 734 136
+ 1586 1034
* 65 1037
* 60 1044
+ 1588 1589
+ 1587 1590
+ 1591 32
= 1585 1592
+ 32 136
s 1594
+ 1595 37
= 1596 60
imp 1597 40
all 1598
imp 1599 40
s 0
+ 1601 37
= 1602 734
imp 1603 40
all 1604
imp 1605 40
v n17
* 1607 67
+ 1340 1608
+ 59 1609
+ 1610 3
* 1607 63
+ 1612 1336
+ 73 1613
+ 1614 32
= 1611 1615
imp 140 411
all 1617
all 1618
all 1619
imp 1620 40
imp 133 1621
imp 1622 40
imp 1623 40
imp 106 1624
imp 1625 40
imp 1626 40
all 1627
imp 1628 40
imp 1629 40
all 1630
imp 1631 40
imp 80 1632
* 5 1150
+ 1634 1427
v n40
* 1636 1165
* 1421 1169
+ 1637 1638
+ 1635 1639
+ 1640 51
* 6 1150
+ 1642 1419
* 1421 1165
* 1636 1169
+ 1644 1645
+ 1643 1646
+ 1647 50
= 1641 1648
* 9 1150
+ 1650 1439
+ 1149 1651
+ 1652 37
* 10 1150
+ 1654 1435
+ 1157 1655
+ 1656 54
= 1653 1657
imp 1658 40
imp 56 1659
imp 1660 40
imp 1661 40
imp 1649 1662
imp 1663 40
imp 1664 40
imp 53 1665
imp 1666 40
imp 1667 40
imp 195 1668
imp 1669 40
imp 1670 40
imp 185 1671
imp 1672 40
imp 1673 40
all 1674
imp 1675 40
imp 1676 40
all 1677
imp 1678 40
imp 1679 40
all 1680
imp 1681 40
imp 1682 40
all 1683
imp 1684 40
imp 1685 40
all 1686
imp 1687 40
imp 1688 40
all 1689
imp 1690 40
imp 1691 40
all 1692
imp 1693 40
imp 1694 40
all 1695
imp 1696 40
imp 175 1697
imp 157 1698
imp 326 1699
all 1700
all 1701
all 1702
imp 1703 40
imp 321 1704
imp 1705 40
imp 1706 40
imp 106 1707
imp 1708 40
imp 1709 40
all 1710
imp 1711 40
imp 1712 40
all 1713
imp 1714 40
imp 1715 440
all 1716
all 1717
all 1718
all 1719
imp 305 1720
imp 300 1721
imp 1722 40
imp 1633 1723
imp 1724 40
imp 1725 479
imp 1726 40
imp 1727 40
imp 12 1728
imp 1729 40
imp 1730 40
all 1731
imp 1732 40
imp 1733 40
all 1734
imp 1735 40
imp 1736 40
all 1737
imp 1738 40
imp 1739 40
all 1740
imp 1741 40
imp 1742 40
all 1743
imp 1744 40
imp 1745 40
all 1746
imp 1747 40
imp 1616 1748
imp 56 1749
imp 53 1750
all 1751
all 1752
all 1753
all 1754
+ 60 136
+ 1756 37
= 1757 110
imp 1758 40
all 1759
imp 1760 40
imp 527 1761
imp 79 1762
imp 56 1763
imp 53 1764
imp 1755 1765
imp 1606 1766
imp 1600 1767
imp 1593 1768
imp 4 1769
imp 1035 1770
imp 1578 1771
all 1772
all 1773
all 1774
* 322 65
= 1776 3
* 734 10
= 1778 3
* 60 60
+ 1780 1579
+ 1308 17
* 65 1782
* 10 734
+ 1784 1778
* 322 1785
+ 1783 1786
+ 1781 1787
+ 1788 3
* 136 60
+ 1790 1306
* 322 1782
* 65 1785
+ 1792 1793
+ 1791 1794
+ 1795 32
= 1789 1796
+ 32 60
s 1798
+ 1799 37
= 1800 65
imp 1801 40
all 1802
imp 1803 40
= 45 136
imp 1805 40
all 1806
imp 1807 40
v n18
* 1809 67
+ 1612 1810
+ 59 1811
+ 1812 3
* 1809 63
+ 1814 1608
+ 73 1815
+ 1816 32
= 1813 1817
+ 366 205
* 865 1819
+ 358 210
* 332 1821
+ 1820 1822
+ 864 1823
+ 1824 51
* 332 1819
* 865 1821
+ 1826 1827
+ 874 1828
+ 1829 50
= 1825 1830
+ 346 226
+ 1832 883
+ 1833 37
+ 330 234
+ 1835 888
+ 1836 54
= 1834 1837
imp 1838 40
imp 56 1839
imp 1840 40
imp 1841 40
imp 1831 1842
imp 1843 40
imp 1844 40
imp 53 1845
imp 1846 40
imp 1847 40
imp 195 1848
imp 1849 40
imp 1850 40
imp 185 1851
imp 1852 40
imp 1853 40
all 1854
imp 1855 40
imp 1856 40
all 1857
imp 1858 40
imp 1859 40
all 1860
imp 1861 40
imp 1862 40
all 1863
imp 1864 40
imp 1865 40
all 1866
imp 1867 40
imp 1868 40
all 1869
imp 1870 40
imp 1871 40
all 1872
imp 1873 40
imp 1874 40
all 1875
imp 1876 40
imp 175 1877
imp 157 1878
imp 140 1879
all 1880
all 1881
all 1882
imp 1883 40
imp 133 1884
imp 1885 40
imp 1886 40
imp 106 1887
imp 1888 40
imp 1889 40
all 1890
imp 1891 40
imp 1892 40
all 1893
imp 1894 40
imp 80 1895
* 5 1421
+ 1897 1642
v n41
+ 1435 334
* 1899 1900
+ 1439 339
* 1636 1902
+ 1901 1903
+ 1898 1904
+ 1905 51
* 6 1421
+ 1907 1634
* 1636 1900
* 1899 1902
+ 1909 1910
+ 1908 1911
+ 1912 50
= 1906 1913
+ 1419 355
* 9 1421
+ 1916 1654
+ 1915 1917
+ 1918 37
+ 1427 363
* 10 1421
+ 1921 1650
+ 1920 1922
+ 1923 54
= 1919 1924
imp 1925 40
imp 56 1926
imp 1927 40
imp 1928 40
imp 1914 1929
imp 1930 40
imp 1931 40
imp 53 1932
imp 1933 40
imp 1934 40
imp 195 1935
imp 1936 40
imp 1937 40
imp 185 1938
imp 1939 40
imp 1940 40
all 1941
imp 1942 40
imp 1943 40
all 1944
imp 1945 40
imp 1946 40
all 1947
imp 1948 40
imp 1949 40
all 1950
imp 1951 40
imp 1952 40
all 1953
imp 1954 40
imp 1955 40
all 1956
imp 1957 40
imp 1958 40
all 1959
imp 1960 40
imp 1961 40
all 1962
imp 1963 40
imp 175 1964
imp 157 1965
imp 326 1966
all 1967
all 1968
all 1969
imp 1970 40
imp 321 1971
imp 1972 40
imp 1973 40
imp 106 1974
imp 1975 40
imp 1976 40
all 1977
imp 1978 40
imp 1979 40
all 1980
imp 1981 40
imp 1982 440
all 1983
all 1984
all 1985
all 1986
imp 305 1987
imp 300 1988
imp 1989 40
imp 1896 1990
imp 1991 40
imp 1992 479
imp 1993 40
imp 1994 40
imp 12 1995
imp 1996 40
imp 1997 40
all 1998
imp 1999 40
imp 2000 40
all 2001
imp 2002 40
imp 2003 40
all 2004
imp 2005 40
imp 2006 40
all 2007
imp 2008 40
imp 2009 40
all 2010
imp 2011 40
imp 2012 40
all 2013
imp 2014 40
imp 1818 2015
imp 56 2016
imp 53 2017
all 2018
all 2019
all 2020
all 2021
+ 65 60
+ 2023 37
= 2024 110
imp 2025 40
all 2026
imp 2027 40
imp 527 2028
imp 780 2029
imp 56 2030
imp 53 2031
imp 2022 2032
imp 1808 2033
imp 1804 2034
imp 1797 2035
imp 1779 2036
imp 1307 2037
imp 1777 2038
all 2039
all 2040
all 2041
all 2042
* 1064 322
= 2044 3
* 65 65
+ 2046 1780
* 322 18
* 1064 21
+ 2048 2049
+ 2047 2050
+ 2051 3
* 60 65
+ 2053 1577
* 1064 18
* 322 21
+ 2055 2056
+ 2054 2057
+ 2058 32
= 2052 2059
+ 32 65
s 2061
+ 2062 37
= 2063 322
imp 2064 40
all 2065
imp 2066 40
v n19
* 2068 67
+ 1814 2069
+ 59 2070
+ 2071 3
* 2068 63
+ 2073 1810
+ 73 2074
+ 2075 32
= 2072 2076
* 1150 206
* 865 211
+ 2078 2079
+ 1149 2080
+ 2081 51
* 865 206
* 1150 211
+ 2083 2084
+ 1157 2085
+ 2086 50
= 2082 2087
+ 227 1165
+ 2089 37
+ 235 1169
+ 2091 54
= 2090 2092
imp 2093 40
imp 56 2094
imp 2095 40
imp 2096 40
imp 2088 2097
imp 2098 40
imp 2099 40
imp 53 2100
imp 2101 40
imp 2102 40
imp 195 2103
imp 2104 40
imp 2105 40
imp 185 2106
imp 2107 40
imp 2108 40
all 2109
imp 2110 40
imp 2111 40
all 2112
imp 2113 40
imp 2114 40
all 2115
imp 2116 40
imp 2117 40
all 2118
imp 2119 40
imp 2120 40
all 2121
imp 2122 40
imp 2123 40
all 2124
imp 2125 40
imp 2126 40
all 2127
imp 2128 40
imp 2129 40
all 2130
imp 2131 40
imp 175 2132
imp 157 2133
imp 140 2134
all 2135
all 2136
all 2137
imp 2138 40
imp 133 2139
imp 2140 40
imp 2141 40
imp 106 2142
imp 2143 40
imp 2144 40
all 2145
imp 2146 40
imp 2147 40
all 2148
imp 2149 40
imp 80 2150
* 5 1636
+ 2152 1907
v n42
* 2154 335
* 1899 340
+ 2155 2156
+ 2153 2157
+ 2158 51
* 6 1636
+ 2160 1897
* 1899 335
* 2154 340
+ 2162 2163
+ 2161 2164
+ 2165 50
= 2159 2166
* 9 1636
+ 2168 1921
+ 356 2169
+ 2170 37
* 10 1636
+ 2172 1916
+ 364 2173
+ 2174 54
= 2171 2175
imp 2176 40
imp 56 2177
imp 2178 40
imp 2179 40
imp 2167 2180
imp 2181 40
imp 2182 40
imp 53 2183
imp 2184 40
imp 2185 40
imp 195 2186
imp 2187 40
imp 2188 40
imp 185 2189
imp 2190 40
imp 2191 40
all 2192
imp 2193 40
imp 2194 40
all 2195
imp 2196 40
imp 2197 40
all 2198
imp 2199 40
imp 2200 40
all 2201
imp 2202 40
imp 2203 40
all 2204
imp 2205 40
imp 2206 40
all 2207
imp 2208 40
imp 2209 40
all 2210
imp 2211 40
imp 2212 40
all 2213
imp 2214 40
imp 175 2215
imp 157 2216
imp 326 2217
all 2218
all 2219
all 2220
imp 2221 40
imp 321 2222
imp 2223 40
imp 2224 40
imp 106 2225
imp 2226 40
imp 2227 40
all 2228
imp 2229 40
imp 2230 40
all 2231
imp 2232 40
imp 2233 440
all 2234
all 2235
all 2236
all 2237
imp 305 2238
imp 300 2239
imp 2240 40
imp 2151 2241
imp 2242 40
imp 2243 479
imp 2244 40
imp 2245 40
imp 12 2246
imp 2247 40
imp 2248 40
all 2249
imp 2250 40
imp 2251 40
all 2252
imp 2253 40
imp 2254 40
all 2255
imp 2256 40
imp 2257 40
all 2258
imp 2259 40
imp 2260 40
all 2261
imp 2262 40
imp 2263 40
all 2264
imp 2265 40
imp 2077 2266
imp 56 2267
imp 53 2268
all 2269
all 2270
all 2271
all 2272
+ 322 65
+ 2274 37
= 2275 110
imp 2276 40
all 2277
imp 2278 40
imp 527 2279
imp 1073 2280
imp 56 2281
imp 53 2282
imp 2273 2283
imp 49 2284
imp 2067 2285
imp 2060 2286
imp 12 2287
imp 1578 2288
imp 2045 2289
all 2290
all 2291
all 2292
all 2293
all 2294
* 1335 1064
= 2296 3
* 322 6
= 2298 3
* 322 322
+ 2300 14
* 1335 21
+ 2055 2302
+ 2301 2303
+ 2304 3
* 6 322
+ 2306 2298
* 1335 18
+ 2308 2049
+ 2307 2309
+ 2310 32
= 2305 2311
= 38 1064
imp 2313 40
all 2314
imp 2315 40
v n20
* 2317 67
+ 2073 2318
+ 59 2319
+ 2320 3
* 2317 63
+ 2322 2069
+ 73 2323
+ 2324 32
= 2321 2325
+ 1419 199
* 1421 206
+ 2328 2084
+ 2327 2329
+ 2330 51
+ 1427 217
* 1421 211
+ 2078 2333
+ 2332 2334
+ 2335 50
= 2331 2336
+ 1435 229
+ 227 2338
+ 2339 37
+ 1439 237
+ 235 2341
+ 2342 54
= 2340 2343
imp 2344 40
imp 56 2345
imp 2346 40
imp 2347 40
imp 2337 2348
imp 2349 40
imp 2350 40
imp 53 2351
imp 2352 40
imp 2353 40
imp 195 2354
imp 2355 40
imp 2356 40
imp 185 2357
imp 2358 40
imp 2359 40
all 2360
imp 2361 40
imp 2362 40
all 2363
imp 2364 40
imp 2365 40
all 2366
imp 2367 40
imp 2368 40
all 2369
imp 2370 40
imp 2371 40
all 2372
imp 2373 40
imp 2374 40
all 2375
imp 2376 40
imp 2377 40
all 2378
imp 2379 40
imp 2380 40
all 2381
imp 2382 40
imp 175 2383
imp 157 2384
imp 140 2385
all 2386
all 2387
all 2388
imp 2389 40
imp 133 2390
imp 2391 40
imp 2392 40
imp 106 2393
imp 2394 40
imp 2395 40
all 2396
imp 2397 40
imp 2398 40
all 2399
imp 2400 40
imp 80 2401
* 5 1899
+ 2403 330
v n43
* 2405 335
+ 2406 2163
+ 2404 2407
+ 2408 51
* 6 1899
+ 2410 346
* 2405 340
+ 2155 2412
+ 2411 2413
+ 2414 50
= 2409 2415
* 9 1899
+ 2417 358
+ 356 2418
+ 2419 37
* 10 1899
+ 2421 366
+ 364 2422
+ 2423 54
= 2420 2424
imp 2425 40
imp 56 2426
imp 2427 40
imp 2428 40
imp 2416 2429
imp 2430 40
imp 2431 40
imp 53 2432
imp 2433 40
imp 2434 40
imp 195 2435
imp 2436 40
imp 2437 40
imp 185 2438
imp 2439 40
imp 2440 40
all 2441
imp 2442 40
imp 2443 40
all 2444
imp 2445 40
imp 2446 40
all 2447
imp 2448 40
imp 2449 40
all 2450
imp 2451 40
imp 2452 40
all 2453
imp 2454 40
imp 2455 40
all 2456
imp 2457 40
imp 2458 40
all 2459
imp 2460 40
imp 2461 40
all 2462
imp 2463 40
imp 175 2464
imp 157 2465
imp 326 2466
all 2467
all 2468
all 2469
imp 2470 40
imp 321 2471
imp 2472 40
imp 2473 40
imp 106 2474
imp 2475 40
imp 2476 40
all 2477
imp 2478 40
imp 2479 40
all 2480
imp 2481 40
imp 2482 440
all 2483
all 2484
all 2485
all 2486
imp 305 2487
imp 300 2488
imp 2489 40
imp 2402 2490
imp 2491 40
imp 2492 479
imp 2493 40
imp 2494 40
imp 12 2495
imp 2496 40
imp 2497 40
all 2498
imp 2499 40
imp 2500 40
all 2501
imp 2502 40
imp 2503 40
all 2504
imp 2505 40
imp 2506 40
all 2507
imp 2508 40
imp 2509 40
all 2510
imp 2511 40
imp 2512 40
all 2513
imp 2514 40
imp 2326 2515
imp 56 2516
imp 53 2517
all 2518
all 2519
all 2520
all 2521
+ 1064 5
+ 2523 37
= 2524 110
imp 2525 40
all 2526
imp 2527 40
imp 527 2528
imp 1344 2529
imp 56 2530
imp 53 2531
imp 2522 2532
imp 49 2533
imp 2316 2534
imp 2312 2535
imp 12 2536
imp 2299 2537
imp 2297 2538
all 2539
all 2540
all 2541
all 2542
all 2543
all 2544
* 1607 1335
= 2546 3
* 1607 21
+ 2308 2548
+ 15 2549
+ 2550 3
* 1607 18
+ 2552 2302
+ 27 2553
+ 2554 32
= 2551 2555
v n21
* 2557 67
+ 2322 2558
+ 59 2559
+ 2560 3
* 2557 63
+ 2562 2318
+ 73 2563
+ 2564 32
= 2561 2565
* 1636 206
+ 2567 2333
+ 200 2568
+ 2569 51
* 1636 211
+ 2328 2571
+ 218 2572
+ 2573 50
= 2570 2574
imp 2575 245
imp 2576 40
imp 2577 40
imp 53 2578
imp 2579 40
imp 2580 40
imp 195 2581
imp 2582 40
imp 2583 40
imp 185 2584
imp 2585 40
imp 2586 40
all 2587
imp 2588 40
imp 2589 40
all 2590
imp 2591 40
imp 2592 40
all 2593
imp 2594 40
imp 2595 40
all 2596
imp 2597 40
imp 2598 40
all 2599
imp 2600 40
imp 2601 40
all 2602
imp 2603 40
imp 2604 40
all 2605
imp 2606 40
imp 2607 40
all 2608
imp 2609 40
imp 175 2610
imp 157 2611
imp 140 2612
all 2613
all 2614
all 2615
imp 2616 40
imp 133 2617
imp 2618 40
imp 2619 40
imp 106 2620
imp 2621 40
imp 2622 40
all 2623
imp 2624 40
imp 2625 40
all 2626
imp 2627 40
imp 80 2628
v n44
* 2630 335
+ 2631 2412
+ 331 2632
+ 2633 51
* 2630 340
+ 2406 2635
+ 347 2636
+ 2637 50
= 2634 2638
imp 2639 374
imp 2640 40
imp 2641 40
imp 53 2642
imp 2643 40
imp 2644 40
imp 195 2645
imp 2646 40
imp 2647 40
imp 185 2648
imp 2649 40
imp 2650 40
all 2651
imp 2652 40
imp 2653 40
all 2654
imp 2655 40
imp 2656 40
all 2657
imp 2658 40
imp 2659 40
all 2660
imp 2661 40
imp 2662 40
all 2663
imp 2664 40
imp 2665 40
all 2666
imp 2667 40
imp 2668 40
all 2669
imp 2670 40
imp 2671 40
all 2672
imp 2673 40
imp 175 2674
imp 157 2675
imp 326 2676
all 2677
all 2678
all 2679
imp 2680 40
imp 321 2681
imp 2682 40
imp 2683 40
imp 106 2684
imp 2685 40
imp 2686 40
all 2687
imp 2688 40
imp 2689 40
all 2690
imp 2691 40
imp 2692 440
all 2693
all 2694
all 2695
all 2696
imp 305 2697
imp 300 2698
imp 2699 40
imp 2629 2700
imp 2701 40
imp 2702 479
imp 2703 40
imp 2704 40
imp 12 2705
imp 2706 40
imp 2707 40
all 2708
imp 2709 40
imp 2710 40
all 2711
imp 2712 40
imp 2713 40
all 2714
imp 2715 40
imp 2716 40
all 2717
imp 2718 40
imp 2719 40
all 2720
imp 2721 40
imp 2722 40
all 2723
imp 2724 40
imp 2566 2725
imp 56 2726
imp 53 2727
all 2728
all 2729
all 2730
all 2731
imp 1616 534
imp 56 2733
imp 53 2734
imp 2732 2735
imp 49 2736
imp 43 2737
imp 2556 2738
imp 12 2739
imp 8 2740
imp 2547 2741
all 2742
all 2743
all 2744
all 2745
all 2746
all 2747
all 2748
* 1809 1
= 2750 3
* 1809 21
+ 19 2752
+ 15 2753
+ 2754 3
* 1809 18
+ 2756 29
+ 27 2757
+ 2758 32
= 2755 2759
v n22
* 2761 67
+ 64 2762
+ 59 2763
+ 2764 3
* 2761 63
+ 2766 75
+ 73 2767
+ 2768 32
= 2765 2769
* 1899 206
+ 2771 212
+ 200 2772
+ 2773 51
* 1899 211
+ 219 2775
+ 218 2776
+ 2777 50
= 2774 2778
imp 2779 245
imp 2780 40
imp 2781 40
imp 53 2782
imp 2783 40
imp 2784 40
imp 195 2785
imp 2786 40
imp 2787 40
imp 185 2788
imp 2789 40
imp 2790 40
all 2791
imp 2792 40
imp 2793 40
all 2794
imp 2795 40
imp 2796 40
all 2797
imp 2798 40
imp 2799 40
all 2800
imp 2801 40
imp 2802 40
all 2803
imp 2804 40
imp 2805 40
all 2806
imp 2807 40
imp 2808 40
all 2809
imp 2810 40
imp 2811 40
all 2812
imp 2813 40
imp 175 2814
imp 157 2815
imp 140 2816
all 2817
all 2818
all 2819
imp 2820 40
imp 133 2821
imp 2822 40
imp 2823 40
imp 106 2824
imp 2825 40
imp 2826 40
all 2827
imp 2828 40
imp 2829 40
all 2830
imp 2831 40
imp 80 2832
v n45
* 2834 335
+ 2835 341
+ 331 2836
+ 2837 51
* 2834 340
+ 348 2839
+ 347 2840
+ 2841 50
= 2838 2842
imp 2843 374
imp 2844 40
imp 2845 40
imp 53 2846
imp 2847 40
imp 2848 40
imp 195 2849
imp 2850 40
imp 2851 40
imp 185 2852
imp 2853 40
imp 2854 40
all 2855
imp 2856 40
imp 2857 40
all 2858
imp 2859 40
imp 2860 40
all 2861
imp 2862 40
imp 2863 40
all 2864
imp 2865 40
imp 2866 40
all 2867
imp 2868 40
imp 2869 40
all 2870
imp 2871 40
imp 2872 40
all 2873
imp 2874 40
imp 2875 40
all 2876
imp 2877 40
imp 175 2878
imp 157 2879
imp 326 2880
all 2881
all 2882
all 2883
imp 2884 40
imp 321 2885
imp 2886 40
imp 2887 40
imp 106 2888
imp 2889 40
imp 2890 40
all 2891
imp 2892 40
imp 2893 40
all 2894
imp 2895 40
imp 2896 440
all 2897
all 2898
all 2899
all 2900
imp 305 2901
imp 300 2902
imp 2903 40
imp 2833 2904
imp 2905 40
imp 2906 479
imp 2907 40
imp 2908 40
imp 12 2909
imp 2910 40
imp 2911 40
all 2912
imp 2913 40
imp 2914 40
all 2915
imp 2916 40
imp 2917 40
all 2918
imp 2919 40
imp 2920 40
all 2921
imp 2922 40
imp 2923 40
all 2924
imp 2925 40
imp 2926 40
all 2927
imp 2928 40
imp 2770 2929
imp 56 2930
imp 53 2931
all 2932
all 2933
all 2934
all 2935
+ 510 1810
+ 59 2937
+ 2938 3
+ 1814 516
+ 73 2940
+ 2941 32
= 2939 2942
imp 2943 534
imp 56 2944
imp 53 2945
imp 2936 2946
imp 49 2947
imp 43 2948
imp 2760 2949
imp 12 2950
imp 8 2951
imp 2751 2952
all 2953
all 2954
all 2955
all 2956
all 2957
all 2958
all 2959
all 2960
mp 554 731 731
spec 553 0 2962
spec 2961 1 2963
spec 2749 5 2964
spec 2545 6 2965
spec 2295 9 2966
spec 2043 10 2967
spec 1775 50 2968
spec 1576 51 2969
spec 1305 54 2970
spec 1033 37 2971
mp 4 2972 731
mp 8 2973 731
mp 12 2974 731
mp 34 2975 731
mp 43 2976 731
mp 49 2977 731
mp 509 2978 731
mp 53 2979 731
mp 56 2980 731
mp 520 2981 731
mp 527 2982 731
intro 2983
intro 2984
intro 2985
intro 2986
gen 2987
gen 2988
gen 2989
gen 2990
mp 727 733 2991
intro 2992
mp 730 732 2993
intro 2994
intro 2995
mp 717 731 731
intro 2997
intro 2998
mp 719 731 2999
intro 3000
dne 3001
mp 717 2996 3002
intro 3003
intro 733
intro 3005
mp 719 731 3006
intro 3007
dne 3008
mp 559 3004 3009
intro 3010
mp 720 731 731
intro 3012
intro 3013
mp 722 731 3014
intro 3015
dne 3016
mp 720 3011 3017
intro 3018
intro 732
intro 3020
mp 722 731 3021
intro 3022
dne 3023
mp 527 3019 3024
intro 3025
mp 723 3026 731
intro 3027
intro 3028
intro 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
gen 3037
intro 3038
intro 3039
intro 731
mp 555 3040 3041"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n10 * n11) = 0) → (((((((n11 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n10) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n10 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n11) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n11) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 = n16) → ((((n13 = n17) → ((((n14 = n19) → ((n15 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n6 = n12) → ((((n7 = n13) → ((((n8 = n14) → ((n9 = n15) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = n13) → ((((n7 = n12) → ((((n8 = n15) → ((n9 = n14) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) → ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7)))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n11) = 0) ∧ ((((n11 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n10)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n10 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n11)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n11)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n12 = n16) ∧ ((n13 = n17) ∧ ((n14 = n19) ∧ (n15 = n18)))))))))))) ∧ ((((n6 = n12) ∧ ((n7 = n13) ∧ ((n8 = n14) ∧ (n9 = n15)))) → False) → ((n6 = n13) ∧ ((n7 = n12) ∧ ((n8 = n15) ∧ (n9 = n14)))))))))))))))))))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))))))))))))))) :=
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
