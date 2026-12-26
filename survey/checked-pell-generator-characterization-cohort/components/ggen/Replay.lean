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
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
+ 54 37
+ 9 10
= 120 121
imp 122 40
all 123
imp 124 40
+ 32 3
* 126 126
+ 127 32
+ 3 3
* 129 129
+ 130 3
+ 128 131
* 132 132
+ 133 128
s 134
+ 135 37
* 32 54
s 137
= 136 138
imp 139 40
all 140
imp 141 40
* 37 138
+ 143 134
= 51 144
imp 145 40
all 146
imp 147 40
imp 148 40
imp 142 149
imp 150 40
+ 5 6
+ 152 3
* 153 153
+ 154 152
+ 121 3
* 156 156
+ 157 121
+ 155 158
* 159 159
+ 160 155
s 161
+ 162 37
s 50
* 164 54
s 165
= 163 166
imp 167 40
all 168
imp 169 40
* 37 166
+ 171 161
= 51 172
imp 173 40
all 174
imp 175 40
imp 176 40
imp 170 177
imp 178 40
+ 164 37
= 180 6
imp 181 40
all 182
imp 183 40
s 51
+ 185 37
* 164 10
s 187
= 186 188
imp 189 40
all 190
imp 191 40
* 37 188
+ 193 51
= 9 194
imp 195 40
all 196
imp 197 40
imp 198 40
imp 192 199
imp 200 40
s 54
+ 202 37
s 164
* 204 10
s 205
= 203 206
imp 207 40
all 208
imp 209 40
* 37 206
+ 211 54
= 9 212
imp 213 40
all 214
imp 215 40
imp 216 40
imp 210 217
imp 218 40
* 152 152
+ 220 5
* 121 121
+ 222 9
+ 221 223
* 224 224
+ 225 221
= 0 226
+ 50 51
* 228 228
+ 229 50
* 120 120
+ 231 54
+ 230 232
* 233 233
+ 234 230
= 1 235
v n21
* 5 237
v n20
* 6 239
+ 238 240
v n23
v n19
* 9 243
v n18
* 10 245
+ 244 246
* 242 247
v n22
* 10 243
* 9 245
+ 250 251
* 249 252
+ 248 253
+ 241 254
+ 255 51
* 6 237
* 5 239
+ 257 258
* 249 247
* 242 252
+ 260 261
+ 259 262
+ 263 50
= 256 264
* 5 243
* 6 245
+ 266 267
* 9 237
* 10 239
+ 269 270
+ 268 271
+ 272 37
* 6 243
* 5 245
+ 274 275
* 10 237
* 9 239
+ 277 278
+ 276 279
+ 280 54
= 273 281
imp 282 40
imp 56 283
imp 284 40
imp 285 40
imp 265 286
imp 287 40
imp 288 40
imp 53 289
imp 290 40
imp 291 40
imp 236 292
imp 293 40
imp 294 40
imp 227 295
imp 296 40
imp 297 40
all 298
imp 299 40
imp 300 40
all 301
imp 302 40
imp 303 40
all 304
imp 305 40
imp 306 40
all 307
imp 308 40
imp 309 40
all 310
imp 311 40
imp 312 40
all 313
imp 314 40
imp 315 40
all 316
imp 317 40
imp 318 40
all 319
imp 320 40
imp 219 321
imp 201 322
imp 184 323
all 324
all 325
all 326
imp 327 40
imp 179 328
imp 329 40
imp 330 40
imp 151 331
imp 332 40
imp 333 40
all 334
imp 335 40
imp 336 40
all 337
imp 338 40
= 10 90
= 50 3
+ 51 54
= 51 342
= 54 3
imp 344 40
imp 343 345
imp 346 40
imp 347 40
imp 341 348
imp 349 40
imp 350 40
imp 340 351
imp 352 40
imp 353 40
= 51 3
= 54 342
imp 356 40
imp 355 357
imp 358 40
imp 359 40
imp 341 360
imp 361 40
imp 362 40
imp 340 363
imp 364 40
imp 365 40
= 10 3
= 50 90
imp 368 360
imp 369 40
imp 370 40
imp 367 371
imp 372 40
imp 373 40
imp 368 348
imp 375 40
imp 376 40
imp 367 377
imp 378 40
imp 374 379
imp 366 380
imp 354 381
imp 382 40
imp 339 383
imp 384 40
imp 385 40
imp 125 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 119 391
imp 56 392
imp 53 393
imp 108 394
imp 34 395
imp 12 396
imp 8 397
imp 4 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
+ 6 9
* 410 410
+ 411 6
* 90 90
+ 413 10
+ 412 414
* 415 415
+ 416 412
s 417
+ 418 37
s 5
* 420 54
s 421
= 419 422
imp 423 40
all 424
imp 425 40
* 37 422
+ 427 417
= 51 428
imp 429 40
all 430
imp 431 40
imp 432 40
imp 426 433
imp 434 40
v n10
= 180 436
imp 437 40
all 438
imp 439 40
imp 440 323
all 441
all 442
all 443
imp 444 40
imp 435 445
imp 446 40
imp 447 40
imp 151 448
imp 449 40
imp 450 40
all 451
imp 452 40
imp 453 40
all 454
imp 455 40
= 3 3
imp 457 456
+ 32 37
= 459 3
imp 460 40
all 461
imp 462 40
= 419 138
imp 464 40
all 465
imp 466 40
+ 143 417
= 51 468
imp 469 40
all 470
imp 471 40
imp 472 40
imp 467 473
imp 474 40
= 180 3
imp 476 40
all 477
imp 478 40
v n25
* 5 480
v n24
* 6 482
+ 481 483
v n27
* 9 242
* 10 249
+ 486 487
* 485 488
v n26
* 10 242
* 9 249
+ 491 492
* 490 493
+ 489 494
+ 484 495
+ 496 51
* 6 480
* 5 482
+ 498 499
* 490 488
* 485 493
+ 501 502
+ 500 503
+ 504 50
= 497 505
* 5 242
* 6 249
+ 507 508
* 9 480
* 10 482
+ 510 511
+ 509 512
+ 513 37
* 6 242
* 5 249
+ 515 516
* 10 480
* 9 482
+ 518 519
+ 517 520
+ 521 54
= 514 522
imp 523 40
imp 56 524
imp 525 40
imp 526 40
imp 506 527
imp 528 40
imp 529 40
imp 53 530
imp 531 40
imp 532 40
imp 236 533
imp 534 40
imp 535 40
imp 227 536
imp 537 40
imp 538 40
all 539
imp 540 40
imp 541 40
all 542
imp 543 40
imp 544 40
all 545
imp 546 40
imp 547 40
all 548
imp 549 40
imp 550 40
all 551
imp 552 40
imp 553 40
all 554
imp 555 40
imp 556 40
all 557
imp 558 40
imp 559 40
all 560
imp 561 40
imp 219 562
imp 201 563
imp 479 564
all 565
all 566
all 567
imp 568 40
imp 475 569
imp 570 40
imp 571 40
imp 151 572
imp 573 40
imp 574 40
all 575
imp 576 40
imp 577 40
all 578
imp 579 40
= 5 50
= 6 51
= 9 37
= 10 54
imp 584 40
imp 583 585
imp 586 40
imp 587 40
imp 582 588
imp 589 40
imp 590 40
imp 581 591
imp 592 40
imp 580 593
all 594
all 595
all 596
all 597
imp 463 598
imp 367 599
imp 600 40
imp 458 601
imp 602 40
imp 456 603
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
+ 50 10
* 616 616
+ 617 50
+ 412 618
* 619 619
+ 620 412
s 621
+ 622 37
= 623 138
imp 624 40
all 625
imp 626 40
+ 143 621
= 51 628
imp 629 40
all 630
imp 631 40
imp 632 40
imp 627 633
imp 634 40
imp 479 323
all 636
all 637
all 638
imp 639 40
imp 635 640
imp 641 40
imp 642 40
imp 151 643
imp 644 40
imp 645 40
all 646
imp 647 40
imp 648 40
all 649
imp 650 40
imp 367 651
= 459 9
imp 653 40
all 654
imp 655 40
s 87
* 657 54
s 658
= 419 659
imp 660 40
all 661
imp 662 40
* 37 659
+ 664 417
= 51 665
imp 666 40
all 667
imp 668 40
imp 669 40
imp 663 670
imp 671 40
v n14
= 180 673
imp 674 40
all 675
imp 676 40
imp 677 564
all 678
all 679
all 680
imp 681 40
imp 672 682
imp 683 40
imp 684 40
imp 151 685
imp 686 40
imp 687 40
all 688
imp 689 40
imp 690 40
all 691
imp 692 40
= 10 37
= 9 54
imp 695 40
imp 694 696
imp 697 40
imp 698 40
imp 582 699
imp 700 40
imp 701 40
imp 581 702
imp 703 40
imp 693 704
all 705
all 706
all 707
all 708
imp 656 709
imp 457 710
imp 711 40
imp 652 712
imp 713 40
imp 456 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
* 10 63
* 9 67
+ 727 728
+ 59 729
+ 730 3
* 9 63
* 10 67
+ 732 733
+ 73 734
+ 735 32
= 731 736
= 203 51
imp 738 40
all 739
imp 740 40
+ 1 5
+ 742 37
= 743 90
imp 744 40
all 745
imp 746 40
imp 86 747
imp 119 748
imp 56 749
imp 53 750
all 751
all 752
all 753
all 754
imp 755 40
imp 741 756
imp 757 40
imp 758 40
imp 86 759
imp 760 40
s 1
* 762 54
s 763
= 419 764
imp 765 40
all 766
imp 767 40
* 37 764
+ 769 417
= 51 770
imp 771 40
all 772
imp 773 40
imp 774 40
imp 768 775
imp 776 40
= 180 87
imp 778 40
all 779
imp 780 40
* 5 490
+ 782 498
v n28
+ 519 491
* 784 785
+ 511 486
* 485 787
+ 786 788
+ 783 789
+ 790 51
* 6 490
+ 792 481
* 485 785
* 784 787
+ 794 795
+ 793 796
+ 797 50
= 791 798
+ 499 515
* 9 490
+ 801 518
+ 800 802
+ 803 37
+ 483 507
* 10 490
+ 806 510
+ 805 807
+ 808 54
= 804 809
imp 810 40
imp 56 811
imp 812 40
imp 813 40
imp 799 814
imp 815 40
imp 816 40
imp 53 817
imp 818 40
imp 819 40
imp 236 820
imp 821 40
imp 822 40
imp 227 823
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
imp 843 40
all 844
imp 845 40
imp 846 40
all 847
imp 848 40
imp 219 849
imp 201 850
imp 781 851
all 852
all 853
all 854
imp 855 40
imp 777 856
imp 857 40
imp 858 40
imp 151 859
imp 860 40
imp 861 40
all 862
imp 863 40
imp 864 40
all 865
imp 866 40
imp 367 867
= 9 3
v n30
* 5 870
v n29
* 6 872
+ 871 873
v n32
* 9 784
* 10 485
+ 876 877
* 875 878
v n31
* 10 784
* 9 485
+ 881 882
* 880 883
+ 879 884
+ 874 885
+ 886 51
* 6 870
* 5 872
+ 888 889
* 880 878
* 875 883
+ 891 892
+ 890 893
+ 894 50
= 887 895
* 5 784
* 6 485
+ 897 898
* 9 870
* 10 872
+ 900 901
+ 899 902
+ 903 37
* 6 784
* 5 485
+ 905 906
* 10 870
* 9 872
+ 908 909
+ 907 910
+ 911 54
= 904 912
imp 913 40
imp 56 914
imp 915 40
imp 916 40
imp 896 917
imp 918 40
imp 919 40
imp 53 920
imp 921 40
imp 922 40
imp 236 923
imp 924 40
imp 925 40
imp 227 926
imp 927 40
imp 928 40
all 929
imp 930 40
imp 931 40
all 932
imp 933 40
imp 934 40
all 935
imp 936 40
imp 937 40
all 938
imp 939 40
imp 940 40
all 941
imp 942 40
imp 943 40
all 944
imp 945 40
imp 946 40
all 947
imp 948 40
imp 949 40
all 950
imp 951 40
imp 219 952
imp 201 953
imp 677 954
all 955
all 956
all 957
imp 958 40
imp 672 959
imp 960 40
imp 961 40
imp 151 962
imp 963 40
imp 964 40
all 965
imp 966 40
imp 967 40
all 968
imp 969 40
imp 970 593
all 971
all 972
all 973
all 974
imp 656 975
imp 869 976
imp 977 40
imp 868 978
imp 979 40
= 0 50
= 1 51
= 5 54
= 6 37
imp 984 40
imp 983 985
imp 986 40
imp 987 40
imp 982 988
imp 989 40
imp 990 40
imp 981 991
imp 992 40
imp 993 40
= 0 51
= 1 50
= 5 37
= 6 54
imp 998 40
imp 997 999
imp 1000 40
imp 1001 40
imp 996 1002
imp 1003 40
imp 1004 40
imp 995 1005
imp 1006 40
imp 994 1007
imp 1008 40
imp 980 1009
imp 1010 40
imp 1011 40
imp 12 1012
imp 1013 40
imp 1014 40
all 1015
imp 1016 40
imp 1017 40
all 1018
imp 1019 40
imp 1020 40
all 1021
imp 1022 40
imp 1023 40
all 1024
imp 1025 40
imp 1026 40
all 1027
imp 1028 40
imp 1029 40
all 1030
imp 1031 40
imp 119 1032
imp 56 1033
imp 53 1034
all 1035
all 1036
all 1037
all 1038
imp 1039 40
imp 741 1040
imp 1041 40
imp 1042 40
imp 86 1043
imp 1044 40
imp 761 1045
imp 737 1046
imp 56 1047
imp 53 1048
imp 12 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
imp 726 1056
imp 615 1057
imp 409 1058"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
* 0 1
= 2 0
all 3
v n9
v n8
* 5 6
= 7 0
v n7
v n6
* 9 10
= 11 0
v n5
v n4
* 13 14
= 15 0
* 9 9
* 10 10
+ 17 18
* 13 13
* 14 14
+ 20 21
* 6 22
* 14 13
+ 24 15
* 5 25
+ 23 26
+ 19 27
+ 28 0
* 10 9
+ 30 11
* 5 22
* 6 25
+ 32 33
+ 31 34
s 0
+ 35 36
= 29 37
+ 36 9
s 39
+ 40 1
= 41 6
bot
imp 42 43
all 44
imp 45 43
s 13
+ 47 1
= 48 10
imp 49 43
all 50
imp 51 43
v n3
v n2
* 53 54
= 55 0
v n1
* 57 1
= 58 0
* 53 53
* 54 54
+ 60 61
v n12
* 57 57
* 1 1
+ 64 65
* 63 66
v n13
* 1 57
+ 69 58
* 68 70
+ 67 71
+ 62 72
+ 73 0
* 54 53
+ 75 55
* 68 66
* 63 70
+ 77 78
+ 76 79
+ 80 36
= 74 81
+ 36 53
s 83
+ 84 1
= 85 14
imp 86 43
all 87
imp 88 43
v n11
+ 63 90
+ 91 1
+ 14 53
= 92 93
imp 94 43
all 95
imp 96 43
imp 89 97
imp 82 98
imp 59 99
imp 56 100
all 101
all 102
all 103
all 104
imp 105 43
imp 52 106
imp 107 43
imp 108 43
imp 46 109
imp 110 43
* 6 66
* 5 70
+ 112 113
+ 62 114
+ 115 0
* 5 66
* 6 70
+ 117 118
+ 76 119
+ 120 36
= 116 121
+ 57 1
+ 13 14
= 123 124
imp 125 43
all 126
imp 127 43
+ 36 0
* 129 129
+ 130 36
+ 0 0
* 132 132
+ 133 0
+ 131 134
* 135 135
+ 136 131
s 137
+ 138 1
* 36 57
s 140
= 139 141
imp 142 43
all 143
imp 144 43
* 1 141
+ 146 137
= 54 147
imp 148 43
all 149
imp 150 43
imp 151 43
imp 145 152
imp 153 43
+ 9 10
+ 155 0
* 156 156
+ 157 155
+ 124 0
* 159 159
+ 160 124
+ 158 161
* 162 162
+ 163 158
s 164
+ 165 1
s 53
* 167 57
s 168
= 166 169
imp 170 43
all 171
imp 172 43
* 1 169
+ 174 164
= 54 175
imp 176 43
all 177
imp 178 43
imp 179 43
imp 173 180
imp 181 43
+ 167 1
= 183 10
imp 184 43
all 185
imp 186 43
s 54
+ 188 1
* 167 14
s 190
= 189 191
imp 192 43
all 193
imp 194 43
* 1 191
+ 196 54
= 13 197
imp 198 43
all 199
imp 200 43
imp 201 43
imp 195 202
imp 203 43
s 57
+ 205 1
s 167
* 207 14
s 208
= 206 209
imp 210 43
all 211
imp 212 43
* 1 209
+ 214 57
= 13 215
imp 216 43
all 217
imp 218 43
imp 219 43
imp 213 220
imp 221 43
* 155 155
+ 223 9
* 124 124
+ 225 13
+ 224 226
* 227 227
+ 228 224
= 5 229
+ 53 54
* 231 231
+ 232 53
* 123 123
+ 234 57
+ 233 235
* 236 236
+ 237 233
= 6 238
v n21
* 9 240
v n20
* 10 242
+ 241 243
v n23
v n19
* 13 246
v n18
* 14 248
+ 247 249
* 245 250
v n22
* 14 246
* 13 248
+ 253 254
* 252 255
+ 251 256
+ 244 257
+ 258 54
* 10 240
* 9 242
+ 260 261
* 252 250
* 245 255
+ 263 264
+ 262 265
+ 266 53
= 259 267
* 9 246
* 10 248
+ 269 270
* 13 240
* 14 242
+ 272 273
+ 271 274
+ 275 1
* 10 246
* 9 248
+ 277 278
* 14 240
* 13 242
+ 280 281
+ 279 282
+ 283 57
= 276 284
imp 285 43
imp 59 286
imp 287 43
imp 288 43
imp 268 289
imp 290 43
imp 291 43
imp 56 292
imp 293 43
imp 294 43
imp 239 295
imp 296 43
imp 297 43
imp 230 298
imp 299 43
imp 300 43
all 301
imp 302 43
imp 303 43
all 304
imp 305 43
imp 306 43
all 307
imp 308 43
imp 309 43
all 310
imp 311 43
imp 312 43
all 313
imp 314 43
imp 315 43
all 316
imp 317 43
imp 318 43
all 319
imp 320 43
imp 321 43
all 322
imp 323 43
imp 222 324
imp 204 325
imp 187 326
all 327
all 328
all 329
imp 330 43
imp 182 331
imp 332 43
imp 333 43
imp 154 334
imp 335 43
imp 336 43
all 337
imp 338 43
imp 339 43
all 340
imp 341 43
= 14 93
= 53 0
+ 54 57
= 54 345
= 57 0
imp 347 43
imp 346 348
imp 349 43
imp 350 43
imp 344 351
imp 352 43
imp 353 43
imp 343 354
imp 355 43
imp 356 43
= 54 0
= 57 345
imp 359 43
imp 358 360
imp 361 43
imp 362 43
imp 344 363
imp 364 43
imp 365 43
imp 343 366
imp 367 43
imp 368 43
= 14 0
= 53 93
imp 371 363
imp 372 43
imp 373 43
imp 370 374
imp 375 43
imp 376 43
imp 371 351
imp 378 43
imp 379 43
imp 370 380
imp 381 43
imp 377 382
imp 369 383
imp 357 384
imp 385 43
imp 342 386
imp 387 43
imp 388 43
imp 128 389
imp 390 43
imp 391 43
all 392
imp 393 43
imp 122 394
imp 59 395
imp 56 396
imp 111 397
imp 38 398
imp 16 399
imp 12 400
imp 8 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
imp 412 412
+ 10 13
* 414 414
+ 415 10
* 93 93
+ 417 14
+ 416 418
* 419 419
+ 420 416
s 421
+ 422 1
s 9
* 424 57
s 425
= 423 426
imp 427 43
all 428
imp 429 43
* 1 426
+ 431 421
= 54 432
imp 433 43
all 434
imp 435 43
imp 436 43
imp 430 437
imp 438 43
v n10
= 183 440
imp 441 43
all 442
imp 443 43
imp 444 326
all 445
all 446
all 447
imp 448 43
imp 439 449
imp 450 43
imp 451 43
imp 154 452
imp 453 43
imp 454 43
all 455
imp 456 43
imp 457 43
all 458
imp 459 43
+ 53 14
* 461 461
+ 462 53
+ 416 463
* 464 464
+ 465 416
s 466
+ 467 1
= 468 141
imp 469 43
all 470
imp 471 43
+ 146 466
= 54 473
imp 474 43
all 475
imp 476 43
imp 477 43
imp 472 478
imp 479 43
= 183 0
imp 481 43
all 482
imp 483 43
imp 484 326
all 485
all 486
all 487
imp 488 43
imp 480 489
imp 490 43
imp 491 43
imp 154 492
imp 493 43
imp 494 43
all 495
imp 496 43
imp 497 43
all 498
imp 499 43
imp 370 500
= 0 0
+ 36 1
= 503 13
imp 504 43
all 505
imp 506 43
s 90
* 508 57
s 509
= 423 510
imp 511 43
all 512
imp 513 43
* 1 510
+ 515 421
= 54 516
imp 517 43
all 518
imp 519 43
imp 520 43
imp 514 521
imp 522 43
v n14
= 183 524
imp 525 43
all 526
imp 527 43
v n25
* 9 529
v n24
* 10 531
+ 530 532
v n27
* 13 245
* 14 252
+ 535 536
* 534 537
v n26
* 14 245
* 13 252
+ 540 541
* 539 542
+ 538 543
+ 533 544
+ 545 54
* 10 529
* 9 531
+ 547 548
* 539 537
* 534 542
+ 550 551
+ 549 552
+ 553 53
= 546 554
* 9 245
* 10 252
+ 556 557
* 13 529
* 14 531
+ 559 560
+ 558 561
+ 562 1
* 10 245
* 9 252
+ 564 565
* 14 529
* 13 531
+ 567 568
+ 566 569
+ 570 57
= 563 571
imp 572 43
imp 59 573
imp 574 43
imp 575 43
imp 555 576
imp 577 43
imp 578 43
imp 56 579
imp 580 43
imp 581 43
imp 239 582
imp 583 43
imp 584 43
imp 230 585
imp 586 43
imp 587 43
all 588
imp 589 43
imp 590 43
all 591
imp 592 43
imp 593 43
all 594
imp 595 43
imp 596 43
all 597
imp 598 43
imp 599 43
all 600
imp 601 43
imp 602 43
all 603
imp 604 43
imp 605 43
all 606
imp 607 43
imp 608 43
all 609
imp 610 43
imp 222 611
imp 204 612
imp 528 613
all 614
all 615
all 616
imp 617 43
imp 523 618
imp 619 43
imp 620 43
imp 154 621
imp 622 43
imp 623 43
all 624
imp 625 43
imp 626 43
all 627
imp 628 43
= 9 53
= 10 54
= 14 1
= 13 57
imp 633 43
imp 632 634
imp 635 43
imp 636 43
imp 631 637
imp 638 43
imp 639 43
imp 630 640
imp 641 43
imp 629 642
all 643
all 644
all 645
all 646
imp 507 647
imp 502 648
imp 649 43
imp 501 650
imp 651 43
imp 460 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
imp 664 664
imp 502 460
= 503 0
imp 667 43
all 668
imp 669 43
= 423 141
imp 671 43
all 672
imp 673 43
+ 146 421
= 54 675
imp 676 43
all 677
imp 678 43
imp 679 43
imp 674 680
imp 681 43
imp 484 613
all 683
all 684
all 685
imp 686 43
imp 682 687
imp 688 43
imp 689 43
imp 154 690
imp 691 43
imp 692 43
all 693
imp 694 43
imp 695 43
all 696
imp 697 43
= 13 1
= 14 57
imp 700 43
imp 699 701
imp 702 43
imp 703 43
imp 631 704
imp 705 43
imp 706 43
imp 630 707
imp 708 43
imp 698 709
all 710
all 711
all 712
all 713
imp 670 714
imp 370 715
imp 716 43
imp 666 717
imp 718 43
imp 460 719
all 720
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
imp 731 731
= 206 54
imp 733 43
all 734
imp 735 43
s 6
* 737 57
s 738
= 423 739
imp 740 43
all 741
imp 742 43
* 1 739
+ 744 421
= 54 745
imp 746 43
all 747
imp 748 43
imp 749 43
imp 743 750
imp 751 43
= 183 90
imp 753 43
all 754
imp 755 43
* 9 539
+ 757 547
v n28
+ 568 540
* 759 760
+ 560 535
* 534 762
+ 761 763
+ 758 764
+ 765 54
* 10 539
+ 767 530
* 534 760
* 759 762
+ 769 770
+ 768 771
+ 772 53
= 766 773
+ 548 564
* 13 539
+ 776 567
+ 775 777
+ 778 1
+ 532 556
* 14 539
+ 781 559
+ 780 782
+ 783 57
= 779 784
imp 785 43
imp 59 786
imp 787 43
imp 788 43
imp 774 789
imp 790 43
imp 791 43
imp 56 792
imp 793 43
imp 794 43
imp 239 795
imp 796 43
imp 797 43
imp 230 798
imp 799 43
imp 800 43
all 801
imp 802 43
imp 803 43
all 804
imp 805 43
imp 806 43
all 807
imp 808 43
imp 809 43
all 810
imp 811 43
imp 812 43
all 813
imp 814 43
imp 815 43
all 816
imp 817 43
imp 818 43
all 819
imp 820 43
imp 821 43
all 822
imp 823 43
imp 222 824
imp 204 825
imp 756 826
all 827
all 828
all 829
imp 830 43
imp 752 831
imp 832 43
imp 833 43
imp 154 834
imp 835 43
imp 836 43
all 837
imp 838 43
imp 839 43
all 840
imp 841 43
imp 370 842
= 13 0
v n30
* 9 845
v n29
* 10 847
+ 846 848
v n32
* 13 759
* 14 534
+ 851 852
* 850 853
v n31
* 14 759
* 13 534
+ 856 857
* 855 858
+ 854 859
+ 849 860
+ 861 54
* 10 845
* 9 847
+ 863 864
* 855 853
* 850 858
+ 866 867
+ 865 868
+ 869 53
= 862 870
* 9 759
* 10 534
+ 872 873
* 13 845
* 14 847
+ 875 876
+ 874 877
+ 878 1
* 10 759
* 9 534
+ 880 881
* 14 845
* 13 847
+ 883 884
+ 882 885
+ 886 57
= 879 887
imp 888 43
imp 59 889
imp 890 43
imp 891 43
imp 871 892
imp 893 43
imp 894 43
imp 56 895
imp 896 43
imp 897 43
imp 239 898
imp 899 43
imp 900 43
imp 230 901
imp 902 43
imp 903 43
all 904
imp 905 43
imp 906 43
all 907
imp 908 43
imp 909 43
all 910
imp 911 43
imp 912 43
all 913
imp 914 43
imp 915 43
all 916
imp 917 43
imp 918 43
all 919
imp 920 43
imp 921 43
all 922
imp 923 43
imp 924 43
all 925
imp 926 43
imp 222 927
imp 204 928
imp 528 929
all 930
all 931
all 932
imp 933 43
imp 523 934
imp 935 43
imp 936 43
imp 154 937
imp 938 43
imp 939 43
all 940
imp 941 43
imp 942 43
all 943
imp 944 43
imp 945 709
all 946
all 947
all 948
all 949
imp 507 950
imp 844 951
imp 952 43
imp 843 953
imp 954 43
= 5 53
= 6 54
= 9 57
= 10 1
imp 959 43
imp 958 960
imp 961 43
imp 962 43
imp 957 963
imp 964 43
imp 965 43
imp 956 966
imp 967 43
imp 968 43
= 5 54
= 6 53
= 9 1
= 10 57
imp 973 43
imp 972 974
imp 975 43
imp 976 43
imp 971 977
imp 978 43
imp 979 43
imp 970 980
imp 981 43
imp 969 982
imp 983 43
imp 955 984
imp 985 43
imp 986 43
imp 16 987
imp 988 43
imp 989 43
all 990
imp 991 43
imp 992 43
all 993
imp 994 43
imp 995 43
all 996
imp 997 43
imp 998 43
all 999
imp 1000 43
imp 1001 43
all 1002
imp 1003 43
imp 1004 43
all 1005
imp 1006 43
imp 122 1007
imp 59 1008
imp 56 1009
all 1010
all 1011
all 1012
all 1013
imp 1014 43
imp 736 1015
imp 1016 43
hyp
mp 89 1018 1018
mp 736 1018 1018
* 440 5
= 1021 0
* 6 9
= 1023 0
* 10 13
= 1025 0
* 6 6
+ 1027 17
+ 18 20
* 5 1029
* 13 10
+ 1031 1025
* 440 1032
+ 1030 1033
+ 1028 1034
+ 1035 0
* 9 6
+ 1037 1023
* 440 1029
* 5 1032
+ 1039 1040
+ 1038 1041
+ 1042 36
= 1036 1043
+ 36 6
s 1045
+ 1046 1
= 1047 5
imp 1048 43
all 1049
imp 1050 43
s 10
+ 1052 1
= 1053 9
imp 1054 43
all 1055
imp 1056 43
* 524 70
+ 77 1058
+ 62 1059
+ 1060 0
* 524 66
+ 1062 71
+ 76 1063
+ 1064 36
= 1061 1065
+ 68 63
+ 1067 1
= 1068 93
imp 1069 43
all 1070
imp 1071 43
imp 89 1072
imp 1066 1073
imp 59 1074
imp 56 1075
all 1076
all 1077
all 1078
all 1079
imp 1080 43
imp 1057 1081
imp 1082 43
imp 1083 43
imp 1051 1084
imp 1085 43
* 14 53
= 1087 0
* 54 1
= 1089 0
+ 21 60
+ 61 65
* 5 1092
* 1 54
+ 1094 1089
* 440 1095
+ 1093 1096
+ 1091 1097
+ 1098 0
* 53 14
+ 1100 1087
* 440 1092
* 5 1095
+ 1102 1103
+ 1101 1104
+ 1105 36
= 1099 1106
= 123 414
imp 1108 43
all 1109
imp 1110 43
+ 6 9
+ 1112 0
* 1113 1113
+ 1114 1112
+ 10 14
+ 1116 0
* 1117 1117
+ 1118 1116
+ 1115 1119
* 1120 1120
+ 1121 1115
s 1122
+ 1123 1
= 1124 169
imp 1125 43
all 1126
imp 1127 43
+ 174 1122
= 54 1129
imp 1130 43
all 1131
imp 1132 43
imp 1133 43
imp 1128 1134
imp 1135 43
+ 565 260
+ 281 253
* 531 1138
+ 273 247
* 245 1140
+ 1139 1141
+ 1137 1142
+ 1143 54
+ 557 241
* 245 1138
* 531 1140
+ 1146 1147
+ 1145 1148
+ 1149 53
= 1144 1150
+ 261 277
+ 541 280
+ 1152 1153
+ 1154 1
+ 243 269
+ 536 272
+ 1156 1157
+ 1158 57
= 1155 1159
imp 1160 43
imp 59 1161
imp 1162 43
imp 1163 43
imp 1151 1164
imp 1165 43
imp 1166 43
imp 56 1167
imp 1168 43
imp 1169 43
imp 239 1170
imp 1171 43
imp 1172 43
imp 230 1173
imp 1174 43
imp 1175 43
all 1176
imp 1177 43
imp 1178 43
all 1179
imp 1180 43
imp 1181 43
all 1182
imp 1183 43
imp 1184 43
all 1185
imp 1186 43
imp 1187 43
all 1188
imp 1189 43
imp 1190 43
all 1191
imp 1192 43
imp 1193 43
all 1194
imp 1195 43
imp 1196 43
all 1197
imp 1198 43
imp 222 1199
imp 204 1200
imp 187 1201
all 1202
all 1203
all 1204
imp 1205 43
imp 1136 1206
imp 1207 43
imp 1208 43
imp 154 1209
imp 1210 43
imp 1211 43
all 1212
imp 1213 43
imp 1214 43
all 1215
imp 1216 43
= 13 124
+ 53 57
= 53 1219
imp 1220 348
imp 1221 43
imp 1222 43
imp 370 1223
imp 1224 43
imp 1225 43
imp 1218 1226
imp 1227 43
imp 1228 43
= 57 1219
imp 1230 43
imp 344 1231
imp 1232 43
imp 1233 43
imp 370 1234
imp 1235 43
imp 1236 43
imp 1218 1237
imp 1238 43
imp 1239 43
= 14 124
imp 1241 1234
imp 1242 43
imp 1243 43
imp 844 1244
imp 1245 43
imp 1246 43
imp 1241 1223
imp 1248 43
imp 1249 43
imp 844 1250
imp 1251 43
imp 1247 1252
imp 1240 1253
imp 1229 1254
imp 1255 43
imp 1217 1256
imp 1257 43
imp 1258 43
imp 1111 1259
imp 1260 43
imp 1261 43
all 1262
imp 1263 43
imp 1107 1264
imp 1090 1265
imp 1088 1266
imp 1086 1267
imp 1044 1268
imp 1026 1269
imp 1024 1270
imp 1022 1271
* 90 440
= 1273 0
* 5 5
+ 1275 1027
* 440 19
* 90 31
+ 1277 1278
+ 1276 1279
+ 1280 0
* 6 5
+ 1282 7
* 90 19
* 440 31
+ 1284 1285
+ 1283 1286
+ 1287 36
= 1281 1288
+ 36 5
s 1290
+ 1291 1
= 1292 440
imp 1293 43
all 1294
imp 1295 43
+ 424 1
= 1297 6
imp 1298 43
all 1299
imp 1300 43
v n15
* 1302 70
+ 1062 1303
+ 62 1304
+ 1305 0
* 1302 66
+ 1307 1058
+ 76 1308
+ 1309 36
= 1306 1310
+ 524 68
+ 1312 1
= 1313 93
imp 1314 43
all 1315
imp 1316 43
imp 89 1317
imp 1311 1318
imp 59 1319
imp 56 1320
all 1321
all 1322
all 1323
all 1324
imp 1325 43
imp 1301 1326
imp 1327 43
imp 1328 43
imp 1296 1329
imp 1330 43
* 440 66
* 90 70
+ 1332 1333
+ 22 1334
+ 1335 0
* 90 66
* 440 70
+ 1337 1338
+ 25 1339
+ 1340 36
= 1336 1341
= 123 155
imp 1343 43
all 1344
imp 1345 43
+ 5 6
+ 1347 0
* 1348 1348
+ 1349 1347
+ 1350 161
* 1351 1351
+ 1352 1350
s 1353
+ 1354 1
= 1355 169
imp 1356 43
all 1357
imp 1358 43
+ 174 1353
= 54 1360
imp 1361 43
all 1362
imp 1363 43
imp 1364 43
imp 1359 1365
imp 1366 43
* 529 274
* 531 282
+ 1368 1369
+ 558 1370
+ 1371 54
* 531 274
* 529 282
+ 1373 1374
+ 566 1375
+ 1376 53
= 1372 1377
+ 244 537
+ 1379 1
+ 262 542
+ 1381 57
= 1380 1382
imp 1383 43
imp 59 1384
imp 1385 43
imp 1386 43
imp 1378 1387
imp 1388 43
imp 1389 43
imp 56 1390
imp 1391 43
imp 1392 43
imp 239 1393
imp 1394 43
imp 1395 43
imp 230 1396
imp 1397 43
imp 1398 43
all 1399
imp 1400 43
imp 1401 43
all 1402
imp 1403 43
imp 1404 43
all 1405
imp 1406 43
imp 1407 43
all 1408
imp 1409 43
imp 1410 43
all 1411
imp 1412 43
imp 1413 43
all 1414
imp 1415 43
imp 1416 43
all 1417
imp 1418 43
imp 1419 43
all 1420
imp 1421 43
imp 222 1422
imp 204 1423
imp 187 1424
all 1425
all 1426
all 1427
imp 1428 43
imp 1367 1429
imp 1430 43
imp 1431 43
imp 154 1432
imp 1433 43
imp 1434 43
all 1435
imp 1436 43
imp 1437 43
all 1438
imp 1439 43
= 10 414
imp 844 351
imp 1442 43
imp 1443 43
imp 1441 1444
imp 1445 43
imp 1446 43
imp 844 363
imp 1448 43
imp 1449 43
imp 1441 1450
imp 1451 43
imp 1452 43
= 10 0
= 13 414
imp 1455 363
imp 1456 43
imp 1457 43
imp 1454 1458
imp 1459 43
imp 1460 43
imp 1455 351
imp 1462 43
imp 1463 43
imp 1454 1464
imp 1465 43
imp 1461 1466
imp 1453 1467
imp 1447 1468
imp 1469 43
imp 1440 1470
imp 1471 43
imp 1472 43
imp 1346 1473
imp 1474 43
imp 1475 43
all 1476
imp 1477 43
imp 1342 1478
imp 59 1479
imp 16 1480
imp 1331 1481
imp 1289 1482
imp 12 1483
imp 8 1484
imp 1274 1485
all 1486
* 63 90
= 1488 0
* 440 440
+ 1490 1275
* 90 1028
* 63 1038
+ 1492 1493
+ 1491 1494
+ 1495 0
* 5 440
+ 1497 1021
* 63 1028
* 90 1038
+ 1499 1500
+ 1498 1501
+ 1502 36
= 1496 1503
+ 36 440
s 1505
+ 1506 1
= 1507 90
imp 1508 43
all 1509
imp 1510 43
+ 737 1
= 1512 5
imp 1513 43
all 1514
imp 1515 43
v n16
* 1517 70
+ 1307 1518
+ 62 1519
+ 1520 0
* 1517 66
+ 1522 1303
+ 76 1523
+ 1524 36
= 1521 1525
+ 1302 524
+ 1527 1
= 1528 93
imp 1529 43
all 1530
imp 1531 43
imp 89 1532
imp 1526 1533
imp 59 1534
imp 56 1535
all 1536
all 1537
all 1538
all 1539
imp 1540 43
imp 1516 1541
imp 1542 43
imp 1543 43
imp 1511 1544
imp 1545 43
* 10 54
= 1547 0
+ 18 61
+ 1337 78
+ 1549 1550
+ 1551 0
* 54 10
+ 1553 1547
+ 67 1333
+ 1554 1555
+ 1556 36
= 1552 1557
+ 6 14
= 123 1559
imp 1560 43
all 1561
imp 1562 43
+ 440 10
+ 1564 0
* 1565 1565
+ 1566 1564
+ 1567 161
* 1568 1568
+ 1569 1567
s 1570
+ 1571 1
= 1572 169
imp 1573 43
all 1574
imp 1575 43
+ 174 1570
= 54 1577
imp 1578 43
all 1579
imp 1580 43
imp 1581 43
imp 1576 1582
imp 1583 43
* 539 1153
* 529 1157
+ 1585 1586
+ 775 1587
+ 1588 54
* 529 1153
* 539 1157
+ 1590 1591
+ 780 1592
+ 1593 53
= 1589 1594
+ 1137 760
+ 1596 1
+ 1145 762
+ 1598 57
= 1597 1599
imp 1600 43
imp 59 1601
imp 1602 43
imp 1603 43
imp 1595 1604
imp 1605 43
imp 1606 43
imp 56 1607
imp 1608 43
imp 1609 43
imp 239 1610
imp 1611 43
imp 1612 43
imp 230 1613
imp 1614 43
imp 1615 43
all 1616
imp 1617 43
imp 1618 43
all 1619
imp 1620 43
imp 1621 43
all 1622
imp 1623 43
imp 1624 43
all 1625
imp 1626 43
imp 1627 43
all 1628
imp 1629 43
imp 1630 43
all 1631
imp 1632 43
imp 1633 43
all 1634
imp 1635 43
imp 1636 43
all 1637
imp 1638 43
imp 222 1639
imp 204 1640
imp 187 1641
all 1642
all 1643
all 1644
imp 1645 43
imp 1584 1646
imp 1647 43
imp 1648 43
imp 154 1649
imp 1650 43
imp 1651 43
all 1652
imp 1653 43
imp 1654 43
all 1655
imp 1656 43
+ 9 53
= 9 1658
imp 1659 354
imp 1660 43
imp 1661 43
imp 1659 366
imp 1663 43
imp 1664 43
= 9 0
= 53 1658
imp 1667 363
imp 1668 43
imp 1669 43
imp 1666 1670
imp 1671 43
imp 1672 43
imp 1667 351
imp 1674 43
imp 1675 43
imp 1666 1676
imp 1677 43
imp 1673 1678
imp 1665 1679
imp 1662 1680
imp 1681 43
imp 1657 1682
imp 1683 43
imp 1684 43
imp 1563 1685
imp 1686 43
imp 1687 43
all 1688
imp 1689 43
imp 1558 1690
imp 59 1691
imp 1548 1692
imp 1546 1693
imp 1504 1694
imp 1024 1695
imp 1022 1696
imp 1489 1697
all 1698
all 1699
* 68 63
= 1701 0
* 90 90
+ 1703 1490
* 63 1276
* 68 1283
+ 1705 1706
+ 1704 1707
+ 1708 0
* 440 90
+ 1710 1273
* 68 1276
* 63 1283
+ 1712 1713
+ 1711 1714
+ 1715 36
= 1709 1716
+ 36 90
s 1718
+ 1719 1
= 1720 63
imp 1721 43
all 1722
imp 1723 43
s 5
+ 1725 1
= 1726 440
imp 1727 43
all 1728
imp 1729 43
v n17
* 1731 70
+ 1522 1732
+ 62 1733
+ 1734 0
* 1731 66
+ 1736 1518
+ 76 1737
+ 1738 36
= 1735 1739
+ 1517 1302
+ 1741 1
= 1742 93
imp 1743 43
all 1744
imp 1745 43
imp 89 1746
imp 1740 1747
imp 59 1748
imp 56 1749
all 1750
all 1751
all 1752
all 1753
imp 1754 43
imp 1730 1755
imp 1756 43
imp 1757 43
imp 1724 1758
imp 1759 43
imp 187 613
all 1761
all 1762
all 1763
imp 1764 43
imp 182 1765
imp 1766 43
imp 1767 43
imp 154 1768
imp 1769 43
imp 1770 43
all 1771
imp 1772 43
imp 1773 43
all 1774
imp 1775 43
imp 1776 386
imp 1777 43
imp 1778 43
imp 128 1779
imp 1780 43
imp 1781 43
all 1782
imp 1783 43
imp 82 1784
imp 59 1785
imp 56 1786
imp 1760 1787
imp 1717 1788
imp 8 1789
imp 1274 1790
imp 1702 1791
all 1792
all 1793
all 1794
* 524 68
= 1796 0
* 440 14
= 1798 0
* 63 63
+ 1800 1703
+ 1490 21
* 68 1802
* 14 440
+ 1804 1798
* 524 1805
+ 1803 1806
+ 1801 1807
+ 1808 0
* 90 63
+ 1810 1488
* 524 1802
* 68 1805
+ 1812 1813
+ 1811 1814
+ 1815 36
= 1809 1816
+ 36 63
s 1818
+ 1819 1
= 1820 68
imp 1821 43
all 1822
imp 1823 43
= 48 90
imp 1825 43
all 1826
imp 1827 43
* 248 70
+ 1736 1829
+ 62 1830
+ 1831 0
* 248 66
+ 1833 1732
+ 76 1834
+ 1835 36
= 1832 1836
+ 1731 1517
+ 1838 1
= 1839 93
imp 1840 43
all 1841
imp 1842 43
imp 89 1843
imp 1837 1844
imp 59 1845
imp 56 1846
all 1847
all 1848
all 1849
all 1850
imp 1851 43
imp 1828 1852
imp 1853 43
imp 1854 43
imp 1824 1855
imp 1856 43
+ 568 249
* 759 1858
+ 560 254
* 534 1860
+ 1859 1861
+ 758 1862
+ 1863 54
* 534 1858
* 759 1860
+ 1865 1866
+ 768 1867
+ 1868 53
= 1864 1869
+ 548 270
+ 1871 777
+ 1872 1
+ 532 278
+ 1874 782
+ 1875 57
= 1873 1876
imp 1877 43
imp 59 1878
imp 1879 43
imp 1880 43
imp 1870 1881
imp 1882 43
imp 1883 43
imp 56 1884
imp 1885 43
imp 1886 43
imp 239 1887
imp 1888 43
imp 1889 43
imp 230 1890
imp 1891 43
imp 1892 43
all 1893
imp 1894 43
imp 1895 43
all 1896
imp 1897 43
imp 1898 43
all 1899
imp 1900 43
imp 1901 43
all 1902
imp 1903 43
imp 1904 43
all 1905
imp 1906 43
imp 1907 43
all 1908
imp 1909 43
imp 1910 43
all 1911
imp 1912 43
imp 1913 43
all 1914
imp 1915 43
imp 222 1916
imp 204 1917
imp 187 1918
all 1919
all 1920
all 1921
imp 1922 43
imp 182 1923
imp 1924 43
imp 1925 43
imp 154 1926
imp 1927 43
imp 1928 43
all 1929
imp 1930 43
imp 1931 43
all 1932
imp 1933 43
imp 1934 386
imp 1935 43
imp 1936 43
imp 128 1937
imp 1938 43
imp 1939 43
all 1940
imp 1941 43
imp 1066 1942
imp 59 1943
imp 56 1944
imp 1857 1945
imp 1817 1946
imp 1799 1947
imp 1489 1948
imp 1797 1949
all 1950
all 1951
all 1952
all 1953
* 1302 524
= 1955 0
* 68 68
+ 1957 1800
* 524 22
* 1302 25
+ 1959 1960
+ 1958 1961
+ 1962 0
* 63 68
+ 1964 1701
* 1302 22
* 524 25
+ 1966 1967
+ 1965 1968
+ 1969 36
= 1963 1970
+ 36 68
s 1972
+ 1973 1
= 1974 524
imp 1975 43
all 1976
imp 1977 43
* 246 70
+ 1833 1979
+ 62 1980
+ 1981 0
* 246 66
+ 1983 1829
+ 76 1984
+ 1985 36
= 1982 1986
+ 248 1731
+ 1988 1
= 1989 93
imp 1990 43
all 1991
imp 1992 43
imp 89 1993
imp 1987 1994
imp 59 1995
imp 56 1996
all 1997
all 1998
all 1999
all 2000
imp 2001 43
imp 52 2002
imp 2003 43
imp 2004 43
imp 1978 2005
imp 2006 43
+ 881 767
* 847 250
* 759 255
+ 2009 2010
+ 2008 2011
+ 2012 54
+ 873 757
* 759 250
* 847 255
+ 2015 2016
+ 2014 2017
+ 2018 53
= 2013 2019
+ 857 781
+ 271 2021
+ 2022 1
+ 852 776
+ 279 2024
+ 2025 57
= 2023 2026
imp 2027 43
imp 59 2028
imp 2029 43
imp 2030 43
imp 2020 2031
imp 2032 43
imp 2033 43
imp 56 2034
imp 2035 43
imp 2036 43
imp 239 2037
imp 2038 43
imp 2039 43
imp 230 2040
imp 2041 43
imp 2042 43
all 2043
imp 2044 43
imp 2045 43
all 2046
imp 2047 43
imp 2048 43
all 2049
imp 2050 43
imp 2051 43
all 2052
imp 2053 43
imp 2054 43
all 2055
imp 2056 43
imp 2057 43
all 2058
imp 2059 43
imp 2060 43
all 2061
imp 2062 43
imp 2063 43
all 2064
imp 2065 43
imp 222 2066
imp 204 2067
imp 187 2068
all 2069
all 2070
all 2071
imp 2072 43
imp 182 2073
imp 2074 43
imp 2075 43
imp 154 2076
imp 2077 43
imp 2078 43
all 2079
imp 2080 43
imp 2081 43
all 2082
imp 2083 43
imp 2084 386
imp 2085 43
imp 2086 43
imp 128 2087
imp 2088 43
imp 2089 43
all 2090
imp 2091 43
imp 1311 2092
imp 59 2093
imp 56 2094
imp 2007 2095
imp 1971 2096
imp 16 2097
imp 1702 2098
imp 1956 2099
all 2100
all 2101
all 2102
all 2103
all 2104
* 1517 1302
= 2106 0
* 524 10
= 2108 0
* 524 524
+ 2110 18
* 1517 25
+ 1966 2112
+ 2111 2113
+ 2114 0
* 10 524
+ 2116 2108
* 1517 22
+ 2118 1960
+ 2117 2119
+ 2120 36
= 2115 2121
= 41 1302
imp 2123 43
all 2124
imp 2125 43
* 242 70
+ 1983 2127
+ 62 2128
+ 2129 0
* 242 66
+ 2131 1979
+ 76 2132
+ 2133 36
= 2130 2134
+ 246 90
+ 2136 1
= 2137 93
imp 2138 43
all 2139
imp 2140 43
imp 89 2141
imp 2135 2142
imp 59 2143
imp 56 2144
all 2145
all 2146
all 2147
all 2148
imp 2149 43
imp 52 2150
imp 2151 43
imp 2152 43
imp 2126 2153
imp 2154 43
+ 872 243
* 845 250
+ 2157 2016
+ 2156 2158
+ 2159 54
+ 880 261
* 845 255
+ 2009 2162
+ 2161 2163
+ 2164 53
= 2160 2165
+ 851 273
+ 271 2167
+ 2168 1
+ 856 281
+ 279 2170
+ 2171 57
= 2169 2172
imp 2173 43
imp 59 2174
imp 2175 43
imp 2176 43
imp 2166 2177
imp 2178 43
imp 2179 43
imp 56 2180
imp 2181 43
imp 2182 43
imp 239 2183
imp 2184 43
imp 2185 43
imp 230 2186
imp 2187 43
imp 2188 43
all 2189
imp 2190 43
imp 2191 43
all 2192
imp 2193 43
imp 2194 43
all 2195
imp 2196 43
imp 2197 43
all 2198
imp 2199 43
imp 2200 43
all 2201
imp 2202 43
imp 2203 43
all 2204
imp 2205 43
imp 2206 43
all 2207
imp 2208 43
imp 2209 43
all 2210
imp 2211 43
imp 222 2212
imp 204 2213
imp 187 2214
all 2215
all 2216
all 2217
imp 2218 43
imp 182 2219
imp 2220 43
imp 2221 43
imp 154 2222
imp 2223 43
imp 2224 43
all 2225
imp 2226 43
imp 2227 43
all 2228
imp 2229 43
imp 2230 386
imp 2231 43
imp 2232 43
imp 128 2233
imp 2234 43
imp 2235 43
all 2236
imp 2237 43
imp 1526 2238
imp 59 2239
imp 56 2240
imp 2155 2241
imp 2122 2242
imp 16 2243
imp 2109 2244
imp 2107 2245
all 2246
all 2247
all 2248
all 2249
all 2250
all 2251
* 1731 1517
= 2253 0
* 1731 25
+ 2118 2255
+ 19 2256
+ 2257 0
* 1731 22
+ 2259 2112
+ 31 2260
+ 2261 36
= 2258 2262
* 240 70
+ 2131 2264
+ 62 2265
+ 2266 0
* 240 66
+ 2268 2127
+ 76 2269
+ 2270 36
= 2267 2271
imp 2272 98
imp 59 2273
imp 56 2274
all 2275
all 2276
all 2277
all 2278
imp 2279 43
imp 52 2280
imp 2281 43
imp 2282 43
imp 46 2283
imp 2284 43
* 855 250
+ 2286 2162
+ 244 2287
+ 2288 54
* 855 255
+ 2157 2290
+ 262 2291
+ 2292 53
= 2289 2293
imp 2294 289
imp 2295 43
imp 2296 43
imp 56 2297
imp 2298 43
imp 2299 43
imp 239 2300
imp 2301 43
imp 2302 43
imp 230 2303
imp 2304 43
imp 2305 43
all 2306
imp 2307 43
imp 2308 43
all 2309
imp 2310 43
imp 2311 43
all 2312
imp 2313 43
imp 2314 43
all 2315
imp 2316 43
imp 2317 43
all 2318
imp 2319 43
imp 2320 43
all 2321
imp 2322 43
imp 2323 43
all 2324
imp 2325 43
imp 2326 43
all 2327
imp 2328 43
imp 222 2329
imp 204 2330
imp 187 2331
all 2332
all 2333
all 2334
imp 2335 43
imp 182 2336
imp 2337 43
imp 2338 43
imp 154 2339
imp 2340 43
imp 2341 43
all 2342
imp 2343 43
imp 2344 43
all 2345
imp 2346 43
imp 2347 386
imp 2348 43
imp 2349 43
imp 128 2350
imp 2351 43
imp 2352 43
all 2353
imp 2354 43
imp 1740 2355
imp 59 2356
imp 56 2357
imp 2285 2358
imp 2263 2359
imp 16 2360
imp 12 2361
imp 2254 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
* 248 6
= 2371 0
* 248 25
+ 23 2373
+ 19 2374
+ 2375 0
* 248 22
+ 2377 33
+ 31 2378
+ 2379 36
= 2376 2380
* 252 70
+ 67 2382
+ 62 2383
+ 2384 0
* 252 66
+ 2386 78
+ 76 2387
+ 2388 36
= 2385 2389
imp 2390 98
imp 59 2391
imp 56 2392
all 2393
all 2394
all 2395
all 2396
imp 2397 43
imp 52 2398
imp 2399 43
imp 2400 43
imp 46 2401
imp 2402 43
+ 112 1829
+ 62 2404
+ 2405 0
+ 1833 118
+ 76 2407
+ 2408 36
= 2406 2409
* 850 250
+ 2411 256
+ 244 2412
+ 2413 54
* 850 255
+ 263 2415
+ 262 2416
+ 2417 53
= 2414 2418
imp 2419 289
imp 2420 43
imp 2421 43
imp 56 2422
imp 2423 43
imp 2424 43
imp 239 2425
imp 2426 43
imp 2427 43
imp 230 2428
imp 2429 43
imp 2430 43
all 2431
imp 2432 43
imp 2433 43
all 2434
imp 2435 43
imp 2436 43
all 2437
imp 2438 43
imp 2439 43
all 2440
imp 2441 43
imp 2442 43
all 2443
imp 2444 43
imp 2445 43
all 2446
imp 2447 43
imp 2448 43
all 2449
imp 2450 43
imp 2451 43
all 2452
imp 2453 43
imp 222 2454
imp 204 2455
imp 187 2456
all 2457
all 2458
all 2459
imp 2460 43
imp 182 2461
imp 2462 43
imp 2463 43
imp 154 2464
imp 2465 43
imp 2466 43
all 2467
imp 2468 43
imp 2469 43
all 2470
imp 2471 43
imp 2472 386
imp 2473 43
imp 2474 43
imp 128 2475
imp 2476 43
imp 2477 43
all 2478
imp 2479 43
imp 2410 2480
imp 59 2481
imp 56 2482
imp 2403 2483
imp 2381 2484
imp 16 2485
imp 12 2486
imp 2372 2487
all 2488
all 2489
all 2490
all 2491
all 2492
all 2493
all 2494
all 2495
mp 412 1018 1018
spec 411 5 2497
spec 2496 6 2498
spec 2370 9 2499
spec 2252 10 2500
spec 2105 13 2501
spec 1954 14 2502
spec 1795 53 2503
spec 1700 54 2504
spec 1487 57 2505
spec 1272 1 2506
mp 8 2507 1018
mp 12 2508 1018
mp 16 2509 1018
mp 38 2510 1018
mp 111 2511 1018
mp 56 2512 1018
mp 59 2513 1018
mp 122 2514 1018
* 847 561
* 759 569
+ 2516 2517
+ 2008 2518
+ 2519 54
* 759 561
* 847 569
+ 2521 2522
+ 2014 2523
+ 2524 53
= 2520 2525
+ 533 2021
+ 2527 1
+ 549 2024
+ 2529 57
= 2528 2530
imp 2531 43
imp 59 2532
imp 2533 43
imp 2534 43
imp 2526 2535
imp 2536 43
imp 2537 43
imp 56 2538
imp 2539 43
imp 2540 43
imp 239 2541
imp 2542 43
imp 2543 43
imp 230 2544
imp 2545 43
imp 2546 43
all 2547
imp 2548 43
imp 2549 43
all 2550
imp 2551 43
imp 2552 43
all 2553
imp 2554 43
imp 2555 43
all 2556
imp 2557 43
imp 2558 43
all 2559
imp 2560 43
imp 2561 43
all 2562
imp 2563 43
imp 2564 43
all 2565
imp 2566 43
imp 2567 43
all 2568
imp 2569 43
imp 222 2570
imp 204 2571
imp 756 2572
all 2573
all 2574
all 2575
imp 2576 43
imp 752 2577
imp 2578 43
imp 2579 43
imp 154 2580
imp 2581 43
imp 2582 43
all 2583
imp 2584 43
imp 2585 43
all 2586
imp 2587 43
imp 370 2588
* 9 855
+ 2590 863
v n33
+ 884 856
* 2592 2593
+ 876 851
* 850 2595
+ 2594 2596
+ 2591 2597
+ 2598 54
* 10 855
+ 2600 846
* 850 2593
* 2592 2595
+ 2602 2603
+ 2601 2604
+ 2605 53
= 2599 2606
+ 864 880
* 13 855
+ 2609 883
+ 2608 2610
+ 2611 1
+ 848 872
* 14 855
+ 2614 875
+ 2613 2615
+ 2616 57
= 2612 2617
imp 2618 43
imp 59 2619
imp 2620 43
imp 2621 43
imp 2607 2622
imp 2623 43
imp 2624 43
imp 56 2625
imp 2626 43
imp 2627 43
imp 239 2628
imp 2629 43
imp 2630 43
imp 230 2631
imp 2632 43
imp 2633 43
all 2634
imp 2635 43
imp 2636 43
all 2637
imp 2638 43
imp 2639 43
all 2640
imp 2641 43
imp 2642 43
all 2643
imp 2644 43
imp 2645 43
all 2646
imp 2647 43
imp 2648 43
all 2649
imp 2650 43
imp 2651 43
all 2652
imp 2653 43
imp 2654 43
all 2655
imp 2656 43
imp 222 2657
imp 204 2658
imp 528 2659
all 2660
all 2661
all 2662
imp 2663 43
imp 523 2664
imp 2665 43
imp 2666 43
imp 154 2667
imp 2668 43
imp 2669 43
all 2670
imp 2671 43
imp 2672 43
all 2673
imp 2674 43
imp 2675 709
all 2676
all 2677
all 2678
all 2679
imp 507 2680
imp 844 2681
imp 2682 43
imp 2589 2683
imp 2684 43
= 440 53
= 6 57
imp 972 43
imp 2687 2688
imp 2689 43
imp 2690 43
imp 970 2691
imp 2692 43
imp 2693 43
imp 2686 2694
imp 2695 43
imp 2696 43
= 440 54
= 6 1
imp 958 43
imp 2699 2700
imp 2701 43
imp 2702 43
imp 956 2703
imp 2704 43
imp 2705 43
imp 2698 2706
imp 2707 43
imp 2697 2708
imp 2709 43
imp 2685 2710
imp 2711 43
imp 2712 43
imp 16 2713
imp 2714 43
imp 2715 43
all 2716
imp 2717 43
imp 2718 43
all 2719
imp 2720 43
imp 2721 43
all 2722
imp 2723 43
imp 2724 43
all 2725
imp 2726 43
imp 2727 43
all 2728
imp 2729 43
imp 2730 43
all 2731
imp 2732 43
* 0 14
= 2734 0
imp 484 826
all 2736
all 2737
all 2738
imp 2739 43
imp 682 2740
imp 2741 43
imp 2742 43
imp 154 2743
imp 2744 43
imp 2745 43
all 2746
imp 2747 43
imp 2748 43
all 2749
imp 2750 43
imp 370 2751
imp 502 951
imp 2753 43
imp 2752 2754
imp 2755 43
imp 2756 984
imp 2757 43
imp 2758 43
imp 2735 2759
imp 2760 43
imp 2761 43
all 2762
imp 2763 43
imp 2764 43
all 2765
imp 2766 43
imp 2767 43
all 2768
imp 2769 43
imp 2770 43
all 2771
imp 2772 43
imp 2773 43
all 2774
imp 2775 43
spec 2731 0 1018
imp 370 698
* 855 2021
* 845 2024
+ 2779 2780
+ 2608 2781
+ 2782 54
* 845 2021
* 855 2024
+ 2784 2785
+ 2613 2786
+ 2787 53
= 2783 2788
+ 2008 2593
+ 2790 1
+ 2014 2595
+ 2792 57
= 2791 2793
imp 2794 43
imp 59 2795
imp 2796 43
imp 2797 43
imp 2789 2798
imp 2799 43
imp 2800 43
imp 56 2801
imp 2802 43
imp 2803 43
imp 239 2804
imp 2805 43
imp 2806 43
imp 230 2807
imp 2808 43
imp 2809 43
all 2810
imp 2811 43
imp 2812 43
all 2813
imp 2814 43
imp 2815 43
all 2816
imp 2817 43
imp 2818 43
all 2819
imp 2820 43
imp 2821 43
all 2822
imp 2823 43
imp 2824 43
all 2825
imp 2826 43
imp 2827 43
all 2828
imp 2829 43
imp 2830 43
all 2831
imp 2832 43
imp 222 2833
imp 204 2834
imp 528 2835
all 2836
all 2837
all 2838
imp 2839 43
imp 523 2840
imp 2841 43
imp 2842 43
imp 154 2843
imp 2844 43
imp 2845 43
all 2846
imp 2847 43
imp 2848 43
all 2849
imp 2850 43
imp 2851 709
all 2852
all 2853
all 2854
all 2855
imp 507 2856
imp 502 2857
imp 2858 43
imp 2778 2859
imp 2860 43
= 9 54
imp 699 43
imp 973 2863
imp 2864 43
imp 2865 43
imp 2862 2866
imp 2867 43
imp 2868 43
imp 971 2869
imp 2870 43
imp 2871 43
imp 959 634
imp 2873 43
imp 2874 43
imp 630 2875
imp 2876 43
imp 2877 43
imp 957 2878
imp 2879 43
imp 2872 2880
imp 2881 43
imp 2861 2882
imp 2883 43
imp 2884 43
imp 2735 2885
imp 2886 43
imp 2887 43
all 2888
imp 2889 43
imp 2890 43
all 2891
imp 2892 43
imp 2893 43
all 2894
imp 2895 43
imp 2896 43
all 2897
imp 2898 43
spec 2774 1 1018
* 0 53
= 2901 0
+ 440 5
+ 2903 13
* 2904 2904
+ 2905 2903
+ 2906 418
* 2907 2907
+ 2908 2906
s 2909
+ 2910 1
= 2911 141
imp 2912 43
all 2913
imp 2914 43
+ 146 2909
= 54 2916
imp 2917 43
all 2918
imp 2919 43
imp 2920 43
imp 2915 2921
imp 2922 43
imp 484 1641
all 2924
all 2925
all 2926
imp 2927 43
imp 2923 2928
imp 2929 43
imp 2930 43
imp 154 2931
imp 2932 43
imp 2933 43
all 2934
imp 2935 43
imp 2936 43
all 2937
imp 2938 43
imp 344 2939
= 503 14
imp 2941 43
all 2942
imp 2943 43
s 440
* 2945 57
s 2946
= 423 2947
imp 2948 43
all 2949
imp 2950 43
* 1 2947
+ 2952 421
= 54 2953
imp 2954 43
all 2955
imp 2956 43
imp 2957 43
imp 2951 2958
imp 2959 43
= 183 68
imp 2961 43
all 2962
imp 2963 43
* 845 777
* 847 782
+ 2965 2966
+ 874 2967
+ 2968 54
* 847 777
* 845 782
+ 2970 2971
+ 882 2972
+ 2973 53
= 2969 2974
+ 758 853
+ 2976 1
+ 768 858
+ 2978 57
= 2977 2979
imp 2980 43
imp 59 2981
imp 2982 43
imp 2983 43
imp 2975 2984
imp 2985 43
imp 2986 43
imp 56 2987
imp 2988 43
imp 2989 43
imp 239 2990
imp 2991 43
imp 2992 43
imp 230 2993
imp 2994 43
imp 2995 43
all 2996
imp 2997 43
imp 2998 43
all 2999
imp 3000 43
imp 3001 43
all 3002
imp 3003 43
imp 3004 43
all 3005
imp 3006 43
imp 3007 43
all 3008
imp 3009 43
imp 3010 43
all 3011
imp 3012 43
imp 3013 43
all 3014
imp 3015 43
imp 3016 43
all 3017
imp 3018 43
imp 222 3019
imp 204 3020
imp 2964 3021
all 3022
all 3023
all 3024
imp 3025 43
imp 2960 3026
imp 3027 43
imp 3028 43
imp 154 3029
imp 3030 43
imp 3031 43
all 3032
imp 3033 43
imp 3034 43
all 3035
imp 3036 43
+ 90 440
= 3038 53
imp 3039 707
imp 3040 43
imp 3037 3041
all 3042
all 3043
all 3044
all 3045
imp 2944 3046
imp 502 3047
imp 3048 43
imp 2940 3049
imp 3050 43
= 9 155
imp 632 43
imp 633 3053
imp 3054 43
imp 3055 43
imp 631 3056
imp 3057 43
imp 3058 43
imp 3052 3059
imp 3060 43
imp 3061 43
= 10 155
imp 3063 704
imp 3064 43
imp 3065 43
imp 2862 3066
imp 3067 43
imp 3062 3068
imp 3069 43
imp 3051 3070
imp 3071 43
imp 3072 43
imp 2902 3073
imp 3074 43
imp 3075 43
all 3076
imp 3077 43
imp 3078 43
all 3079
imp 3080 43
imp 3081 43
all 3082
imp 3083 43
spec 2897 93 1018
* 0 54
= 3086 0
+ 1350 418
* 3088 3088
+ 3089 1350
s 3090
+ 3091 1
= 3092 141
imp 3093 43
all 3094
imp 3095 43
+ 146 3090
= 54 3097
imp 3098 43
all 3099
imp 3100 43
imp 3101 43
imp 3096 3102
imp 3103 43
imp 484 1424
all 3105
all 3106
all 3107
imp 3108 43
imp 3104 3109
imp 3110 43
imp 3111 43
imp 154 3112
imp 3113 43
imp 3114 43
all 3115
imp 3116 43
imp 3117 43
all 3118
imp 3119 43
imp 358 3120
= 503 53
imp 3122 43
all 3123
imp 3124 43
* 1725 57
s 3126
= 423 3127
imp 3128 43
all 3129
imp 3130 43
* 1 3127
+ 3132 421
= 54 3133
imp 3134 43
all 3135
imp 3136 43
imp 3137 43
imp 3131 3138
imp 3139 43
= 183 63
imp 3141 43
all 3142
imp 3143 43
imp 3144 2572
all 3145
all 3146
all 3147
imp 3148 43
imp 3140 3149
imp 3150 43
imp 3151 43
imp 154 3152
imp 3153 43
imp 3154 43
all 3155
imp 3156 43
imp 3157 43
all 3158
imp 3159 43
= 2903 53
= 0 54
imp 3162 704
imp 3163 43
imp 3164 43
imp 3161 3165
imp 3166 43
imp 3160 3167
all 3168
all 3169
all 3170
all 3171
imp 3125 3172
imp 502 3173
imp 3174 43
imp 3121 3175
imp 3176 43
= 53 1
imp 3178 43
imp 700 3179
imp 3180 43
imp 3181 43
imp 844 3182
imp 3183 43
imp 3184 43
imp 1441 3185
imp 3186 43
imp 3187 43
= 53 57
imp 3189 43
imp 632 3190
imp 3191 43
imp 3192 43
imp 1455 3193
imp 3194 43
imp 3195 43
imp 1454 3196
imp 3197 43
imp 3188 3198
imp 3199 43
imp 3177 3200
imp 3201 43
imp 3202 43
imp 3087 3203
imp 3204 43
imp 3205 43
all 3206
imp 3207 43
imp 3208 43
all 3209
imp 3210 43
spec 3082 0 1018
* 0 57
= 3213 0
+ 0 53
* 3215 3215
+ 3216 0
+ 1115 3217
* 3218 3218
+ 3219 1115
s 3220
+ 3221 1
= 3222 141
imp 3223 43
all 3224
imp 3225 43
+ 146 3220
= 54 3227
imp 3228 43
all 3229
imp 3230 43
imp 3231 43
imp 3226 3232
imp 3233 43
imp 484 1201
all 3235
all 3236
all 3237
imp 3238 43
imp 3234 3239
imp 3240 43
imp 3241 43
imp 154 3242
imp 3243 43
imp 3244 43
all 3245
imp 3246 43
imp 3247 43
all 3248
imp 3249 43
imp 347 3250
= 503 54
imp 3252 43
all 3253
imp 3254 43
= 1347 53
= 0 1
imp 3257 701
imp 3258 43
imp 3259 43
imp 3162 3260
imp 3261 43
imp 3262 43
imp 3256 3263
imp 3264 43
imp 842 3265
all 3266
all 3267
all 3268
all 3269
imp 3255 3270
imp 502 3271
imp 3272 43
imp 3251 3273
imp 3274 43
= 54 1
imp 3276 43
imp 344 3277
imp 3278 43
imp 3279 43
imp 370 3280
imp 3281 43
imp 3282 43
imp 1218 3283
imp 3284 43
imp 3285 43
imp 358 43
imp 3178 3287
imp 3288 43
imp 3289 43
imp 1241 3290
imp 3291 43
imp 3292 43
imp 844 3293
imp 3294 43
imp 3286 3295
imp 3296 43
imp 3275 3297
imp 3298 43
imp 3299 43
imp 3214 3300
imp 3301 43
imp 3302 43
all 3303
imp 3304 43
spec 3209 0 1018
= 1 0
+ 0 124
* 3308 3308
+ 3309 0
+ 158 3310
* 3311 3311
+ 3312 158
s 3313
+ 3314 1
= 3315 141
imp 3316 43
all 3317
imp 3318 43
+ 146 3313
= 54 3320
imp 3321 43
all 3322
imp 3323 43
imp 3324 43
imp 3319 3325
imp 3326 43
imp 3327 489
imp 3328 43
imp 3329 43
imp 154 3330
imp 3331 43
imp 3332 43
all 3333
imp 3334 43
imp 3335 43
all 3336
imp 3337 43
imp 3307 3338
= 503 57
imp 3340 43
all 3341
imp 3342 43
imp 444 613
all 3344
all 3345
all 3346
imp 3347 43
imp 439 3348
imp 3349 43
imp 3350 43
imp 154 3351
imp 3352 43
imp 3353 43
all 3354
imp 3355 43
imp 3356 43
all 3357
imp 3358 43
= 1112 53
= 414 57
imp 3361 43
imp 3257 3362
imp 3363 43
imp 3364 43
imp 3162 3365
imp 3366 43
imp 3367 43
imp 3360 3368
imp 3369 43
imp 3359 3370
all 3371
all 3372
all 3373
all 3374
imp 3343 3375
imp 502 3376
imp 3377 43
imp 3339 3378
imp 3379 43
imp 369 382
imp 3381 43
imp 3380 3382
imp 3383 43
imp 3384 43
imp 3 3385
imp 3386 43
spec 3303 345 1018
spec 3 1 1018
mp 3 1018 3389
+ 414 53
* 3391 3391
+ 3392 414
+ 1115 3393
* 3394 3394
+ 3395 1115
s 3396
+ 3397 1
s 14
* 3399 57
s 3400
= 3398 3401
imp 3402 43
all 3403
imp 3404 43
* 1 3401
+ 3406 3396
= 54 3407
imp 3408 43
all 3409
imp 3410 43
imp 3411 43
imp 3405 3412
imp 3413 43
= 183 9
imp 3415 43
all 3416
imp 3417 43
imp 3418 1201
all 3419
all 3420
all 3421
imp 3422 43
imp 3414 3423
imp 3424 43
imp 3425 43
imp 154 3426
imp 3427 43
imp 3428 43
all 3429
imp 3430 43
imp 3431 43
all 3432
imp 3433 43
+ 53 414
* 3435 3435
+ 3436 53
+ 1115 3437
* 3438 3438
+ 3439 1115
s 3440
+ 3441 1
= 3442 141
imp 3443 43
all 3444
imp 3445 43
+ 146 3440
= 54 3447
imp 3448 43
all 3449
imp 3450 43
imp 3451 43
imp 3446 3452
imp 3453 43
imp 3454 3239
imp 3455 43
imp 3456 43
imp 154 3457
imp 3458 43
imp 3459 43
all 3460
imp 3461 43
imp 3462 43
all 3463
imp 3464 43
imp 347 3465
= 155 57
imp 3467 43
imp 632 3468
imp 3469 43
imp 3470 43
imp 3162 3471
imp 3472 43
imp 3473 43
imp 3256 3474
imp 3475 43
imp 842 3476
all 3477
all 3478
all 3479
all 3480
imp 3255 3481
imp 502 3482
imp 3483 43
imp 3466 3484
imp 3485 43
imp 3434 3486
* 47 57
s 3488
= 3092 3489
imp 3490 43
all 3491
imp 3492 43
* 1 3489
+ 3494 3090
= 54 3495
imp 3496 43
all 3497
imp 3498 43
imp 3499 43
imp 3493 3500
imp 3501 43
= 183 6
imp 3503 43
all 3504
imp 3505 43
imp 3506 1424
all 3507
all 3508
all 3509
imp 3510 43
imp 3502 3511
imp 3512 43
imp 3513 43
imp 154 3514
imp 3515 43
imp 3516 43
all 3517
imp 3518 43
imp 3519 43
all 3520
imp 3521 43
+ 1350 463
* 3523 3523
+ 3524 1350
s 3525
+ 3526 1
= 3527 141
imp 3528 43
all 3529
imp 3530 43
+ 146 3525
= 54 3532
imp 3533 43
all 3534
imp 3535 43
imp 3536 43
imp 3531 3537
imp 3538 43
imp 3539 3109
imp 3540 43
imp 3541 43
imp 154 3542
imp 3543 43
imp 3544 43
all 3545
imp 3546 43
imp 3547 43
all 3548
imp 3549 43
imp 358 3550
imp 3162 637
imp 3552 43
imp 3553 43
imp 3161 3554
imp 3555 43
imp 3160 3556
all 3557
all 3558
all 3559
all 3560
imp 3125 3561
imp 502 3562
imp 3563 43
imp 3551 3564
imp 3565 43
imp 3522 3566
all 3567
* 1052 57
s 3569
= 2911 3570
imp 3571 43
all 3572
imp 3573 43
* 1 3570
+ 3575 2909
= 54 3576
imp 3577 43
all 3578
imp 3579 43
imp 3580 43
imp 3574 3581
imp 3582 43
= 183 5
imp 3584 43
all 3585
imp 3586 43
imp 3587 1641
all 3588
all 3589
all 3590
imp 3591 43
imp 3583 3592
imp 3593 43
imp 3594 43
imp 154 3595
imp 3596 43
imp 3597 43
all 3598
imp 3599 43
imp 3600 43
all 3601
imp 3602 43
+ 2906 463
* 3604 3604
+ 3605 2906
s 3606
+ 3607 1
= 3608 141
imp 3609 43
all 3610
imp 3611 43
+ 146 3606
= 54 3613
imp 3614 43
all 3615
imp 3616 43
imp 3617 43
imp 3612 3618
imp 3619 43
imp 3620 2928
imp 3621 43
imp 3622 43
imp 154 3623
imp 3624 43
imp 3625 43
all 3626
imp 3627 43
imp 3628 43
all 3629
imp 3630 43
imp 344 3631
imp 3039 640
imp 3633 43
imp 3037 3634
all 3635
all 3636
all 3637
all 3638
imp 2944 3639
imp 502 3640
imp 3641 43
imp 3632 3642
imp 3643 43
imp 3603 3644
all 3645
all 3646
imp 480 687
imp 3648 43
imp 3649 43
imp 154 3650
imp 3651 43
imp 3652 43
all 3653
imp 3654 43
imp 3655 43
all 3656
imp 3657 43
imp 370 3658
imp 2851 642
all 3660
all 3661
all 3662
all 3663
imp 507 3664
imp 502 3665
imp 3666 43
imp 3659 3667
imp 3668 43
imp 3359 3669
all 3670
all 3671
all 3672
imp 444 826
all 3674
all 3675
all 3676
imp 3677 43
imp 439 3678
imp 3679 43
imp 3680 43
imp 154 3681
imp 3682 43
imp 3683 43
all 3684
imp 3685 43
imp 3686 43
all 3687
imp 3688 43
imp 480 2740
imp 3690 43
imp 3691 43
imp 154 3692
imp 3693 43
imp 3694 43
all 3695
imp 3696 43
imp 3697 43
all 3698
imp 3699 43
imp 370 3700
imp 945 642
all 3702
all 3703
all 3704
all 3705
imp 507 3706
imp 502 3707
imp 3708 43
imp 3701 3709
imp 3710 43
imp 3689 3711
all 3712
all 3713
all 3714
all 3715
+ 559 249
* 847 3717
+ 567 254
* 759 3719
+ 3718 3720
+ 2008 3721
+ 3722 54
* 759 3717
* 847 3719
+ 3724 3725
+ 2014 3726
+ 3727 53
= 3723 3728
+ 530 270
+ 3730 2021
+ 3731 1
+ 547 278
+ 3733 2024
+ 3734 57
= 3732 3735
imp 3736 43
imp 59 3737
imp 3738 43
imp 3739 43
imp 3729 3740
imp 3741 43
imp 3742 43
imp 56 3743
imp 3744 43
imp 3745 43
imp 239 3746
imp 3747 43
imp 3748 43
imp 230 3749
imp 3750 43
imp 3751 43
all 3752
imp 3753 43
imp 3754 43
all 3755
imp 3756 43
imp 3757 43
all 3758
imp 3759 43
imp 3760 43
all 3761
imp 3762 43
imp 3763 43
all 3764
imp 3765 43
imp 3766 43
all 3767
imp 3768 43
imp 3769 43
all 3770
imp 3771 43
imp 3772 43
all 3773
imp 3774 43
imp 222 3775
imp 204 3776
imp 444 3777
all 3778
all 3779
all 3780
imp 3781 43
imp 439 3782
imp 3783 43
imp 3784 43
imp 154 3785
imp 3786 43
imp 3787 43
all 3788
imp 3789 43
imp 3790 43
all 3791
imp 3792 43
imp 484 3777
all 3794
all 3795
all 3796
imp 3797 43
imp 480 3798
imp 3799 43
imp 3800 43
imp 154 3801
imp 3802 43
imp 3803 43
all 3804
imp 3805 43
imp 3806 43
all 3807
imp 3808 43
imp 370 3809
+ 884 536
* 2592 3811
+ 876 541
* 850 3813
+ 3812 3814
+ 2591 3815
+ 3816 54
* 850 3811
* 2592 3813
+ 3818 3819
+ 2601 3820
+ 3821 53
= 3817 3822
+ 864 557
+ 3824 2610
+ 3825 1
+ 848 565
+ 3827 2615
+ 3828 57
= 3826 3829
imp 3830 43
imp 59 3831
imp 3832 43
imp 3833 43
imp 3823 3834
imp 3835 43
imp 3836 43
imp 56 3837
imp 3838 43
imp 3839 43
imp 239 3840
imp 3841 43
imp 3842 43
imp 230 3843
imp 3844 43
imp 3845 43
all 3846
imp 3847 43
imp 3848 43
all 3849
imp 3850 43
imp 3851 43
all 3852
imp 3853 43
imp 3854 43
all 3855
imp 3856 43
imp 3857 43
all 3858
imp 3859 43
imp 3860 43
all 3861
imp 3862 43
imp 3863 43
all 3864
imp 3865 43
imp 3866 43
all 3867
imp 3868 43
imp 222 3869
imp 204 3870
imp 528 3871
all 3872
all 3873
all 3874
imp 3875 43
imp 523 3876
imp 3877 43
imp 3878 43
imp 154 3879
imp 3880 43
imp 3881 43
all 3882
imp 3883 43
imp 3884 43
all 3885
imp 3886 43
imp 3887 642
all 3888
all 3889
all 3890
all 3891
imp 507 3892
imp 502 3893
imp 3894 43
imp 3810 3895
imp 3896 43
imp 3793 3897
all 3898
all 3899
all 3900
all 3901
all 3902
+ 874 2158
+ 3904 54
+ 882 2163
+ 3906 53
= 3905 3907
+ 271 853
+ 3909 1
+ 279 858
+ 3911 57
= 3910 3912
imp 3913 43
imp 59 3914
imp 3915 43
imp 3916 43
imp 3908 3917
imp 3918 43
imp 3919 43
imp 56 3920
imp 3921 43
imp 3922 43
imp 239 3923
imp 3924 43
imp 3925 43
imp 230 3926
imp 3927 43
imp 3928 43
all 3929
imp 3930 43
imp 3931 43
all 3932
imp 3933 43
imp 3934 43
all 3935
imp 3936 43
imp 3937 43
all 3938
imp 3939 43
imp 3940 43
all 3941
imp 3942 43
imp 3943 43
all 3944
imp 3945 43
imp 3946 43
all 3947
imp 3948 43
imp 3949 43
all 3950
imp 3951 43
imp 222 3952
imp 204 3953
imp 444 3954
all 3955
all 3956
all 3957
imp 3958 43
imp 439 3959
imp 3960 43
imp 3961 43
imp 154 3962
imp 3963 43
imp 3964 43
all 3965
imp 3966 43
imp 3967 43
all 3968
imp 3969 43
imp 484 3954
all 3971
all 3972
all 3973
imp 3974 43
imp 480 3975
imp 3976 43
imp 3977 43
imp 154 3978
imp 3979 43
imp 3980 43
all 3981
imp 3982 43
imp 3983 43
all 3984
imp 3985 43
imp 370 3986
* 9 850
+ 3988 2600
v n34
* 3990 537
* 2592 542
+ 3991 3992
+ 3989 3993
+ 3994 54
* 10 850
+ 3996 2590
* 2592 537
* 3990 542
+ 3998 3999
+ 3997 4000
+ 4001 53
= 3995 4002
* 13 850
+ 4004 2614
+ 558 4005
+ 4006 1
* 14 850
+ 4008 2609
+ 566 4009
+ 4010 57
= 4007 4011
imp 4012 43
imp 59 4013
imp 4014 43
imp 4015 43
imp 4003 4016
imp 4017 43
imp 4018 43
imp 56 4019
imp 4020 43
imp 4021 43
imp 239 4022
imp 4023 43
imp 4024 43
imp 230 4025
imp 4026 43
imp 4027 43
all 4028
imp 4029 43
imp 4030 43
all 4031
imp 4032 43
imp 4033 43
all 4034
imp 4035 43
imp 4036 43
all 4037
imp 4038 43
imp 4039 43
all 4040
imp 4041 43
imp 4042 43
all 4043
imp 4044 43
imp 4045 43
all 4046
imp 4047 43
imp 4048 43
all 4049
imp 4050 43
imp 222 4051
imp 204 4052
imp 528 4053
all 4054
all 4055
all 4056
imp 4057 43
imp 523 4058
imp 4059 43
imp 4060 43
imp 154 4061
imp 4062 43
imp 4063 43
all 4064
imp 4065 43
imp 4066 43
all 4067
imp 4068 43
imp 4069 642
all 4070
all 4071
all 4072
all 4073
imp 507 4074
imp 502 4075
imp 4076 43
imp 3987 4077
imp 4078 43
imp 3970 4079
all 4080
all 4081
all 4082
all 4083
all 4084
all 4085
+ 864 243
+ 4087 2287
+ 4088 54
+ 848 261
+ 4090 2291
+ 4091 53
= 4089 4092
+ 884 273
+ 271 4094
+ 4095 1
+ 876 281
+ 279 4097
+ 4098 57
= 4096 4099
imp 4100 43
imp 59 4101
imp 4102 43
imp 4103 43
imp 4093 4104
imp 4105 43
imp 4106 43
imp 56 4107
imp 4108 43
imp 4109 43
imp 239 4110
imp 4111 43
imp 4112 43
imp 230 4113
imp 4114 43
imp 4115 43
all 4116
imp 4117 43
imp 4118 43
all 4119
imp 4120 43
imp 4121 43
all 4122
imp 4123 43
imp 4124 43
all 4125
imp 4126 43
imp 4127 43
all 4128
imp 4129 43
imp 4130 43
all 4131
imp 4132 43
imp 4133 43
all 4134
imp 4135 43
imp 4136 43
all 4137
imp 4138 43
imp 222 4139
imp 204 4140
imp 444 4141
all 4142
all 4143
all 4144
imp 4145 43
imp 439 4146
imp 4147 43
imp 4148 43
imp 154 4149
imp 4150 43
imp 4151 43
all 4152
imp 4153 43
imp 4154 43
all 4155
imp 4156 43
imp 484 4141
all 4158
all 4159
all 4160
imp 4161 43
imp 480 4162
imp 4163 43
imp 4164 43
imp 154 4165
imp 4166 43
imp 4167 43
all 4168
imp 4169 43
imp 4170 43
all 4171
imp 4172 43
imp 370 4173
* 9 2592
+ 4175 532
v n35
* 4177 537
+ 4178 3999
+ 4176 4179
+ 4180 54
* 10 2592
+ 4182 548
* 4177 542
+ 3991 4184
+ 4183 4185
+ 4186 53
= 4181 4187
* 13 2592
+ 4189 560
+ 558 4190
+ 4191 1
* 14 2592
+ 4193 568
+ 566 4194
+ 4195 57
= 4192 4196
imp 4197 43
imp 59 4198
imp 4199 43
imp 4200 43
imp 4188 4201
imp 4202 43
imp 4203 43
imp 56 4204
imp 4205 43
imp 4206 43
imp 239 4207
imp 4208 43
imp 4209 43
imp 230 4210
imp 4211 43
imp 4212 43
all 4213
imp 4214 43
imp 4215 43
all 4216
imp 4217 43
imp 4218 43
all 4219
imp 4220 43
imp 4221 43
all 4222
imp 4223 43
imp 4224 43
all 4225
imp 4226 43
imp 4227 43
all 4228
imp 4229 43
imp 4230 43
all 4231
imp 4232 43
imp 4233 43
all 4234
imp 4235 43
imp 222 4236
imp 204 4237
imp 528 4238
all 4239
all 4240
all 4241
imp 4242 43
imp 523 4243
imp 4244 43
imp 4245 43
imp 154 4246
imp 4247 43
imp 4248 43
all 4249
imp 4250 43
imp 4251 43
all 4252
imp 4253 43
imp 4254 642
all 4255
all 4256
all 4257
all 4258
imp 507 4259
imp 502 4260
imp 4261 43
imp 4174 4262
imp 4263 43
imp 4157 4264
all 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
+ 2411 2290
+ 244 4273
+ 4274 54
+ 2286 2415
+ 262 4276
+ 4277 53
= 4275 4278
imp 4279 289
imp 4280 43
imp 4281 43
imp 56 4282
imp 4283 43
imp 4284 43
imp 239 4285
imp 4286 43
imp 4287 43
imp 230 4288
imp 4289 43
imp 4290 43
all 4291
imp 4292 43
imp 4293 43
all 4294
imp 4295 43
imp 4296 43
all 4297
imp 4298 43
imp 4299 43
all 4300
imp 4301 43
imp 4302 43
all 4303
imp 4304 43
imp 4305 43
all 4306
imp 4307 43
imp 4308 43
all 4309
imp 4310 43
imp 4311 43
all 4312
imp 4313 43
imp 222 4314
imp 204 4315
imp 444 4316
all 4317
all 4318
all 4319
imp 4320 43
imp 439 4321
imp 4322 43
imp 4323 43
imp 154 4324
imp 4325 43
imp 4326 43
all 4327
imp 4328 43
imp 4329 43
all 4330
imp 4331 43
imp 484 4316
all 4333
all 4334
all 4335
imp 4336 43
imp 480 4337
imp 4338 43
imp 4339 43
imp 154 4340
imp 4341 43
imp 4342 43
all 4343
imp 4344 43
imp 4345 43
all 4346
imp 4347 43
imp 370 4348
v n36
* 4350 537
+ 4351 4184
+ 533 4352
+ 4353 54
* 4350 542
+ 4178 4355
+ 549 4356
+ 4357 53
= 4354 4358
imp 4359 576
imp 4360 43
imp 4361 43
imp 56 4362
imp 4363 43
imp 4364 43
imp 239 4365
imp 4366 43
imp 4367 43
imp 230 4368
imp 4369 43
imp 4370 43
all 4371
imp 4372 43
imp 4373 43
all 4374
imp 4375 43
imp 4376 43
all 4377
imp 4378 43
imp 4379 43
all 4380
imp 4381 43
imp 4382 43
all 4383
imp 4384 43
imp 4385 43
all 4386
imp 4387 43
imp 4388 43
all 4389
imp 4390 43
imp 4391 43
all 4392
imp 4393 43
imp 222 4394
imp 204 4395
imp 528 4396
all 4397
all 4398
all 4399
imp 4400 43
imp 523 4401
imp 4402 43
imp 4403 43
imp 154 4404
imp 4405 43
imp 4406 43
all 4407
imp 4408 43
imp 4409 43
all 4410
imp 4411 43
imp 4412 642
all 4413
all 4414
all 4415
all 4416
imp 507 4417
imp 502 4418
imp 4419 43
imp 4349 4420
imp 4421 43
imp 4332 4422
all 4423
all 4424
all 4425
all 4426
all 4427
all 4428
all 4429
all 4430
* 2592 250
+ 4432 256
+ 244 4433
+ 4434 54
* 2592 255
+ 263 4436
+ 262 4437
+ 4438 53
= 4435 4439
imp 4440 289
imp 4441 43
imp 4442 43
imp 56 4443
imp 4444 43
imp 4445 43
imp 239 4446
imp 4447 43
imp 4448 43
imp 230 4449
imp 4450 43
imp 4451 43
all 4452
imp 4453 43
imp 4454 43
all 4455
imp 4456 43
imp 4457 43
all 4458
imp 4459 43
imp 4460 43
all 4461
imp 4462 43
imp 4463 43
all 4464
imp 4465 43
imp 4466 43
all 4467
imp 4468 43
imp 4469 43
all 4470
imp 4471 43
imp 4472 43
all 4473
imp 4474 43
imp 222 4475
imp 204 4476
imp 444 4477
all 4478
all 4479
all 4480
imp 4481 43
imp 439 4482
imp 4483 43
imp 4484 43
imp 154 4485
imp 4486 43
imp 4487 43
all 4488
imp 4489 43
imp 4490 43
all 4491
imp 4492 43
imp 484 4477
all 4494
all 4495
all 4496
imp 4497 43
imp 480 4498
imp 4499 43
imp 4500 43
imp 154 4501
imp 4502 43
imp 4503 43
all 4504
imp 4505 43
imp 4506 43
all 4507
imp 4508 43
imp 370 4509
v n37
* 4511 537
+ 4512 543
+ 533 4513
+ 4514 54
* 4511 542
+ 550 4516
+ 549 4517
+ 4518 53
= 4515 4519
imp 4520 576
imp 4521 43
imp 4522 43
imp 56 4523
imp 4524 43
imp 4525 43
imp 239 4526
imp 4527 43
imp 4528 43
imp 230 4529
imp 4530 43
imp 4531 43
all 4532
imp 4533 43
imp 4534 43
all 4535
imp 4536 43
imp 4537 43
all 4538
imp 4539 43
imp 4540 43
all 4541
imp 4542 43
imp 4543 43
all 4544
imp 4545 43
imp 4546 43
all 4547
imp 4548 43
imp 4549 43
all 4550
imp 4551 43
imp 4552 43
all 4553
imp 4554 43
imp 222 4555
imp 204 4556
imp 528 4557
all 4558
all 4559
all 4560
imp 4561 43
imp 523 4562
imp 4563 43
imp 4564 43
imp 154 4565
imp 4566 43
imp 4567 43
all 4568
imp 4569 43
imp 4570 43
all 4571
imp 4572 43
imp 4573 642
all 4574
all 4575
all 4576
all 4577
imp 507 4578
imp 502 4579
imp 4580 43
imp 4510 4581
imp 4582 43
imp 4493 4583
all 4584
all 4585
all 4586
all 4587
all 4588
all 4589
all 4590
all 4591
all 4592
mp 664 1018 1018
spec 663 440 4594
spec 4593 5 4595
spec 4431 6 4596
spec 4272 9 4597
spec 4086 10 4598
spec 3903 13 4599
spec 3716 1 4600
spec 3673 93 4601
spec 3647 0 4602
spec 3568 345 4603
spec 3487 0 4604
mp 342 4605 1018
mp 3380 1018 4606
intro 1018
mp 3381 4607 4608
intro 4609
mp 3384 3390 4610
intro 4611
mp 3387 3388 4612
intro 4613
mp 3305 3306 4614
intro 4615
mp 3211 3212 4616
intro 4617
mp 3084 3085 4618
intro 4619
mp 2899 2900 4620
intro 4621
mp 2776 2777 4622
intro 4623
intro 4624
mp 377 1018 1018
mp 382 4625 4626
mp 2733 1018 4627
intro 4628
spec 2731 1 1018
* 14 0
= 4631 0
imp 502 3359
imp 484 2835
all 4634
all 4635
all 4636
imp 4637 43
imp 682 4638
imp 4639 43
imp 4640 43
imp 154 4641
imp 4642 43
imp 4643 43
all 4644
imp 4645 43
imp 4646 43
all 4647
imp 4648 43
imp 4649 709
all 4650
all 4651
all 4652
all 4653
imp 670 4654
imp 370 4655
imp 4656 43
imp 4633 4657
imp 4658 43
imp 4659 2882
imp 4660 43
imp 4661 43
imp 4632 4662
imp 4663 43
imp 4664 43
all 4665
imp 4666 43
imp 4667 43
all 4668
imp 4669 43
imp 4670 43
all 4671
imp 4672 43
imp 4673 43
all 4674
imp 4675 43
spec 1002 0 1018
* 53 0
= 4678 0
imp 502 3603
imp 484 3021
all 4681
all 4682
all 4683
imp 4684 43
imp 682 4685
imp 4686 43
imp 4687 43
imp 154 4688
imp 4689 43
imp 4690 43
all 4691
imp 4692 43
imp 4693 43
all 4694
imp 4695 43
imp 4696 3041
all 4697
all 4698
all 4699
all 4700
imp 670 4701
imp 344 4702
imp 4703 43
imp 4680 4704
imp 4705 43
imp 4706 3070
imp 4707 43
imp 4708 43
imp 4679 4709
imp 4710 43
imp 4711 43
all 4712
imp 4713 43
imp 4714 43
all 4715
imp 4716 43
imp 4717 43
all 4718
imp 4719 43
spec 4674 93 1018
* 54 0
= 4722 0
imp 502 3522
imp 484 2572
all 4725
all 4726
all 4727
imp 4728 43
imp 682 4729
imp 4730 43
imp 4731 43
imp 154 4732
imp 4733 43
imp 4734 43
all 4735
imp 4736 43
imp 4737 43
all 4738
imp 4739 43
imp 4740 3167
all 4741
all 4742
all 4743
all 4744
imp 670 4745
imp 358 4746
imp 4747 43
imp 4724 4748
imp 4749 43
imp 4750 3200
imp 4751 43
imp 4752 43
imp 4723 4753
imp 4754 43
imp 4755 43
all 4756
imp 4757 43
imp 4758 43
all 4759
imp 4760 43
spec 4718 0 1018
* 57 0
= 4763 0
imp 502 3434
= 155 1
imp 4766 701
imp 4767 43
imp 4768 43
imp 3162 4769
imp 4770 43
imp 4771 43
imp 3256 4772
imp 4773 43
imp 2751 4774
all 4775
all 4776
all 4777
all 4778
imp 670 4779
imp 347 4780
imp 4781 43
imp 4765 4782
imp 4783 43
= 53 231
imp 4785 3277
imp 4786 43
imp 4787 43
imp 370 4788
imp 4789 43
imp 4790 43
imp 1218 4791
imp 4792 43
imp 4793 43
= 54 231
imp 4795 43
imp 3178 4796
imp 4797 43
imp 4798 43
imp 1241 4799
imp 4800 43
imp 4801 43
imp 844 4802
imp 4803 43
imp 4794 4804
imp 4805 43
imp 4784 4806
imp 4807 43
imp 4808 43
imp 4764 4809
imp 4810 43
imp 4811 43
all 4812
imp 4813 43
spec 4759 345 1018
* 1 0
= 4816 0
imp 502 342
= 414 1
= 0 57
imp 4820 43
imp 4819 4821
imp 4822 43
imp 4823 43
imp 3162 4824
imp 4825 43
imp 4826 43
imp 3360 4827
imp 4828 43
imp 698 4829
all 4830
all 4831
all 4832
all 4833
imp 670 4834
imp 3307 4835
imp 4836 43
imp 4818 4837
imp 4838 43
imp 357 376
imp 4840 43
imp 4839 4841
imp 4842 43
imp 4843 43
imp 4817 4844
imp 4845 43
spec 4812 0 1018
mul0 1
law 4848
mp 4817 1018 4849
imp 3434 4784
imp 3522 4750
all 4852
imp 3603 4706
all 4854
all 4855
imp 3359 4659
all 4857
all 4858
all 4859
imp 502 3689
imp 484 929
all 4862
all 4863
all 4864
imp 4865 43
imp 682 4866
imp 4867 43
imp 4868 43
imp 154 4869
imp 4870 43
imp 4871 43
all 4872
imp 4873 43
imp 4874 43
all 4875
imp 4876 43
imp 4877 709
all 4878
all 4879
all 4880
all 4881
imp 670 4882
imp 370 4883
imp 4884 43
imp 4861 4885
imp 4886 43
imp 3689 4887
all 4888
all 4889
all 4890
all 4891
imp 502 3793
imp 484 3871
all 4894
all 4895
all 4896
imp 4897 43
imp 682 4898
imp 4899 43
imp 4900 43
imp 154 4901
imp 4902 43
imp 4903 43
all 4904
imp 4905 43
imp 4906 43
all 4907
imp 4908 43
imp 4909 709
all 4910
all 4911
all 4912
all 4913
imp 670 4914
imp 370 4915
imp 4916 43
imp 4893 4917
imp 4918 43
imp 3793 4919
all 4920
all 4921
all 4922
all 4923
all 4924
imp 502 3970
imp 484 4053
all 4927
all 4928
all 4929
imp 4930 43
imp 682 4931
imp 4932 43
imp 4933 43
imp 154 4934
imp 4935 43
imp 4936 43
all 4937
imp 4938 43
imp 4939 43
all 4940
imp 4941 43
imp 4942 709
all 4943
all 4944
all 4945
all 4946
imp 670 4947
imp 370 4948
imp 4949 43
imp 4926 4950
imp 4951 43
imp 3970 4952
all 4953
all 4954
all 4955
all 4956
all 4957
all 4958
imp 502 4157
imp 484 4238
all 4961
all 4962
all 4963
imp 4964 43
imp 682 4965
imp 4966 43
imp 4967 43
imp 154 4968
imp 4969 43
imp 4970 43
all 4971
imp 4972 43
imp 4973 43
all 4974
imp 4975 43
imp 4976 709
all 4977
all 4978
all 4979
all 4980
imp 670 4981
imp 370 4982
imp 4983 43
imp 4960 4984
imp 4985 43
imp 4157 4986
all 4987
all 4988
all 4989
all 4990
all 4991
all 4992
all 4993
imp 502 4332
imp 484 4396
all 4996
all 4997
all 4998
imp 4999 43
imp 682 5000
imp 5001 43
imp 5002 43
imp 154 5003
imp 5004 43
imp 5005 43
all 5006
imp 5007 43
imp 5008 43
all 5009
imp 5010 43
imp 5011 709
all 5012
all 5013
all 5014
all 5015
imp 670 5016
imp 370 5017
imp 5018 43
imp 4995 5019
imp 5020 43
imp 4332 5021
all 5022
all 5023
all 5024
all 5025
all 5026
all 5027
all 5028
all 5029
imp 502 4493
imp 484 4557
all 5032
all 5033
all 5034
imp 5035 43
imp 682 5036
imp 5037 43
imp 5038 43
imp 154 5039
imp 5040 43
imp 5041 43
all 5042
imp 5043 43
imp 5044 43
all 5045
imp 5046 43
imp 5047 709
all 5048
all 5049
all 5050
all 5051
imp 670 5052
imp 370 5053
imp 5054 43
imp 5031 5055
imp 5056 43
imp 4493 5057
all 5058
all 5059
all 5060
all 5061
all 5062
all 5063
all 5064
all 5065
all 5066
mp 731 1018 1018
spec 730 440 5068
spec 5067 5 5069
spec 5030 6 5070
spec 4994 9 5071
spec 4959 10 5072
spec 4925 13 5073
spec 4892 1 5074
spec 4860 93 5075
spec 4856 0 5076
spec 4853 345 5077
spec 4851 0 5078
mp 342 5079 1018
mp 4839 1018 5080
mp 4840 5081 4608
intro 5082
mp 4843 4850 5083
intro 5084
mp 4846 4847 5085
intro 5086
mp 4814 4815 5087
intro 5088
mp 4761 4762 5089
intro 5090
mp 4720 4721 5091
intro 5092
mp 4676 4677 5093
intro 5094
mp 1004 4630 5095
intro 5096
mp 2733 1018 5097
intro 5098
mp 377 4629 5099
intro 5100
dne 5101
intro 5102
mp 369 1018 1018
mp 383 5103 5104
mp 2733 1018 5105
intro 5106
mp 368 1018 1018
intro 5108
dne 5109
intro 5110
mp 3381 4607 5111
intro 5112
mp 3384 3390 5113
intro 5114
mp 3387 3388 5115
intro 5116
mp 3305 3306 5117
intro 5118
mp 3211 3212 5119
intro 5120
mp 3084 3085 5121
intro 5122
mp 2899 2900 5123
intro 5124
mp 2776 2777 5125
intro 5126
mp 2733 1018 5127
intro 5128
mp 369 5107 5129
intro 5130
dne 5131
intro 5132
mp 357 1018 1018
mp 384 5133 5134
mp 2733 1018 5135
intro 5136
mp 356 1018 1018
intro 5138
dne 5139
intro 5140
mp 4840 5081 5141
intro 5142
mp 4843 4850 5143
intro 5144
mp 4846 4847 5145
intro 5146
mp 4814 4815 5147
intro 5148
mp 4761 4762 5149
intro 5150
mp 4720 4721 5151
intro 5152
mp 4676 4677 5153
intro 5154
mp 1004 4630 5155
intro 5156
mp 2733 1018 5157
intro 5158
mp 357 5137 5159
intro 5160
dne 5161
intro 5162
mp 385 1018 1018
intro 5164
intro 5165
mp 387 1018 5166
intro 5167
dne 5168
mp 385 5163 5169
intro 5170
mp 342 1018 1018
intro 5172
intro 5173
mp 387 1018 5174
intro 5175
dne 5176
mp 342 5171 5177
intro 5178
mp 388 1018 1018
intro 5180
intro 5181
mp 390 1018 5182
intro 5183
dne 5184
mp 388 5179 5185
intro 5186
mp 128 1018 1018
intro 5188
intro 5189
mp 390 1018 5190
intro 5191
dne 5192
mp 128 5187 5193
intro 5194
mp 391 5195 1018
mp 2733 1018 5196
intro 5197
gen 5198
mp 393 2515 5199
intro 5200
dne 5201
intro 5202
intro 5203
intro 5204
gen 5205
gen 5206
gen 5207
gen 5208
mp 1014 1020 5209
intro 5210
mp 1017 1019 5211
intro 5212
intro 5213
+ 1112 1
= 5215 93
imp 5216 43
all 5217
imp 5218 43
imp 89 5219
imp 122 5220
imp 59 5221
imp 56 5222
all 5223
all 5224
all 5225
all 5226
imp 5227 43
imp 736 5228
imp 5229 43
imp 5230 43
imp 89 5231
mp 5230 1018 1018
intro 5233
intro 5234
mp 5232 1018 5235
intro 5236
dne 5237
intro 1020
intro 5239
mp 5229 5238 5240
intro 5241
dne 5242
mp 736 5214 5243
intro 5244
intro 1019
intro 5246
mp 5232 1018 5247
intro 5248
dne 5249
mp 89 5245 5250
intro 5251
intro 5252
intro 5253
intro 5254
intro 5255
gen 5256
gen 5257
gen 5258
gen 5259
gen 5260
gen 5261
intro 5262
intro 5263
intro 5264
intro 5265
mp 732 5266 4608
intro 5267
mp 665 5268 4608
intro 5269
mp 413 5270 4608
intro 5271
s 1
* 0 5273
= 5274 0
imp 3 5275
all 5276
* 0 0
= 5278 0
ind 3
mul0 0
law 5281
mp 5279 5280 5282
* 0 205
= 5284 1
+ 2 0
+ 3213 0
= 5287 1
add0 2
law 5289
subst 5288 2 0 1018 5290
mulS 0 1
law 5292
subst 5285 5286 0 5291 5293
intro 5294
gen 5295
mp 5277 5283 5296
mp 4 5272 5297"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7))))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n6 = (n6 + n7)) → ((((n7 = 0) → ((((n8 = (n8 + n9)) → ((n9 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n6 = (n6 + n7)) → ((((n7 = 0) → ((((n8 = 0) → ((n9 = (n8 + n9)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n6 = 0) → ((((n7 = (n6 + n7)) → ((((n8 = 0) → ((n9 = (n8 + n9)) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = 0) → ((((n7 = (n6 + n7)) → ((((n8 = (n8 + n9)) → ((n9 = 0) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((0 = 0) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = 0) → False)) → False) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = 0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n14) → ((n10 = n13) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 = 0) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = 0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((0 = 0) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n6) → False)) → False) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n10 = n14) → ((n9 = n13) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n10 * n11) = 0) → (((((((n11 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n10) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n10 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n11) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n11) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 = n16) → ((((n13 = n17) → ((((n14 = n19) → ((n15 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n6 = n12) → ((((n7 = n13) → ((((n8 = n14) → ((n9 = n15) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = n13) → ((((n7 = n12) → ((((n8 = n15) → ((n9 = n14) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7))))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) ∧ ((((n6 = (n6 + n7)) ∧ ((n7 = 0) ∧ ((n8 = (n8 + n9)) ∧ (n9 = 0)))) → False) → ((((n6 = (n6 + n7)) ∧ ((n7 = 0) ∧ ((n8 = 0) ∧ (n9 = (n8 + n9))))) → False) → ((((n6 = 0) ∧ ((n7 = (n6 + n7)) ∧ ((n8 = 0) ∧ (n9 = (n8 + n9))))) → False) → ((n6 = 0) ∧ ((n7 = (n6 + n7)) ∧ ((n8 = (n8 + n9)) ∧ (n9 = 0)))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((0 = 0) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = 0)) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = 0)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n14) ∧ (n10 = n13)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n6 = 0) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n10 + n9) * (n10 + n9)) + n10))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = 0)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))) ∧ ((0 = 0) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n6)) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n10 = n14) ∧ (n9 = n13)))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n11) = 0) ∧ ((((n11 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n10)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n10 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n11)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n11)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n12 = n16) ∧ ((n13 = n17) ∧ ((n14 = n19) ∧ (n15 = n18)))))))))))) ∧ ((((n6 = n12) ∧ ((n7 = n13) ∧ ((n8 = n14) ∧ (n9 = n15)))) → False) → ((n6 = n13) ∧ ((n7 = n12) ∧ ((n8 = n15) ∧ (n9 = n14)))))))))))))))))))))))))))))))))))) :=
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
