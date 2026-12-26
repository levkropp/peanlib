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
  peanis_table% "v n14
v n13
* 0 1
z
= 2 3
v n12
v n11
* 5 6
= 7 3
v n10
v n9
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
+ 32 3
* 50 50
+ 51 32
+ 3 3
* 53 53
+ 54 3
+ 52 55
* 56 56
+ 57 52
s 58
+ 59 37
v n1
* 32 61
s 62
= 60 63
imp 64 40
all 65
imp 66 40
v n2
* 37 63
+ 69 58
= 68 70
imp 71 40
all 72
imp 73 40
imp 74 40
imp 67 75
imp 76 40
+ 9 10
* 78 78
+ 79 9
v n8
v n7
+ 81 82
* 83 83
+ 84 81
+ 80 85
* 86 86
+ 87 80
s 88
+ 89 37
s 6
* 91 61
s 92
= 90 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 88
= 68 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
v n3
s 107
+ 108 37
= 109 0
imp 110 40
all 111
imp 112 40
s 68
+ 114 37
v n4
* 108 116
s 117
= 115 118
imp 119 40
all 120
imp 121 40
v n5
* 37 118
+ 124 68
= 123 125
imp 126 40
all 127
imp 128 40
imp 129 40
imp 122 130
imp 131 40
s 61
+ 133 37
s 108
* 135 116
s 136
= 134 137
imp 138 40
all 139
imp 140 40
* 37 137
+ 142 61
= 123 143
imp 144 40
all 145
imp 146 40
imp 147 40
imp 141 148
imp 149 40
v n6
+ 82 151
* 152 152
+ 153 82
+ 123 116
* 155 155
+ 156 123
+ 154 157
* 158 158
+ 159 154
= 10 160
+ 107 68
* 162 162
+ 163 107
+ 61 37
* 165 165
+ 166 61
+ 164 167
* 168 168
+ 169 164
= 81 170
* 107 68
= 172 3
v n25
* 82 174
v n24
* 151 176
+ 175 177
v n27
v n23
* 123 180
v n22
* 116 182
+ 181 183
* 179 184
v n26
* 116 180
* 123 182
+ 187 188
* 186 189
+ 185 190
+ 178 191
+ 192 68
* 151 174
* 82 176
+ 194 195
* 186 184
* 179 189
+ 197 198
+ 196 199
+ 200 107
= 193 201
* 61 37
= 203 3
* 82 180
* 151 182
+ 205 206
* 123 174
* 116 176
+ 208 209
+ 207 210
+ 211 37
* 151 180
* 82 182
+ 213 214
* 116 174
* 123 176
+ 216 217
+ 215 218
+ 219 61
= 212 220
imp 221 40
imp 204 222
imp 223 40
imp 224 40
imp 202 225
imp 226 40
imp 227 40
imp 173 228
imp 229 40
imp 230 40
imp 171 231
imp 232 40
imp 233 40
imp 161 234
imp 235 40
imp 236 40
all 237
imp 238 40
imp 239 40
all 240
imp 241 40
imp 242 40
all 243
imp 244 40
imp 245 40
all 246
imp 247 40
imp 248 40
all 249
imp 250 40
imp 251 40
all 252
imp 253 40
imp 254 40
all 255
imp 256 40
imp 257 40
all 258
imp 259 40
imp 150 260
imp 132 261
imp 113 262
all 263
all 264
all 265
imp 266 40
imp 106 267
imp 268 40
imp 269 40
imp 77 270
imp 271 40
imp 272 40
all 273
imp 274 40
imp 275 40
all 276
imp 277 40
+ 151 123
* 279 279
+ 280 151
+ 116 107
* 282 282
+ 283 116
+ 281 284
* 285 285
+ 286 281
s 287
+ 288 37
s 91
* 290 61
s 291
= 289 292
imp 293 40
all 294
imp 295 40
* 37 292
+ 297 287
= 68 298
imp 299 40
all 300
imp 301 40
imp 302 40
imp 296 303
imp 304 40
s 0
= 109 306
imp 307 40
all 308
imp 309 40
imp 310 262
all 311
all 312
all 313
imp 314 40
imp 305 315
imp 316 40
imp 317 40
imp 77 318
imp 319 40
imp 320 40
all 321
imp 322 40
imp 323 40
all 324
imp 325 40
+ 1 5
+ 327 37
= 328 282
imp 329 40
all 330
imp 331 40
imp 326 332
imp 278 333
imp 49 334
imp 43 335
imp 34 336
imp 12 337
imp 8 338
imp 4 339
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
all 350
all 351
all 352
all 353
all 354
= 289 63
imp 356 40
all 357
imp 358 40
+ 69 287
= 68 360
imp 361 40
all 362
imp 363 40
imp 364 40
imp 359 365
imp 366 40
= 109 3
imp 368 40
all 369
imp 370 40
v n20
* 82 372
v n19
* 151 374
+ 373 375
v n18
* 123 377
v n17
* 116 379
+ 378 380
* 182 381
v n21
* 116 377
* 123 379
+ 384 385
* 383 386
+ 382 387
+ 376 388
+ 389 68
* 151 372
* 82 374
+ 391 392
* 383 381
* 182 386
+ 394 395
+ 393 396
+ 397 107
= 390 398
* 82 377
* 151 379
+ 400 401
* 123 372
* 116 374
+ 403 404
+ 402 405
+ 406 37
* 151 377
* 82 379
+ 408 409
* 116 372
* 123 374
+ 411 412
+ 410 413
+ 414 61
= 407 415
imp 416 40
imp 204 417
imp 418 40
imp 419 40
imp 399 420
imp 421 40
imp 422 40
imp 173 423
imp 424 40
imp 425 40
imp 171 426
imp 427 40
imp 428 40
imp 161 429
imp 430 40
imp 431 40
all 432
imp 433 40
imp 434 40
all 435
imp 436 40
imp 437 40
all 438
imp 439 40
imp 440 40
all 441
imp 442 40
imp 443 40
all 444
imp 445 40
imp 446 40
all 447
imp 448 40
imp 449 40
all 450
imp 451 40
imp 452 40
all 453
imp 454 40
imp 150 455
imp 132 456
imp 371 457
all 458
all 459
all 460
imp 461 40
imp 367 462
imp 463 40
imp 464 40
imp 77 465
imp 466 40
imp 467 40
all 468
imp 469 40
imp 470 40
all 471
imp 472 40
= 32 107
= 3 68
= 3 61
= 3 37
imp 477 40
imp 476 478
imp 479 40
imp 480 40
imp 475 481
imp 482 40
imp 483 40
imp 474 484
imp 485 40
imp 473 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
s 82
s 498
* 499 61
s 500
= 289 501
imp 502 40
all 503
imp 504 40
* 37 501
+ 506 287
= 68 507
imp 508 40
all 509
imp 510 40
imp 511 40
imp 505 512
imp 513 40
= 109 44
imp 515 40
all 516
imp 517 40
* 82 383
+ 519 391
+ 412 384
* 180 521
+ 404 378
* 182 523
+ 522 524
+ 520 525
+ 526 68
* 151 383
+ 528 373
* 182 521
* 180 523
+ 530 531
+ 529 532
+ 533 107
= 527 534
+ 392 408
* 123 383
+ 537 411
+ 536 538
+ 539 37
+ 375 400
* 116 383
+ 542 403
+ 541 543
+ 544 61
= 540 545
imp 546 40
imp 204 547
imp 548 40
imp 549 40
imp 535 550
imp 551 40
imp 552 40
imp 173 553
imp 554 40
imp 555 40
imp 171 556
imp 557 40
imp 558 40
imp 161 559
imp 560 40
imp 561 40
all 562
imp 563 40
imp 564 40
all 565
imp 566 40
imp 567 40
all 568
imp 569 40
imp 570 40
all 571
imp 572 40
imp 573 40
all 574
imp 575 40
imp 576 40
all 577
imp 578 40
imp 579 40
all 580
imp 581 40
imp 582 40
all 583
imp 584 40
imp 150 585
imp 132 586
imp 518 587
all 588
all 589
all 590
imp 591 40
imp 514 592
imp 593 40
imp 594 40
imp 77 595
imp 596 40
imp 597 40
all 598
imp 599 40
imp 600 40
all 601
imp 602 40
= 289 93
imp 604 40
all 605
imp 606 40
+ 98 287
= 68 608
imp 609 40
all 610
imp 611 40
imp 612 40
imp 607 613
imp 614 40
imp 615 267
imp 616 40
imp 617 40
imp 77 618
imp 619 40
imp 620 40
all 621
imp 622 40
imp 623 40
all 624
imp 625 40
* 82 151
= 627 3
* 107 5
* 68 6
+ 629 630
* 61 9
* 37 10
+ 632 633
* 0 634
* 37 9
* 61 10
+ 636 637
* 1 638
+ 635 639
+ 631 640
+ 641 151
* 68 5
* 107 6
+ 643 644
* 1 634
* 0 638
+ 646 647
+ 645 648
+ 649 82
= 642 650
* 123 116
= 652 3
* 107 9
* 68 10
+ 654 655
* 61 5
* 37 6
+ 657 658
+ 656 659
+ 660 116
* 68 9
* 107 10
+ 662 663
* 37 5
* 61 6
+ 665 666
+ 664 667
+ 668 123
= 661 669
imp 670 40
imp 653 671
imp 672 40
imp 673 40
imp 651 674
imp 675 40
imp 676 40
imp 628 677
imp 678 40
imp 679 40
imp 626 680
imp 681 40
imp 682 40
all 683
imp 684 40
imp 685 40
all 686
imp 687 40
imp 688 40
all 689
imp 690 40
imp 691 40
all 692
imp 693 40
imp 603 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
all 705
* 82 5
* 151 6
+ 707 708
* 123 9
* 116 10
+ 710 711
* 0 712
* 116 9
* 123 10
+ 714 715
* 1 716
+ 713 717
+ 709 718
+ 719 68
* 151 5
* 82 6
+ 721 722
* 1 712
* 0 716
+ 724 725
+ 723 726
+ 727 107
= 720 728
* 82 9
* 151 10
+ 730 731
* 123 5
* 116 6
+ 733 734
+ 732 735
+ 736 37
* 151 9
* 82 10
+ 738 739
* 116 5
* 123 6
+ 741 742
+ 740 743
+ 744 61
= 737 745
imp 746 40
imp 204 747
imp 748 40
imp 749 40
imp 729 750
imp 751 40
imp 752 40
imp 173 753
imp 754 40
imp 755 326
imp 278 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
* 498 61
s 773
= 289 774
imp 775 40
all 776
imp 777 40
* 37 774
+ 779 287
= 68 780
imp 781 40
all 782
imp 783 40
imp 784 40
imp 778 785
imp 786 40
= 109 9
imp 788 40
all 789
imp 790 40
imp 791 587
all 792
all 793
all 794
imp 795 40
imp 787 796
imp 797 40
imp 798 40
imp 77 799
imp 800 40
imp 801 40
all 802
imp 803 40
imp 804 40
all 805
imp 806 40
imp 807 40
all 808
imp 809 40
imp 810 40
all 811
imp 812 40
imp 813 40
all 814
imp 815 40
imp 816 40
all 817
imp 818 40
all 819
all 820
all 821
all 822
all 823
all 824
all 825
= 82 107
= 151 68
= 123 61
= 116 37
imp 830 40
imp 829 831
imp 832 40
imp 833 40
imp 828 834
imp 835 40
imp 836 40
imp 827 837
imp 838 40
imp 626 839
imp 278 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
imp 326 755
imp 278 857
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
all 869
all 870
all 871
all 872
imp 873 40
imp 856 874
imp 875 40
imp 876 40
imp 826 877
imp 878 40
imp 879 40
imp 772 880
imp 881 40
imp 882 40
imp 706 883
imp 884 40
imp 885 40
imp 497 886
imp 887 40
* 81 82
= 889 3
* 151 123
= 891 3
* 81 81
* 82 82
+ 893 894
* 151 151
* 123 123
+ 896 897
* 10 898
* 123 151
+ 900 891
* 9 901
+ 899 902
+ 895 903
+ 904 3
* 82 81
+ 906 889
* 9 898
* 10 901
+ 908 909
+ 907 910
+ 911 32
= 905 912
+ 32 81
s 914
+ 915 37
= 916 10
imp 917 40
all 918
imp 919 40
s 151
+ 921 37
= 922 82
imp 923 40
all 924
imp 925 40
+ 32 37
= 927 123
imp 928 40
all 929
imp 930 40
+ 10 81
+ 932 37
= 933 282
imp 934 40
all 935
imp 936 40
imp 807 937
imp 931 938
imp 926 939
imp 920 940
imp 913 941
imp 892 942
imp 890 943
imp 12 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
imp 888 956
imp 355 957"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
s 17
+ 118 1
= 119 5
imp 120 90
all 121
imp 122 90
imp 88 90
imp 123 124
all 125
all 126
= 1 0
imp 128 90
s 1
= 5 130
imp 131 90
all 132
imp 133 90
imp 129 134
all 135
+ 51 1
= 137 5
imp 138 90
all 139
imp 140 90
imp 141 134
all 142
+ 51 0
* 144 144
+ 145 51
+ 0 0
* 147 147
+ 148 0
+ 146 149
* 150 150
+ 151 146
s 152
+ 153 1
* 51 5
s 155
= 154 156
imp 157 90
all 158
imp 159 90
* 1 156
+ 161 152
= 17 162
imp 163 90
all 164
imp 165 90
imp 166 90
imp 160 167
imp 168 90
v n6
v n5
+ 170 171
* 172 172
+ 173 170
v n4
+ 175 97
* 176 176
+ 177 175
+ 174 178
* 179 179
+ 180 174
s 181
+ 182 1
= 183 156
imp 184 90
all 185
imp 186 90
+ 161 181
= 17 188
imp 189 90
all 190
imp 191 90
imp 192 90
imp 187 193
imp 194 90
s 97
+ 196 1
= 197 0
imp 198 90
all 199
imp 200 90
* 196 175
s 202
= 119 203
imp 204 90
all 205
imp 206 90
* 1 203
+ 208 17
= 171 209
imp 210 90
all 211
imp 212 90
imp 213 90
imp 207 214
imp 215 90
s 196
* 217 175
s 218
= 7 219
imp 220 90
all 221
imp 222 90
* 1 219
+ 224 5
= 171 225
imp 226 90
all 227
imp 228 90
imp 229 90
imp 223 230
imp 231 90
v n9
v n7
+ 234 170
* 235 235
+ 236 234
+ 171 175
* 238 238
+ 239 171
+ 237 240
* 241 241
+ 242 237
= 233 243
v n8
+ 97 17
* 246 246
+ 247 97
* 8 8
+ 249 5
+ 248 250
* 251 251
+ 252 248
= 245 253
* 97 17
= 255 0
v n20
* 234 257
v n19
* 170 259
+ 258 260
v n22
v n18
* 171 263
v n17
* 175 265
+ 264 266
* 262 267
v n21
* 175 263
* 171 265
+ 270 271
* 269 272
+ 268 273
+ 261 274
+ 275 17
* 170 257
* 234 259
+ 277 278
* 269 267
* 262 272
+ 280 281
+ 279 282
+ 283 97
= 276 284
= 59 0
* 234 263
* 170 265
+ 287 288
* 171 257
* 175 259
+ 290 291
+ 289 292
+ 293 1
* 170 263
* 234 265
+ 295 296
* 175 257
* 171 259
+ 298 299
+ 297 300
+ 301 5
= 294 302
imp 303 90
imp 286 304
imp 305 90
imp 306 90
imp 285 307
imp 308 90
imp 309 90
imp 256 310
imp 311 90
imp 312 90
imp 254 313
imp 314 90
imp 315 90
imp 244 316
imp 317 90
imp 318 90
all 319
imp 320 90
imp 321 90
all 322
imp 323 90
imp 324 90
all 325
imp 326 90
imp 327 90
all 328
imp 329 90
imp 330 90
all 331
imp 332 90
imp 333 90
all 334
imp 335 90
imp 336 90
all 337
imp 338 90
imp 339 90
all 340
imp 341 90
imp 232 342
imp 216 343
imp 201 344
all 345
all 346
all 347
imp 348 90
imp 195 349
imp 350 90
imp 351 90
imp 169 352
imp 353 90
imp 354 90
all 355
imp 356 90
imp 357 90
all 358
imp 359 90
= 51 97
= 0 17
= 0 5
= 0 1
imp 364 90
imp 363 365
imp 366 90
imp 367 90
imp 362 368
imp 369 90
imp 370 90
imp 361 371
imp 372 90
imp 360 373
all 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
s 234
s 385
* 386 5
s 387
= 183 388
imp 389 90
all 390
imp 391 90
* 1 388
+ 393 181
= 17 394
imp 395 90
all 396
imp 397 90
imp 398 90
imp 392 399
imp 400 90
v n10
s 402
= 197 403
imp 404 90
all 405
imp 406 90
* 234 269
+ 408 277
v n23
+ 299 270
* 410 411
+ 291 264
* 262 413
+ 412 414
+ 409 415
+ 416 17
* 170 269
+ 418 258
* 262 411
* 410 413
+ 420 421
+ 419 422
+ 423 97
= 417 424
+ 278 295
* 171 269
+ 427 298
+ 426 428
+ 429 1
+ 260 287
* 175 269
+ 432 290
+ 431 433
+ 434 5
= 430 435
imp 436 90
imp 286 437
imp 438 90
imp 439 90
imp 425 440
imp 441 90
imp 442 90
imp 256 443
imp 444 90
imp 445 90
imp 254 446
imp 447 90
imp 448 90
imp 244 449
imp 450 90
imp 451 90
all 452
imp 453 90
imp 454 90
all 455
imp 456 90
imp 457 90
all 458
imp 459 90
imp 460 90
all 461
imp 462 90
imp 463 90
all 464
imp 465 90
imp 466 90
all 467
imp 468 90
imp 469 90
all 470
imp 471 90
imp 472 90
all 473
imp 474 90
imp 232 475
imp 216 476
imp 407 477
all 478
all 479
all 480
imp 481 90
imp 401 482
imp 483 90
imp 484 90
imp 169 485
imp 486 90
imp 487 90
all 488
imp 489 90
imp 490 90
all 491
imp 492 90
v n11
s 494
* 495 5
s 496
= 183 497
imp 498 90
all 499
imp 500 90
* 1 497
+ 502 181
= 17 503
imp 504 90
all 505
imp 506 90
imp 507 90
imp 501 508
imp 509 90
v n14
= 197 511
imp 512 90
all 513
imp 514 90
v n25
* 234 516
v n24
* 170 518
+ 517 519
v n27
* 171 410
* 175 262
+ 522 523
* 521 524
v n26
* 175 410
* 171 262
+ 527 528
* 526 529
+ 525 530
+ 520 531
+ 532 17
* 170 516
* 234 518
+ 534 535
* 526 524
* 521 529
+ 537 538
+ 536 539
+ 540 97
= 533 541
* 234 410
* 170 262
+ 543 544
* 171 516
* 175 518
+ 546 547
+ 545 548
+ 549 1
* 170 410
* 234 262
+ 551 552
* 175 516
* 171 518
+ 554 555
+ 553 556
+ 557 5
= 550 558
imp 559 90
imp 286 560
imp 561 90
imp 562 90
imp 542 563
imp 564 90
imp 565 90
imp 256 566
imp 567 90
imp 568 90
imp 254 569
imp 570 90
imp 571 90
imp 244 572
imp 573 90
imp 574 90
all 575
imp 576 90
imp 577 90
all 578
imp 579 90
imp 580 90
all 581
imp 582 90
imp 583 90
all 584
imp 585 90
imp 586 90
all 587
imp 588 90
imp 589 90
all 590
imp 591 90
imp 592 90
all 593
imp 594 90
imp 595 90
all 596
imp 597 90
imp 232 598
imp 216 599
imp 515 600
all 601
all 602
all 603
imp 604 90
imp 510 605
imp 606 90
imp 607 90
imp 169 608
imp 609 90
imp 610 90
all 611
imp 612 90
imp 613 90
all 614
imp 615 90
* 234 170
= 617 0
v n12
* 97 619
* 17 494
+ 620 621
* 5 402
* 1 233
+ 623 624
* 511 625
v n13
* 1 402
* 5 233
+ 628 629
* 627 630
+ 626 631
+ 622 632
+ 633 170
* 17 619
* 97 494
+ 635 636
* 627 625
* 511 630
+ 638 639
+ 637 640
+ 641 234
= 634 642
* 171 175
= 644 0
* 97 402
* 17 233
+ 646 647
* 5 619
* 1 494
+ 649 650
+ 648 651
+ 652 175
* 17 402
* 97 233
+ 654 655
* 1 619
* 5 494
+ 657 658
+ 656 659
+ 660 171
= 653 661
imp 662 90
imp 645 663
imp 664 90
imp 665 90
imp 643 666
imp 667 90
imp 668 90
imp 618 669
imp 670 90
imp 671 90
imp 616 672
imp 673 90
imp 674 90
all 675
imp 676 90
imp 677 90
all 678
imp 679 90
imp 680 90
all 681
imp 682 90
imp 683 90
all 684
imp 685 90
imp 493 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
+ 402 233
* 699 699
+ 700 402
+ 245 234
* 702 702
+ 703 245
+ 701 704
* 705 705
+ 706 701
s 707
+ 708 1
= 709 497
imp 710 90
all 711
imp 712 90
+ 502 707
= 17 714
imp 715 90
all 716
imp 717 90
imp 718 90
imp 713 719
imp 720 90
imp 721 605
imp 722 90
imp 723 90
imp 169 724
imp 725 90
imp 726 90
all 727
imp 728 90
imp 729 90
all 730
imp 731 90
* 234 619
* 170 494
+ 733 734
* 171 402
* 175 233
+ 736 737
* 511 738
* 175 402
* 171 233
+ 740 741
* 627 742
+ 739 743
+ 735 744
+ 745 17
* 170 619
* 234 494
+ 747 748
* 627 738
* 511 742
+ 750 751
+ 749 752
+ 753 97
= 746 754
* 234 402
* 170 233
+ 756 757
* 171 619
* 175 494
+ 759 760
+ 758 761
+ 762 1
* 170 402
* 234 233
+ 764 765
* 175 619
* 171 494
+ 767 768
+ 766 769
+ 770 5
= 763 771
imp 772 90
imp 286 773
imp 774 90
imp 775 90
imp 755 776
imp 777 90
imp 778 90
imp 256 779
imp 780 90
s 495
* 782 5
s 783
= 183 784
imp 785 90
all 786
imp 787 90
* 1 784
+ 789 181
= 17 790
imp 791 90
all 792
imp 793 90
imp 794 90
imp 788 795
imp 796 90
s 511
= 197 798
imp 799 90
all 800
imp 801 90
imp 802 600
all 803
all 804
all 805
imp 806 90
imp 797 807
imp 808 90
imp 809 90
imp 169 810
imp 811 90
imp 812 90
all 813
imp 814 90
imp 815 90
all 816
imp 817 90
imp 781 818
imp 732 819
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
all 830
all 831
all 832
all 833
all 834
* 385 5
s 836
= 183 837
imp 838 90
all 839
imp 840 90
* 1 837
+ 842 181
= 17 843
imp 844 90
all 845
imp 846 90
imp 847 90
imp 841 848
imp 849 90
= 197 402
imp 851 90
all 852
imp 853 90
imp 854 477
all 855
all 856
all 857
imp 858 90
imp 850 859
imp 860 90
imp 861 90
imp 169 862
imp 863 90
imp 864 90
all 865
imp 866 90
imp 867 90
all 868
imp 869 90
imp 870 90
all 871
imp 872 90
imp 873 90
all 874
imp 875 90
imp 876 90
all 877
imp 878 90
imp 879 90
all 880
imp 881 90
all 882
all 883
all 884
all 885
all 886
all 887
all 888
= 234 97
= 170 17
= 171 5
= 175 1
imp 893 90
imp 892 894
imp 895 90
imp 896 90
imp 891 897
imp 898 90
imp 899 90
imp 890 900
imp 901 90
imp 616 902
imp 732 903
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
all 914
all 915
all 916
all 917
all 918
imp 818 781
imp 732 920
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
all 931
all 932
all 933
all 934
all 935
imp 936 90
imp 919 937
imp 938 90
imp 939 90
imp 889 940
imp 941 90
imp 942 90
imp 835 943
imp 944 90
imp 945 90
imp 698 946
imp 947 90
imp 948 90
imp 384 949
imp 950 90
imp 951 889
* 511 627
= 953 0
* 619 494
= 955 0
* 402 233
= 957 0
* 619 619
* 494 494
+ 959 960
* 402 402
* 233 233
+ 962 963
* 627 964
* 233 402
+ 966 957
* 511 967
+ 965 968
+ 961 969
+ 970 0
* 494 619
+ 972 955
* 511 964
* 627 967
+ 974 975
+ 973 976
+ 977 51
= 971 978
+ 51 619
s 980
+ 981 1
= 982 627
imp 983 90
all 984
imp 985 90
+ 403 1
= 987 494
imp 988 90
all 989
imp 990 90
+ 627 619
+ 992 1
= 993 176
imp 994 90
all 995
imp 996 90
imp 818 997
imp 732 998
imp 991 999
imp 986 1000
imp 979 1001
imp 958 1002
imp 956 1003
imp 954 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
imp 1020 1020
= 171 130
imp 1022 90
all 1023
= 137 171
imp 1025 90
all 1026
imp 1027 90
hyp
spec 142 175 1029
mp 1028 1030 1029
+ 699 1
= 1032 238
imp 1033 90
all 1034
imp 1035 90
s 243
+ 1037 1
* 217 5
s 1039
= 1038 1040
imp 1041 90
all 1042
imp 1043 90
* 1 1040
+ 1045 243
= 17 1046
imp 1047 90
all 1048
imp 1049 90
imp 1050 90
imp 1044 1051
imp 1052 90
s 170
= 197 1054
imp 1055 90
all 1056
imp 1057 90
+ 552 418
* 518 292
* 410 300
+ 1060 1061
+ 1059 1062
+ 1063 17
+ 544 408
* 410 292
* 518 300
+ 1066 1067
+ 1065 1068
+ 1069 97
= 1064 1070
+ 528 432
+ 261 1072
+ 1073 1
+ 523 427
+ 279 1075
+ 1076 5
= 1074 1077
imp 1078 90
imp 286 1079
imp 1080 90
imp 1081 90
imp 1071 1082
imp 1083 90
imp 1084 90
imp 256 1085
imp 1086 90
imp 1087 90
imp 254 1088
imp 1089 90
imp 1090 90
imp 244 1091
imp 1092 90
imp 1093 90
all 1094
imp 1095 90
imp 1096 90
all 1097
imp 1098 90
imp 1099 90
all 1100
imp 1101 90
imp 1102 90
all 1103
imp 1104 90
imp 1105 90
all 1106
imp 1107 90
imp 1108 90
all 1109
imp 1110 90
imp 1111 90
all 1112
imp 1113 90
imp 1114 90
all 1115
imp 1116 90
imp 232 1117
imp 216 1118
imp 1058 1119
all 1120
all 1121
all 1122
imp 1123 90
imp 1053 1124
imp 1125 90
imp 1126 90
imp 169 1127
imp 1128 90
imp 1129 90
all 1130
imp 1131 90
imp 1132 90
all 1133
imp 1134 90
* 234 526
+ 1136 534
v n28
+ 555 527
* 1138 1139
+ 547 522
* 521 1141
+ 1140 1142
+ 1137 1143
+ 1144 17
* 170 526
+ 1146 517
* 521 1139
* 1138 1141
+ 1148 1149
+ 1147 1150
+ 1151 97
= 1145 1152
+ 535 551
* 171 526
+ 1155 554
+ 1154 1156
+ 1157 1
+ 519 543
* 175 526
+ 1160 546
+ 1159 1161
+ 1162 5
= 1158 1163
imp 1164 90
imp 286 1165
imp 1166 90
imp 1167 90
imp 1153 1168
imp 1169 90
imp 1170 90
imp 256 1171
imp 1172 90
imp 1173 90
imp 254 1174
imp 1175 90
imp 1176 90
imp 244 1177
imp 1178 90
imp 1179 90
all 1180
imp 1181 90
imp 1182 90
all 1183
imp 1184 90
imp 1185 90
all 1186
imp 1187 90
imp 1188 90
all 1189
imp 1190 90
imp 1191 90
all 1192
imp 1193 90
imp 1194 90
all 1195
imp 1196 90
imp 1197 90
all 1198
imp 1199 90
imp 1200 90
all 1201
imp 1202 90
imp 232 1203
imp 216 1204
imp 854 1205
all 1206
all 1207
all 1208
imp 1209 90
imp 850 1210
imp 1211 90
imp 1212 90
imp 169 1213
imp 1214 90
imp 1215 90
all 1216
imp 1217 90
imp 1218 90
all 1219
imp 1220 90
imp 1221 90
all 1222
imp 1223 90
imp 1224 90
all 1225
imp 1226 90
imp 1227 90
all 1228
imp 1229 90
imp 1230 90
all 1231
* 234 521
+ 1233 1146
v n29
* 1235 548
* 1138 556
+ 1236 1237
+ 1234 1238
+ 1239 17
* 170 521
+ 1241 1136
* 1138 548
* 1235 556
+ 1243 1244
+ 1242 1245
+ 1246 97
= 1240 1247
* 171 521
+ 1249 1160
+ 520 1250
+ 1251 1
* 175 521
+ 1253 1155
+ 536 1254
+ 1255 5
= 1252 1256
imp 1257 90
imp 286 1258
imp 1259 90
imp 1260 90
imp 1248 1261
imp 1262 90
imp 1263 90
imp 256 1264
imp 1265 90
imp 1266 90
imp 254 1267
imp 1268 90
imp 1269 90
imp 244 1270
imp 1271 90
imp 1272 90
all 1273
imp 1274 90
imp 1275 90
all 1276
imp 1277 90
imp 1278 90
all 1279
imp 1280 90
imp 1281 90
all 1282
imp 1283 90
imp 1284 90
all 1285
imp 1286 90
imp 1287 90
all 1288
imp 1289 90
imp 1290 90
all 1291
imp 1292 90
imp 1293 90
all 1294
imp 1295 90
imp 232 1296
imp 216 1297
imp 854 1298
all 1299
all 1300
all 1301
imp 1302 90
imp 850 1303
imp 1304 90
imp 1305 90
imp 169 1306
imp 1307 90
imp 1308 90
all 1309
imp 1310 90
imp 1311 90
all 1312
imp 1313 90
imp 1314 90
all 1315
imp 1316 90
imp 1317 90
all 1318
imp 1319 90
imp 1320 90
all 1321
imp 1322 90
imp 1323 90
all 1324
imp 1325 90
* 234 1138
+ 1327 1241
v n30
+ 1155 270
* 1329 1330
+ 1160 264
* 1235 1332
+ 1331 1333
+ 1328 1334
+ 1335 17
* 170 1138
+ 1337 1233
* 1235 1330
* 1329 1332
+ 1339 1340
+ 1338 1341
+ 1342 97
= 1336 1343
+ 1136 295
* 171 1138
+ 1346 1253
+ 1345 1347
+ 1348 1
+ 1146 287
* 175 1138
+ 1351 1249
+ 1350 1352
+ 1353 5
= 1349 1354
imp 1355 90
imp 286 1356
imp 1357 90
imp 1358 90
imp 1344 1359
imp 1360 90
imp 1361 90
imp 256 1362
imp 1363 90
imp 1364 90
imp 254 1365
imp 1366 90
imp 1367 90
imp 244 1368
imp 1369 90
imp 1370 90
all 1371
imp 1372 90
imp 1373 90
all 1374
imp 1375 90
imp 1376 90
all 1377
imp 1378 90
imp 1379 90
all 1380
imp 1381 90
imp 1382 90
all 1383
imp 1384 90
imp 1385 90
all 1386
imp 1387 90
imp 1388 90
all 1389
imp 1390 90
imp 1391 90
all 1392
imp 1393 90
imp 232 1394
imp 216 1395
imp 854 1396
all 1397
all 1398
all 1399
imp 1400 90
imp 850 1401
imp 1402 90
imp 1403 90
imp 169 1404
imp 1405 90
imp 1406 90
all 1407
imp 1408 90
imp 1409 90
all 1410
imp 1411 90
imp 1412 90
all 1413
imp 1414 90
imp 1415 90
all 1416
imp 1417 90
imp 1418 90
all 1419
imp 1420 90
imp 1421 90
all 1422
imp 1423 90
all 1424
* 234 1235
+ 1426 1337
v n31
* 1428 411
* 1329 413
+ 1429 1430
+ 1427 1431
+ 1432 17
* 170 1235
+ 1434 1327
* 1329 411
* 1428 413
+ 1436 1437
+ 1435 1438
+ 1439 97
= 1433 1440
* 171 1235
+ 1442 1351
+ 426 1443
+ 1444 1
* 175 1235
+ 1446 1346
+ 431 1447
+ 1448 5
= 1445 1449
imp 1450 90
imp 286 1451
imp 1452 90
imp 1453 90
imp 1441 1454
imp 1455 90
imp 1456 90
imp 256 1457
imp 1458 90
imp 1459 90
imp 254 1460
imp 1461 90
imp 1462 90
imp 244 1463
imp 1464 90
imp 1465 90
all 1466
imp 1467 90
imp 1468 90
all 1469
imp 1470 90
imp 1471 90
all 1472
imp 1473 90
imp 1474 90
all 1475
imp 1476 90
imp 1477 90
all 1478
imp 1479 90
imp 1480 90
all 1481
imp 1482 90
imp 1483 90
all 1484
imp 1485 90
imp 1486 90
all 1487
imp 1488 90
imp 232 1489
imp 216 1490
imp 854 1491
all 1492
all 1493
all 1494
imp 1495 90
imp 850 1496
imp 1497 90
imp 1498 90
imp 169 1499
imp 1500 90
imp 1501 90
all 1502
imp 1503 90
imp 1504 90
all 1505
imp 1506 90
imp 1507 90
all 1508
imp 1509 90
imp 1510 90
all 1511
imp 1512 90
imp 1513 90
all 1514
imp 1515 90
imp 1516 90
all 1517
imp 1518 90
all 1519
all 1520
* 234 1329
+ 1522 277
v n32
* 1524 411
+ 1525 1437
+ 1523 1526
+ 1527 17
* 170 1329
+ 1529 258
* 1524 413
+ 1429 1531
+ 1530 1532
+ 1533 97
= 1528 1534
* 171 1329
+ 1536 298
+ 426 1537
+ 1538 1
* 175 1329
+ 1540 290
+ 431 1541
+ 1542 5
= 1539 1543
imp 1544 90
imp 286 1545
imp 1546 90
imp 1547 90
imp 1535 1548
imp 1549 90
imp 1550 90
imp 256 1551
imp 1552 90
imp 1553 90
imp 254 1554
imp 1555 90
imp 1556 90
imp 244 1557
imp 1558 90
imp 1559 90
all 1560
imp 1561 90
imp 1562 90
all 1563
imp 1564 90
imp 1565 90
all 1566
imp 1567 90
imp 1568 90
all 1569
imp 1570 90
imp 1571 90
all 1572
imp 1573 90
imp 1574 90
all 1575
imp 1576 90
imp 1577 90
all 1578
imp 1579 90
imp 1580 90
all 1581
imp 1582 90
imp 232 1583
imp 216 1584
imp 854 1585
all 1586
all 1587
all 1588
imp 1589 90
imp 850 1590
imp 1591 90
imp 1592 90
imp 169 1593
imp 1594 90
imp 1595 90
all 1596
imp 1597 90
imp 1598 90
all 1599
imp 1600 90
imp 1601 90
all 1602
imp 1603 90
imp 1604 90
all 1605
imp 1606 90
imp 1607 90
all 1608
imp 1609 90
imp 1610 90
all 1611
imp 1612 90
all 1613
all 1614
all 1615
v n33
* 1617 411
+ 1618 1531
+ 409 1619
+ 1620 17
* 1617 413
+ 1525 1622
+ 419 1623
+ 1624 97
= 1621 1625
imp 1626 440
imp 1627 90
imp 1628 90
imp 256 1629
imp 1630 90
imp 1631 90
imp 254 1632
imp 1633 90
imp 1634 90
imp 244 1635
imp 1636 90
imp 1637 90
all 1638
imp 1639 90
imp 1640 90
all 1641
imp 1642 90
imp 1643 90
all 1644
imp 1645 90
imp 1646 90
all 1647
imp 1648 90
imp 1649 90
all 1650
imp 1651 90
imp 1652 90
all 1653
imp 1654 90
imp 1655 90
all 1656
imp 1657 90
imp 1658 90
all 1659
imp 1660 90
imp 232 1661
imp 216 1662
imp 854 1663
all 1664
all 1665
all 1666
imp 1667 90
imp 850 1668
imp 1669 90
imp 1670 90
imp 169 1671
imp 1672 90
imp 1673 90
all 1674
imp 1675 90
imp 1676 90
all 1677
imp 1678 90
imp 1679 90
all 1680
imp 1681 90
imp 1682 90
all 1683
imp 1684 90
imp 1685 90
all 1686
imp 1687 90
imp 1688 90
all 1689
imp 1690 90
all 1691
all 1692
all 1693
all 1694
v n34
* 1696 411
+ 1697 414
+ 409 1698
+ 1699 17
* 1696 413
+ 420 1701
+ 419 1702
+ 1703 97
= 1700 1704
imp 1705 440
imp 1706 90
imp 1707 90
imp 256 1708
imp 1709 90
imp 1710 90
imp 254 1711
imp 1712 90
imp 1713 90
imp 244 1714
imp 1715 90
imp 1716 90
all 1717
imp 1718 90
imp 1719 90
all 1720
imp 1721 90
imp 1722 90
all 1723
imp 1724 90
imp 1725 90
all 1726
imp 1727 90
imp 1728 90
all 1729
imp 1730 90
imp 1731 90
all 1732
imp 1733 90
imp 1734 90
all 1735
imp 1736 90
imp 1737 90
all 1738
imp 1739 90
imp 232 1740
imp 216 1741
imp 854 1742
all 1743
all 1744
all 1745
imp 1746 90
imp 850 1747
imp 1748 90
imp 1749 90
imp 169 1750
imp 1751 90
imp 1752 90
all 1753
imp 1754 90
imp 1755 90
all 1756
imp 1757 90
imp 1758 90
all 1759
imp 1760 90
imp 1761 90
all 1762
imp 1763 90
imp 1764 90
all 1765
imp 1766 90
imp 1767 90
all 1768
imp 1769 90
all 1770
all 1771
all 1772
all 1773
all 1774
mp 951 1029 1029
spec 888 494 1776
spec 1775 402 1777
spec 1695 233 1778
spec 1616 245 1779
spec 1521 234 1780
spec 1425 170 1781
spec 1326 1 1782
+ 494 402
+ 1784 1
= 1785 172
imp 1786 90
all 1787
imp 1788 90
+ 619 494
+ 1790 1
= 1791 235
imp 1792 90
all 1793
imp 1794 90
= 993 702
imp 1796 90
all 1797
imp 1798 90
+ 511 627
+ 1800 1
+ 233 245
= 1801 1802
imp 1803 90
all 1804
imp 1805 90
* 1784 1784
+ 1807 494
* 1802 1802
+ 1809 233
+ 1808 1810
* 1811 1811
+ 1812 1808
s 1813
+ 1814 1
= 1815 388
imp 1816 90
all 1817
imp 1818 90
+ 393 1813
= 17 1820
imp 1821 90
all 1822
imp 1823 90
imp 1824 90
imp 1819 1825
imp 1826 90
imp 407 1205
all 1828
all 1829
all 1830
imp 1831 90
imp 1827 1832
imp 1833 90
imp 1834 90
imp 169 1835
imp 1836 90
imp 1837 90
all 1838
imp 1839 90
imp 1840 90
all 1841
imp 1842 90
+ 495 1
= 1844 619
imp 1845 90
all 1846
imp 1847 90
+ 51 627
s 1849
+ 1850 1
= 1851 511
imp 1852 90
all 1853
imp 1854 90
* 627 627
+ 1856 959
+ 960 962
* 511 1858
v n15
* 402 494
* 494 402
+ 1861 1862
* 1860 1863
+ 1859 1864
+ 1857 1865
+ 1866 0
* 619 627
* 627 619
+ 1868 1869
* 1860 1858
* 511 1863
+ 1871 1872
+ 1870 1873
+ 1874 51
= 1867 1875
= 1862 0
= 1869 0
* 1860 511
= 1879 0
v n16
* 1881 1860
= 1882 0
* 511 511
+ 1884 1856
* 1860 961
* 1881 973
+ 1886 1887
+ 1885 1888
+ 1889 0
* 627 511
+ 1891 953
* 1881 961
* 1860 973
+ 1893 1894
+ 1892 1895
+ 1896 51
= 1890 1897
+ 51 511
s 1899
+ 1900 1
= 1901 1860
imp 1902 90
all 1903
imp 1904 90
s 619
+ 1906 1
= 1907 627
imp 1908 90
all 1909
imp 1910 90
s 245
* 1912 5
s 1913
= 1038 1914
imp 1915 90
all 1916
imp 1917 90
* 1 1914
+ 1919 243
= 17 1920
imp 1921 90
all 1922
imp 1923 90
imp 1924 90
imp 1918 1925
imp 1926 90
= 197 494
imp 1928 90
all 1929
imp 1930 90
imp 1931 1298
all 1932
all 1933
all 1934
imp 1935 90
imp 1927 1936
imp 1937 90
imp 1938 90
imp 169 1939
imp 1940 90
imp 1941 90
all 1942
imp 1943 90
imp 1944 90
all 1945
imp 1946 90
* 1790 1790
+ 1948 619
+ 402 97
* 1950 1950
+ 1951 402
+ 1949 1952
* 1953 1953
+ 1954 1949
s 1955
+ 1956 1
s 1912
* 1958 5
s 1959
= 1957 1960
imp 1961 90
all 1962
imp 1963 90
* 1 1960
+ 1965 1955
= 17 1966
imp 1967 90
all 1968
imp 1969 90
imp 1970 90
imp 1964 1971
imp 1972 90
= 197 495
imp 1974 90
all 1975
imp 1976 90
imp 1977 1298
all 1978
all 1979
all 1980
imp 1981 90
imp 1973 1982
imp 1983 90
imp 1984 90
imp 169 1985
imp 1986 90
imp 1987 90
all 1988
imp 1989 90
imp 1990 90
all 1991
imp 1992 90
+ 1860 511
+ 1994 1
= 1995 699
imp 1996 90
all 1997
imp 1998 90
imp 1993 1999
imp 1947 2000
imp 1911 2001
imp 1905 2002
imp 1898 2003
imp 956 2004
imp 954 2005
imp 1883 2006
* 265 1881
= 2008 0
* 1860 1860
+ 2010 1884
* 1881 1857
* 265 1870
+ 2012 2013
+ 2011 2014
+ 2015 0
* 511 1860
+ 2017 1879
* 265 1857
* 1881 1870
+ 2019 2020
+ 2018 2021
+ 2022 51
= 2016 2023
+ 51 1860
s 2025
+ 2026 1
= 2027 1881
imp 2028 90
all 2029
imp 2030 90
s 627
+ 2032 1
= 2033 511
imp 2034 90
all 2035
imp 2036 90
+ 704 174
* 2038 2038
+ 2039 704
s 2040
+ 2041 1
s 233
* 2043 5
s 2044
= 2042 2045
imp 2046 90
all 2047
imp 2048 90
* 1 2045
+ 2050 2040
= 17 2051
imp 2052 90
all 2053
imp 2054 90
imp 2055 90
imp 2049 2056
imp 2057 90
= 197 619
imp 2059 90
all 2060
imp 2061 90
* 1329 1156
* 1235 1161
+ 2063 2064
+ 1328 2065
+ 2066 17
* 1235 1156
* 1329 1161
+ 2068 2069
+ 1338 2070
+ 2071 97
= 2067 2072
+ 1137 1347
+ 2074 1
+ 1147 1352
+ 2076 5
= 2075 2077
imp 2078 90
imp 286 2079
imp 2080 90
imp 2081 90
imp 2073 2082
imp 2083 90
imp 2084 90
imp 256 2085
imp 2086 90
imp 2087 90
imp 254 2088
imp 2089 90
imp 2090 90
imp 244 2091
imp 2092 90
imp 2093 90
all 2094
imp 2095 90
imp 2096 90
all 2097
imp 2098 90
imp 2099 90
all 2100
imp 2101 90
imp 2102 90
all 2103
imp 2104 90
imp 2105 90
all 2106
imp 2107 90
imp 2108 90
all 2109
imp 2110 90
imp 2111 90
all 2112
imp 2113 90
imp 2114 90
all 2115
imp 2116 90
imp 232 2117
imp 216 2118
imp 2062 2119
all 2120
all 2121
all 2122
imp 2123 90
imp 2058 2124
imp 2125 90
imp 2126 90
imp 169 2127
imp 2128 90
imp 2129 90
all 2130
imp 2131 90
imp 2132 90
all 2133
imp 2134 90
* 992 992
+ 2136 627
+ 2137 178
* 2138 2138
+ 2139 2137
s 2140
+ 2141 1
s 2043
* 2143 5
s 2144
= 2142 2145
imp 2146 90
all 2147
imp 2148 90
* 1 2145
+ 2150 2140
= 17 2151
imp 2152 90
all 2153
imp 2154 90
imp 2155 90
imp 2149 2156
imp 2157 90
= 197 1906
imp 2159 90
all 2160
imp 2161 90
imp 2162 2119
all 2163
all 2164
all 2165
imp 2166 90
imp 2158 2167
imp 2168 90
imp 2169 90
imp 169 2170
imp 2171 90
imp 2172 90
all 2173
imp 2174 90
imp 2175 90
all 2176
imp 2177 90
+ 1881 1860
+ 2179 1
= 2180 1784
imp 2181 90
all 2182
imp 2183 90
imp 2178 2184
imp 2135 2185
imp 2037 2186
imp 2031 2187
imp 2024 2188
imp 1878 2189
imp 1880 2190
imp 2009 2191
all 2192
* 263 265
= 2194 0
* 1881 1881
+ 2196 2010
* 265 1885
* 263 1892
+ 2198 2199
+ 2197 2200
+ 2201 0
* 1860 1881
+ 2203 1882
* 263 1885
* 265 1892
+ 2205 2206
+ 2204 2207
+ 2208 51
= 2202 2209
+ 51 1881
s 2211
+ 2212 1
= 2213 265
imp 2214 90
all 2215
imp 2216 90
+ 798 1
= 2218 1860
imp 2219 90
all 2220
imp 2221 90
+ 1810 237
* 2223 2223
+ 2224 1810
s 2225
+ 2226 1
* 403 5
s 2228
= 2227 2229
imp 2230 90
all 2231
imp 2232 90
* 1 2229
+ 2234 2225
= 17 2235
imp 2236 90
all 2237
imp 2238 90
imp 2239 90
imp 2233 2240
imp 2241 90
= 197 627
imp 2243 90
all 2244
imp 2245 90
* 1428 1250
* 1329 1254
+ 2247 2248
+ 1427 2249
+ 2250 17
* 1329 1250
* 1428 1254
+ 2252 2253
+ 1435 2254
+ 2255 97
= 2251 2256
+ 1234 1443
+ 2258 1
+ 1242 1447
+ 2260 5
= 2259 2261
imp 2262 90
imp 286 2263
imp 2264 90
imp 2265 90
imp 2257 2266
imp 2267 90
imp 2268 90
imp 256 2269
imp 2270 90
imp 2271 90
imp 254 2272
imp 2273 90
imp 2274 90
imp 244 2275
imp 2276 90
imp 2277 90
all 2278
imp 2279 90
imp 2280 90
all 2281
imp 2282 90
imp 2283 90
all 2284
imp 2285 90
imp 2286 90
all 2287
imp 2288 90
imp 2289 90
all 2290
imp 2291 90
imp 2292 90
all 2293
imp 2294 90
imp 2295 90
all 2296
imp 2297 90
imp 2298 90
all 2299
imp 2300 90
imp 232 2301
imp 216 2302
imp 2246 2303
all 2304
all 2305
all 2306
imp 2307 90
imp 2242 2308
imp 2309 90
imp 2310 90
imp 169 2311
imp 2312 90
imp 2313 90
all 2314
imp 2315 90
imp 2316 90
all 2317
imp 2318 90
+ 511 171
* 2320 2320
+ 2321 511
+ 2322 178
* 2323 2323
+ 2324 2322
s 2325
+ 2326 1
s 403
* 2328 5
s 2329
= 2327 2330
imp 2331 90
all 2332
imp 2333 90
* 1 2330
+ 2335 2325
= 17 2336
imp 2337 90
all 2338
imp 2339 90
imp 2340 90
imp 2334 2341
imp 2342 90
= 197 2032
imp 2344 90
all 2345
imp 2346 90
imp 2347 2303
all 2348
all 2349
all 2350
imp 2351 90
imp 2343 2352
imp 2353 90
imp 2354 90
imp 169 2355
imp 2356 90
imp 2357 90
all 2358
imp 2359 90
imp 2360 90
all 2361
imp 2362 90
+ 265 1881
+ 2364 1
+ 619 97
= 2365 2366
imp 2367 90
all 2368
imp 2369 90
imp 2363 2370
imp 2319 2371
imp 2222 2372
imp 2217 2373
imp 2210 2374
imp 954 2375
imp 1883 2376
imp 2195 2377
all 2378
all 2379
* 259 263
= 2381 0
* 265 265
+ 2383 2196
* 263 2011
* 259 2018
+ 2385 2386
+ 2384 2387
+ 2388 0
* 1881 265
+ 2390 2008
* 259 2011
* 263 2018
+ 2392 2393
+ 2391 2394
+ 2395 51
= 2389 2396
+ 51 265
s 2398
+ 2399 1
= 2400 263
imp 2401 90
all 2402
imp 2403 90
s 1860
+ 2405 1
= 2406 1881
imp 2407 90
all 2408
imp 2409 90
+ 1522 1434
* 1524 1347
* 1428 1352
+ 2412 2413
+ 2411 2414
+ 2415 17
+ 1529 1426
* 1428 1347
* 1524 1352
+ 2418 2419
+ 2417 2420
+ 2421 97
= 2416 2422
+ 1536 1446
+ 1328 2424
+ 2425 1
+ 1540 1442
+ 1338 2427
+ 2428 5
= 2426 2429
imp 2430 90
imp 286 2431
imp 2432 90
imp 2433 90
imp 2423 2434
imp 2435 90
imp 2436 90
imp 256 2437
imp 2438 90
imp 2439 90
imp 254 2440
imp 2441 90
imp 2442 90
imp 244 2443
imp 2444 90
imp 2445 90
all 2446
imp 2447 90
imp 2448 90
all 2449
imp 2450 90
imp 2451 90
all 2452
imp 2453 90
imp 2454 90
all 2455
imp 2456 90
imp 2457 90
all 2458
imp 2459 90
imp 2460 90
all 2461
imp 2462 90
imp 2463 90
all 2464
imp 2465 90
imp 2466 90
all 2467
imp 2468 90
imp 232 2469
imp 216 2470
imp 515 2471
all 2472
all 2473
all 2474
imp 2475 90
imp 721 2476
imp 2477 90
imp 2478 90
imp 169 2479
imp 2480 90
imp 2481 90
all 2482
imp 2483 90
imp 2484 90
all 2485
imp 2486 90
imp 802 2471
all 2488
all 2489
all 2490
imp 2491 90
imp 797 2492
imp 2493 90
imp 2494 90
imp 169 2495
imp 2496 90
imp 2497 90
all 2498
imp 2499 90
imp 2500 90
all 2501
imp 2502 90
+ 263 265
+ 2504 1
= 2505 176
imp 2506 90
all 2507
imp 2508 90
imp 2503 2509
imp 2487 2510
imp 2410 2511
imp 2404 2512
imp 2397 2513
imp 1880 2514
imp 2009 2515
imp 2382 2516
all 2517
all 2518
all 2519
* 257 259
= 2521 0
* 263 263
+ 2523 2383
* 259 2197
* 257 2204
+ 2525 2526
+ 2524 2527
+ 2528 0
* 265 263
+ 2530 2194
* 257 2197
* 259 2204
+ 2532 2533
+ 2531 2534
+ 2535 51
= 2529 2536
+ 51 263
s 2538
+ 2539 1
= 2540 259
imp 2541 90
all 2542
imp 2543 90
s 1881
+ 2545 1
= 2546 265
imp 2547 90
all 2548
imp 2549 90
+ 233 234
* 2551 2551
+ 2552 233
+ 1808 2553
* 2554 2554
+ 2555 1808
s 2556
+ 2557 1
* 1906 5
s 2559
= 2558 2560
imp 2561 90
all 2562
imp 2563 90
* 1 2560
+ 2565 2556
= 17 2566
imp 2567 90
all 2568
imp 2569 90
imp 2570 90
imp 2564 2571
imp 2572 90
= 197 1860
imp 2574 90
all 2575
imp 2576 90
* 234 1428
+ 2578 1529
* 1617 1443
* 1524 1447
+ 2580 2581
+ 2579 2582
+ 2583 17
* 170 1428
+ 2585 1522
* 1524 1443
* 1617 1447
+ 2587 2588
+ 2586 2589
+ 2590 97
= 2584 2591
* 171 1428
+ 2593 1540
+ 1427 2594
+ 2595 1
* 175 1428
+ 2597 1536
+ 1435 2598
+ 2599 5
= 2596 2600
imp 2601 90
imp 286 2602
imp 2603 90
imp 2604 90
imp 2592 2605
imp 2606 90
imp 2607 90
imp 256 2608
imp 2609 90
imp 2610 90
imp 254 2611
imp 2612 90
imp 2613 90
imp 244 2614
imp 2615 90
imp 2616 90
all 2617
imp 2618 90
imp 2619 90
all 2620
imp 2621 90
imp 2622 90
all 2623
imp 2624 90
imp 2625 90
all 2626
imp 2627 90
imp 2628 90
all 2629
imp 2630 90
imp 2631 90
all 2632
imp 2633 90
imp 2634 90
all 2635
imp 2636 90
imp 2637 90
all 2638
imp 2639 90
imp 232 2640
imp 216 2641
imp 2577 2642
all 2643
all 2644
all 2645
imp 2646 90
imp 2573 2647
imp 2648 90
imp 2649 90
imp 169 2650
imp 2651 90
imp 2652 90
all 2653
imp 2654 90
imp 2655 90
all 2656
imp 2657 90
s 1906
* 2659 5
s 2660
= 183 2661
imp 2662 90
all 2663
imp 2664 90
* 1 2661
+ 2666 181
= 17 2667
imp 2668 90
all 2669
imp 2670 90
imp 2671 90
imp 2665 2672
imp 2673 90
= 197 2405
imp 2675 90
all 2676
imp 2677 90
imp 2678 2642
all 2679
all 2680
all 2681
imp 2682 90
imp 2674 2683
imp 2684 90
imp 2685 90
imp 169 2686
imp 2687 90
imp 2688 90
all 2689
imp 2690 90
imp 2691 90
all 2692
imp 2693 90
+ 259 263
+ 2695 1
= 2696 176
imp 2697 90
all 2698
imp 2699 90
imp 2694 2700
imp 2658 2701
imp 2550 2702
imp 2544 2703
imp 2537 2704
imp 1883 2705
imp 2195 2706
imp 2522 2707
all 2708
all 2709
all 2710
all 2711
* 269 257
= 2713 0
* 259 259
+ 2715 2523
* 257 2384
* 269 2391
+ 2717 2718
+ 2716 2719
+ 2720 0
* 263 259
+ 2722 2381
* 269 2384
* 257 2391
+ 2724 2725
+ 2723 2726
+ 2727 51
= 2721 2728
+ 51 259
s 2730
+ 2731 1
= 2732 257
imp 2733 90
all 2734
imp 2735 90
s 265
+ 2737 1
= 2738 263
imp 2739 90
all 2740
imp 2741 90
+ 1949 704
* 2743 2743
+ 2744 1949
s 2745
+ 2746 1
* 2032 5
s 2748
= 2747 2749
imp 2750 90
all 2751
imp 2752 90
* 1 2749
+ 2754 2745
= 17 2755
imp 2756 90
all 2757
imp 2758 90
imp 2759 90
imp 2753 2760
imp 2761 90
= 197 1881
imp 2763 90
all 2764
imp 2765 90
* 234 1524
+ 2767 2585
* 1696 2424
* 1617 2427
+ 2769 2770
+ 2768 2771
+ 2772 17
* 170 1524
+ 2774 2578
* 1617 2424
* 1696 2427
+ 2776 2777
+ 2775 2778
+ 2779 97
= 2773 2780
* 171 1524
+ 2782 2597
+ 2411 2783
+ 2784 1
* 175 1524
+ 2786 2593
+ 2417 2787
+ 2788 5
= 2785 2789
imp 2790 90
imp 286 2791
imp 2792 90
imp 2793 90
imp 2781 2794
imp 2795 90
imp 2796 90
imp 256 2797
imp 2798 90
imp 2799 90
imp 254 2800
imp 2801 90
imp 2802 90
imp 244 2803
imp 2804 90
imp 2805 90
all 2806
imp 2807 90
imp 2808 90
all 2809
imp 2810 90
imp 2811 90
all 2812
imp 2813 90
imp 2814 90
all 2815
imp 2816 90
imp 2817 90
all 2818
imp 2819 90
imp 2820 90
all 2821
imp 2822 90
imp 2823 90
all 2824
imp 2825 90
imp 2826 90
all 2827
imp 2828 90
imp 232 2829
imp 216 2830
imp 2766 2831
all 2832
all 2833
all 2834
imp 2835 90
imp 2762 2836
imp 2837 90
imp 2838 90
imp 169 2839
imp 2840 90
imp 2841 90
all 2842
imp 2843 90
imp 2844 90
all 2845
imp 2846 90
s 2032
* 2848 5
s 2849
= 183 2850
imp 2851 90
all 2852
imp 2853 90
* 1 2850
+ 2855 181
= 17 2856
imp 2857 90
all 2858
imp 2859 90
imp 2860 90
imp 2854 2861
imp 2862 90
= 197 2545
imp 2864 90
all 2865
imp 2866 90
imp 2867 2831
all 2868
all 2869
all 2870
imp 2871 90
imp 2863 2872
imp 2873 90
imp 2874 90
imp 169 2875
imp 2876 90
imp 2877 90
all 2878
imp 2879 90
imp 2880 90
all 2881
imp 2882 90
+ 257 259
+ 2884 1
= 2885 176
imp 2886 90
all 2887
imp 2888 90
imp 2883 2889
imp 2847 2890
imp 2742 2891
imp 2736 2892
imp 2729 2893
imp 2009 2894
imp 2382 2895
imp 2714 2896
all 2897
all 2898
all 2899
all 2900
all 2901
* 262 269
= 2903 0
* 257 257
+ 2905 2715
* 269 2524
* 262 2531
+ 2907 2908
+ 2906 2909
+ 2910 0
* 259 257
+ 2912 2521
* 262 2524
* 269 2531
+ 2914 2915
+ 2913 2916
+ 2917 51
= 2911 2918
+ 51 257
s 2920
+ 2921 1
= 2922 269
imp 2923 90
all 2924
imp 2925 90
s 263
+ 2927 1
= 2928 259
imp 2929 90
all 2930
imp 2931 90
+ 627 233
* 2933 2933
+ 2934 627
+ 2935 704
* 2936 2936
+ 2937 2935
s 2938
+ 2939 1
* 798 5
s 2941
= 2940 2942
imp 2943 90
all 2944
imp 2945 90
* 1 2942
+ 2947 2938
= 17 2948
imp 2949 90
all 2950
imp 2951 90
imp 2952 90
imp 2946 2953
imp 2954 90
= 197 265
imp 2956 90
all 2957
imp 2958 90
* 234 1617
+ 2960 2774
v n35
* 2962 2594
* 1696 2598
+ 2963 2964
+ 2961 2965
+ 2966 17
* 170 1617
+ 2968 2767
* 1696 2594
* 2962 2598
+ 2970 2971
+ 2969 2972
+ 2973 97
= 2967 2974
* 171 1617
+ 2976 2786
+ 2579 2977
+ 2978 1
* 175 1617
+ 2980 2782
+ 2586 2981
+ 2982 5
= 2979 2983
imp 2984 90
imp 286 2985
imp 2986 90
imp 2987 90
imp 2975 2988
imp 2989 90
imp 2990 90
imp 256 2991
imp 2992 90
imp 2993 90
imp 254 2994
imp 2995 90
imp 2996 90
imp 244 2997
imp 2998 90
imp 2999 90
all 3000
imp 3001 90
imp 3002 90
all 3003
imp 3004 90
imp 3005 90
all 3006
imp 3007 90
imp 3008 90
all 3009
imp 3010 90
imp 3011 90
all 3012
imp 3013 90
imp 3014 90
all 3015
imp 3016 90
imp 3017 90
all 3018
imp 3019 90
imp 3020 90
all 3021
imp 3022 90
imp 232 3023
imp 216 3024
imp 2959 3025
all 3026
all 3027
all 3028
imp 3029 90
imp 2955 3030
imp 3031 90
imp 3032 90
imp 169 3033
imp 3034 90
imp 3035 90
all 3036
imp 3037 90
imp 3038 90
all 3039
imp 3040 90
s 798
* 3042 5
s 3043
= 183 3044
imp 3045 90
all 3046
imp 3047 90
* 1 3044
+ 3049 181
= 17 3050
imp 3051 90
all 3052
imp 3053 90
imp 3054 90
imp 3048 3055
imp 3056 90
= 197 2737
imp 3058 90
all 3059
imp 3060 90
imp 3061 3025
all 3062
all 3063
all 3064
imp 3065 90
imp 3057 3066
imp 3067 90
imp 3068 90
imp 169 3069
imp 3070 90
imp 3071 90
all 3072
imp 3073 90
imp 3074 90
all 3075
imp 3076 90
+ 269 257
+ 3078 1
= 3079 176
imp 3080 90
all 3081
imp 3082 90
imp 3077 3083
imp 3041 3084
imp 2932 3085
imp 2926 3086
imp 2919 3087
imp 2195 3088
imp 2522 3089
imp 2904 3090
all 3091
all 3092
all 3093
all 3094
all 3095
all 3096
* 410 262
= 3098 0
* 269 269
+ 3100 2905
* 262 2716
* 410 2723
+ 3102 3103
+ 3101 3104
+ 3105 0
* 257 269
+ 3107 2713
* 410 2716
* 262 2723
+ 3109 3110
+ 3108 3111
+ 3112 51
= 3106 3113
+ 51 269
s 3115
+ 3116 1
= 3117 262
imp 3118 90
all 3119
imp 3120 90
s 259
+ 3122 1
= 3123 257
imp 3124 90
all 3125
imp 3126 90
* 2405 5
s 3128
= 709 3129
imp 3130 90
all 3131
imp 3132 90
* 1 3129
+ 3134 707
= 17 3135
imp 3136 90
all 3137
imp 3138 90
imp 3139 90
imp 3133 3140
imp 3141 90
= 197 263
imp 3143 90
all 3144
imp 3145 90
* 234 1696
+ 3147 2968
v n36
* 3149 2783
* 2962 2787
+ 3150 3151
+ 3148 3152
+ 3153 17
* 170 1696
+ 3155 2960
* 2962 2783
* 3149 2787
+ 3157 3158
+ 3156 3159
+ 3160 97
= 3154 3161
* 171 1696
+ 3163 2980
+ 2768 3164
+ 3165 1
* 175 1696
+ 3167 2976
+ 2775 3168
+ 3169 5
= 3166 3170
imp 3171 90
imp 286 3172
imp 3173 90
imp 3174 90
imp 3162 3175
imp 3176 90
imp 3177 90
imp 256 3178
imp 3179 90
imp 3180 90
imp 254 3181
imp 3182 90
imp 3183 90
imp 244 3184
imp 3185 90
imp 3186 90
all 3187
imp 3188 90
imp 3189 90
all 3190
imp 3191 90
imp 3192 90
all 3193
imp 3194 90
imp 3195 90
all 3196
imp 3197 90
imp 3198 90
all 3199
imp 3200 90
imp 3201 90
all 3202
imp 3203 90
imp 3204 90
all 3205
imp 3206 90
imp 3207 90
all 3208
imp 3209 90
imp 232 3210
imp 216 3211
imp 3146 3212
all 3213
all 3214
all 3215
imp 3216 90
imp 3142 3217
imp 3218 90
imp 3219 90
imp 169 3220
imp 3221 90
imp 3222 90
all 3223
imp 3224 90
imp 3225 90
all 3226
imp 3227 90
s 2405
* 3229 5
s 3230
= 183 3231
imp 3232 90
all 3233
imp 3234 90
* 1 3231
+ 3236 181
= 17 3237
imp 3238 90
all 3239
imp 3240 90
imp 3241 90
imp 3235 3242
imp 3243 90
= 197 2927
imp 3245 90
all 3246
imp 3247 90
imp 3248 3212
all 3249
all 3250
all 3251
imp 3252 90
imp 3244 3253
imp 3254 90
imp 3255 90
imp 169 3256
imp 3257 90
imp 3258 90
all 3259
imp 3260 90
imp 3261 90
all 3262
imp 3263 90
+ 262 269
+ 3265 1
= 3266 176
imp 3267 90
all 3268
imp 3269 90
imp 3264 3270
imp 3228 3271
imp 3127 3272
imp 3121 3273
imp 3114 3274
imp 2382 3275
imp 2714 3276
imp 3099 3277
all 3278
all 3279
all 3280
all 3281
all 3282
all 3283
all 3284
* 518 410
= 3286 0
* 262 262
+ 3288 3100
* 410 2906
* 518 2913
+ 3290 3291
+ 3289 3292
+ 3293 0
* 269 262
+ 3295 2903
* 518 2906
* 410 2913
+ 3297 3298
+ 3296 3299
+ 3300 51
= 3294 3301
+ 51 262
s 3303
+ 3304 1
= 3305 410
imp 3306 90
all 3307
imp 3308 90
s 257
+ 3310 1
= 3311 269
imp 3312 90
all 3313
imp 3314 90
* 234 2962
+ 3316 3155
v n37
* 3318 2977
* 3149 2981
+ 3319 3320
+ 3317 3321
+ 3322 17
* 170 2962
+ 3324 3147
* 3149 2977
* 3318 2981
+ 3326 3327
+ 3325 3328
+ 3329 97
= 3323 3330
* 171 2962
+ 3332 3167
+ 2961 3333
+ 3334 1
* 175 2962
+ 3336 3163
+ 2969 3337
+ 3338 5
= 3335 3339
imp 3340 90
imp 286 3341
imp 3342 90
imp 3343 90
imp 3331 3344
imp 3345 90
imp 3346 90
imp 256 3347
imp 3348 90
imp 3349 90
imp 254 3350
imp 3351 90
imp 3352 90
imp 244 3353
imp 3354 90
imp 3355 90
all 3356
imp 3357 90
imp 3358 90
all 3359
imp 3360 90
imp 3361 90
all 3362
imp 3363 90
imp 3364 90
all 3365
imp 3366 90
imp 3367 90
all 3368
imp 3369 90
imp 3370 90
all 3371
imp 3372 90
imp 3373 90
all 3374
imp 3375 90
imp 3376 90
all 3377
imp 3378 90
imp 232 3379
imp 216 3380
imp 515 3381
all 3382
all 3383
all 3384
imp 3385 90
imp 721 3386
imp 3387 90
imp 3388 90
imp 169 3389
imp 3390 90
imp 3391 90
all 3392
imp 3393 90
imp 3394 90
all 3395
imp 3396 90
imp 802 3381
all 3398
all 3399
all 3400
imp 3401 90
imp 797 3402
imp 3403 90
imp 3404 90
imp 169 3405
imp 3406 90
imp 3407 90
all 3408
imp 3409 90
imp 3410 90
all 3411
imp 3412 90
+ 410 262
+ 3414 1
= 3415 176
imp 3416 90
all 3417
imp 3418 90
imp 3413 3419
imp 3397 3420
imp 3315 3421
imp 3309 3422
imp 3302 3423
imp 2522 3424
imp 2904 3425
imp 3287 3426
all 3427
all 3428
all 3429
all 3430
all 3431
all 3432
all 3433
all 3434
* 516 518
= 3436 0
* 269 233
= 3438 0
* 410 410
+ 3440 3288
+ 3100 963
* 518 3442
* 233 269
+ 3444 3438
* 516 3445
+ 3443 3446
+ 3441 3447
+ 3448 0
* 262 410
+ 3450 3098
* 516 3442
* 518 3445
+ 3452 3453
+ 3451 3454
+ 3455 51
= 3449 3456
+ 51 410
s 3458
+ 3459 1
= 3460 518
imp 3461 90
all 3462
imp 3463 90
= 987 262
imp 3465 90
all 3466
imp 3467 90
* 234 3149
+ 3469 3324
v n38
+ 3163 523
* 3471 3472
+ 3167 528
* 3318 3474
+ 3473 3475
+ 3470 3476
+ 3477 17
* 170 3149
+ 3479 3316
* 3318 3472
* 3471 3474
+ 3481 3482
+ 3480 3483
+ 3484 97
= 3478 3485
+ 3147 544
* 171 3149
+ 3488 3336
+ 3487 3489
+ 3490 1
+ 3155 552
* 175 3149
+ 3493 3332
+ 3492 3494
+ 3495 5
= 3491 3496
imp 3497 90
imp 286 3498
imp 3499 90
imp 3500 90
imp 3486 3501
imp 3502 90
imp 3503 90
imp 256 3504
imp 3505 90
imp 3506 90
imp 254 3507
imp 3508 90
imp 3509 90
imp 244 3510
imp 3511 90
imp 3512 90
all 3513
imp 3514 90
imp 3515 90
all 3516
imp 3517 90
imp 3518 90
all 3519
imp 3520 90
imp 3521 90
all 3522
imp 3523 90
imp 3524 90
all 3525
imp 3526 90
imp 3527 90
all 3528
imp 3529 90
imp 3530 90
all 3531
imp 3532 90
imp 3533 90
all 3534
imp 3535 90
imp 232 3536
imp 216 3537
imp 515 3538
all 3539
all 3540
all 3541
imp 3542 90
imp 721 3543
imp 3544 90
imp 3545 90
imp 169 3546
imp 3547 90
imp 3548 90
all 3549
imp 3550 90
imp 3551 90
all 3552
imp 3553 90
imp 802 3538
all 3555
all 3556
all 3557
imp 3558 90
imp 797 3559
imp 3560 90
imp 3561 90
imp 169 3562
imp 3563 90
imp 3564 90
all 3565
imp 3566 90
imp 3567 90
all 3568
imp 3569 90
+ 518 410
+ 3571 1
= 3572 176
imp 3573 90
all 3574
imp 3575 90
imp 3570 3576
imp 3554 3577
imp 3468 3578
imp 3464 3579
imp 3457 3580
imp 3439 3581
imp 3099 3582
imp 3437 3583
all 3584
all 3585
all 3586
all 3587
all 3588
all 3589
all 3590
all 3591
all 3592
* 526 516
= 3594 0
* 518 518
+ 3596 3440
* 516 964
* 526 967
+ 3598 3599
+ 3597 3600
+ 3601 0
* 410 518
+ 3603 3286
* 526 964
* 516 967
+ 3605 3606
+ 3604 3607
+ 3608 51
= 3602 3609
+ 51 518
s 3611
+ 3612 1
= 3613 516
imp 3614 90
all 3615
imp 3616 90
* 234 3318
+ 3618 3479
v n39
* 3620 524
* 3471 529
+ 3621 3622
+ 3619 3623
+ 3624 17
* 170 3318
+ 3626 3469
* 3471 524
* 3620 529
+ 3628 3629
+ 3627 3630
+ 3631 97
= 3625 3632
* 171 3318
+ 3634 3493
+ 545 3635
+ 3636 1
* 175 3318
+ 3638 3488
+ 553 3639
+ 3640 5
= 3637 3641
imp 3642 90
imp 286 3643
imp 3644 90
imp 3645 90
imp 3633 3646
imp 3647 90
imp 3648 90
imp 256 3649
imp 3650 90
imp 3651 90
imp 254 3652
imp 3653 90
imp 3654 90
imp 244 3655
imp 3656 90
imp 3657 90
all 3658
imp 3659 90
imp 3660 90
all 3661
imp 3662 90
imp 3663 90
all 3664
imp 3665 90
imp 3666 90
all 3667
imp 3668 90
imp 3669 90
all 3670
imp 3671 90
imp 3672 90
all 3673
imp 3674 90
imp 3675 90
all 3676
imp 3677 90
imp 3678 90
all 3679
imp 3680 90
imp 232 3681
imp 216 3682
imp 515 3683
all 3684
all 3685
all 3686
imp 3687 90
imp 721 3688
imp 3689 90
imp 3690 90
imp 169 3691
imp 3692 90
imp 3693 90
all 3694
imp 3695 90
imp 3696 90
all 3697
imp 3698 90
imp 802 3683
all 3700
all 3701
all 3702
imp 3703 90
imp 797 3704
imp 3705 90
imp 3706 90
imp 169 3707
imp 3708 90
imp 3709 90
all 3710
imp 3711 90
imp 3712 90
all 3713
imp 3714 90
+ 516 518
+ 3716 1
= 3717 176
imp 3718 90
all 3719
imp 3720 90
imp 3715 3721
imp 3699 3722
imp 991 3723
imp 3617 3724
imp 3610 3725
imp 958 3726
imp 3287 3727
imp 3595 3728
all 3729
all 3730
all 3731
all 3732
all 3733
all 3734
all 3735
all 3736
all 3737
all 3738
* 521 526
= 3740 0
* 516 494
= 3742 0
* 516 516
+ 3744 960
* 521 967
+ 3605 3746
+ 3745 3747
+ 3748 0
* 494 516
+ 3750 3742
* 521 964
+ 3752 3599
+ 3751 3753
+ 3754 51
= 3749 3755
= 982 526
imp 3757 90
all 3758
imp 3759 90
* 234 3471
+ 3761 519
v n40
* 3763 524
+ 3764 3629
+ 3762 3765
+ 3766 17
* 170 3471
+ 3768 535
* 3763 529
+ 3621 3770
+ 3769 3771
+ 3772 97
= 3767 3773
* 171 3471
+ 3775 547
+ 545 3776
+ 3777 1
* 175 3471
+ 3779 555
+ 553 3780
+ 3781 5
= 3778 3782
imp 3783 90
imp 286 3784
imp 3785 90
imp 3786 90
imp 3774 3787
imp 3788 90
imp 3789 90
imp 256 3790
imp 3791 90
imp 3792 90
imp 254 3793
imp 3794 90
imp 3795 90
imp 244 3796
imp 3797 90
imp 3798 90
all 3799
imp 3800 90
imp 3801 90
all 3802
imp 3803 90
imp 3804 90
all 3805
imp 3806 90
imp 3807 90
all 3808
imp 3809 90
imp 3810 90
all 3811
imp 3812 90
imp 3813 90
all 3814
imp 3815 90
imp 3816 90
all 3817
imp 3818 90
imp 3819 90
all 3820
imp 3821 90
imp 232 3822
imp 216 3823
imp 515 3824
all 3825
all 3826
all 3827
imp 3828 90
imp 721 3829
imp 3830 90
imp 3831 90
imp 169 3832
imp 3833 90
imp 3834 90
all 3835
imp 3836 90
imp 3837 90
all 3838
imp 3839 90
imp 802 3824
all 3841
all 3842
all 3843
imp 3844 90
imp 797 3845
imp 3846 90
imp 3847 90
imp 169 3848
imp 3849 90
imp 3850 90
all 3851
imp 3852 90
imp 3853 90
all 3854
imp 3855 90
+ 526 619
+ 3857 1
= 3858 176
imp 3859 90
all 3860
imp 3861 90
imp 3856 3862
imp 3840 3863
imp 991 3864
imp 3760 3865
imp 3756 3866
imp 958 3867
imp 3743 3868
imp 3741 3869
all 3870
all 3871
all 3872
all 3873
all 3874
all 3875
all 3876
all 3877
all 3878
all 3879
all 3880
* 1138 521
= 3882 0
* 1138 967
+ 3752 3884
+ 961 3885
+ 3886 0
* 1138 964
+ 3888 3746
+ 973 3889
+ 3890 51
= 3887 3891
v n41
* 3893 524
+ 3894 3770
+ 520 3895
+ 3896 17
* 3893 529
+ 3764 3898
+ 536 3899
+ 3900 97
= 3897 3901
imp 3902 563
imp 3903 90
imp 3904 90
imp 256 3905
imp 3906 90
imp 3907 90
imp 254 3908
imp 3909 90
imp 3910 90
imp 244 3911
imp 3912 90
imp 3913 90
all 3914
imp 3915 90
imp 3916 90
all 3917
imp 3918 90
imp 3919 90
all 3920
imp 3921 90
imp 3922 90
all 3923
imp 3924 90
imp 3925 90
all 3926
imp 3927 90
imp 3928 90
all 3929
imp 3930 90
imp 3931 90
all 3932
imp 3933 90
imp 3934 90
all 3935
imp 3936 90
imp 232 3937
imp 216 3938
imp 515 3939
all 3940
all 3941
all 3942
imp 3943 90
imp 721 3944
imp 3945 90
imp 3946 90
imp 169 3947
imp 3948 90
imp 3949 90
all 3950
imp 3951 90
imp 3952 90
all 3953
imp 3954 90
imp 802 3939
all 3956
all 3957
all 3958
imp 3959 90
imp 797 3960
imp 3961 90
imp 3962 90
imp 169 3963
imp 3964 90
imp 3965 90
all 3966
imp 3967 90
imp 3968 90
all 3969
imp 3970 90
imp 3971 997
imp 3955 3972
imp 991 3973
imp 986 3974
imp 3892 3975
imp 958 3976
imp 956 3977
imp 3883 3978
all 3979
all 3980
all 3981
all 3982
all 3983
all 3984
all 3985
all 3986
all 3987
all 3988
all 3989
all 3990
* 1235 627
= 3992 0
* 1235 967
+ 965 3994
+ 961 3995
+ 3996 0
* 1235 964
+ 3998 975
+ 973 3999
+ 4000 51
= 3997 4001
v n42
* 4003 524
+ 4004 530
+ 520 4005
+ 4006 17
* 4003 529
+ 537 4008
+ 536 4009
+ 4010 97
= 4007 4011
imp 4012 563
imp 4013 90
imp 4014 90
imp 256 4015
imp 4016 90
imp 4017 90
imp 254 4018
imp 4019 90
imp 4020 90
imp 244 4021
imp 4022 90
imp 4023 90
all 4024
imp 4025 90
imp 4026 90
all 4027
imp 4028 90
imp 4029 90
all 4030
imp 4031 90
imp 4032 90
all 4033
imp 4034 90
imp 4035 90
all 4036
imp 4037 90
imp 4038 90
all 4039
imp 4040 90
imp 4041 90
all 4042
imp 4043 90
imp 4044 90
all 4045
imp 4046 90
imp 232 4047
imp 216 4048
imp 515 4049
all 4050
all 4051
all 4052
imp 4053 90
imp 721 4054
imp 4055 90
imp 4056 90
imp 169 4057
imp 4058 90
imp 4059 90
all 4060
imp 4061 90
imp 4062 90
all 4063
imp 4064 90
imp 802 4049
all 4066
all 4067
all 4068
imp 4069 90
imp 797 4070
imp 4071 90
imp 4072 90
imp 169 4073
imp 4074 90
imp 4075 90
all 4076
imp 4077 90
imp 4078 90
all 4079
imp 4080 90
imp 4081 997
imp 4065 4082
imp 991 4083
imp 986 4084
imp 4002 4085
imp 958 4086
imp 956 4087
imp 3993 4088
all 4089
all 4090
all 4091
all 4092
all 4093
all 4094
all 4095
all 4096
all 4097
all 4098
all 4099
all 4100
all 4101
mp 1020 1029 1029
spec 1019 1860 4103
spec 4102 511 4104
spec 3991 627 4105
spec 3881 619 4106
spec 3739 494 4107
spec 3593 402 4108
spec 3435 175 4109
spec 3285 97 4110
spec 3097 17 4111
spec 2902 5 4112
spec 2712 1 4113
spec 2520 245 4114
spec 2380 234 4115
spec 2193 170 4116
spec 2007 171 4117
mp 1880 4118 1029
mp 1878 4119 1029
mp 1877 4120 1029
mp 1876 4121 1029
mp 1855 4122 1029
mp 1848 4123 1029
mp 1221 4124 1029
mp 1843 4125 1029
mp 1806 1029 4126
intro 4127
gen 4128
mp 1223 1029 4129
intro 4130
dne 4131
mp 1799 1029 4132
intro 4133
gen 4134
mp 1226 1029 4135
intro 4136
dne 4137
mp 1795 1029 4138
intro 4139
gen 4140
mp 1229 1029 4141
intro 4142
dne 4143
mp 1789 1029 4144
intro 4145
gen 4146
mp 1232 1783 4147
intro 4148
dne 4149
intro 4150
* 196 5
s 4152
= 2042 4153
imp 4154 90
all 4155
imp 4156 90
* 1 4153
+ 4158 2040
= 17 4159
imp 4160 90
all 4161
imp 4162 90
imp 4163 90
imp 4157 4164
imp 4165 90
= 197 170
imp 4167 90
all 4168
imp 4169 90
* 516 428
* 518 433
+ 4171 4172
+ 545 4173
+ 4174 17
* 518 428
* 516 433
+ 4176 4177
+ 553 4178
+ 4179 97
= 4175 4180
+ 409 524
+ 4182 1
+ 419 529
+ 4184 5
= 4183 4185
imp 4186 90
imp 286 4187
imp 4188 90
imp 4189 90
imp 4181 4190
imp 4191 90
imp 4192 90
imp 256 4193
imp 4194 90
imp 4195 90
imp 254 4196
imp 4197 90
imp 4198 90
imp 244 4199
imp 4200 90
imp 4201 90
all 4202
imp 4203 90
imp 4204 90
all 4205
imp 4206 90
imp 4207 90
all 4208
imp 4209 90
imp 4210 90
all 4211
imp 4212 90
imp 4213 90
all 4214
imp 4215 90
imp 4216 90
all 4217
imp 4218 90
imp 4219 90
all 4220
imp 4221 90
imp 4222 90
all 4223
imp 4224 90
imp 232 4225
imp 216 4226
imp 4170 4227
all 4228
all 4229
all 4230
imp 4231 90
imp 4166 4232
imp 4233 90
imp 4234 90
imp 169 4235
imp 4236 90
imp 4237 90
all 4238
imp 4239 90
imp 4240 90
all 4241
imp 4242 90
subst 4243 171 130 1029 1029
mp 1135 4151 4244
mp 1036 1029 4245
intro 4246
gen 4247
mp 1024 1031 4248
intro 4249
dne 4250
intro 4251
intro 4252
intro 4253
intro 4254
intro 4255
intro 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
gen 4263
gen 4264
gen 4265
gen 4266
gen 4267
gen 4268
gen 4269
intro 4270
intro 4271
intro 4272
intro 1029
mp 1021 4273 4274
intro 4275
mp 948 1029 1029
intro 4277
intro 4278
mp 950 1029 4279
intro 4280
dne 4281
mp 945 1029 1029
intro 4283
intro 4284
mp 947 4282 4285
intro 4286
dne 4287
mp 942 1029 1029
intro 4289
intro 4290
mp 944 4288 4291
intro 4292
dne 4293
mp 889 1029 1029
intro 4295
intro 4296
mp 941 4294 4297
intro 4298
dne 4299
intro 4300
mp 952 4276 4301
intro 4302
spec 135 1 1029
imp 141 365
spec 126 0 1029
spec 4305 1 4306
mp 141 4307 1029
= 1 5
refl 1
law 4310
subst 4309 1 0 1029 4311
mp 364 4308 4312
intro 4313
mp 129 4304 4314
intro 4315
gen 4316
mp 143 4303 4317
intro 4318
= 130 0
imp 4320 90
= 6 130
imp 4322 90
all 4323
imp 4324 90
imp 4321 4325
imp 135 4326
all 4327
= 0 0
imp 4329 90
= 0 130
imp 4331 90
all 4332
imp 4333 90
imp 4330 4334
ind 135
refl 0
law 4337
mp 4329 1029 4338
intro 4339
dne 4340
intro 4341
mp 4335 4336 4342
= 130 130
spec 4323 1 1029
refl 130
law 4346
mp 4344 4345 4347
intro 4348
intro 4349
intro 4350
gen 4351
mp 4328 4343 4352
mp 136 4319 4353
intro 4354
= 119 17
imp 4356 90
all 4357
imp 4358 90
spec 116 5 1029
= 8 17
imp 4361 90
all 4362
imp 4363 90
= 197 17
imp 4365 90
all 4366
imp 4367 90
= 197 5
imp 4369 90
all 4370
imp 4371 90
imp 93 4372
imp 4368 4373
s 175
+ 4375 1
= 4376 17
imp 4377 90
all 4378
imp 4379 90
= 4376 5
imp 4381 90
all 4382
imp 4383 90
imp 93 4384
imp 4380 4385
all 4386
spec 110 6 1029
spec 4387 1 4388
spec 4374 5 4389
mp 123 4390 1029
spec 95 1 1029
spec 94 5 4392
= 1 17
refl 5
law 4395
subst 4394 5 1 1029 4396
mp 4309 4393 4397
mp 4364 4391 4398
mp 4359 4360 4399
intro 4400
intro 4401
gen 4402
gen 4403
mp 127 4355 4404
intro 4405
nz 1
law 4407
+ 5 130
+ 5 0
= 4409 4410
+ 1 6
+ 1 0
= 4412 4413
= 6 0
imp 4414 4415
+ 1 118
= 4417 13
= 118 5
imp 4418 4419
all 4420
spec 46 130 1029
spec 4421 0 4422
spec 4416 5 4423
+ 17 6
= 4425 1
+ 118 5
= 4427 1
+ 17 0
= 1 4429
add0 5
law 4431
refl 4410
law 4433
subst 4430 4410 5 4432 4434
subst 4428 5 4410 4435 1029
+ 51 13
= 1 4427
+ 51 5
+ 4439 1
+ 51 17
+ 4441 5
= 4442 1
+ 51 8
+ 51 18
= 4445 137
= 25 42
spec 15 5 1029
spec 4447 1 4448
refl 4444
law 4450
subst 4446 8 13 4449 4451
+ 4441 1
+ 51 25
= 4453 4454
= 4440 4444
all 4456
spec 23 51 1029
spec 4457 5 4458
spec 4455 1 4459
subst 4443 4444 4437 4452 4460
= 4427 13
= 118 1
+ 5 51
spec 4447 51 4448
+ 17 51
= 1 4466
= 4466 1
s 4410
s 4429
= 4470 130
refl 4469
law 4472
subst 4471 4410 5 4432 4473
addS 5 0
law 4475
subst 4468 4469 6 4474 4476
refl 4464
law 4478
subst 4467 4464 6 4477 4479
subst 4463 4464 4439 4465 4480
refl 7
law 4482
subst 4462 6 4439 4481 4483
subst 4428 4440 4437 4461 4484
subst 4438 7 4437 4485 4483
+ 5 137
+ 17 4439
= 4488 1
+ 17 137
= 4490 4454
+ 97 8
+ 5 98
= 4492 4493
all 4494
spec 34 5 1029
spec 4495 51 4496
spec 4491 1 4497
subst 4489 4444 4437 4452 4498
= 4425 25
= 6 1
+ 1 51
spec 15 1 1029
spec 14 51 4503
= 1 4464
= 4464 1
s 4413
= 4469 130
add0 1
law 4509
refl 4507
law 4511
subst 4508 4413 1 4510 4512
addS 1 0
law 4514
subst 4506 4507 130 4513 4515
refl 4502
law 4517
subst 4505 4502 130 4516 4518
subst 4501 4502 137 4504 4519
refl 4409
law 4521
subst 4500 130 137 4520 4522
subst 4426 4487 4437 4499 4523
subst 4426 4437 7 4486 4524
subst 4426 7 4410 4436 4525
mp 4411 4424 4526
mp 4320 4408 4527
mp 90 1029 4528
intro 4529
gen 4530
mp 114 1029 4531
intro 4532
dne 4533
intro 4534
gen 4535
mp 117 4406 4536
intro 4537
+ 175 1
= 4539 17
imp 4540 90
all 4541
imp 4542 90
+ 171 1
= 4544 97
imp 4545 90
all 4546
imp 4547 90
+ 175 8
= 4549 17
spec 4546 8 1029
+ 171 18
= 4552 1
= 1 97
+ 175 5
= 1 4555
refl 98
law 4557
subst 4556 98 17 1029 4558
refl 17
law 4560
subst 4554 17 98 4559 4561
= 4552 13
= 1 175
+ 171 17
= 1 4565
refl 4555
law 4567
subst 4566 4555 97 1029 4568
refl 97
law 4570
subst 4564 97 4555 4569 4571
+ 5 175
+ 1 4573
+ 4555 1
+ 4565 5
= 1 4576
= 4576 1
+ 4573 1
+ 17 171
+ 4580 5
= 4581 1
+ 1 175
+ 5 4583
spec 4495 1 4496
spec 32 175 4585
+ 5 4539
+ 171 5
+ 17 4588
= 4589 25
+ 1 171
= 4544 4591
spec 15 175 1029
spec 4592 1 4593
refl 4587
law 4595
subst 4590 4539 4583 4594 4596
+ 4580 1
+ 17 4544
= 4598 4599
+ 97 5
+ 4601 1
= 4602 4492
all 4603
spec 23 5 1029
spec 4604 175 4605
spec 4600 1 4606
subst 4582 4587 4584 4597 4607
subst 4582 4584 4574 4586 4608
= 4576 13
spec 4592 5 4593
refl 4575
law 4612
subst 4610 4555 4573 4611 4613
subst 4578 4579 4574 4609 4614
subst 4577 4575 4574 4615 4613
+ 175 13
+ 5 17
+ 171 4618
= 4619 1
+ 1 4555
+ 5 4565
= 4622 8
refl 4621
law 4624
subst 4623 4555 4573 4611 4625
+ 171 8
+ 5 4544
= 4627 4628
+ 170 8
+ 170 1
+ 5 4631
= 4630 4632
all 4633
spec 34 175 1029
spec 4634 1 4635
spec 4629 5 4636
subst 4620 4621 4574 4626 4637
= 4552 4544
refl 4549
law 4640
subst 4639 8 13 4449 4641
subst 4553 4617 4574 4638 4642
subst 4553 4574 4575 4616 4643
subst 4563 4555 97 4572 4644
subst 4553 98 17 4562 4645
mp 4550 4551 4646
intro 4647
mp 4548 1029 4648
intro 4649
gen 4650
mp 101 1029 4651
intro 4652
dne 4653
mp 4543 1029 4654
intro 4655
gen 4656
mp 101 1029 4657
intro 4658
dne 4659
intro 4660
intro 4661
gen 4662
gen 4663
gen 4664
mp 111 4538 4665
intro 4666
= 4410 1
spec 91 0 1029
= 4429 1
subst 4670 5 1 1029 4432
mp 4668 4669 4671
intro 4672
intro 4673
gen 4674
gen 4675
mp 96 4667 4676
intro 4677
* 69 130
* 5 130
* 17 4680
= 4679 4681
imp 84 4682
all 4683
* 59 0
* 1 0
* 5 4686
= 4685 4687
ind 84
* 69 0
= 4690 1
* 5 0
* 17 0
= 4693 70
= 1 4692
mul0 1
law 4696
refl 4686
law 4698
subst 4695 4686 0 4697 4699
refl 4692
law 4701
subst 4694 0 4686 4700 4702
= 1 4693
mul0 5
law 4705
subst 4704 4692 0 4706 4702
subst 364 4692 4687 4703 4707
mul0 59
law 4709
subst 4691 0 4687 4708 4710
mp 4688 4689 4711
* 255 6
= 4713 1
+ 82 69
* 255 5
+ 4716 255
= 4717 1
+ 83 69
* 97 69
+ 4720 255
= 4721 1
+ 59 5
* 17 4723
+ 69 17
* 97 4725
* 97 1
= 4726 4727
* 17 6
= 1 4729
mulS 5 1
law 4731
refl 4680
law 4733
subst 4730 4680 4723 4732 4734
refl 4724
law 4736
subst 4728 4723 4680 4735 4737
= 1 4726
+ 69 1
* 97 4740
+ 4720 4727
= 4741 4742
* 175 8
* 175 5
* 175 1
+ 4745 4746
= 4744 4747
all 4748
spec 74 17 1029
spec 4749 59 4750
spec 4743 5 4751
subst 4739 4724 4719 4752 4737
subst 4722 4724 4681 4738 4753
+ 1 255
= 4717 4755
refl 4715
law 4757
subst 4756 82 83 1029 4758
subst 4718 4719 4681 4754 4759
mulS 69 1
law 4761
subst 4714 4715 4681 4760 4762
intro 4763
gen 4764
mp 4684 4712 4765
gen 4766
gen 4767
mp 87 4678 4768
intro 4769
* 246 5
= 4771 1
* 1 18
* 5 246
= 4774 1
* 1 17
+ 4776 64
* 5 97
* 5 17
+ 4778 4779
= 4780 1
+ 70 64
* 97 5
+ 4783 4779
+ 4783 1
= 4784 4785
spec 66 1 1029
spec 65 5 4787
refl 4782
law 4789
subst 4786 64 59 4788 4790
+ 1 4779
= 4780 4792
spec 65 17 4787
refl 4777
law 4795
subst 4793 4776 70 4794 4796
subst 4781 4782 77 4791 4797
* 5 98
+ 4778 59
= 4799 4800
spec 74 1 1029
spec 73 17 4802
spec 4801 5 4803
subst 4775 4777 77 4798 4804
* 246 1
* 1 246
= 4806 4807
spec 66 18 1029
spec 4808 1 4809
subst 4772 4773 77 4805 4810
gen 4811
gen 4812
gen 4813
mp 81 4770 4814
intro 4815
* 17 4409
* 17 130
+ 69 4818
= 4817 4819
imp 72 4820
all 4821
* 5 4413
+ 59 4692
= 4823 4824
ind 72
* 17 4410
= 4827 1
= 69 1
+ 59 0
+ 69 0
= 4831 4740
refl 4830
law 4833
subst 4832 0 4692 4707 4834
= 1 4831
add0 59
law 4837
subst 4836 4830 59 4838 4834
subst 4829 4830 4824 4835 4839
= 4827 70
refl 4823
law 4842
subst 4841 4413 1 4510 4843
subst 4828 59 4824 4840 4844
mp 4825 4826 4845
* 97 4425
= 4847 1
* 17 9
s 18
* 97 4850
= 4851 1
+ 68 17
* 97 18
+ 4854 97
= 4855 1
+ 71 17
+ 255 4783
+ 4858 97
= 4859 1
+ 70 17
+ 69 4861
+ 4783 97
+ 255 4863
+ 255 1
= 4864 4865
* 97 6
= 1 4867
mulS 17 1
law 4869
refl 4818
law 4871
subst 4868 4818 4861 4870 4872
refl 4862
law 4874
subst 4866 4861 4818 4873 4875
+ 4858 1
+ 255 4785
= 4877 4878
* 175 97
+ 4880 5
+ 4881 1
+ 4880 8
= 4882 4883
all 4884
spec 23 69 1029
spec 4885 70 4886
spec 4879 17 4887
subst 4860 4862 4819 4876 4888
+ 1 97
= 4855 4890
refl 4853
law 4892
subst 4891 68 71 1029 4893
subst 4856 4857 4819 4889 4894
mulS 17 8
law 4896
subst 4852 4853 4819 4895 4897
= 4847 4727
addS 5 1
law 4900
refl 4817
law 4902
subst 4899 4409 9 4901 4903
subst 4848 4849 4819 4898 4904
intro 4905
gen 4906
mp 4822 4846 4907
gen 4908
gen 4909
mp 75 4816 4910
intro 4911
* 130 5
= 4680 4913
imp 65 4914
all 4915
= 4686 48
ind 65
= 4692 1
* 0 5
= 1 4920
spec 49 1 1029
refl 48
law 4923
subst 4921 48 0 4922 4924
subst 4919 0 48 4925 4697
mp 4917 4918 4926
= 4729 1
= 4725 1
+ 64 5
* 6 17
= 1 4931
spec 62 1 1029
spec 61 5 4933
refl 4913
law 4935
subst 4932 4913 4930 4934 4936
= 4725 42
refl 4723
law 4939
subst 4938 59 64 1029 4940
subst 4929 4930 4913 4937 4941
subst 4928 4723 4913 4942 4732
intro 4943
gen 4944
mp 4916 4927 4945
gen 4946
mp 67 4912 4947
intro 4948
* 6 130
+ 4680 130
= 4950 4951
imp 61 4952
all 4953
* 130 0
+ 4686 0
= 4955 4956
ind 61
* 6 0
= 4959 1
+ 4692 0
= 1 4961
add0 4686
law 4963
refl 4956
law 4965
subst 4962 4956 4686 4964 4966
subst 364 4686 4956 4967 4700
mul0 130
law 4969
subst 4960 0 4956 4968 4970
mp 4957 4958 4971
* 118 6
= 4973 1
+ 58 6
* 118 5
+ 4976 118
= 4977 1
+ 60 6
+ 69 5
+ 4980 118
= 4981 1
+ 60 5
s 4983
+ 4980 17
s 4985
= 4986 1
+ 4723 1
s 4988
+ 4725 5
s 4990
= 4991 1
+ 4723 130
+ 4725 6
= 4994 4412
refl 4993
law 4996
subst 4995 4723 4680 4735 4997
= 1 4994
addS 4723 1
law 5000
subst 4999 4993 4989 5001 4997
subst 4992 4993 4951 4998 5002
= 4986 130
+ 4980 1
+ 4740 5
= 5005 5006
+ 255 5
+ 5008 1
+ 4865 5
= 5009 5010
all 5011
spec 29 59 1029
spec 5012 1 5013
spec 5007 5 5014
refl 4984
law 5016
subst 5004 4983 4988 5015 5017
subst 4987 4989 4951 5003 5018
addS 60 5
law 5020
subst 4982 4984 4951 5019 5021
= 4977 4417
refl 4975
law 5024
subst 5023 58 60 1029 5025
subst 4978 4979 4951 5022 5026
mulS 6 1
law 5028
subst 4974 4975 4951 5027 5029
intro 5030
gen 5031
mp 4954 4972 5032
gen 5033
mp 63 4949 5034
intro 5035
* 51 130
= 5037 130
imp 56 5038
all 5039
* 51 0
= 5041 0
ind 56
mul0 51
law 5044
mp 5042 5043 5045
* 51 6
= 5047 1
+ 55 51
+ 155 51
= 5050 1
+ 55 0
s 5052
+ 155 0
s 5054
= 5055 1
s 55
= 156 130
refl 5057
law 5059
subst 5058 55 1 1029 5060
= 5055 130
add0 55
law 5063
refl 5053
law 5065
subst 5062 5052 55 5064 5066
subst 5056 5057 130 5061 5067
addS 55 0
law 5069
subst 5051 5053 130 5068 5070
mulS 51 1
law 5072
subst 5048 5049 130 5071 5073
intro 5074
gen 5075
mp 5040 5046 5076
mp 57 5036 5077
intro 5078
* 5 51
= 5080 1
+ 4686 1
+ 4692 5
= 5083 1
spec 3 1 1029
= 5083 13
refl 5082
law 5087
subst 5086 4686 0 4697 5088
subst 5084 2 1 5085 5089
mulS 1 0
law 5091
subst 5081 5082 1 5090 5092
gen 5093
mp 54 5079 5094
intro 5095
* 0 130
= 5097 0
imp 49 5098
all 5099
* 0 0
= 5101 0
ind 49
mul0 0
law 5104
mp 5102 5103 5105
* 0 6
= 5107 1
+ 48 0
+ 4920 0
= 5110 1
add0 48
law 5112
subst 5111 48 0 1029 5113
mulS 0 1
law 5115
subst 5108 5109 0 5114 5116
intro 5117
gen 5118
mp 5100 5106 5119
mp 50 5096 5120
intro 5121
= 98 25
= 97 17
imp 5123 5124
= 4539 8
= 175 5
imp 5126 5127
all 5128
spec 40 17 1029
spec 5129 5 5130
spec 5125 1 5131
= 4601 1
+ 5 97
= 5134 1
spec 14 5 4503
subst 5135 13 8 5136 1029
= 98 4890
spec 15 17 1029
spec 5138 1 5139
subst 5133 42 8 5137 5140
mp 36 5132 5141
intro 5142
gen 5143
gen 5144
gen 5145
mp 47 5122 5146
intro 5147
+ 17 130
= 5149 4409
imp 5150 37
imp 38 5151
all 5152
= 4410 4413
imp 5154 88
ind 38
= 17 1
subst 4670 4413 1 4510 1029
subst 5157 4410 1 5158 4435
intro 5159
mp 5155 5156 5160
s 25
= 5162 9
inj 25 8
law 5164
s 4601
= 5166 1
+ 97 6
= 5168 1
subst 5169 4409 9 4901 1029
= 1 5168
addS 17 1
law 5172
refl 5149
law 5174
subst 5171 5149 5162 5173 5175
subst 5167 5149 9 5170 5176
mp 5163 5165 5177
mp 36 1029 5178
intro 5179
intro 5180
gen 5181
mp 5153 5161 5182
gen 5183
gen 5184
mp 41 5148 5185
intro 5186
+ 97 18
= 5188 1
+ 246 5
= 5190 1
+ 4618 1
+ 17 97
+ 5193 1
+ 17 98
= 5194 5195
spec 4604 17 4605
spec 5196 1 5197
= 5190 13
spec 5138 5 5139
refl 19
law 5201
subst 5199 18 4618 5200 5202
subst 5191 5192 31 5198 5203
= 1 5190
+ 246 1
+ 97 25
= 5206 5207
= 4575 4549
all 5209
spec 23 17 1029
spec 5210 5 5211
spec 5208 1 5212
subst 5205 19 20 5213 5202
subst 5189 19 31 5204 5214
gen 5215
gen 5216
gen 5217
mp 35 5187 5218
intro 5219
+ 17 13
+ 4601 17
= 1 5222
spec 5210 1 5211
spec 4603 5 5224
refl 26
law 5226
subst 5223 26 5221 5225 5227
= 5188 98
refl 20
law 5230
subst 5229 8 13 4449 5231
subst 5189 5221 26 5228 5232
subst 5191 20 26 5233 5213
gen 5234
gen 5235
gen 5236
mp 30 5220 5237
intro 5238
+ 18 130
+ 17 4409
= 5240 5241
imp 21 5242
all 5243
+ 8 0
+ 5 4413
= 5245 5246
ind 21
+ 18 0
= 5249 1
= 18 25
= 1 4410
refl 4413
law 5253
subst 5252 4413 1 4510 5254
refl 8
law 5256
subst 5251 1 4413 5255 5257
add0 8
law 5259
subst 5250 8 5246 5258 5260
mp 5247 5248 5261
+ 246 6
= 5263 1
s 19
s 5190
= 5266 1
s 20
s 5188
= 5269 1
+ 17 9
+ 97 4850
= 5272 98
= 1 4425
subst 5274 4409 9 4901 4522
refl 5271
law 5276
subst 5273 9 4409 5275 5277
= 1 5272
addS 17 8
law 5280
subst 5279 5271 5268 5281 5277
subst 5270 5271 5241 5278 5282
= 5266 130
refl 5265
law 5285
subst 5284 19 20 1029 5286
subst 5267 5268 5241 5283 5287
addS 18 1
law 5289
subst 5264 5265 5241 5288 5290
intro 5291
gen 5292
mp 5244 5262 5293
gen 5294
gen 5295
mp 24 5239 5296
intro 5297
+ 130 5
= 4409 5299
imp 14 5300
all 5301
= 4413 2
ind 14
+ 0 5
= 1 5305
refl 2
law 5307
subst 5306 2 1 5085 5308
subst 4668 1 2 5309 4510
mp 5303 5304 5310
= 4850 1
s 13
+ 6 17
= 1 5314
spec 11 1 1029
spec 10 5 5316
refl 5299
law 5318
subst 5315 5299 5313 5317 5319
= 4850 130
refl 9
law 5322
subst 5321 8 13 1029 5323
subst 5312 5313 5299 5320 5324
subst 4426 9 5299 5325 4901
intro 5326
gen 5327
mp 5302 5311 5328
gen 5329
mp 16 5298 5330
intro 5331
+ 6 130
s 4409
= 5333 5334
imp 10 5335
all 5336
+ 130 0
= 5338 4507
ind 10
+ 6 0
= 5341 1
subst 4322 1 4413 5255 4347
add0 130
law 5344
subst 5342 130 4507 5343 5345
mp 5339 5340 5346
+ 118 6
= 5348 1
s 7
s 4427
= 5351 1
s 9
s 4850
= 5354 130
refl 5353
law 5356
subst 5355 9 4409 5275 5357
= 5351 130
refl 5350
law 5360
subst 5359 7 9 1029 5361
subst 5352 5353 5334 5358 5362
addS 6 1
law 5364
subst 5349 5350 5334 5363 5365
intro 5366
gen 5367
mp 5337 5347 5368
gen 5369
mp 12 5332 5370
intro 5371
+ 0 130
= 5373 130
imp 3 5374
all 5375
= 147 0
ind 3
add0 0
law 5379
mp 5377 5378 5380
+ 0 6
= 5382 1
s 2
s 5305
= 5385 130
refl 5384
law 5387
subst 5386 2 1 1029 5388
addS 0 1
law 5390
subst 5383 5384 130 5389 5391
intro 5392
gen 5393
mp 5376 5381 5394
mp 4 5372 5395"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, ((((n2 + n3) + n15) = (n11 + n12)) → False)) → False)))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((n2 + n3) + n11) = (n7 + n8)) → False)) → False)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2)) → ((∃ n15 : Nat, (((Nat.succ n5) + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (∃ n15 : Nat, (((n2 + n3) + n15) = (n11 + n12)))))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n6)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((n2 + n3) + n11) = (n7 + n8)))))))))))))))))))))))) :=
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
