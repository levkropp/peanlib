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
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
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
+ 36 10
= 37 1
bot
imp 38 39
all 40
imp 41 39
s 9
+ 43 10
= 44 6
imp 45 39
all 46
imp 47 39
v n8
* 49 18
v n9
* 51 21
+ 50 52
+ 15 53
+ 54 3
* 51 18
* 49 21
+ 56 57
+ 27 58
+ 59 32
= 55 60
= 1 3
+ 32 3
* 63 63
+ 64 32
+ 3 3
* 66 66
+ 67 3
+ 65 68
* 69 69
+ 70 65
s 71
+ 72 10
* 32 9
s 74
= 73 75
imp 76 39
all 77
imp 78 39
* 10 75
+ 80 71
= 6 81
imp 82 39
all 83
imp 84 39
imp 85 39
imp 79 86
imp 87 39
v n6
+ 89 0
* 90 90
+ 91 89
+ 1 5
* 93 93
+ 94 1
+ 92 95
* 96 96
+ 97 92
s 98
+ 99 10
s 49
* 101 9
s 102
= 100 103
imp 104 39
all 105
imp 106 39
* 10 103
+ 108 98
= 6 109
imp 110 39
all 111
imp 112 39
imp 113 39
imp 107 114
imp 115 39
s 5
+ 117 10
v n11
= 118 119
imp 120 39
all 121
imp 122 39
s 6
+ 124 10
* 117 1
s 126
= 125 127
imp 128 39
all 129
imp 130 39
* 10 127
+ 132 6
= 0 133
imp 134 39
all 135
imp 136 39
imp 137 39
imp 131 138
imp 139 39
s 117
* 141 1
s 142
= 44 143
imp 144 39
all 145
imp 146 39
* 10 143
+ 148 9
= 0 149
imp 150 39
all 151
imp 152 39
imp 153 39
imp 147 154
imp 155 39
v n7
+ 157 89
* 158 158
+ 159 157
+ 0 1
* 161 161
+ 162 0
+ 160 163
* 164 164
+ 165 160
= 51 166
+ 5 6
* 168 168
+ 169 5
+ 9 10
* 171 171
+ 172 9
+ 170 173
* 174 174
+ 175 170
= 49 176
v n26
* 157 178
v n25
* 89 180
+ 179 181
v n28
v n24
* 0 184
v n23
* 1 186
+ 185 187
* 183 188
v n27
* 1 184
* 0 186
+ 191 192
* 190 193
+ 189 194
+ 182 195
+ 196 6
* 89 178
* 157 180
+ 198 199
* 190 188
* 183 193
+ 201 202
+ 200 203
+ 204 5
= 197 205
* 157 184
* 89 186
+ 207 208
* 0 178
* 1 180
+ 210 211
+ 209 212
+ 213 10
* 89 184
* 157 186
+ 215 216
* 1 178
* 0 180
+ 218 219
+ 217 220
+ 221 9
= 214 222
imp 223 39
imp 12 224
imp 225 39
imp 226 39
imp 206 227
imp 228 39
imp 229 39
imp 8 230
imp 231 39
imp 232 39
imp 177 233
imp 234 39
imp 235 39
imp 167 236
imp 237 39
imp 238 39
all 239
imp 240 39
imp 241 39
all 242
imp 243 39
imp 244 39
all 245
imp 246 39
imp 247 39
all 248
imp 249 39
imp 250 39
all 251
imp 252 39
imp 253 39
all 254
imp 255 39
imp 256 39
all 257
imp 258 39
imp 259 39
all 260
imp 261 39
imp 156 262
imp 140 263
imp 123 264
all 265
all 266
all 267
imp 268 39
imp 116 269
imp 270 39
imp 271 39
imp 88 272
imp 273 39
imp 274 39
all 275
imp 276 39
imp 277 39
all 278
imp 279 39
imp 62 280
= 0 3
+ 32 10
= 283 0
imp 284 39
all 285
imp 286 39
s 119
* 288 9
s 289
= 100 290
imp 291 39
all 292
imp 293 39
* 10 290
+ 295 98
= 6 296
imp 297 39
all 298
imp 299 39
imp 300 39
imp 294 301
imp 302 39
v n14
= 118 304
imp 305 39
all 306
imp 307 39
v n30
* 157 309
v n29
* 89 311
+ 310 312
v n32
* 0 183
* 1 190
+ 315 316
* 314 317
v n31
* 1 183
* 0 190
+ 320 321
* 319 322
+ 318 323
+ 313 324
+ 325 6
* 89 309
* 157 311
+ 327 328
* 319 317
* 314 322
+ 330 331
+ 329 332
+ 333 5
= 326 334
* 157 183
* 89 190
+ 336 337
* 0 309
* 1 311
+ 339 340
+ 338 341
+ 342 10
* 89 183
* 157 190
+ 344 345
* 1 309
* 0 311
+ 347 348
+ 346 349
+ 350 9
= 343 351
imp 352 39
imp 12 353
imp 354 39
imp 355 39
imp 335 356
imp 357 39
imp 358 39
imp 8 359
imp 360 39
imp 361 39
imp 177 362
imp 363 39
imp 364 39
imp 167 365
imp 366 39
imp 367 39
all 368
imp 369 39
imp 370 39
all 371
imp 372 39
imp 373 39
all 374
imp 375 39
imp 376 39
all 377
imp 378 39
imp 379 39
all 380
imp 381 39
imp 382 39
all 383
imp 384 39
imp 385 39
all 386
imp 387 39
imp 388 39
all 389
imp 390 39
imp 156 391
imp 140 392
imp 308 393
all 394
all 395
all 396
imp 397 39
imp 303 398
imp 399 39
imp 400 39
imp 88 401
imp 402 39
imp 403 39
all 404
imp 405 39
imp 406 39
all 407
imp 408 39
= 157 5
= 89 6
= 0 10
= 1 9
imp 413 39
imp 412 414
imp 415 39
imp 416 39
imp 411 417
imp 418 39
imp 419 39
imp 410 420
imp 421 39
imp 409 422
all 423
all 424
all 425
all 426
imp 287 427
imp 282 428
imp 429 39
imp 281 430
imp 431 39
= 51 5
= 49 6
= 157 9
= 89 10
imp 436 39
imp 435 437
imp 438 39
imp 439 39
imp 434 440
imp 441 39
imp 442 39
imp 433 443
imp 444 39
imp 445 39
= 51 6
= 49 5
= 157 10
= 89 9
imp 450 39
imp 449 451
imp 452 39
imp 453 39
imp 448 454
imp 455 39
imp 456 39
imp 447 457
imp 458 39
imp 446 459
imp 460 39
imp 432 461
imp 462 39
imp 463 39
imp 4 464
imp 465 39
imp 466 39
all 467
imp 468 39
imp 469 39
all 470
imp 471 39
imp 472 39
all 473
imp 474 39
imp 475 39
all 476
imp 477 39
imp 478 39
all 479
imp 480 39
imp 481 39
all 482
imp 483 39
imp 61 484
imp 12 485
imp 8 486
all 487
all 488
all 489
all 490
imp 491 39
imp 48 492
imp 493 39
imp 494 39
imp 42 495
imp 496 39
+ 49 157
+ 498 10
= 499 93
imp 500 39
all 501
imp 502 39
imp 42 503
imp 61 504
imp 12 505
imp 8 506
all 507
all 508
all 509
all 510
imp 511 39
imp 48 512
imp 513 39
imp 514 39
imp 42 515
imp 516 39
imp 497 517
imp 34 518
imp 12 519
imp 8 520
imp 4 521
all 522
all 523
all 524
all 525
all 526
all 527
* 51 49
= 529 3
* 157 89
= 531 3
* 157 157
* 89 89
+ 533 534
* 0 0
* 1 1
+ 536 537
* 49 538
* 1 0
+ 540 2
* 51 541
+ 539 542
+ 535 543
+ 544 3
* 89 157
+ 546 531
* 51 538
* 49 541
+ 548 549
+ 547 550
+ 551 32
= 545 552
+ 32 157
s 554
+ 555 10
= 556 49
imp 557 39
all 558
imp 559 39
s 0
+ 561 10
= 562 89
imp 563 39
all 564
imp 565 39
v n12
* 567 18
v n13
* 569 21
+ 568 570
+ 15 571
+ 572 3
* 569 18
* 567 21
+ 574 575
+ 27 576
+ 577 32
= 573 578
+ 567 119
+ 580 10
= 581 93
imp 582 39
all 583
imp 584 39
imp 42 585
imp 579 586
imp 12 587
imp 8 588
all 589
all 590
all 591
all 592
imp 593 39
imp 566 594
imp 595 39
imp 596 39
imp 560 597
imp 598 39
+ 90 10
+ 6 9
= 600 601
imp 602 39
all 603
imp 604 39
imp 48 605
imp 42 606
imp 61 607
imp 12 608
imp 8 609
imp 599 610
imp 553 611
imp 4 612
imp 532 613
imp 530 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
imp 579 504
imp 12 626
imp 8 627
all 628
all 629
all 630
all 631
imp 632 39
imp 48 633
imp 634 39
imp 635 39
imp 42 636
imp 637 39
= 158 168
= 161 171
imp 640 39
imp 639 641
imp 642 39
imp 638 643
imp 61 644
imp 12 645
imp 8 646
imp 599 647
imp 553 648
imp 4 649
imp 532 650
imp 530 651
all 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
imp 662 39
imp 625 663
imp 664 39
imp 123 393
all 666
all 667
all 668
imp 669 39
imp 116 670
imp 671 39
imp 672 39
imp 88 673
imp 674 39
imp 675 39
all 676
imp 677 39
imp 678 39
all 679
imp 680 39
imp 62 681
v n34
* 157 683
v n33
* 89 685
+ 684 686
v n36
* 0 314
* 1 319
+ 689 690
* 688 691
v n35
* 1 314
* 0 319
+ 694 695
* 693 696
+ 692 697
+ 687 698
+ 699 6
* 89 683
* 157 685
+ 701 702
* 693 691
* 688 696
+ 704 705
+ 703 706
+ 707 5
= 700 708
* 157 314
* 89 319
+ 710 711
* 0 683
* 1 685
+ 713 714
+ 712 715
+ 716 10
* 89 314
* 157 319
+ 718 719
* 1 683
* 0 685
+ 721 722
+ 720 723
+ 724 9
= 717 725
imp 726 39
imp 12 727
imp 728 39
imp 729 39
imp 709 730
imp 731 39
imp 732 39
imp 8 733
imp 734 39
imp 735 39
imp 177 736
imp 737 39
imp 738 39
imp 167 739
imp 740 39
imp 741 39
all 742
imp 743 39
imp 744 39
all 745
imp 746 39
imp 747 39
all 748
imp 749 39
imp 750 39
all 751
imp 752 39
imp 753 39
all 754
imp 755 39
imp 756 39
all 757
imp 758 39
imp 759 39
all 760
imp 761 39
imp 762 39
all 763
imp 764 39
imp 156 765
imp 140 766
imp 308 767
all 768
all 769
all 770
imp 771 39
imp 303 772
imp 773 39
imp 774 39
imp 88 775
imp 776 39
imp 777 39
all 778
imp 779 39
imp 780 39
all 781
imp 782 39
imp 783 422
all 784
all 785
all 786
all 787
imp 287 788
imp 282 789
imp 790 39
imp 682 791
imp 792 39
imp 793 461
imp 794 39
imp 795 39
imp 4 796
imp 797 39
imp 798 39
all 799
imp 800 39
imp 801 39
all 802
imp 803 39
imp 804 39
all 805
imp 806 39
imp 807 39
all 808
imp 809 39
imp 810 39
all 811
imp 812 39
imp 813 39
all 814
imp 815 39
imp 579 816
imp 12 817
imp 8 818
all 819
all 820
all 821
all 822
imp 823 39
imp 566 824
imp 825 39
imp 826 39
imp 560 827
imp 828 39
* 314 188
* 319 193
+ 830 831
+ 182 832
+ 833 6
* 319 188
* 314 193
+ 835 836
+ 200 837
+ 838 5
= 834 839
imp 840 227
imp 841 39
imp 842 39
imp 8 843
imp 844 39
imp 845 39
imp 177 846
imp 847 39
imp 848 39
imp 167 849
imp 850 39
imp 851 39
all 852
imp 853 39
imp 854 39
all 855
imp 856 39
imp 857 39
all 858
imp 859 39
imp 860 39
all 861
imp 862 39
imp 863 39
all 864
imp 865 39
imp 866 39
all 867
imp 868 39
imp 869 39
all 870
imp 871 39
imp 872 39
all 873
imp 874 39
imp 156 875
imp 140 876
imp 123 877
all 878
all 879
all 880
imp 881 39
imp 116 882
imp 883 39
imp 884 39
imp 88 885
imp 886 39
imp 887 39
all 888
imp 889 39
imp 890 39
all 891
imp 892 39
imp 62 893
* 688 317
* 693 322
+ 895 896
+ 313 897
+ 898 6
* 693 317
* 688 322
+ 900 901
+ 329 902
+ 903 5
= 899 904
imp 905 356
imp 906 39
imp 907 39
imp 8 908
imp 909 39
imp 910 39
imp 177 911
imp 912 39
imp 913 39
imp 167 914
imp 915 39
imp 916 39
all 917
imp 918 39
imp 919 39
all 920
imp 921 39
imp 922 39
all 923
imp 924 39
imp 925 39
all 926
imp 927 39
imp 928 39
all 929
imp 930 39
imp 931 39
all 932
imp 933 39
imp 934 39
all 935
imp 936 39
imp 937 39
all 938
imp 939 39
imp 156 940
imp 140 941
imp 308 942
all 943
all 944
all 945
imp 946 39
imp 303 947
imp 948 39
imp 949 39
imp 88 950
imp 951 39
imp 952 39
all 953
imp 954 39
imp 955 39
all 956
imp 957 39
imp 958 422
all 959
all 960
all 961
all 962
imp 287 963
imp 282 964
imp 965 39
imp 894 966
imp 967 39
imp 968 461
imp 969 39
imp 970 39
imp 4 971
imp 972 39
imp 973 39
all 974
imp 975 39
imp 976 39
all 977
imp 978 39
imp 979 39
all 980
imp 981 39
imp 982 39
all 983
imp 984 39
imp 985 39
all 986
imp 987 39
imp 988 39
all 989
imp 990 39
imp 579 991
imp 12 992
imp 8 993
all 994
all 995
all 996
all 997
imp 998 39
imp 48 999
imp 1000 39
imp 1001 39
imp 42 1002
imp 1003 39
= 0 9
= 1 10
imp 1006 39
imp 1005 1007
imp 1008 39
imp 1009 39
imp 411 1010
imp 1011 39
imp 1012 39
imp 410 1013
imp 1014 39
imp 1004 1015
imp 829 1016
imp 61 1017
imp 12 1018
imp 8 1019
imp 553 1020
imp 4 1021
imp 532 1022
imp 530 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
imp 665 1034
imp 528 1035"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 7 5
imp 117 80
all 118
imp 119 80
imp 120 80
all 121
= 109 5
imp 123 80
all 124
imp 125 80
imp 85 80
imp 126 127
all 128
all 129
= 1 0
imp 131 80
s 1
= 5 133
imp 134 80
all 135
imp 136 80
imp 132 137
all 138
imp 89 80
= 8 17
imp 141 80
all 142
imp 143 80
imp 140 144
all 145
all 146
= 8 0
imp 148 131
all 149
all 150
* 17 133
* 5 133
= 152 153
imp 154 37
imp 98 155
all 156
all 157
all 158
all 155
all 160
all 161
v n5
v n4
* 163 164
= 165 0
* 93 17
= 167 0
= 56 0
* 93 93
* 17 17
+ 170 171
* 5 5
* 1 1
+ 173 174
* 164 175
+ 61 56
* 163 177
+ 176 178
+ 172 179
+ 180 0
* 17 93
+ 182 167
* 163 175
* 164 177
+ 184 185
+ 183 186
+ 187 51
= 181 188
+ 51 93
s 190
+ 191 1
= 192 164
imp 193 80
all 194
imp 195 80
= 7 17
imp 197 80
all 198
imp 199 80
v n8
* 201 175
v n9
* 203 177
+ 202 204
+ 172 205
+ 206 0
* 203 175
* 201 177
+ 208 209
+ 183 210
+ 211 51
= 207 212
= 164 0
+ 51 0
* 215 215
+ 216 51
+ 0 0
* 218 218
+ 219 0
+ 217 220
* 221 221
+ 222 217
s 223
+ 224 1
* 51 5
s 226
= 225 227
imp 228 80
all 229
imp 230 80
* 1 227
+ 232 223
= 17 233
imp 234 80
all 235
imp 236 80
imp 237 80
imp 231 238
imp 239 80
v n6
+ 241 163
* 242 242
+ 243 241
+ 164 93
* 245 245
+ 246 164
+ 244 247
* 248 248
+ 249 244
s 250
+ 251 1
s 201
* 253 5
s 254
= 252 255
imp 256 80
all 257
imp 258 80
* 1 255
+ 260 250
= 17 261
imp 262 80
all 263
imp 264 80
imp 265 80
imp 259 266
imp 267 80
s 93
+ 269 1
v n11
= 270 271
imp 272 80
all 273
imp 274 80
* 269 164
s 276
= 109 277
imp 278 80
all 279
imp 280 80
* 1 277
+ 282 17
= 163 283
imp 284 80
all 285
imp 286 80
imp 287 80
imp 281 288
imp 289 80
s 269
* 291 164
s 292
= 7 293
imp 294 80
all 295
imp 296 80
* 1 293
+ 298 5
= 163 299
imp 300 80
all 301
imp 302 80
imp 303 80
imp 297 304
imp 305 80
v n7
+ 307 241
* 308 308
+ 309 307
+ 163 164
* 311 311
+ 312 163
+ 310 313
* 314 314
+ 315 310
= 203 316
+ 93 17
* 318 318
+ 319 93
* 8 8
+ 321 5
+ 320 322
* 323 323
+ 324 320
= 201 325
v n26
* 307 327
v n25
* 241 329
+ 328 330
v n28
v n24
* 163 333
v n23
* 164 335
+ 334 336
* 332 337
v n27
* 164 333
* 163 335
+ 340 341
* 339 342
+ 338 343
+ 331 344
+ 345 17
* 241 327
* 307 329
+ 347 348
* 339 337
* 332 342
+ 350 351
+ 349 352
+ 353 93
= 346 354
* 307 333
* 241 335
+ 356 357
* 163 327
* 164 329
+ 359 360
+ 358 361
+ 362 1
* 241 333
* 307 335
+ 364 365
* 164 327
* 163 329
+ 367 368
+ 366 369
+ 370 5
= 363 371
imp 372 80
imp 169 373
imp 374 80
imp 375 80
imp 355 376
imp 377 80
imp 378 80
imp 168 379
imp 380 80
imp 381 80
imp 326 382
imp 383 80
imp 384 80
imp 317 385
imp 386 80
imp 387 80
all 388
imp 389 80
imp 390 80
all 391
imp 392 80
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
imp 399 80
all 400
imp 401 80
imp 402 80
all 403
imp 404 80
imp 405 80
all 406
imp 407 80
imp 408 80
all 409
imp 410 80
imp 306 411
imp 290 412
imp 275 413
all 414
all 415
all 416
imp 417 80
imp 268 418
imp 419 80
imp 420 80
imp 240 421
imp 422 80
imp 423 80
all 424
imp 425 80
imp 426 80
all 427
imp 428 80
imp 214 429
= 163 0
+ 51 1
= 432 163
imp 433 80
all 434
imp 435 80
s 271
* 437 5
s 438
= 252 439
imp 440 80
all 441
imp 442 80
* 1 439
+ 444 250
= 17 445
imp 446 80
all 447
imp 448 80
imp 449 80
imp 443 450
imp 451 80
v n14
= 270 453
imp 454 80
all 455
imp 456 80
v n30
* 307 458
v n29
* 241 460
+ 459 461
v n32
* 163 332
* 164 339
+ 464 465
* 463 466
v n31
* 164 332
* 163 339
+ 469 470
* 468 471
+ 467 472
+ 462 473
+ 474 17
* 241 458
* 307 460
+ 476 477
* 468 466
* 463 471
+ 479 480
+ 478 481
+ 482 93
= 475 483
* 307 332
* 241 339
+ 485 486
* 163 458
* 164 460
+ 488 489
+ 487 490
+ 491 1
* 241 332
* 307 339
+ 493 494
* 164 458
* 163 460
+ 496 497
+ 495 498
+ 499 5
= 492 500
imp 501 80
imp 169 502
imp 503 80
imp 504 80
imp 484 505
imp 506 80
imp 507 80
imp 168 508
imp 509 80
imp 510 80
imp 326 511
imp 512 80
imp 513 80
imp 317 514
imp 515 80
imp 516 80
all 517
imp 518 80
imp 519 80
all 520
imp 521 80
imp 522 80
all 523
imp 524 80
imp 525 80
all 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 534 80
all 535
imp 536 80
imp 537 80
all 538
imp 539 80
imp 306 540
imp 290 541
imp 457 542
all 543
all 544
all 545
imp 546 80
imp 452 547
imp 548 80
imp 549 80
imp 240 550
imp 551 80
imp 552 80
all 553
imp 554 80
imp 555 80
all 556
imp 557 80
= 307 93
= 241 17
= 163 1
= 164 5
imp 562 80
imp 561 563
imp 564 80
imp 565 80
imp 560 566
imp 567 80
imp 568 80
imp 559 569
imp 570 80
imp 558 571
all 572
all 573
all 574
all 575
imp 436 576
imp 431 577
imp 578 80
imp 430 579
imp 580 80
= 203 93
= 201 17
= 307 5
= 241 1
imp 585 80
imp 584 586
imp 587 80
imp 588 80
imp 583 589
imp 590 80
imp 591 80
imp 582 592
imp 593 80
imp 594 80
= 203 17
= 201 93
= 307 1
= 241 5
imp 599 80
imp 598 600
imp 601 80
imp 602 80
imp 597 603
imp 604 80
imp 605 80
imp 596 606
imp 607 80
imp 595 608
imp 609 80
imp 581 610
imp 611 80
imp 612 80
imp 166 613
imp 614 80
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
imp 621 80
all 622
imp 623 80
imp 624 80
all 625
imp 626 80
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 213 633
imp 169 634
imp 168 635
all 636
all 637
all 638
all 639
imp 640 80
imp 200 641
imp 642 80
imp 643 80
imp 196 644
imp 645 80
+ 201 307
+ 647 1
= 648 245
imp 649 80
all 650
imp 651 80
imp 196 652
imp 213 653
imp 169 654
imp 168 655
all 656
all 657
all 658
all 659
imp 660 80
imp 200 661
imp 662 80
imp 663 80
imp 196 664
imp 665 80
imp 646 666
imp 189 667
imp 169 668
imp 168 669
imp 166 670
all 671
all 672
all 673
all 674
all 675
all 676
imp 677 677
* 203 201
= 679 0
* 307 241
= 681 0
* 307 307
* 241 241
+ 683 684
* 163 163
* 164 164
+ 686 687
* 201 688
* 164 163
+ 690 165
* 203 691
+ 689 692
+ 685 693
+ 694 0
* 241 307
+ 696 681
* 203 688
* 201 691
+ 698 699
+ 697 700
+ 701 51
= 695 702
+ 51 307
s 704
+ 705 1
= 706 201
imp 707 80
all 708
imp 709 80
s 163
+ 711 1
= 712 241
imp 713 80
all 714
imp 715 80
v n12
* 717 175
v n13
* 719 177
+ 718 720
+ 172 721
+ 722 0
* 719 175
* 717 177
+ 724 725
+ 183 726
+ 727 51
= 723 728
+ 717 271
+ 730 1
= 731 245
imp 732 80
all 733
imp 734 80
imp 196 735
imp 729 736
imp 169 737
imp 168 738
all 739
all 740
all 741
all 742
imp 743 80
imp 716 744
imp 745 80
imp 746 80
imp 710 747
imp 748 80
+ 242 1
= 750 18
imp 751 80
all 752
imp 753 80
imp 200 754
imp 196 755
imp 213 756
imp 169 757
imp 168 758
imp 749 759
imp 703 760
imp 166 761
imp 682 762
imp 680 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
all 773
imp 729 653
imp 169 775
imp 168 776
all 777
all 778
all 779
all 780
imp 781 80
imp 200 782
imp 783 80
imp 784 80
imp 196 785
imp 786 80
= 308 318
= 311 8
imp 789 80
imp 788 790
imp 791 80
imp 787 792
imp 213 793
imp 169 794
imp 168 795
imp 749 796
imp 703 797
imp 166 798
imp 682 799
imp 680 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
imp 811 80
imp 774 812
imp 813 80
imp 814 811
+ 51 5
s 816
+ 817 1
= 818 17
imp 819 80
all 820
imp 821 80
imp 822 200
all 823
all 824
= 5 0
imp 132 826
imp 169 827
all 828
all 829
imp 200 131
imp 169 831
all 832
all 833
imp 275 542
all 835
all 836
all 837
imp 838 80
imp 268 839
imp 840 80
imp 841 80
imp 240 842
imp 843 80
imp 844 80
all 845
imp 846 80
imp 847 80
all 848
imp 849 80
imp 214 850
v n34
* 307 852
v n33
* 241 854
+ 853 855
v n36
* 163 463
* 164 468
+ 858 859
* 857 860
v n35
* 164 463
* 163 468
+ 863 864
* 862 865
+ 861 866
+ 856 867
+ 868 17
* 241 852
* 307 854
+ 870 871
* 862 860
* 857 865
+ 873 874
+ 872 875
+ 876 93
= 869 877
* 307 463
* 241 468
+ 879 880
* 163 852
* 164 854
+ 882 883
+ 881 884
+ 885 1
* 241 463
* 307 468
+ 887 888
* 164 852
* 163 854
+ 890 891
+ 889 892
+ 893 5
= 886 894
imp 895 80
imp 169 896
imp 897 80
imp 898 80
imp 878 899
imp 900 80
imp 901 80
imp 168 902
imp 903 80
imp 904 80
imp 326 905
imp 906 80
imp 907 80
imp 317 908
imp 909 80
imp 910 80
all 911
imp 912 80
imp 913 80
all 914
imp 915 80
imp 916 80
all 917
imp 918 80
imp 919 80
all 920
imp 921 80
imp 922 80
all 923
imp 924 80
imp 925 80
all 926
imp 927 80
imp 928 80
all 929
imp 930 80
imp 931 80
all 932
imp 933 80
imp 306 934
imp 290 935
imp 457 936
all 937
all 938
all 939
imp 940 80
imp 452 941
imp 942 80
imp 943 80
imp 240 944
imp 945 80
imp 946 80
all 947
imp 948 80
imp 949 80
all 950
imp 951 80
imp 952 571
all 953
all 954
all 955
all 956
imp 436 957
imp 431 958
imp 959 80
imp 851 960
imp 961 80
imp 962 610
imp 963 80
imp 964 80
imp 166 965
imp 966 80
imp 967 80
all 968
imp 969 80
imp 970 80
all 971
imp 972 80
imp 973 80
all 974
imp 975 80
imp 976 80
all 977
imp 978 80
imp 979 80
all 980
imp 981 80
imp 982 80
all 983
imp 984 80
imp 729 985
imp 169 986
imp 168 987
all 988
all 989
all 990
all 991
imp 992 80
imp 716 993
imp 994 80
imp 995 80
imp 710 996
imp 997 80
* 463 337
* 468 342
+ 999 1000
+ 331 1001
+ 1002 17
* 468 337
* 463 342
+ 1004 1005
+ 349 1006
+ 1007 93
= 1003 1008
imp 1009 376
imp 1010 80
imp 1011 80
imp 168 1012
imp 1013 80
imp 1014 80
imp 326 1015
imp 1016 80
imp 1017 80
imp 317 1018
imp 1019 80
imp 1020 80
all 1021
imp 1022 80
imp 1023 80
all 1024
imp 1025 80
imp 1026 80
all 1027
imp 1028 80
imp 1029 80
all 1030
imp 1031 80
imp 1032 80
all 1033
imp 1034 80
imp 1035 80
all 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 1041 80
all 1042
imp 1043 80
imp 306 1044
imp 290 1045
imp 275 1046
all 1047
all 1048
all 1049
imp 1050 80
imp 268 1051
imp 1052 80
imp 1053 80
imp 240 1054
imp 1055 80
imp 1056 80
all 1057
imp 1058 80
imp 1059 80
all 1060
imp 1061 80
imp 214 1062
* 857 466
* 862 471
+ 1064 1065
+ 462 1066
+ 1067 17
* 862 466
* 857 471
+ 1069 1070
+ 478 1071
+ 1072 93
= 1068 1073
imp 1074 505
imp 1075 80
imp 1076 80
imp 168 1077
imp 1078 80
imp 1079 80
imp 326 1080
imp 1081 80
imp 1082 80
imp 317 1083
imp 1084 80
imp 1085 80
all 1086
imp 1087 80
imp 1088 80
all 1089
imp 1090 80
imp 1091 80
all 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 1100 80
all 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
all 1107
imp 1108 80
imp 306 1109
imp 290 1110
imp 457 1111
all 1112
all 1113
all 1114
imp 1115 80
imp 452 1116
imp 1117 80
imp 1118 80
imp 240 1119
imp 1120 80
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
all 1125
imp 1126 80
imp 1127 571
all 1128
all 1129
all 1130
all 1131
imp 436 1132
imp 431 1133
imp 1134 80
imp 1063 1135
imp 1136 80
imp 1137 610
imp 1138 80
imp 1139 80
imp 166 1140
imp 1141 80
imp 1142 80
all 1143
imp 1144 80
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
all 1149
imp 1150 80
imp 1151 80
all 1152
imp 1153 80
imp 1154 80
all 1155
imp 1156 80
imp 1157 80
all 1158
imp 1159 80
imp 729 1160
imp 169 1161
imp 168 1162
all 1163
all 1164
all 1165
all 1166
imp 1167 80
imp 200 1168
imp 1169 80
imp 1170 80
imp 196 1171
imp 1172 80
s 307
+ 1174 1
= 1175 201
imp 1176 80
all 1177
imp 1178 80
= 270 164
imp 1180 80
all 1181
imp 1182 80
= 241 0
= 17 0
= 163 5
= 164 1
imp 1187 80
imp 1186 1188
imp 1189 80
imp 1190 80
imp 560 1191
imp 1192 80
hyp
= 201 1
= 647 1
+ 164 1
= 1197 164
= 1 93
refl 17
law 1200
subst 1199 17 0 1194 1201
add0 93
law 1203
subst 1198 0 17 1202 1204
subst 1196 318 93 1205 1194
+ 201 1
= 201 1207
= 1 307
refl 241
law 1210
subst 1209 241 0 1194 1211
+ 201 0
= 1 1213
+ 307 0
add0 307
law 1216
refl 1215
law 1218
subst 1214 1215 307 1217 1219
subst 1208 0 241 1212 1220
subst 1195 308 93 1206 1221
mp 559 1194 1222
subst 598 0 17 1202 1194
mp 560 1194 1224
= 242 1
= 25 17
= 1 5
refl 1
law 1229
subst 1228 1 0 1194 1230
add0 5
law 1232
subst 1227 0 1 1231 1233
subst 1226 8 5 1234 1194
+ 241 1
= 241 1236
= 1 163
refl 164
law 1239
subst 1238 164 0 1194 1240
+ 241 0
= 1 1242
+ 163 0
add0 163
law 1245
refl 1244
law 1247
subst 1243 1244 163 1246 1248
subst 1237 0 164 1241 1249
subst 585 311 5 1235 1250
mp 1186 1194 1251
subst 561 0 1 1231 1194
mp 1187 1252 1253
intro 1254
mp 1190 1225 1255
intro 1256
mp 1193 1223 1257
intro 1258
intro 1259
= 67 0
= 7 93
imp 1262 80
all 1263
imp 1264 80
imp 1265 131
imp 1261 1266
spec 833 5 1194
spec 1267 1 1268
mp 169 1269 1194
mp 200 1270 1194
mp 131 1260 1271
intro 1272
* 164 1
= 1274 0
= 7 163
imp 1276 80
all 1277
imp 1278 80
imp 1279 131
imp 1275 1280
spec 833 93 1194
spec 1281 17 1282
mp 168 1283 1194
mp 1183 1284 1194
mp 1185 1273 1285
intro 1286
* 241 1
= 1288 0
= 7 307
imp 1290 80
all 1291
imp 1292 80
imp 1293 131
imp 1289 1294
spec 833 163 1194
spec 1295 164 1296
mp 166 1297 1194
mp 716 1298 1194
mp 214 1287 1299
intro 1300
* 201 1
= 1302 0
= 7 203
imp 1304 80
all 1305
imp 1306 80
imp 1307 131
imp 1303 1308
spec 833 307 1194
spec 1309 241 1310
mp 682 1311 1194
mp 1179 1312 1194
mp 1184 1301 1313
intro 1314
= 818 163
imp 1316 80
all 1317
imp 1318 80
imp 1319 1279
spec 824 93 1194
spec 1320 17 1321
mp 196 1322 1194
mp 1183 1315 1323
intro 1324
= 818 203
imp 1326 80
all 1327
imp 1328 80
imp 1329 1307
spec 824 307 1194
spec 1330 241 1331
mp 710 1332 1194
mp 1179 1325 1333
intro 1334
mp 789 1194 1194
intro 1336
intro 1337
mp 791 1194 1338
intro 1339
dne 1340
mp 789 1335 1341
intro 1342
mp 788 1194 1194
intro 1344
intro 1345
mp 791 1194 1346
intro 1347
dne 1348
mp 788 1343 1349
intro 1350
v n10
* 1352 203
= 1353 0
* 201 307
= 1355 0
* 241 163
= 1357 0
* 201 201
+ 1359 683
+ 684 686
* 203 1361
* 163 241
+ 1363 1357
* 1352 1364
+ 1362 1365
+ 1360 1366
+ 1367 0
* 307 201
+ 1369 1355
* 1352 1361
* 203 1364
+ 1371 1372
+ 1370 1373
+ 1374 51
= 1368 1375
+ 51 201
s 1377
+ 1378 1
= 1379 203
imp 1380 80
all 1381
imp 1382 80
s 241
+ 1384 1
= 1385 307
imp 1386 80
all 1387
imp 1388 80
* 453 177
+ 724 1390
+ 172 1391
+ 1392 0
* 453 175
+ 1394 720
+ 183 1395
+ 1396 51
= 1393 1397
+ 719 717
+ 1399 1
= 1400 245
imp 1401 80
all 1402
imp 1403 80
imp 196 1404
imp 1398 1405
imp 169 1406
imp 168 1407
all 1408
all 1409
all 1410
all 1411
imp 1412 80
imp 1389 1413
imp 1414 80
imp 1415 80
imp 1383 1416
imp 1417 80
* 164 93
= 1419 0
+ 687 170
+ 171 174
* 203 1422
* 1 17
+ 1424 67
* 1352 1425
+ 1423 1426
+ 1421 1427
+ 1428 0
* 93 164
+ 1430 1419
* 1352 1422
* 203 1425
+ 1432 1433
+ 1431 1434
+ 1435 51
= 1429 1436
+ 51 164
s 1438
+ 1439 1
= 1440 163
imp 1441 80
all 1442
imp 1443 80
+ 203 201
+ 1445 1
= 1446 245
imp 1447 80
all 1448
imp 1449 80
imp 196 1450
imp 1398 1451
imp 169 1452
imp 168 1453
all 1454
all 1455
all 1456
all 1457
imp 1458 80
imp 1265 1459
imp 1460 80
imp 1461 80
imp 1444 1462
imp 1463 80
= 647 245
= 242 25
imp 1466 80
imp 1465 1467
imp 1468 80
imp 1464 1469
imp 1437 1470
imp 1261 1471
imp 1420 1472
imp 1418 1473
imp 1376 1474
imp 1358 1475
imp 1356 1476
imp 1354 1477
* 271 1352
= 1479 0
* 203 203
+ 1481 1359
* 1352 685
* 271 697
+ 1483 1484
+ 1482 1485
+ 1486 0
* 201 203
+ 1488 679
* 271 685
* 1352 697
+ 1490 1491
+ 1489 1492
+ 1493 51
= 1487 1494
+ 51 203
s 1496
+ 1497 1
= 1498 1352
imp 1499 80
all 1500
imp 1501 80
v n15
* 1503 177
+ 1394 1504
+ 172 1505
+ 1506 0
* 1503 175
+ 1508 1390
+ 183 1509
+ 1510 51
= 1507 1511
+ 453 719
+ 1513 1
= 1514 245
imp 1515 80
all 1516
imp 1517 80
imp 196 1518
imp 1512 1519
imp 169 1520
imp 168 1521
all 1522
all 1523
all 1524
all 1525
imp 1526 80
imp 1179 1527
imp 1528 80
imp 1529 80
imp 1502 1530
imp 1531 80
* 1352 175
* 271 177
+ 1533 1534
+ 688 1535
+ 1536 0
* 271 175
* 1352 177
+ 1538 1539
+ 691 1540
+ 1541 51
= 1537 1542
+ 51 163
s 1544
+ 1545 1
= 1546 241
imp 1547 80
all 1548
imp 1549 80
+ 1352 203
+ 1551 1
= 1552 245
imp 1553 80
all 1554
imp 1555 80
imp 196 1556
imp 1512 1557
imp 169 1558
imp 168 1559
all 1560
all 1561
all 1562
all 1563
imp 1564 80
imp 200 1565
imp 1566 80
imp 1567 80
imp 1550 1568
imp 1569 80
= 1445 311
= 308 8
imp 1572 80
imp 1571 1573
imp 1574 80
imp 1570 1575
imp 1543 1576
imp 169 1577
imp 166 1578
imp 1532 1579
imp 1495 1580
imp 682 1581
imp 680 1582
imp 1480 1583
all 1584
* 717 271
= 1586 0
* 1352 1352
+ 1588 1481
* 271 1360
* 717 1370
+ 1590 1591
+ 1589 1592
+ 1593 0
* 203 1352
+ 1595 1353
* 717 1360
* 271 1370
+ 1597 1598
+ 1596 1599
+ 1600 51
= 1594 1601
+ 51 1352
s 1603
+ 1604 1
= 1605 271
imp 1606 80
all 1607
imp 1608 80
+ 253 1
= 1610 203
imp 1611 80
all 1612
imp 1613 80
v n16
* 1615 177
+ 1508 1616
+ 172 1617
+ 1618 0
* 1615 175
+ 1620 1504
+ 183 1621
+ 1622 51
= 1619 1623
+ 1503 453
+ 1625 1
= 1626 245
imp 1627 80
all 1628
imp 1629 80
imp 196 1630
imp 1624 1631
imp 169 1632
imp 168 1633
all 1634
all 1635
all 1636
all 1637
imp 1638 80
imp 1614 1639
imp 1640 80
imp 1641 80
imp 1609 1642
imp 1643 80
* 241 17
= 1645 0
+ 684 171
+ 1538 725
+ 1647 1648
+ 1649 0
* 17 241
+ 1651 1645
+ 718 1534
+ 1652 1653
+ 1654 51
= 1650 1655
= 192 307
imp 1657 80
all 1658
imp 1659 80
+ 271 307
+ 1661 1
= 1662 245
imp 1663 80
all 1664
imp 1665 80
imp 196 1666
imp 1624 1667
imp 169 1668
imp 168 1669
all 1670
all 1671
all 1672
all 1673
imp 1674 80
imp 200 1675
imp 1676 80
imp 1677 80
imp 1660 1678
imp 1679 80
+ 241 17
= 1551 1681
= 647 8
imp 1683 80
imp 1682 1684
imp 1685 80
imp 1680 1686
imp 1656 1687
imp 169 1688
imp 1646 1689
imp 1644 1690
imp 1602 1691
imp 1356 1692
imp 1354 1693
imp 1587 1694
all 1695
all 1696
* 719 717
= 1698 0
* 271 271
+ 1700 1588
* 717 1482
* 719 1489
+ 1702 1703
+ 1701 1704
+ 1705 0
* 1352 271
+ 1707 1479
* 719 1482
* 717 1489
+ 1709 1710
+ 1708 1711
+ 1712 51
= 1706 1713
+ 51 271
s 1715
+ 1716 1
= 1717 717
imp 1718 80
all 1719
imp 1720 80
s 203
+ 1722 1
= 1723 1352
imp 1724 80
all 1725
imp 1726 80
v n17
* 1728 177
+ 1620 1729
+ 172 1730
+ 1731 0
* 1728 175
+ 1733 1616
+ 183 1734
+ 1735 51
= 1732 1736
+ 1615 1503
+ 1738 1
= 1739 245
imp 1740 80
all 1741
imp 1742 80
imp 196 1743
imp 1737 1744
imp 169 1745
imp 168 1746
all 1747
all 1748
all 1749
all 1750
imp 1751 80
imp 1727 1752
imp 1753 80
imp 1754 80
imp 1721 1755
imp 1756 80
imp 1737 653
imp 169 1758
imp 168 1759
all 1760
all 1761
all 1762
all 1763
imp 1764 80
imp 200 1765
imp 1766 80
imp 1767 80
imp 196 1768
imp 1769 80
+ 271 1352
= 1771 318
= 1445 8
imp 1773 80
imp 1772 1774
imp 1775 80
imp 1770 1776
imp 729 1777
imp 169 1778
imp 168 1779
imp 1757 1780
imp 1714 1781
imp 680 1782
imp 1480 1783
imp 1699 1784
all 1785
all 1786
all 1787
* 453 719
= 1789 0
* 1352 164
= 1791 0
* 717 717
+ 1793 1700
+ 1588 687
* 719 1795
* 164 1352
+ 1797 1791
* 453 1798
+ 1796 1799
+ 1794 1800
+ 1801 0
* 271 717
+ 1803 1586
* 453 1795
* 719 1798
+ 1805 1806
+ 1804 1807
+ 1808 51
= 1802 1809
+ 51 717
s 1811
+ 1812 1
= 1813 719
imp 1814 80
all 1815
imp 1816 80
= 712 271
imp 1818 80
all 1819
imp 1820 80
v n18
* 1822 177
+ 1733 1823
+ 172 1824
+ 1825 0
* 1822 175
+ 1827 1729
+ 183 1828
+ 1829 51
= 1826 1830
+ 1728 1615
+ 1832 1
= 1833 245
imp 1834 80
all 1835
imp 1836 80
imp 196 1837
imp 1831 1838
imp 169 1839
imp 168 1840
all 1841
all 1842
all 1843
all 1844
imp 1845 80
imp 1821 1846
imp 1847 80
imp 1848 80
imp 1817 1849
imp 1850 80
imp 1831 653
imp 169 1852
imp 168 1853
all 1854
all 1855
all 1856
all 1857
imp 1858 80
imp 200 1859
imp 1860 80
imp 1861 80
imp 196 1862
imp 1863 80
= 730 318
+ 1352 164
= 1866 8
imp 1867 80
imp 1865 1868
imp 1869 80
imp 1864 1870
imp 1398 1871
imp 169 1872
imp 168 1873
imp 1851 1874
imp 1810 1875
imp 1792 1876
imp 1587 1877
imp 1790 1878
all 1879
all 1880
all 1881
all 1882
* 1503 453
= 1884 0
* 719 719
+ 1886 1793
* 453 688
* 1503 691
+ 1888 1889
+ 1887 1890
+ 1891 0
* 717 719
+ 1893 1698
* 1503 688
* 453 691
+ 1895 1896
+ 1894 1897
+ 1898 51
= 1892 1899
+ 51 719
s 1901
+ 1902 1
= 1903 453
imp 1904 80
all 1905
imp 1906 80
v n19
* 1908 177
+ 1827 1909
+ 172 1910
+ 1911 0
* 1908 175
+ 1913 1823
+ 183 1914
+ 1915 51
= 1912 1916
+ 1822 1728
+ 1918 1
= 1919 245
imp 1920 80
all 1921
imp 1922 80
imp 196 1923
imp 1917 1924
imp 169 1925
imp 168 1926
all 1927
all 1928
all 1929
all 1930
imp 1931 80
imp 716 1932
imp 1933 80
imp 1934 80
imp 1907 1935
imp 1936 80
imp 1917 653
imp 169 1938
imp 168 1939
all 1940
all 1941
all 1942
all 1943
imp 1944 80
imp 200 1945
imp 1946 80
imp 1947 80
imp 196 1948
imp 1949 80
= 1399 318
imp 1951 790
imp 1952 80
imp 1950 1953
imp 1512 1954
imp 169 1955
imp 168 1956
imp 1937 1957
imp 1900 1958
imp 166 1959
imp 1699 1960
imp 1885 1961
all 1962
all 1963
all 1964
all 1965
all 1966
* 1615 1503
= 1968 0
* 453 241
= 1970 0
* 453 453
+ 1972 684
* 1615 691
+ 1895 1974
+ 1973 1975
+ 1976 0
* 241 453
+ 1978 1970
* 1615 688
+ 1980 1889
+ 1979 1981
+ 1982 51
= 1977 1983
= 706 1503
imp 1985 80
all 1986
imp 1987 80
v n20
* 1989 177
+ 1913 1990
+ 172 1991
+ 1992 0
* 1989 175
+ 1994 1909
+ 183 1995
+ 1996 51
= 1993 1997
+ 1908 271
+ 1999 1
= 2000 245
imp 2001 80
all 2002
imp 2003 80
imp 196 2004
imp 1998 2005
imp 169 2006
imp 168 2007
all 2008
all 2009
all 2010
all 2011
imp 2012 80
imp 716 2013
imp 2014 80
imp 2015 80
imp 1988 2016
imp 2017 80
imp 1998 653
imp 169 2019
imp 168 2020
all 2021
all 2022
all 2023
all 2024
imp 2025 80
imp 200 2026
imp 2027 80
imp 2028 80
imp 196 2029
imp 2030 80
+ 453 241
= 2032 318
imp 2033 790
imp 2034 80
imp 2031 2035
imp 1624 2036
imp 169 2037
imp 168 2038
imp 2018 2039
imp 1984 2040
imp 166 2041
imp 1971 2042
imp 1969 2043
all 2044
all 2045
all 2046
all 2047
all 2048
all 2049
* 1728 1615
= 2051 0
* 1728 691
+ 1980 2053
+ 685 2054
+ 2055 0
* 1728 688
+ 2057 1974
+ 697 2058
+ 2059 51
= 2056 2060
v n21
* 2062 177
+ 1994 2063
+ 172 2064
+ 2065 0
* 2062 175
+ 2067 1990
+ 183 2068
+ 2069 51
= 2066 2070
imp 2071 736
imp 169 2072
imp 168 2073
all 2074
all 2075
all 2076
all 2077
imp 2078 80
imp 716 2079
imp 2080 80
imp 2081 80
imp 710 2082
imp 2083 80
imp 2071 653
imp 169 2085
imp 168 2086
all 2087
all 2088
all 2089
all 2090
imp 2091 80
imp 200 2092
imp 2093 80
imp 2094 80
imp 196 2095
imp 2096 80
imp 2097 792
imp 1737 2098
imp 169 2099
imp 168 2100
imp 2084 2101
imp 2061 2102
imp 166 2103
imp 682 2104
imp 2052 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
all 2112
* 1822 201
= 2114 0
* 1822 691
+ 689 2116
+ 685 2117
+ 2118 0
* 1822 688
+ 2120 699
+ 697 2121
+ 2122 51
= 2119 2123
v n22
* 2125 177
+ 718 2126
+ 172 2127
+ 2128 0
* 2125 175
+ 2130 725
+ 183 2131
+ 2132 51
= 2129 2133
imp 2134 736
imp 169 2135
imp 168 2136
all 2137
all 2138
all 2139
all 2140
imp 2141 80
imp 716 2142
imp 2143 80
imp 2144 80
imp 710 2145
imp 2146 80
+ 202 1823
+ 172 2148
+ 2149 0
+ 1827 209
+ 183 2151
+ 2152 51
= 2150 2153
imp 2134 653
imp 169 2155
imp 168 2156
all 2157
all 2158
all 2159
all 2160
imp 2161 80
imp 200 2162
imp 2163 80
imp 2164 80
imp 196 2165
imp 2166 80
imp 2167 792
imp 2154 2168
imp 169 2169
imp 168 2170
imp 2147 2171
imp 2124 2172
imp 166 2173
imp 682 2174
imp 2115 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
all 2182
all 2183
mp 814 1194 1194
spec 810 203 2185
spec 2184 201 2186
spec 2113 307 2187
spec 2050 241 2188
spec 1967 163 2189
spec 1883 164 2190
spec 1788 93 2191
spec 1697 17 2192
spec 1585 5 2193
spec 1478 1 2194
mp 680 2195 1194
mp 682 2196 1194
mp 166 2197 1194
mp 703 2198 1194
mp 749 2199 1194
mp 168 2200 1194
mp 169 2201 1194
mp 213 2202 1194
mp 787 2203 1194
mp 792 1351 2204
intro 2205
+ 494 347
+ 368 336
* 854 2208
+ 360 341
* 463 2210
+ 2209 2211
+ 2207 2212
+ 2213 17
+ 486 328
* 463 2208
* 854 2210
+ 2216 2217
+ 2215 2218
+ 2219 93
= 2214 2220
+ 348 357
+ 470 367
+ 2222 2223
+ 2224 1
+ 330 365
+ 465 359
+ 2226 2227
+ 2228 5
= 2225 2229
imp 2230 80
imp 169 2231
imp 2232 80
imp 2233 80
imp 2221 2234
imp 2235 80
imp 2236 80
imp 168 2237
imp 2238 80
imp 2239 80
imp 326 2240
imp 2241 80
imp 2242 80
imp 317 2243
imp 2244 80
imp 2245 80
all 2246
imp 2247 80
imp 2248 80
all 2249
imp 2250 80
imp 2251 80
all 2252
imp 2253 80
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
all 2258
imp 2259 80
imp 2260 80
all 2261
imp 2262 80
imp 2263 80
all 2264
imp 2265 80
imp 2266 80
all 2267
imp 2268 80
imp 306 2269
imp 290 2270
imp 275 2271
all 2272
all 2273
all 2274
imp 2275 80
imp 268 2276
imp 2277 80
imp 2278 80
imp 240 2279
imp 2280 80
imp 2281 80
all 2282
imp 2283 80
imp 2284 80
all 2285
imp 2286 80
imp 214 2287
+ 888 476
v n37
+ 497 465
* 2290 2291
+ 489 470
* 857 2293
+ 2292 2294
+ 2289 2295
+ 2296 17
+ 880 459
* 857 2291
* 2290 2293
+ 2299 2300
+ 2298 2301
+ 2302 93
= 2297 2303
+ 477 486
+ 864 496
+ 2305 2306
+ 2307 1
+ 461 494
+ 859 488
+ 2309 2310
+ 2311 5
= 2308 2312
imp 2313 80
imp 169 2314
imp 2315 80
imp 2316 80
imp 2304 2317
imp 2318 80
imp 2319 80
imp 168 2320
imp 2321 80
imp 2322 80
imp 326 2323
imp 2324 80
imp 2325 80
imp 317 2326
imp 2327 80
imp 2328 80
all 2329
imp 2330 80
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
all 2335
imp 2336 80
imp 2337 80
all 2338
imp 2339 80
imp 2340 80
all 2341
imp 2342 80
imp 2343 80
all 2344
imp 2345 80
imp 2346 80
all 2347
imp 2348 80
imp 2349 80
all 2350
imp 2351 80
imp 306 2352
imp 290 2353
imp 457 2354
all 2355
all 2356
all 2357
imp 2358 80
imp 452 2359
imp 2360 80
imp 2361 80
imp 240 2362
imp 2363 80
imp 2364 80
all 2365
imp 2366 80
imp 2367 80
all 2368
imp 2369 80
imp 2370 571
all 2371
all 2372
all 2373
all 2374
imp 436 2375
imp 431 2376
imp 2377 80
imp 2288 2378
imp 2379 80
imp 2380 610
imp 2381 80
imp 2382 80
imp 166 2383
imp 2384 80
imp 2385 80
all 2386
imp 2387 80
imp 2388 80
all 2389
imp 2390 80
imp 2391 80
all 2392
imp 2393 80
imp 2394 80
all 2395
imp 2396 80
imp 2397 80
all 2398
imp 2399 80
imp 2400 80
all 2401
imp 2402 80
imp 1398 2403
imp 169 2404
imp 168 2405
all 2406
all 2407
all 2408
all 2409
imp 2410 80
imp 1265 2411
imp 2412 80
imp 2413 80
imp 1444 2414
imp 2415 80
imp 2416 1464
imp 1437 2417
imp 1261 2418
imp 1420 2419
imp 1354 2420
* 852 337
* 854 342
+ 2422 2423
+ 487 2424
+ 2425 17
* 854 337
* 852 342
+ 2427 2428
+ 495 2429
+ 2430 93
= 2426 2431
+ 358 466
+ 2433 1
+ 366 471
+ 2435 5
= 2434 2436
imp 2437 80
imp 169 2438
imp 2439 80
imp 2440 80
imp 2432 2441
imp 2442 80
imp 2443 80
imp 168 2444
imp 2445 80
imp 2446 80
imp 326 2447
imp 2448 80
imp 2449 80
imp 317 2450
imp 2451 80
imp 2452 80
all 2453
imp 2454 80
imp 2455 80
all 2456
imp 2457 80
imp 2458 80
all 2459
imp 2460 80
imp 2461 80
all 2462
imp 2463 80
imp 2464 80
all 2465
imp 2466 80
imp 2467 80
all 2468
imp 2469 80
imp 2470 80
all 2471
imp 2472 80
imp 2473 80
all 2474
imp 2475 80
imp 306 2476
imp 290 2477
imp 275 2478
all 2479
all 2480
all 2481
imp 2482 80
imp 268 2483
imp 2484 80
imp 2485 80
imp 240 2486
imp 2487 80
imp 2488 80
all 2489
imp 2490 80
imp 2491 80
all 2492
imp 2493 80
imp 214 2494
v n38
* 2496 466
* 2290 471
+ 2497 2498
+ 881 2499
+ 2500 17
* 2290 466
* 2496 471
+ 2502 2503
+ 889 2504
+ 2505 93
= 2501 2506
+ 487 860
+ 2508 1
+ 495 865
+ 2510 5
= 2509 2511
imp 2512 80
imp 169 2513
imp 2514 80
imp 2515 80
imp 2507 2516
imp 2517 80
imp 2518 80
imp 168 2519
imp 2520 80
imp 2521 80
imp 326 2522
imp 2523 80
imp 2524 80
imp 317 2525
imp 2526 80
imp 2527 80
all 2528
imp 2529 80
imp 2530 80
all 2531
imp 2532 80
imp 2533 80
all 2534
imp 2535 80
imp 2536 80
all 2537
imp 2538 80
imp 2539 80
all 2540
imp 2541 80
imp 2542 80
all 2543
imp 2544 80
imp 2545 80
all 2546
imp 2547 80
imp 2548 80
all 2549
imp 2550 80
imp 306 2551
imp 290 2552
imp 457 2553
all 2554
all 2555
all 2556
imp 2557 80
imp 452 2558
imp 2559 80
imp 2560 80
imp 240 2561
imp 2562 80
imp 2563 80
all 2564
imp 2565 80
imp 2566 80
all 2567
imp 2568 80
imp 2569 571
all 2570
all 2571
all 2572
all 2573
imp 436 2574
imp 431 2575
imp 2576 80
imp 2495 2577
imp 2578 80
imp 2579 610
imp 2580 80
imp 2581 80
imp 166 2582
imp 2583 80
imp 2584 80
all 2585
imp 2586 80
imp 2587 80
all 2588
imp 2589 80
imp 2590 80
all 2591
imp 2592 80
imp 2593 80
all 2594
imp 2595 80
imp 2596 80
all 2597
imp 2598 80
imp 2599 80
all 2600
imp 2601 80
imp 1512 2602
imp 169 2603
imp 168 2604
all 2605
all 2606
all 2607
all 2608
imp 2609 80
imp 200 2610
imp 2611 80
imp 2612 80
imp 1550 2613
imp 2614 80
imp 2615 1570
imp 1543 2616
imp 169 2617
imp 166 2618
imp 1480 2619
all 2620
+ 477 330
* 862 337
+ 2623 2428
+ 2622 2624
+ 2625 17
+ 461 348
* 862 342
+ 2422 2628
+ 2627 2629
+ 2630 93
= 2626 2631
+ 497 360
+ 358 2633
+ 2634 1
+ 489 368
+ 366 2636
+ 2637 5
= 2635 2638
imp 2639 80
imp 169 2640
imp 2641 80
imp 2642 80
imp 2632 2643
imp 2644 80
imp 2645 80
imp 168 2646
imp 2647 80
imp 2648 80
imp 326 2649
imp 2650 80
imp 2651 80
imp 317 2652
imp 2653 80
imp 2654 80
all 2655
imp 2656 80
imp 2657 80
all 2658
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
imp 2663 80
all 2664
imp 2665 80
imp 2666 80
all 2667
imp 2668 80
imp 2669 80
all 2670
imp 2671 80
imp 2672 80
all 2673
imp 2674 80
imp 2675 80
all 2676
imp 2677 80
imp 306 2678
imp 290 2679
imp 275 2680
all 2681
all 2682
all 2683
imp 2684 80
imp 268 2685
imp 2686 80
imp 2687 80
imp 240 2688
imp 2689 80
imp 2690 80
all 2691
imp 2692 80
imp 2693 80
all 2694
imp 2695 80
imp 214 2696
+ 871 461
v n39
* 2699 466
+ 2700 2503
+ 2698 2701
+ 2702 17
+ 855 477
* 2699 471
+ 2497 2705
+ 2704 2706
+ 2707 93
= 2703 2708
+ 891 489
+ 487 2710
+ 2711 1
+ 883 497
+ 495 2713
+ 2714 5
= 2712 2715
imp 2716 80
imp 169 2717
imp 2718 80
imp 2719 80
imp 2709 2720
imp 2721 80
imp 2722 80
imp 168 2723
imp 2724 80
imp 2725 80
imp 326 2726
imp 2727 80
imp 2728 80
imp 317 2729
imp 2730 80
imp 2731 80
all 2732
imp 2733 80
imp 2734 80
all 2735
imp 2736 80
imp 2737 80
all 2738
imp 2739 80
imp 2740 80
all 2741
imp 2742 80
imp 2743 80
all 2744
imp 2745 80
imp 2746 80
all 2747
imp 2748 80
imp 2749 80
all 2750
imp 2751 80
imp 2752 80
all 2753
imp 2754 80
imp 306 2755
imp 290 2756
imp 457 2757
all 2758
all 2759
all 2760
imp 2761 80
imp 452 2762
imp 2763 80
imp 2764 80
imp 240 2765
imp 2766 80
imp 2767 80
all 2768
imp 2769 80
imp 2770 80
all 2771
imp 2772 80
imp 2773 571
all 2774
all 2775
all 2776
all 2777
imp 436 2778
imp 431 2779
imp 2780 80
imp 2697 2781
imp 2782 80
imp 2783 610
imp 2784 80
imp 2785 80
imp 166 2786
imp 2787 80
imp 2788 80
all 2789
imp 2790 80
imp 2791 80
all 2792
imp 2793 80
imp 2794 80
all 2795
imp 2796 80
imp 2797 80
all 2798
imp 2799 80
imp 2800 80
all 2801
imp 2802 80
imp 2803 80
all 2804
imp 2805 80
imp 1624 2806
imp 169 2807
imp 168 2808
all 2809
all 2810
all 2811
all 2812
imp 2813 80
imp 200 2814
imp 2815 80
imp 2816 80
imp 1660 2817
imp 2818 80
imp 2819 1680
imp 1656 2820
imp 169 2821
imp 1646 2822
imp 1587 2823
all 2824
all 2825
* 857 337
+ 2827 2628
+ 331 2828
+ 2829 17
* 857 342
+ 2623 2831
+ 349 2832
+ 2833 93
= 2830 2834
imp 2835 376
imp 2836 80
imp 2837 80
imp 168 2838
imp 2839 80
imp 2840 80
imp 326 2841
imp 2842 80
imp 2843 80
imp 317 2844
imp 2845 80
imp 2846 80
all 2847
imp 2848 80
imp 2849 80
all 2850
imp 2851 80
imp 2852 80
all 2853
imp 2854 80
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
all 2859
imp 2860 80
imp 2861 80
all 2862
imp 2863 80
imp 2864 80
all 2865
imp 2866 80
imp 2867 80
all 2868
imp 2869 80
imp 306 2870
imp 290 2871
imp 275 2872
all 2873
all 2874
all 2875
imp 2876 80
imp 268 2877
imp 2878 80
imp 2879 80
imp 240 2880
imp 2881 80
imp 2882 80
all 2883
imp 2884 80
imp 2885 80
all 2886
imp 2887 80
imp 214 2888
v n40
* 2890 466
+ 2891 2705
+ 462 2892
+ 2893 17
* 2890 471
+ 2700 2895
+ 478 2896
+ 2897 93
= 2894 2898
imp 2899 505
imp 2900 80
imp 2901 80
imp 168 2902
imp 2903 80
imp 2904 80
imp 326 2905
imp 2906 80
imp 2907 80
imp 317 2908
imp 2909 80
imp 2910 80
all 2911
imp 2912 80
imp 2913 80
all 2914
imp 2915 80
imp 2916 80
all 2917
imp 2918 80
imp 2919 80
all 2920
imp 2921 80
imp 2922 80
all 2923
imp 2924 80
imp 2925 80
all 2926
imp 2927 80
imp 2928 80
all 2929
imp 2930 80
imp 2931 80
all 2932
imp 2933 80
imp 306 2934
imp 290 2935
imp 457 2936
all 2937
all 2938
all 2939
imp 2940 80
imp 452 2941
imp 2942 80
imp 2943 80
imp 240 2944
imp 2945 80
imp 2946 80
all 2947
imp 2948 80
imp 2949 80
all 2950
imp 2951 80
imp 2952 571
all 2953
all 2954
all 2955
all 2956
imp 436 2957
imp 431 2958
imp 2959 80
imp 2889 2960
imp 2961 80
imp 2962 610
imp 2963 80
imp 2964 80
imp 166 2965
imp 2966 80
imp 2967 80
all 2968
imp 2969 80
imp 2970 80
all 2971
imp 2972 80
imp 2973 80
all 2974
imp 2975 80
imp 2976 80
all 2977
imp 2978 80
imp 2979 80
all 2980
imp 2981 80
imp 2982 80
all 2983
imp 2984 80
imp 1737 2985
imp 169 2986
imp 168 2987
all 2988
all 2989
all 2990
all 2991
imp 2992 80
imp 200 2993
imp 2994 80
imp 2995 80
imp 196 2996
imp 2997 80
imp 2998 1770
imp 729 2999
imp 169 3000
imp 168 3001
imp 1699 3002
all 3003
all 3004
all 3005
* 453 164
= 3007 0
+ 176 1390
+ 172 3009
+ 3010 0
+ 1394 185
+ 183 3012
+ 3013 51
= 3011 3014
* 2290 337
+ 3016 343
+ 331 3017
+ 3018 17
* 2290 342
+ 350 3020
+ 349 3021
+ 3022 93
= 3019 3023
imp 3024 376
imp 3025 80
imp 3026 80
imp 168 3027
imp 3028 80
imp 3029 80
imp 326 3030
imp 3031 80
imp 3032 80
imp 317 3033
imp 3034 80
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
all 3039
imp 3040 80
imp 3041 80
all 3042
imp 3043 80
imp 3044 80
all 3045
imp 3046 80
imp 3047 80
all 3048
imp 3049 80
imp 3050 80
all 3051
imp 3052 80
imp 3053 80
all 3054
imp 3055 80
imp 3056 80
all 3057
imp 3058 80
imp 306 3059
imp 290 3060
imp 275 3061
all 3062
all 3063
all 3064
imp 3065 80
imp 268 3066
imp 3067 80
imp 3068 80
imp 240 3069
imp 3070 80
imp 3071 80
all 3072
imp 3073 80
imp 3074 80
all 3075
imp 3076 80
imp 214 3077
v n41
* 3079 466
+ 3080 472
+ 462 3081
+ 3082 17
* 3079 471
+ 479 3084
+ 478 3085
+ 3086 93
= 3083 3087
imp 3088 505
imp 3089 80
imp 3090 80
imp 168 3091
imp 3092 80
imp 3093 80
imp 326 3094
imp 3095 80
imp 3096 80
imp 317 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
imp 3102 80
all 3103
imp 3104 80
imp 3105 80
all 3106
imp 3107 80
imp 3108 80
all 3109
imp 3110 80
imp 3111 80
all 3112
imp 3113 80
imp 3114 80
all 3115
imp 3116 80
imp 3117 80
all 3118
imp 3119 80
imp 3120 80
all 3121
imp 3122 80
imp 306 3123
imp 290 3124
imp 457 3125
all 3126
all 3127
all 3128
imp 3129 80
imp 452 3130
imp 3131 80
imp 3132 80
imp 240 3133
imp 3134 80
imp 3135 80
all 3136
imp 3137 80
imp 3138 80
all 3139
imp 3140 80
imp 3141 571
all 3142
all 3143
all 3144
all 3145
imp 436 3146
imp 431 3147
imp 3148 80
imp 3078 3149
imp 3150 80
imp 3151 610
imp 3152 80
imp 3153 80
imp 166 3154
imp 3155 80
imp 3156 80
all 3157
imp 3158 80
imp 3159 80
all 3160
imp 3161 80
imp 3162 80
all 3163
imp 3164 80
imp 3165 80
all 3166
imp 3167 80
imp 3168 80
all 3169
imp 3170 80
imp 3171 80
all 3172
imp 3173 80
imp 2154 3174
imp 169 3175
imp 168 3176
all 3177
all 3178
all 3179
all 3180
imp 3181 80
imp 200 3182
imp 3183 80
imp 3184 80
imp 196 3185
imp 3186 80
imp 2154 653
imp 169 3188
imp 168 3189
all 3190
all 3191
all 3192
all 3193
imp 3194 80
imp 200 3195
imp 3196 80
imp 3197 80
imp 196 3198
imp 3199 80
imp 3187 3200
imp 3015 3201
imp 169 3202
imp 168 3203
imp 3008 3204
all 3205
all 3206
all 3207
all 3208
mp 677 1194 1194
spec 676 203 3210
spec 3209 201 3211
spec 3006 93 3212
spec 2826 17 3213
spec 2621 5 3214
spec 2421 1 3215
mp 680 3216 1194
mp 168 3217 1194
mp 169 3218 1194
mp 213 3219 1194
mp 1173 3220 1194
mp 787 2206 3221
intro 3222
+ 684 174
* 203 3224
* 1 241
+ 3226 1288
* 1352 3227
+ 3225 3228
+ 1360 3229
+ 3230 0
* 1352 3224
* 203 3227
+ 3232 3233
+ 1370 3234
+ 3235 51
= 3231 3236
+ 497 336
* 854 3238
+ 489 341
* 463 3240
+ 3239 3241
+ 2289 3242
+ 3243 17
* 463 3238
* 854 3240
+ 3245 3246
+ 2298 3247
+ 3248 93
= 3244 3249
+ 477 357
+ 3251 2306
+ 3252 1
+ 461 365
+ 3254 2310
+ 3255 5
= 3253 3256
imp 3257 80
imp 169 3258
imp 3259 80
imp 3260 80
imp 3250 3261
imp 3262 80
imp 3263 80
imp 168 3264
imp 3265 80
imp 3266 80
imp 326 3267
imp 3268 80
imp 3269 80
imp 317 3270
imp 3271 80
imp 3272 80
all 3273
imp 3274 80
imp 3275 80
all 3276
imp 3277 80
imp 3278 80
all 3279
imp 3280 80
imp 3281 80
all 3282
imp 3283 80
imp 3284 80
all 3285
imp 3286 80
imp 3287 80
all 3288
imp 3289 80
imp 3290 80
all 3291
imp 3292 80
imp 3293 80
all 3294
imp 3295 80
imp 306 3296
imp 290 3297
imp 275 3298
all 3299
all 3300
all 3301
imp 3302 80
imp 268 3303
imp 3304 80
imp 3305 80
imp 240 3306
imp 3307 80
imp 3308 80
all 3309
imp 3310 80
imp 3311 80
all 3312
imp 3313 80
imp 214 3314
* 307 862
+ 3316 870
+ 891 465
* 2290 3318
+ 883 470
* 857 3320
+ 3319 3321
+ 3317 3322
+ 3323 17
* 241 862
+ 3325 853
* 857 3318
* 2290 3320
+ 3327 3328
+ 3326 3329
+ 3330 93
= 3324 3331
+ 871 486
* 163 862
+ 3334 890
+ 3333 3335
+ 3336 1
+ 855 494
* 164 862
+ 3339 882
+ 3338 3340
+ 3341 5
= 3337 3342
imp 3343 80
imp 169 3344
imp 3345 80
imp 3346 80
imp 3332 3347
imp 3348 80
imp 3349 80
imp 168 3350
imp 3351 80
imp 3352 80
imp 326 3353
imp 3354 80
imp 3355 80
imp 317 3356
imp 3357 80
imp 3358 80
all 3359
imp 3360 80
imp 3361 80
all 3362
imp 3363 80
imp 3364 80
all 3365
imp 3366 80
imp 3367 80
all 3368
imp 3369 80
imp 3370 80
all 3371
imp 3372 80
imp 3373 80
all 3374
imp 3375 80
imp 3376 80
all 3377
imp 3378 80
imp 3379 80
all 3380
imp 3381 80
imp 306 3382
imp 290 3383
imp 457 3384
all 3385
all 3386
all 3387
imp 3388 80
imp 452 3389
imp 3390 80
imp 3391 80
imp 240 3392
imp 3393 80
imp 3394 80
all 3395
imp 3396 80
imp 3397 80
all 3398
imp 3399 80
imp 3400 571
all 3401
all 3402
all 3403
all 3404
imp 436 3405
imp 431 3406
imp 3407 80
imp 3315 3408
imp 3409 80
imp 3410 610
imp 3411 80
imp 3412 80
imp 166 3413
imp 3414 80
imp 3415 80
all 3416
imp 3417 80
imp 3418 80
all 3419
imp 3420 80
imp 3421 80
all 3422
imp 3423 80
imp 3424 80
all 3425
imp 3426 80
imp 3427 80
all 3428
imp 3429 80
imp 3430 80
all 3431
imp 3432 80
imp 1398 3433
imp 169 3434
imp 168 3435
all 3436
all 3437
all 3438
all 3439
imp 3440 80
imp 1293 3441
imp 3442 80
imp 3443 80
imp 1383 3444
imp 3445 80
imp 1293 1413
imp 3447 80
imp 3448 80
imp 1383 3449
imp 3450 80
imp 3446 3451
imp 3237 3452
imp 1289 3453
imp 1356 3454
imp 1354 3455
+ 1482 1535
+ 3457 0
+ 1489 1540
+ 3459 51
= 3458 3460
+ 881 2424
+ 3462 17
+ 889 2429
+ 3464 93
= 3463 3465
+ 358 860
+ 3467 1
+ 366 865
+ 3469 5
= 3468 3470
imp 3471 80
imp 169 3472
imp 3473 80
imp 3474 80
imp 3466 3475
imp 3476 80
imp 3477 80
imp 168 3478
imp 3479 80
imp 3480 80
imp 326 3481
imp 3482 80
imp 3483 80
imp 317 3484
imp 3485 80
imp 3486 80
all 3487
imp 3488 80
imp 3489 80
all 3490
imp 3491 80
imp 3492 80
all 3493
imp 3494 80
imp 3495 80
all 3496
imp 3497 80
imp 3498 80
all 3499
imp 3500 80
imp 3501 80
all 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
imp 3507 80
all 3508
imp 3509 80
imp 306 3510
imp 290 3511
imp 275 3512
all 3513
all 3514
all 3515
imp 3516 80
imp 268 3517
imp 3518 80
imp 3519 80
imp 240 3520
imp 3521 80
imp 3522 80
all 3523
imp 3524 80
imp 3525 80
all 3526
imp 3527 80
imp 214 3528
* 307 857
+ 3530 3325
+ 3531 2499
+ 3532 17
* 241 857
+ 3534 3316
+ 3535 2504
+ 3536 93
= 3533 3537
* 163 857
+ 3539 3339
+ 487 3540
+ 3541 1
* 164 857
+ 3543 3334
+ 495 3544
+ 3545 5
= 3542 3546
imp 3547 80
imp 169 3548
imp 3549 80
imp 3550 80
imp 3538 3551
imp 3552 80
imp 3553 80
imp 168 3554
imp 3555 80
imp 3556 80
imp 326 3557
imp 3558 80
imp 3559 80
imp 317 3560
imp 3561 80
imp 3562 80
all 3563
imp 3564 80
imp 3565 80
all 3566
imp 3567 80
imp 3568 80
all 3569
imp 3570 80
imp 3571 80
all 3572
imp 3573 80
imp 3574 80
all 3575
imp 3576 80
imp 3577 80
all 3578
imp 3579 80
imp 3580 80
all 3581
imp 3582 80
imp 3583 80
all 3584
imp 3585 80
imp 306 3586
imp 290 3587
imp 457 3588
all 3589
all 3590
all 3591
imp 3592 80
imp 452 3593
imp 3594 80
imp 3595 80
imp 240 3596
imp 3597 80
imp 3598 80
all 3599
imp 3600 80
imp 3601 80
all 3602
imp 3603 80
imp 3604 571
all 3605
all 3606
all 3607
all 3608
imp 436 3609
imp 431 3610
imp 3611 80
imp 3529 3612
imp 3613 80
imp 3614 610
imp 3615 80
imp 3616 80
imp 166 3617
imp 3618 80
imp 3619 80
all 3620
imp 3621 80
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
all 3626
imp 3627 80
imp 3628 80
all 3629
imp 3630 80
imp 3631 80
all 3632
imp 3633 80
imp 3634 80
all 3635
imp 3636 80
imp 1512 3637
imp 169 3638
imp 168 3639
all 3640
all 3641
all 3642
all 3643
imp 3644 80
imp 200 3645
imp 3646 80
imp 3647 80
imp 1502 3648
imp 3649 80
imp 200 1527
imp 3651 80
imp 3652 80
imp 1502 3653
imp 3654 80
imp 3650 3655
imp 3461 3656
imp 169 3657
imp 680 3658
imp 1480 3659
all 3660
* 1352 17
= 3662 0
+ 1588 171
+ 3664 1648
+ 3665 0
* 17 1352
+ 3667 3662
+ 3668 1653
+ 3669 51
= 3666 3670
= 192 271
imp 3672 80
all 3673
imp 3674 80
+ 871 330
+ 3676 2624
+ 3677 17
+ 855 348
+ 3679 2629
+ 3680 93
= 3678 3681
+ 891 360
+ 358 3683
+ 3684 1
+ 883 368
+ 366 3686
+ 3687 5
= 3685 3688
imp 3689 80
imp 169 3690
imp 3691 80
imp 3692 80
imp 3682 3693
imp 3694 80
imp 3695 80
imp 168 3696
imp 3697 80
imp 3698 80
imp 326 3699
imp 3700 80
imp 3701 80
imp 317 3702
imp 3703 80
imp 3704 80
all 3705
imp 3706 80
imp 3707 80
all 3708
imp 3709 80
imp 3710 80
all 3711
imp 3712 80
imp 3713 80
all 3714
imp 3715 80
imp 3716 80
all 3717
imp 3718 80
imp 3719 80
all 3720
imp 3721 80
imp 3722 80
all 3723
imp 3724 80
imp 3725 80
all 3726
imp 3727 80
imp 306 3728
imp 290 3729
imp 275 3730
all 3731
all 3732
all 3733
imp 3734 80
imp 268 3735
imp 3736 80
imp 3737 80
imp 240 3738
imp 3739 80
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
all 3744
imp 3745 80
imp 214 3746
* 307 2290
+ 3748 461
+ 3749 2701
+ 3750 17
* 241 2290
+ 3752 477
+ 3753 2706
+ 3754 93
= 3751 3755
* 163 2290
+ 3757 489
+ 487 3758
+ 3759 1
* 164 2290
+ 3761 497
+ 495 3762
+ 3763 5
= 3760 3764
imp 3765 80
imp 169 3766
imp 3767 80
imp 3768 80
imp 3756 3769
imp 3770 80
imp 3771 80
imp 168 3772
imp 3773 80
imp 3774 80
imp 326 3775
imp 3776 80
imp 3777 80
imp 317 3778
imp 3779 80
imp 3780 80
all 3781
imp 3782 80
imp 3783 80
all 3784
imp 3785 80
imp 3786 80
all 3787
imp 3788 80
imp 3789 80
all 3790
imp 3791 80
imp 3792 80
all 3793
imp 3794 80
imp 3795 80
all 3796
imp 3797 80
imp 3798 80
all 3799
imp 3800 80
imp 3801 80
all 3802
imp 3803 80
imp 306 3804
imp 290 3805
imp 457 3806
all 3807
all 3808
all 3809
imp 3810 80
imp 452 3811
imp 3812 80
imp 3813 80
imp 240 3814
imp 3815 80
imp 3816 80
all 3817
imp 3818 80
imp 3819 80
all 3820
imp 3821 80
imp 3822 571
all 3823
all 3824
all 3825
all 3826
imp 436 3827
imp 431 3828
imp 3829 80
imp 3747 3830
imp 3831 80
imp 3832 610
imp 3833 80
imp 3834 80
imp 166 3835
imp 3836 80
imp 3837 80
all 3838
imp 3839 80
imp 3840 80
all 3841
imp 3842 80
imp 3843 80
all 3844
imp 3845 80
imp 3846 80
all 3847
imp 3848 80
imp 3849 80
all 3850
imp 3851 80
imp 3852 80
all 3853
imp 3854 80
imp 1624 3855
imp 169 3856
imp 168 3857
all 3858
all 3859
all 3860
all 3861
imp 3862 80
imp 200 3863
imp 3864 80
imp 3865 80
imp 3675 3866
imp 3867 80
+ 1503 307
+ 3869 1
= 3870 245
imp 3871 80
all 3872
imp 3873 80
imp 196 3874
imp 1624 3875
imp 169 3876
imp 168 3877
all 3878
all 3879
all 3880
all 3881
imp 3882 80
imp 200 3883
imp 3884 80
imp 3885 80
imp 3675 3886
imp 3887 80
imp 3868 3888
imp 3671 3889
imp 169 3890
imp 3663 3891
imp 1587 3892
all 3893
all 3894
spec 3006 307 3212
spec 3895 241 3896
spec 3661 163 3897
spec 3456 164 3898
mp 680 3899 1194
mp 682 3900 1194
mp 166 3901 1194
mp 703 3902 1194
mp 998 3903 1194
mp 749 3223 3904
intro 3905
mp 1167 1194 1194
intro 3907
intro 3908
mp 1169 1194 3909
intro 3910
dne 3911
mp 1167 3906 3912
intro 3913
mp 200 1194 1194
intro 3915
intro 3916
mp 1169 1194 3917
intro 3918
dne 3919
mp 200 3914 3920
intro 3921
mp 1170 1194 1194
intro 3923
intro 3924
mp 1172 1194 3925
intro 3926
dne 3927
mp 1170 3922 3928
intro 3929
mp 196 1194 1194
intro 3931
intro 3932
mp 1172 1194 3933
intro 3934
dne 3935
mp 196 3930 3936
intro 3937
mp 1173 3938 1194
intro 3939
mp 992 1194 1194
intro 3941
intro 3942
mp 994 1194 3943
intro 3944
dne 3945
mp 992 3940 3946
intro 3947
mp 716 1194 1194
intro 3949
intro 3950
mp 994 1194 3951
intro 3952
dne 3953
mp 716 3948 3954
intro 3955
mp 995 1194 1194
intro 3957
intro 3958
mp 997 1194 3959
intro 3960
dne 3961
mp 995 3956 3962
intro 3963
mp 710 1194 1194
intro 3965
intro 3966
mp 997 1194 3967
intro 3968
dne 3969
mp 710 3964 3970
intro 3971
mp 998 3972 1194
intro 3973
intro 3974
intro 3975
intro 3976
intro 3977
intro 3978
intro 3979
intro 3980
intro 3981
gen 3982
gen 3983
gen 3984
gen 3985
gen 3986
gen 3987
gen 3988
gen 3989
gen 3990
gen 3991
intro 3992
intro 3993
intro 3994
imp 826 80
= 61 0
spec 829 1 1194
spec 828 5 3998
* 5 17
= 4000 1
= 1 66
= 67 1424
spec 63 5 1194
spec 4003 1 4004
refl 56
law 4006
subst 4002 56 61 4005 4007
subst 4001 56 0 1194 4008
mp 3997 3999 4009
= 0 5
= 432 17
imp 4012 80
all 4013
imp 4014 80
= 432 5
imp 4016 80
all 4017
imp 4018 80
= 0 1
imp 4020 80
imp 4019 4021
spec 129 0 1194
spec 4022 5 4023
= 432 6
imp 4025 80
all 4026
imp 4027 80
= 432 108
imp 4029 80
all 4030
imp 4031 80
imp 126 4019
imp 4032 4033
imp 89 4019
imp 4015 4035
all 4036
spec 106 51 1194
spec 4037 133 4038
spec 4034 5 4039
imp 83 4028
spec 115 0 1194
spec 4041 1 4042
spec 83 1 1194
mp 83 4043 4044
mp 4028 4040 4045
mp 200 4046 1194
mp 4015 4024 4047
= 1 17
refl 5
law 4050
subst 4049 5 0 1194 4051
mp 4011 4048 4052
intro 4053
mp 3996 4010 4054
intro 4055
intro 4056
gen 4057
gen 4058
mp 834 3995 4059
intro 4060
spec 138 1 1194
mp 132 4062 1194
* 0 133
= 152 4064
* 93 133
= 4066 4064
= 93 0
imp 4067 4068
* 164 133
= 4070 153
imp 4071 562
all 4072
spec 161 17 1194
spec 4073 0 4074
spec 4069 1 4075
mp 4065 4076 1194
intro 4077
* 93 6
= 4079 1
= 167 1
* 0 6
= 1 4082
spec 49 133 1194
refl 4064
law 4085
subst 4083 4064 0 4084 4086
subst 4081 0 4064 4087 1194
* 93 1
= 4079 4089
subst 4049 5 133 1194 4051
refl 152
law 4092
subst 4090 133 5 4091 4093
subst 4080 66 4064 4088 4094
mp 4065 4078 4095
mp 1185 1194 4096
intro 4097
gen 4098
mp 136 4063 4099
intro 4100
dne 4101
intro 4102
intro 4103
gen 4104
gen 4105
mp 830 4061 4106
intro 4107
= 7 817
imp 4109 80
all 4110
imp 4111 80
+ 51 17
s 4113
= 109 4114
imp 4115 80
all 4116
imp 4117 80
+ 4114 1
= 4119 5
imp 4120 80
all 4121
imp 4122 80
imp 4123 126
imp 4118 4124
= 270 17
imp 4126 80
all 4127
imp 4128 80
= 270 5
imp 4130 80
all 4131
imp 4132 80
imp 89 4133
imp 4129 4134
all 4135
s 432
spec 106 133 1194
spec 4136 4137 4138
spec 4125 5 4139
= 8 816
imp 4141 80
all 4142
imp 4143 80
spec 115 1 1194
spec 114 432 4145
+ 1 51
= 4147 432
spec 4142 51 1194
spec 15 1 1194
spec 14 51 4150
mp 4148 4149 4151
intro 4152
mp 4144 4146 4153
mp 4112 4140 4154
mp 822 4155 1194
intro 4156
gen 4157
gen 4158
mp 825 4108 4159
intro 4160
mp 811 1194 1194
intro 4162
intro 4163
mp 813 1194 4164
intro 4165
dne 4166
intro 4167
mp 815 4161 4168
intro 4169
intro 1194
mp 678 4170 4171
intro 4172
imp 98 80
= 153 152
= 25 93
imp 4176 80
all 4177
imp 4178 80
= 94 164
imp 4180 80
all 4181
imp 4182 80
= 152 4066
= 17 93
imp 4184 4185
imp 4183 4186
= 1197 17
imp 4188 80
all 4189
imp 4190 80
= 4066 153
= 93 5
imp 4192 4193
imp 4191 4194
all 4195
spec 158 5 1194
spec 4196 17 4197
spec 4187 1 4198
= 1197 5
imp 4200 80
all 4201
imp 4202 80
imp 4203 80
= 8 164
imp 4205 80
all 4206
imp 4207 80
imp 4204 4208
spec 146 17 1194
spec 4209 5 4210
mp 4174 4211 1194
mp 4179 4199 4212
= 1 4079
subst 4214 152 153 1194 4093
mp 4175 4213 4215
subst 4049 5 17 4216 4051
mp 37 1194 4217
intro 4218
= 1197 93
imp 4220 80
all 4221
imp 4222 80
= 4066 152
= 93 17
imp 4224 4225
imp 4223 4226
+ 163 1
= 4228 17
imp 4229 80
all 4230
imp 4231 80
imp 4232 4072
all 4233
spec 158 17 1194
spec 4234 5 4235
spec 4227 1 4236
mp 98 4237 1194
mp 154 4238 1194
mp 37 1194 4239
intro 4240
mp 4174 4219 4241
intro 4242
dne 4243
intro 4244
gen 4245
gen 4246
gen 4247
mp 162 4173 4248
intro 4249
* 1 6
= 4251 0
= 164 1197
+ 164 0
= 1 4254
+ 93 0
refl 4256
law 4257
subst 4255 4256 93 1204 4258
subst 4253 0 1 1231 4259
subst 1187 94 17 1194 4260
intro 4261
+ 61 1
= 4263 0
+ 4000 1
= 4265 0
imp 4266 131
spec 150 61 1194
spec 4267 1 4268
+ 4000 5
= 4270 1
* 5 108
= 1 4272
mulS 1 5
law 4274
refl 4251
law 4276
subst 4273 4251 4263 4275 4277
subst 4271 4251 0 1194 4278
mp 4264 4269 4279
mp 131 4262 4280
intro 4281
+ 4079 4251
+ 4079 0
= 4283 4284
+ 1 4272
+ 1 0
= 4286 4287
= 4272 0
imp 4288 4289
* 17 269
+ 1 4291
= 4292 13
= 4291 5
imp 4293 4294
all 4295
spec 46 4251 1194
spec 4296 0 4297
spec 4290 4079 4298
* 164 108
+ 4300 4272
= 4301 1
* 94 6
+ 164 5
* 4304 108
= 4305 1
* 17 6
* 93 108
= 4308 1
+ 4300 0
= 1 4310
add0 4079
law 4312
refl 4284
law 4314
subst 4311 4284 4079 4313 4315
= 1 4300
refl 4079
law 4318
subst 4317 4079 4307 1194 4319
subst 4309 4079 4284 4316 4320
* 1 108
= 4305 4322
refl 4303
law 4324
subst 4323 94 17 1194 4325
subst 4306 4307 4284 4321 4326
* 5 93
+ 4328 93
+ 61 4329
+ 1 4330
= 1 4305
+ 1 93
* 4333 816
+ 5 164
* 4335 4113
= 4336 1
+ 1 61
+ 4338 4329
+ 5 4000
+ 4340 1
+ 5 4265
= 4341 4342
spec 23 1 1194
spec 22 61 4344
spec 4343 4329 4345
* 1 816
* 93 816
+ 4347 4348
* 5 4113
* 164 4113
+ 4350 4351
= 4352 1
+ 4338 4348
+ 4340 4351
= 4355 4341
= 4351 1
+ 93 4328
+ 1 164
= 1197 4359
spec 15 93 1194
spec 4360 4328 4361
* 93 51
* 93 5
+ 4363 4364
* 164 51
* 164 17
+ 4366 4367
= 4368 1
+ 93 4364
+ 164 4367
= 4371 1197
* 1 164
= 1274 4373
spec 63 93 1194
spec 4374 5 4375
refl 4370
law 4377
subst 4372 4364 4328 4376 4378
+ 1 4367
= 4368 4380
spec 53 93 1194
refl 4365
law 4383
subst 4381 4363 93 4382 4384
subst 4369 4370 4358 4379 4385
* 164 432
+ 4366 1274
= 4387 4388
* 163 8
* 163 5
* 163 1
+ 4391 4392
= 4390 4393
all 4394
spec 71 93 1194
spec 4395 51 4396
spec 4389 5 4397
subst 4357 4365 4358 4386 4398
subst 4357 4358 4329 4362 4399
refl 4354
law 4401
subst 4356 4348 4329 4400 4402
+ 1 4351
= 4352 4404
= 4350 1
+ 52 61
* 5 51
+ 4408 4000
+ 1 4000
= 4409 4410
spec 53 1 1194
refl 4407
law 4413
subst 4411 52 1 4412 4414
* 5 432
+ 4408 56
= 4416 4417
spec 71 1 1194
spec 70 51 4419
spec 4418 5 4420
subst 4406 4407 4338 4415 4421
refl 4349
law 4423
subst 4405 4347 4338 4422 4424
subst 4353 4354 4339 4403 4425
* 4335 1
+ 56 1274
= 4427 4428
spec 77 1 1194
spec 76 93 4430
spec 4429 816 4431
subst 4337 4349 4339 4426 4432
subst 4337 4339 4331 4346 4433
* 4333 6
* 4335 108
= 4436 4427
= 108 1
+ 5 51
= 25 42
spec 15 5 1194
spec 4440 51 4441
+ 17 51
= 1 4443
= 4443 1
+ 5 0
s 4446
+ 17 0
s 4448
= 4449 133
refl 4447
law 4451
subst 4450 4446 5 1233 4452
addS 5 0
law 4454
subst 4445 4447 6 4453 4455
refl 4439
law 4457
subst 4444 4439 6 4456 4458
subst 4438 4439 816 4442 4459
refl 4435
law 4461
subst 4437 6 816 4460 4462
spec 4360 1 4361
subst 4323 94 4333 4464 4325
subst 4306 4435 4334 4463 4465
subst 4306 4334 4331 4434 4466
subst 4332 4303 4331 4467 4325
+ 4329 4338
* 17 164
+ 4470 164
+ 4471 4340
= 4472 1
+ 61 93
+ 1 4474
+ 4328 4475
+ 4000 164
+ 5 4477
+ 4470 4478
= 4479 1
+ 4328 4474
+ 1 4481
+ 4470 4477
+ 5 4483
= 4484 8
+ 4470 4265
+ 4470 1
+ 4000 4487
= 4486 4488
* 93 163
+ 4490 8
+ 4490 1
+ 5 4492
= 4491 4493
all 4494
spec 34 4328 1194
spec 4495 61 4496
spec 4489 93 4497
refl 4482
law 4499
subst 4485 4481 4330 4498 4500
+ 4470 8
+ 5 4487
= 4502 4503
spec 4495 1 4496
spec 4504 4474 4505
subst 4480 4482 4331 4501 4506
+ 93 4338
+ 4328 4508
+ 164 4340
+ 4470 4510
= 4511 4487
= 4510 1
+ 93 61
+ 1 4514
+ 164 4000
+ 5 4516
= 4517 8
spec 4360 61 4361
refl 4515
law 4520
subst 4518 4514 4474 4519 4521
+ 164 8
+ 5 1197
= 4523 4524
+ 163 8
+ 5 4228
= 4526 4527
all 4528
spec 34 93 1194
spec 4529 1 4530
spec 4525 61 4531
subst 4513 4515 4475 4522 4532
refl 4509
law 4534
subst 4512 4508 4475 4533 4535
+ 4471 1
+ 4470 1197
= 4537 4538
+ 4490 5
+ 4540 1
= 4541 4491
all 4542
spec 23 4328 1194
spec 4543 93 4544
spec 4539 4338 4545
subst 4473 4509 4476 4536 4546
subst 4473 4476 4331 4507 4547
+ 4329 4251
+ 4471 4272
= 4550 4537
= 4272 1
= 4272 56
subst 4553 6 816 4460 4277
subst 4552 4347 4338 4422 4554
refl 4549
law 4556
subst 4551 4251 4338 4555 4557
= 4301 4286
= 4300 1
= 4300 1274
subst 4561 6 816 4460 4319
subst 4560 4348 4329 4400 4562
refl 4283
law 4564
subst 4559 4079 4329 4563 4565
subst 4302 4549 4469 4558 4566
subst 4302 4469 4331 4548 4567
subst 4302 4331 4303 4468 4568
subst 4302 4303 4284 4327 4569
mp 4285 4299 4570
mp 4252 4282 4571
mp 4225 1194 4572
intro 4573
gen 4574
mp 97 1194 4575
intro 4576
dne 4577
intro 4578
intro 4579
gen 4580
gen 4581
gen 4582
mp 159 4250 4583
intro 4584
+ 5 133
= 4586 0
= 133 0
imp 4587 4588
imp 149 4589
all 4590
= 4287 0
= 0 0
imp 4592 4593
ind 149
refl 0
law 4596
intro 4597
mp 4594 4595 4598
= 9 0
nz 8
law 4601
s 18
= 4603 1
+ 17 6
= 1 4605
addS 5 1
law 4607
refl 4586
law 4609
subst 4606 4586 9 4608 4610
subst 4604 4586 0 1194 4611
mp 4600 4602 4612
intro 4613
dne 4614
intro 4615
intro 4616
gen 4617
mp 4591 4599 4618
gen 4619
mp 151 4585 4620
intro 4621
imp 126 80
= 8 108
imp 4624 80
all 4625
imp 4626 80
imp 4623 4627
all 4628
imp 146 4629
all 4630
imp 83 80
imp 148 80
all 4633
imp 4634 80
imp 4632 4635
all 4636
ind 146
mp 83 1194 4044
intro 4639
dne 4640
intro 4641
gen 4642
mp 4637 4638 4643
= 25 269
imp 4645 80
all 4646
imp 4647 80
s 164
= 8 4649
imp 4650 80
all 4651
imp 4652 80
= 8 93
imp 4654 80
all 4655
imp 4656 80
spec 114 17 4145
imp 102 80
spec 4209 1 1194
+ 4649 1
= 4661 5
imp 4662 80
all 4663
imp 4664 80
= 4661 6
imp 4666 80
all 4667
imp 4668 80
imp 4203 4669
spec 115 17 1194
spec 4670 1 4671
mp 102 4672 1194
subst 4665 133 5 4091 4673
mp 4129 1194 4674
intro 4675
mp 4659 4660 4676
mp 4657 4658 4677
subst 4653 133 5 4091 4678
mp 4648 1194 4679
intro 4680
gen 4681
mp 136 4063 4682
intro 4683
dne 4684
mp 4627 1194 4685
intro 4686
= 8 269
imp 4688 80
all 4689
imp 4690 80
spec 83 6 1194
subst 4691 0 1 1231 4692
mp 4627 1194 4693
intro 4694
mp 132 4687 4695
intro 4696
dne 4697
intro 4698
gen 4699
intro 4700
gen 4701
mp 4631 4644 4702
mp 147 4622 4703
intro 4704
imp 4588 80
= 6 133
imp 4707 80
all 4708
imp 4709 80
imp 4706 4710
imp 138 4711
all 4712
imp 4593 80
= 0 133
imp 4715 80
all 4716
imp 4717 80
imp 4714 4718
ind 138
mp 4593 1194 4597
intro 4721
dne 4722
intro 4723
mp 4719 4720 4724
= 133 133
spec 4708 1 1194
refl 133
law 4728
mp 4726 4727 4729
intro 4730
intro 4731
intro 4732
gen 4733
mp 4713 4725 4734
mp 139 4705 4735
intro 4736
= 109 17
imp 4738 80
all 4739
imp 4740 80
spec 121 5 1194
= 4661 17
imp 4743 80
all 4744
imp 4745 80
imp 89 4665
imp 4746 4747
all 4748
spec 106 6 1194
spec 4749 1 4750
spec 4135 5 4751
mp 126 4752 1194
spec 91 1 1194
spec 90 5 4754
subst 4049 5 1 1194 4051
mp 1228 4755 4756
mp 144 4753 4757
mp 4741 4742 4758
intro 4759
intro 4760
gen 4761
gen 4762
mp 130 4737 4763
intro 4764
nz 1
law 4766
= 4586 4446
+ 1 6
= 4769 4287
= 6 0
imp 4770 4771
+ 1 108
= 4773 13
= 108 5
imp 4774 4775
all 4776
spec 46 133 1194
spec 4777 0 4778
spec 4772 5 4779
= 4605 1
+ 108 5
= 4782 1
= 1 4448
refl 4446
law 4785
subst 4784 4446 5 1233 4786
subst 4783 5 4446 4787 1194
+ 51 13
= 1 4782
+ 816 1
+ 4113 5
= 4792 1
+ 51 8
+ 51 18
= 4795 432
spec 4440 1 4441
refl 4794
law 4798
subst 4796 8 13 4797 4799
+ 4113 1
+ 51 25
= 4801 4802
= 4791 4794
all 4804
spec 23 51 1194
spec 4805 5 4806
spec 4803 1 4807
subst 4793 4794 4789 4800 4808
= 4782 13
refl 7
law 4811
subst 4810 6 816 4460 4812
subst 4783 4791 4789 4809 4813
subst 4790 7 4789 4814 4812
+ 5 432
+ 17 816
= 4817 1
+ 17 432
= 4819 4802
+ 93 8
+ 5 94
= 4821 4822
all 4823
spec 34 5 1194
spec 4824 51 4825
spec 4820 1 4826
subst 4818 4794 4789 4800 4827
= 4605 25
= 6 1
= 1 4439
= 4439 1
s 4287
= 4447 133
add0 1
law 4835
refl 4833
law 4837
subst 4834 4287 1 4836 4838
addS 1 0
law 4840
subst 4832 4833 133 4839 4841
refl 4147
law 4843
subst 4831 4147 133 4842 4844
subst 4830 4147 432 4151 4845
subst 4829 133 432 4846 4610
subst 4781 4816 4789 4828 4847
subst 4781 4789 7 4815 4848
subst 4781 7 4446 4788 4849
mp 4768 4780 4850
mp 4588 4767 4851
mp 80 1194 4852
intro 4853
gen 4854
mp 119 1194 4855
intro 4856
dne 4857
intro 4858
gen 4859
mp 122 4765 4860
intro 4861
= 270 108
imp 4863 80
all 4864
imp 4865 80
spec 4864 1 1194
+ 269 5
= 4868 133
+ 93 5
= 1 4870
refl 25
law 4872
subst 4871 25 5 1194 4873
subst 4049 5 25 4874 4051
= 4868 1
+ 51 42
s 25
s 4870
= 1 4879
= 4879 1
+ 42 51
+ 5 93
+ 4883 51
= 4884 1
+ 1 4113
= 4816 4794
spec 34 1 1194
spec 33 51 4888
spec 4887 17 4889
+ 1 4443
+ 93 51
+ 5 4892
= 4893 8
= 94 4333
spec 15 17 1194
spec 4895 51 4896
refl 4891
law 4898
subst 4894 4443 4113 4897 4899
+ 4883 1
= 4901 4822
spec 22 17 4344
spec 4902 51 4903
subst 4885 4891 4886 4900 4904
subst 4885 4886 4877 4890 4905
s 42
= 1 4884
+ 42 0
s 4909
+ 4883 0
s 4911
= 4912 133
add0 42
law 4914
refl 4910
law 4916
subst 4913 4909 42 4915 4917
addS 42 0
law 4919
subst 4885 4910 4907 4918 4920
refl 4882
law 4922
subst 4908 4882 4907 4921 4923
= 4879 133
spec 4895 1 4896
refl 4878
law 4927
subst 4925 25 42 4926 4928
subst 4881 4907 4882 4924 4929
subst 4881 4882 4877 4906 4930
subst 4880 4878 4877 4931 4928
+ 190 5
= 4933 1
+ 51 4870
= 4935 432
refl 4802
law 4937
subst 4936 25 42 4926 4938
+ 190 1
+ 51 94
= 4940 4941
spec 4805 17 4806
spec 4942 1 4943
subst 4934 4802 4877 4939 4944
= 4868 13
= 269 1
= 1 4892
= 4892 1
s 4256
= 4950 133
add0 17
law 4952
refl 4449
law 4954
subst 4951 4448 17 4953 4955
addS 17 0
law 4957
subst 4949 4449 108 4956 4958
refl 4443
law 4960
subst 4948 4443 108 4959 4961
subst 4947 4443 4113 4897 4962
refl 109
law 4964
subst 4946 108 4113 4963 4965
subst 4876 4801 4877 4945 4966
subst 4876 4877 4878 4932 4967
subst 4869 25 5 4875 4968
mp 110 4867 4969
intro 4970
mp 4866 1194 4971
intro 4972
gen 4973
mp 88 1194 4974
intro 4975
dne 4976
intro 4977
gen 4978
gen 4979
mp 116 4862 4980
intro 4981
= 4228 93
imp 4983 80
all 4984
imp 4985 80
= 4523 17
spec 4984 8 1194
+ 163 18
= 4989 1
= 1 4304
refl 94
law 4992
subst 4991 94 17 1194 4993
subst 1199 17 94 4994 1201
= 4989 13
= 1 164
+ 163 17
= 1 4998
refl 4304
law 5000
subst 4999 4304 93 1194 5001
refl 93
law 5003
subst 4997 93 4304 5002 5004
+ 1 4335
+ 4304 1
+ 4998 5
= 1 5008
= 5008 1
+ 4335 1
+ 17 163
+ 5012 5
= 5013 1
+ 5 4359
spec 4824 1 4825
spec 32 164 5016
+ 163 5
+ 17 5018
= 5019 25
+ 1 163
= 4228 5021
spec 15 164 1194
spec 5022 1 5023
refl 4524
law 5025
subst 5020 1197 4359 5024 5026
+ 5012 1
+ 17 4228
= 5028 5029
+ 4870 1
= 5031 4821
all 5032
spec 23 5 1194
spec 5033 164 5034
spec 5030 1 5035
subst 5014 4524 5015 5027 5036
subst 5014 5015 5006 5017 5037
= 5008 13
spec 5022 5 5023
refl 5007
law 5041
subst 5039 4304 4335 5040 5042
subst 5010 5011 5006 5038 5043
subst 5009 5007 5006 5044 5042
+ 164 13
+ 5 17
+ 163 5047
= 5048 1
+ 1 4304
+ 5 4998
= 5051 8
refl 5050
law 5053
subst 5052 4304 4335 5040 5054
+ 241 8
+ 5 1236
= 5056 5057
all 5058
spec 34 164 1194
spec 5059 1 5060
spec 4528 5 5061
subst 5049 5050 5006 5055 5062
= 4989 4228
refl 4523
law 5065
subst 5064 8 13 4797 5066
subst 4990 5046 5006 5063 5067
subst 4990 5006 5007 5045 5068
subst 4996 4304 93 5005 5069
subst 4990 94 17 4995 5070
mp 4987 4988 5071
intro 5072
mp 4986 1194 5073
intro 5074
gen 5075
mp 97 1194 5076
intro 5077
dne 5078
mp 4191 1194 5079
intro 5080
gen 5081
mp 97 1194 5082
intro 5083
dne 5084
intro 5085
intro 5086
gen 5087
gen 5088
gen 5089
mp 107 4982 5090
intro 5091
= 4446 1
spec 87 0 1194
= 4448 1
subst 5095 5 1 1194 1233
mp 5093 5094 5096
intro 5097
intro 5098
gen 5099
gen 5100
mp 92 5092 5101
intro 5102
spec 81 1 1194
spec 3 1 1194
mp 3 5104 5105
intro 5106
gen 5107
mp 84 5103 5108
intro 5109
* 318 5
= 5111 1
* 1 18
* 5 318
= 5114 1
+ 1424 61
+ 4328 4000
= 5117 1
+ 67 61
+ 4364 4000
+ 4364 1
= 5120 5121
spec 63 1 1194
spec 62 5 5123
refl 5119
law 5125
subst 5122 61 56 5124 5126
= 5117 4410
spec 62 17 5123
refl 5116
law 5130
subst 5128 1424 67 5129 5131
subst 5118 5119 74 5127 5132
* 5 94
+ 4328 56
= 5134 5135
spec 70 17 4419
spec 5136 5 5137
subst 5115 5116 74 5133 5138
* 318 1
* 1 318
= 5140 5141
spec 63 18 1194
spec 5142 1 5143
subst 5112 5113 74 5139 5144
gen 5145
gen 5146
gen 5147
mp 78 5110 5148
intro 5149
* 17 4586
+ 66 152
= 5151 5152
imp 69 5153
all 5154
* 5 4287
* 5 0
+ 56 5157
= 5156 5158
ind 69
* 17 4446
= 5161 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5165 5166
* 17 0
= 1 5168
mul0 5
law 5170
refl 5157
law 5172
subst 5169 5157 0 5171 5173
refl 5164
law 5175
subst 5167 0 5157 5174 5176
= 1 5165
add0 56
law 5179
subst 5178 5164 56 5180 5176
subst 5163 5164 5158 5177 5181
= 5161 67
refl 5156
law 5184
subst 5183 4287 1 4836 5185
subst 5162 56 5158 5182 5186
mp 5159 5160 5187
* 93 4605
= 5189 1
* 17 9
* 93 4603
= 5192 1
+ 65 17
* 93 18
+ 5195 93
= 5196 1
+ 68 17
+ 167 4364
+ 5199 93
= 5200 1
+ 67 17
+ 66 5202
+ 4364 93
+ 167 5204
+ 167 1
= 5205 5206
mulS 17 1
law 5208
subst 4214 152 5202 5209 4093
refl 5203
law 5211
subst 5207 5202 152 5210 5212
+ 5199 1
+ 167 5121
= 5214 5215
+ 1419 5
+ 5217 1
+ 1419 8
= 5218 5219
all 5220
spec 23 66 1194
spec 5221 67 5222
spec 5216 17 5223
subst 5201 5203 5152 5213 5224
= 5196 4333
refl 5194
law 5227
subst 5226 65 68 1194 5228
subst 5197 5198 5152 5225 5229
mulS 17 8
law 5231
subst 5193 5194 5152 5230 5232
= 5189 4089
refl 5151
law 5235
subst 5234 4586 9 4608 5236
subst 5190 5191 5152 5233 5237
intro 5238
gen 5239
mp 5155 5188 5240
gen 5241
gen 5242
mp 72 5150 5243
intro 5244
* 133 5
= 153 5246
imp 62 5247
all 5248
* 1 0
= 5250 48
ind 62
= 5157 1
* 0 5
= 1 5254
spec 49 1 1194
refl 48
law 5257
subst 5255 48 0 5256 5258
mul0 1
law 5260
subst 5253 0 48 5259 5261
mp 5251 5252 5262
= 4307 1
+ 56 5
+ 66 17
= 5266 1
+ 61 5
* 6 17
= 1 5269
spec 59 1 1194
spec 58 5 5271
refl 5246
law 5273
subst 5270 5246 5268 5272 5274
= 5266 42
refl 5265
law 5277
subst 5276 56 61 1194 5278
subst 5267 5268 5246 5275 5279
mulS 5 1
law 5281
subst 5264 5265 5246 5280 5282
intro 5283
gen 5284
mp 5249 5263 5285
gen 5286
mp 64 5245 5287
intro 5288
* 6 133
+ 153 133
= 5290 5291
imp 58 5292
all 5293
* 133 0
+ 5250 0
= 5295 5296
ind 58
* 6 0
= 5299 1
+ 5157 0
= 1 5301
add0 5250
law 5303
refl 5296
law 5305
subst 5302 5296 5250 5304 5306
= 1 5157
refl 5250
law 5309
subst 5308 5250 0 5261 5310
subst 4020 5250 5296 5307 5311
mul0 133
law 5313
subst 5300 0 5296 5312 5314
mp 5297 5298 5315
* 108 6
= 5317 1
+ 55 6
* 108 5
+ 5320 108
= 5321 1
+ 57 6
+ 66 5
+ 5324 108
= 5325 1
+ 57 5
s 5327
+ 5324 17
s 5329
= 5330 1
+ 5265 1
s 5332
+ 5266 5
s 5334
= 5335 1
+ 5265 133
+ 5266 6
= 5338 4769
= 1 4307
refl 153
law 5341
subst 5340 153 5265 5282 5342
refl 5337
law 5344
subst 5339 5265 153 5343 5345
= 1 5338
addS 5265 1
law 5348
subst 5347 5337 5333 5349 5345
subst 5336 5337 5291 5346 5350
= 5330 133
+ 5324 1
+ 5166 5
= 5353 5354
+ 167 5
+ 5356 1
+ 5206 5
= 5357 5358
all 5359
spec 29 56 1194
spec 5360 1 5361
spec 5355 5 5362
refl 5328
law 5364
subst 5352 5327 5332 5363 5365
subst 5331 5333 5291 5351 5366
addS 57 5
law 5368
subst 5326 5328 5291 5367 5369
= 5321 4773
refl 5319
law 5372
subst 5371 55 57 1194 5373
subst 5322 5323 5291 5370 5374
mulS 6 1
law 5376
subst 5318 5319 5291 5375 5377
intro 5378
gen 5379
mp 5294 5316 5380
gen 5381
mp 60 5289 5382
intro 5383
= 4408 1
+ 5250 1
+ 5157 5
= 5387 1
= 5387 13
refl 5386
law 5390
subst 5389 5250 0 5261 5391
subst 5388 2 1 5105 5392
mulS 1 0
law 5394
subst 5385 5386 1 5393 5395
gen 5396
mp 54 5384 5397
intro 5398
= 4064 0
imp 49 5400
all 5401
* 0 0
= 5403 0
ind 49
mul0 0
law 5406
mp 5404 5405 5407
= 4082 1
+ 48 0
+ 5254 0
= 5411 1
add0 48
law 5413
subst 5412 48 0 1194 5414
mulS 0 1
law 5416
subst 5409 5410 0 5415 5417
intro 5418
gen 5419
mp 5402 5408 5420
mp 50 5399 5421
intro 5422
= 94 25
imp 5424 4225
= 1197 8
imp 5426 562
all 5427
spec 40 17 1194
spec 5428 5 5429
spec 5425 1 5430
= 4870 1
= 4883 1
spec 14 5 4150
subst 5433 13 8 5434 1194
subst 5432 42 8 5435 4926
mp 36 5431 5436
intro 5437
gen 5438
gen 5439
gen 5440
mp 47 5423 5441
intro 5442
+ 17 133
= 5444 4586
imp 5445 37
imp 38 5446
all 5447
= 4446 4287
imp 5449 85
ind 38
= 17 1
subst 5095 4287 1 4836 1194
subst 5452 4446 1 5453 4787
intro 5454
mp 5450 5451 5455
= 4878 9
inj 25 8
law 5458
+ 93 6
= 5460 1
subst 5461 4586 9 4608 1194
= 1 5460
addS 17 1
law 5464
refl 5444
law 5466
subst 5463 5444 4878 5465 5467
subst 4881 5444 9 5462 5468
mp 5457 5459 5469
mp 36 1194 5470
intro 5471
intro 5472
gen 5473
mp 5448 5456 5474
gen 5475
gen 5476
mp 41 5443 5477
intro 5478
+ 93 18
= 5480 1
+ 318 5
= 5482 1
+ 5047 1
+ 17 93
+ 5485 1
+ 17 94
= 5486 5487
spec 5033 17 5034
spec 5488 1 5489
= 5482 13
spec 4895 5 4896
refl 19
law 5493
subst 5491 18 5047 5492 5494
subst 5483 5484 31 5490 5495
= 1 5482
+ 318 1
+ 93 25
= 5498 5499
= 5007 4523
all 5501
spec 23 17 1194
spec 5502 5 5503
spec 5500 1 5504
subst 5497 19 20 5505 5494
subst 5481 19 31 5496 5506
gen 5507
gen 5508
gen 5509
mp 35 5479 5510
intro 5511
+ 17 13
+ 4870 17
= 1 5514
spec 5502 1 5503
spec 5032 5 5516
refl 26
law 5518
subst 5515 26 5513 5517 5519
= 5480 94
refl 20
law 5522
subst 5521 8 13 4797 5523
subst 5481 5513 26 5520 5524
subst 5483 20 26 5525 5505
gen 5526
gen 5527
gen 5528
mp 30 5512 5529
intro 5530
+ 18 133
+ 17 4586
= 5532 5533
imp 21 5534
all 5535
+ 8 0
+ 5 4287
= 5537 5538
ind 21
+ 18 0
= 5541 1
= 18 25
= 1 4446
refl 4287
law 5545
subst 5544 4287 1 4836 5546
refl 8
law 5548
subst 5543 1 4287 5547 5549
add0 8
law 5551
subst 5542 8 5538 5550 5552
mp 5539 5540 5553
+ 318 6
= 5555 1
s 19
s 5482
= 5558 1
s 20
s 5480
= 5561 1
+ 17 9
+ 93 4603
= 5564 94
refl 5563
law 5566
subst 5565 9 4586 4611 5567
= 1 5564
addS 17 8
law 5570
subst 5569 5563 5560 5571 5567
subst 5562 5563 5533 5568 5572
= 5558 133
refl 5557
law 5575
subst 5574 19 20 1194 5576
subst 5559 5560 5533 5573 5577
addS 18 1
law 5579
subst 5556 5557 5533 5578 5580
intro 5581
gen 5582
mp 5536 5554 5583
gen 5584
gen 5585
mp 24 5531 5586
intro 5587
+ 133 5
= 4586 5589
imp 14 5590
all 5591
= 4287 2
ind 14
+ 0 5
= 1 5595
refl 2
law 5597
subst 5596 2 1 5105 5598
subst 5093 1 2 5599 4836
mp 5593 5594 5600
s 13
+ 6 17
= 1 5603
spec 11 1 1194
spec 10 5 5605
refl 5589
law 5607
subst 5604 5589 5602 5606 5608
= 4603 133
refl 9
law 5611
subst 5610 8 13 1194 5612
subst 4604 5602 5589 5609 5613
subst 4781 9 5589 5614 4608
intro 5615
gen 5616
mp 5592 5601 5617
gen 5618
mp 16 5588 5619
intro 5620
+ 6 133
s 4586
= 5622 5623
imp 10 5624
all 5625
+ 133 0
= 5627 4833
ind 10
+ 6 0
= 5630 1
subst 4707 1 4287 5547 4729
add0 133
law 5633
subst 5631 133 4833 5632 5634
mp 5628 5629 5635
+ 108 6
= 5637 1
s 7
s 4782
= 5640 1
s 9
s 4603
= 5643 133
refl 5642
law 5645
subst 5644 9 4586 4611 5646
= 5640 133
refl 5639
law 5649
subst 5648 7 9 1194 5650
subst 5641 5642 5623 5647 5651
addS 6 1
law 5653
subst 5638 5639 5623 5652 5654
intro 5655
gen 5656
mp 5626 5636 5657
gen 5658
mp 12 5621 5659
intro 5660
+ 0 133
= 5662 133
imp 3 5663
all 5664
= 218 0
ind 3
add0 0
law 5668
mp 5666 5667 5669
+ 0 6
= 5671 1
s 2
s 5595
= 5674 133
refl 5673
law 5676
subst 5675 2 1 1194 5677
addS 0 1
law 5679
subst 5672 5673 133 5678 5680
intro 5681
gen 5682
mp 5665 5670 5683
mp 4 5661 5684"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n10 * n11) = 0) → (((((((n11 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n10) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n10 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n11) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n11) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 = n16) → ((((n13 = n17) → ((((n14 = n19) → ((n15 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n6 = n12) → ((((n7 = n13) → ((((n8 = n14) → ((n9 = n15) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = n13) → ((((n7 = n12) → ((((n8 = n15) → ((n9 = n14) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((n4 + n5) + n10) = (n8 + n9)) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n6 + n7) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((n2 + n3) = (n6 + n7)) → (((n4 + n5) = (n8 + n9)) → False)) → False)))))))))))))))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n14 * n15) = 0) → (((((((n15 = 0) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n14) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n6) + (n26 * n7)) + ((n0 * ((n27 * n8) + (n28 * n9))) + (n1 * ((n28 * n8) + (n27 * n9))))) + n30) = ((((n26 * n6) + (n25 * n7)) + ((n1 * ((n27 * n8) + (n28 * n9))) + (n0 * ((n28 * n8) + (n27 * n9))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n8) + (n26 * n9)) + ((n27 * n6) + (n28 * n7))) + n32) = ((((n26 * n8) + (n25 * n9)) + ((n28 * n6) + (n27 * n7))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n14 = 0) → (((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n15) → False)) → False) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n15) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, ((((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → ((((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) → (((((n33 * n34) = 0) → ((((((((n29 * n6) + (n30 * n7)) + ((n0 * ((n31 * n8) + (n32 * n9))) + (n1 * ((n32 * n8) + (n31 * n9))))) + n34) = ((((n30 * n6) + (n29 * n7)) + ((n1 * ((n31 * n8) + (n32 * n9))) + (n0 * ((n32 * n8) + (n31 * n9))))) + n33)) → (((((n35 * n36) = 0) → ((((((n29 * n8) + (n30 * n9)) + ((n31 * n6) + (n32 * n7))) + n36) = ((((n30 * n8) + (n29 * n9)) + ((n32 * n6) + (n31 * n7))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 = n20) → ((((n17 = n21) → ((((n18 = n23) → ((n19 = n22) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n10 = n16) → ((((n11 = n17) → ((((n12 = n18) → ((n13 = n19) → False)) → False) → False)) → False) → False)) → False) → False) → (((n10 = n17) → ((((n11 = n16) → ((((n12 = n19) → ((n13 = n18) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → (((n2 = n6) → ((((n3 = n7) → ((((n4 = n8) → ((n5 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n11) = 0) ∧ ((((n11 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n10)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n10 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n11)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n11) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n11)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n12 = n16) ∧ ((n13 = n17) ∧ ((n14 = n19) ∧ (n15 = n18)))))))))))) ∧ ((((n6 = n12) ∧ ((n7 = n13) ∧ ((n8 = n14) ∧ (n9 = n15)))) → False) → ((n6 = n13) ∧ ((n7 = n12) ∧ ((n8 = n15) ∧ (n9 = n14)))))))))))))))))))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7)))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((n4 + n5) + n10) = (n8 + n9))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n6 + n7) + n14) = (n10 + n11))))))))))))) → (((n2 + n3) = (n6 + n7)) ∧ ((n4 + n5) = (n8 + n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n0 * ((n31 * n4) + (n32 * n5))) + (n1 * ((n32 * n4) + (n31 * n5))))) + n34) = ((((n30 * n2) + (n29 * n3)) + ((n1 * ((n31 * n4) + (n32 * n5))) + (n0 * ((n32 * n4) + (n31 * n5))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n4) + (n30 * n5)) + ((n31 * n2) + (n32 * n3))) + n36) = ((((n30 * n4) + (n29 * n5)) + ((n32 * n2) + (n31 * n3))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n14 * n15) = 0) ∧ ((((n15 = 0) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n14)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n6) + (n26 * n7)) + ((n0 * ((n27 * n8) + (n28 * n9))) + (n1 * ((n28 * n8) + (n27 * n9))))) + n30) = ((((n26 * n6) + (n25 * n7)) + ((n1 * ((n27 * n8) + (n28 * n9))) + (n0 * ((n28 * n8) + (n27 * n9))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n8) + (n26 * n9)) + ((n27 * n6) + (n28 * n7))) + n32) = ((((n26 * n8) + (n25 * n9)) + ((n28 * n6) + (n27 * n7))) + n31)))))))))))))))))))))))))) ∧ ((n14 = 0) → ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n15)) → (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n26 : Nat, (((Nat.succ ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20)))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n15)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, ((n27 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ ((n28 = ((((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35)) * ((((n33 + n34) * (n33 + n34)) + n33) + (((n35 + n36) * (n35 + n36)) + n35))) + (((n33 + n34) * (n33 + n34)) + n33))) ∧ (((n33 * n34) = 0) ∧ ((((((n29 * n6) + (n30 * n7)) + ((n0 * ((n31 * n8) + (n32 * n9))) + (n1 * ((n32 * n8) + (n31 * n9))))) + n34) = ((((n30 * n6) + (n29 * n7)) + ((n1 * ((n31 * n8) + (n32 * n9))) + (n0 * ((n32 * n8) + (n31 * n9))))) + n33)) ∧ (((n35 * n36) = 0) ∧ (((((n29 * n8) + (n30 * n9)) + ((n31 * n6) + (n32 * n7))) + n36) = ((((n30 * n8) + (n29 * n9)) + ((n32 * n6) + (n31 * n7))) + n35))))))))))))))))))))))))) → ((n16 = n20) ∧ ((n17 = n21) ∧ ((n18 = n23) ∧ (n19 = n22)))))))))))) ∧ ((((n10 = n16) ∧ ((n11 = n17) ∧ ((n12 = n18) ∧ (n13 = n19)))) → False) → ((n10 = n17) ∧ ((n11 = n16) ∧ ((n12 = n19) ∧ (n13 = n18)))))))))))))))))))))) → ((n2 = n6) ∧ ((n3 = n7) ∧ ((n4 = n8) ∧ (n5 = n9))))))))))))))))))))))))) :=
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
