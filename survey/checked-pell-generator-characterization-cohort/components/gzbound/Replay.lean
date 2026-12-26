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
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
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
+ 32 37
= 50 10
imp 51 40
all 52
imp 53 40
+ 32 3
* 55 55
+ 56 32
+ 3 3
* 58 58
+ 59 3
+ 57 60
* 61 61
+ 62 57
s 63
+ 64 37
v n1
* 32 66
s 67
= 65 68
imp 69 40
all 70
imp 71 40
v n2
* 37 68
+ 74 63
= 73 75
imp 76 40
all 77
imp 78 40
imp 79 40
imp 72 80
imp 81 40
+ 9 10
* 83 83
+ 84 9
v n4
v n3
+ 86 87
* 88 88
+ 89 86
+ 85 90
* 91 91
+ 92 85
s 93
+ 94 37
s 6
* 96 66
s 97
= 95 98
imp 99 40
all 100
imp 101 40
* 37 98
+ 103 93
= 73 104
imp 105 40
all 106
imp 107 40
imp 108 40
imp 102 109
imp 110 40
s 87
+ 112 37
= 113 0
imp 114 40
all 115
imp 116 40
s 73
+ 118 37
* 112 86
s 120
= 119 121
imp 122 40
all 123
imp 124 40
* 37 121
+ 126 73
= 10 127
imp 128 40
all 129
imp 130 40
imp 131 40
imp 125 132
imp 133 40
s 66
+ 135 37
s 112
* 137 86
s 138
= 136 139
imp 140 40
all 141
imp 142 40
* 37 139
+ 144 66
= 10 145
imp 146 40
all 147
imp 148 40
imp 149 40
imp 143 150
imp 151 40
+ 6 9
* 153 153
+ 154 6
+ 10 86
* 156 156
+ 157 10
+ 155 158
* 159 159
+ 160 155
= 1 161
+ 87 73
* 163 163
+ 164 87
+ 66 37
* 166 166
+ 167 66
+ 165 168
* 169 169
+ 170 165
= 5 171
* 87 73
= 173 3
v n21
* 6 175
v n20
* 9 177
+ 176 178
v n23
v n19
* 10 181
v n18
* 86 183
+ 182 184
* 180 185
v n22
* 86 181
* 10 183
+ 188 189
* 187 190
+ 186 191
+ 179 192
+ 193 73
* 9 175
* 6 177
+ 195 196
* 187 185
* 180 190
+ 198 199
+ 197 200
+ 201 87
= 194 202
* 66 37
= 204 3
* 6 181
* 9 183
+ 206 207
* 10 175
* 86 177
+ 209 210
+ 208 211
+ 212 37
* 9 181
* 6 183
+ 214 215
* 86 175
* 10 177
+ 217 218
+ 216 219
+ 220 66
= 213 221
imp 222 40
imp 205 223
imp 224 40
imp 225 40
imp 203 226
imp 227 40
imp 228 40
imp 174 229
imp 230 40
imp 231 40
imp 172 232
imp 233 40
imp 234 40
imp 162 235
imp 236 40
imp 237 40
all 238
imp 239 40
imp 240 40
all 241
imp 242 40
imp 243 40
all 244
imp 245 40
imp 246 40
all 247
imp 248 40
imp 249 40
all 250
imp 251 40
imp 252 40
all 253
imp 254 40
imp 255 40
all 256
imp 257 40
imp 258 40
all 259
imp 260 40
imp 152 261
imp 134 262
imp 117 263
all 264
all 265
all 266
imp 267 40
imp 111 268
imp 269 40
imp 270 40
imp 82 271
imp 272 40
imp 273 40
all 274
imp 275 40
imp 276 40
all 277
imp 278 40
+ 1 5
+ 280 37
= 281 88
imp 282 40
all 283
imp 284 40
imp 279 285
imp 54 286
imp 49 287
imp 43 288
imp 34 289
imp 12 290
imp 8 291
imp 4 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303
= 95 68
imp 305 40
all 306
imp 307 40
+ 74 93
= 73 309
imp 310 40
all 311
imp 312 40
imp 313 40
imp 308 314
imp 315 40
= 113 3
imp 317 40
all 318
imp 319 40
+ 196 214
v n17
* 86 322
+ 189 323
* 187 324
* 10 322
+ 184 326
* 175 327
+ 325 328
+ 321 329
+ 330 73
+ 178 206
* 175 324
* 187 327
+ 333 334
+ 332 335
+ 336 87
= 331 337
* 9 322
+ 215 339
+ 218 188
+ 340 341
+ 342 37
* 6 322
+ 207 344
+ 210 182
+ 345 346
+ 347 66
= 343 348
imp 349 40
imp 205 350
imp 351 40
imp 352 40
imp 338 353
imp 354 40
imp 355 40
imp 174 356
imp 357 40
imp 358 40
imp 172 359
imp 360 40
imp 361 40
imp 162 362
imp 363 40
imp 364 40
all 365
imp 366 40
imp 367 40
all 368
imp 369 40
imp 370 40
all 371
imp 372 40
imp 373 40
all 374
imp 375 40
imp 376 40
all 377
imp 378 40
imp 379 40
all 380
imp 381 40
imp 382 40
all 383
imp 384 40
imp 385 40
all 386
imp 387 40
imp 152 388
imp 134 389
imp 320 390
all 391
all 392
all 393
imp 394 40
imp 316 395
imp 396 40
imp 397 40
imp 82 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
= 32 87
= 3 73
= 3 66
= 3 37
imp 410 40
imp 409 411
imp 412 40
imp 413 40
imp 408 414
imp 415 40
imp 416 40
imp 407 417
imp 418 40
imp 406 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
s 96
* 431 66
s 432
= 95 433
imp 434 40
all 435
imp 436 40
* 37 433
+ 438 93
= 73 439
imp 440 40
all 441
imp 442 40
imp 443 40
imp 437 444
imp 445 40
s 0
= 113 447
imp 448 40
all 449
imp 450 40
imp 451 263
all 452
all 453
all 454
imp 455 40
imp 446 456
imp 457 40
imp 458 40
imp 82 459
imp 460 40
imp 461 40
all 462
imp 463 40
imp 464 40
all 465
imp 466 40
v n11
s 468
* 469 66
s 470
= 95 471
imp 472 40
all 473
imp 474 40
* 37 471
+ 476 93
= 73 477
imp 478 40
all 479
imp 480 40
imp 481 40
imp 475 482
imp 483 40
v n14
= 113 485
imp 486 40
all 487
imp 488 40
v n25
* 6 490
v n24
* 9 492
+ 491 493
v n27
* 10 180
* 86 187
+ 496 497
* 495 498
v n26
* 86 180
* 10 187
+ 501 502
* 500 503
+ 499 504
+ 494 505
+ 506 73
* 9 490
* 6 492
+ 508 509
* 500 498
* 495 503
+ 511 512
+ 510 513
+ 514 87
= 507 515
* 6 180
* 9 187
+ 517 518
* 10 490
* 86 492
+ 520 521
+ 519 522
+ 523 37
* 9 180
* 6 187
+ 525 526
* 86 490
* 10 492
+ 528 529
+ 527 530
+ 531 66
= 524 532
imp 533 40
imp 205 534
imp 535 40
imp 536 40
imp 516 537
imp 538 40
imp 539 40
imp 174 540
imp 541 40
imp 542 40
imp 172 543
imp 544 40
imp 545 40
imp 162 546
imp 547 40
imp 548 40
all 549
imp 550 40
imp 551 40
all 552
imp 553 40
imp 554 40
all 555
imp 556 40
imp 557 40
all 558
imp 559 40
imp 560 40
all 561
imp 562 40
imp 563 40
all 564
imp 565 40
imp 566 40
all 567
imp 568 40
imp 569 40
all 570
imp 571 40
imp 152 572
imp 134 573
imp 489 574
all 575
all 576
all 577
imp 578 40
imp 484 579
imp 580 40
imp 581 40
imp 82 582
imp 583 40
imp 584 40
all 585
imp 586 40
imp 587 40
all 588
imp 589 40
* 6 9
= 591 3
v n12
* 87 593
* 73 468
+ 594 595
* 66 0
* 37 1
+ 597 598
* 485 599
v n13
* 37 0
* 66 1
+ 602 603
* 601 604
+ 600 605
+ 596 606
+ 607 9
* 73 593
* 87 468
+ 609 610
* 601 599
* 485 604
+ 612 613
+ 611 614
+ 615 6
= 608 616
* 10 86
= 618 3
* 87 0
* 73 1
+ 620 621
* 66 593
* 37 468
+ 623 624
+ 622 625
+ 626 86
* 73 0
* 87 1
+ 628 629
* 37 593
* 66 468
+ 631 632
+ 630 633
+ 634 10
= 627 635
imp 636 40
imp 619 637
imp 638 40
imp 639 40
imp 617 640
imp 641 40
imp 642 40
imp 592 643
imp 644 40
imp 645 40
imp 590 646
imp 647 40
imp 648 40
all 649
imp 650 40
imp 651 40
all 652
imp 653 40
imp 654 40
all 655
imp 656 40
imp 657 40
all 658
imp 659 40
imp 467 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
+ 0 1
* 673 673
+ 674 0
+ 5 6
* 676 676
+ 677 5
+ 675 678
* 679 679
+ 680 675
s 681
+ 682 37
= 683 471
imp 684 40
all 685
imp 686 40
+ 476 681
= 73 688
imp 689 40
all 690
imp 691 40
imp 692 40
imp 687 693
imp 694 40
imp 695 579
imp 696 40
imp 697 40
imp 82 698
imp 699 40
imp 700 40
all 701
imp 702 40
imp 703 40
all 704
imp 705 40
* 6 593
* 9 468
+ 707 708
* 10 0
* 86 1
+ 710 711
* 485 712
* 86 0
* 10 1
+ 714 715
* 601 716
+ 713 717
+ 709 718
+ 719 73
* 9 593
* 6 468
+ 721 722
* 601 712
* 485 716
+ 724 725
+ 723 726
+ 727 87
= 720 728
* 6 0
* 9 1
+ 730 731
* 10 593
* 86 468
+ 733 734
+ 732 735
+ 736 37
* 9 0
* 6 1
+ 738 739
* 86 593
* 10 468
+ 741 742
+ 740 743
+ 744 66
= 737 745
imp 746 40
imp 205 747
imp 748 40
imp 749 40
imp 729 750
imp 751 40
imp 752 40
imp 174 753
imp 754 40
s 469
* 756 66
s 757
= 95 758
imp 759 40
all 760
imp 761 40
* 37 758
+ 763 93
= 73 764
imp 765 40
all 766
imp 767 40
imp 768 40
imp 762 769
imp 770 40
s 485
= 113 772
imp 773 40
all 774
imp 775 40
imp 776 574
all 777
all 778
all 779
imp 780 40
imp 771 781
imp 782 40
imp 783 40
imp 82 784
imp 785 40
imp 786 40
all 787
imp 788 40
imp 789 40
all 790
imp 791 40
imp 755 792
imp 706 793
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
all 805
all 806
all 807
all 808
imp 279 40
all 810
imp 811 40
imp 812 40
all 813
imp 814 40
imp 815 40
all 816
imp 817 40
imp 818 40
all 819
imp 820 40
all 821
all 822
all 823
all 824
all 825
all 826
all 827
= 6 87
= 9 73
= 10 66
= 86 37
imp 832 40
imp 831 833
imp 834 40
imp 835 40
imp 830 836
imp 837 40
imp 838 40
imp 829 839
imp 840 40
imp 590 841
imp 706 842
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
all 856
all 857
imp 792 755
imp 706 859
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
all 873
all 874
imp 875 40
imp 858 876
imp 877 40
imp 878 40
imp 828 879
imp 880 40
imp 881 40
imp 809 882
imp 883 40
imp 884 40
imp 672 885
imp 886 40
imp 887 40
imp 430 888
imp 889 40
* 468 0
= 891 3
* 1 5
= 893 3
* 1 1
+ 895 13
+ 14 16
* 0 897
* 9 6
+ 899 591
* 468 900
+ 898 901
+ 896 902
+ 903 3
* 5 1
+ 905 893
* 468 897
* 0 900
+ 907 908
+ 906 909
+ 910 32
= 904 911
+ 32 1
s 913
+ 914 37
= 915 0
imp 916 40
all 917
imp 918 40
+ 96 37
= 920 5
imp 921 40
all 922
imp 923 40
= 86 3
s 5
* 926 66
s 927
= 95 928
imp 929 40
all 930
imp 931 40
* 37 928
+ 933 93
= 73 934
imp 935 40
all 936
imp 937 40
imp 938 40
imp 932 939
imp 940 40
= 113 468
imp 942 40
all 943
imp 944 40
+ 526 195
* 492 341
* 180 346
+ 947 948
+ 946 949
+ 950 73
+ 518 176
* 180 341
* 492 346
+ 953 954
+ 952 955
+ 956 87
= 951 957
+ 502 217
+ 321 959
+ 960 37
+ 497 209
+ 332 962
+ 963 66
= 961 964
imp 965 40
imp 205 966
imp 967 40
imp 968 40
imp 958 969
imp 970 40
imp 971 40
imp 174 972
imp 973 40
imp 974 40
imp 172 975
imp 976 40
imp 977 40
imp 162 978
imp 979 40
imp 980 40
all 981
imp 982 40
imp 983 40
all 984
imp 985 40
imp 986 40
all 987
imp 988 40
imp 989 40
all 990
imp 991 40
imp 992 40
all 993
imp 994 40
imp 995 40
all 996
imp 997 40
imp 998 40
all 999
imp 1000 40
imp 1001 40
all 1002
imp 1003 40
imp 152 1004
imp 134 1005
imp 945 1006
all 1007
all 1008
all 1009
imp 1010 40
imp 941 1011
imp 1012 40
imp 1013 40
imp 82 1014
imp 1015 40
imp 1016 40
all 1017
imp 1018 40
imp 1019 40
all 1020
imp 1021 40
imp 925 1022
= 10 3
* 6 500
+ 1025 508
v n28
+ 529 501
* 1027 1028
+ 521 496
* 495 1030
+ 1029 1031
+ 1026 1032
+ 1033 73
* 9 500
+ 1035 491
* 495 1028
* 1027 1030
+ 1037 1038
+ 1036 1039
+ 1040 87
= 1034 1041
+ 509 525
* 10 500
+ 1044 528
+ 1043 1045
+ 1046 37
+ 493 517
* 86 500
+ 1049 520
+ 1048 1050
+ 1051 66
= 1047 1052
imp 1053 40
imp 205 1054
imp 1055 40
imp 1056 40
imp 1042 1057
imp 1058 40
imp 1059 40
imp 174 1060
imp 1061 40
imp 1062 40
imp 172 1063
imp 1064 40
imp 1065 40
imp 162 1066
imp 1067 40
imp 1068 40
all 1069
imp 1070 40
imp 1071 40
all 1072
imp 1073 40
imp 1074 40
all 1075
imp 1076 40
imp 1077 40
all 1078
imp 1079 40
imp 1080 40
all 1081
imp 1082 40
imp 1083 40
all 1084
imp 1085 40
imp 1086 40
all 1087
imp 1088 40
imp 1089 40
all 1090
imp 1091 40
imp 152 1092
imp 134 1093
imp 489 1094
all 1095
all 1096
all 1097
imp 1098 40
imp 484 1099
imp 1100 40
imp 1101 40
imp 82 1102
imp 1103 40
imp 1104 40
all 1105
imp 1106 40
imp 1107 40
all 1108
imp 1109 40
= 10 37
= 86 66
imp 1112 40
imp 1111 1113
imp 1114 40
imp 1115 40
imp 830 1116
imp 1117 40
imp 1118 40
imp 829 1119
imp 1120 40
imp 1110 1121
all 1122
all 1123
all 1124
all 1125
imp 54 1126
imp 1024 1127
imp 1128 40
imp 1023 1129
imp 1130 40
+ 32 87
s 1132
+ 1133 37
= 1134 86
imp 1135 40
all 1136
imp 1137 40
+ 673 37
= 1139 88
imp 1140 40
all 1141
imp 1142 40
imp 1138 1143
imp 1131 1144
imp 619 1145
imp 924 1146
imp 919 1147
imp 912 1148
imp 592 1149
imp 894 1150
imp 892 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
imp 890 1164
imp 304 1165"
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
= 1 0
imp 123 80
s 1
= 5 125
imp 126 80
all 127
imp 128 80
imp 124 129
all 130
imp 89 80
= 8 17
imp 133 80
all 134
imp 135 80
imp 132 136
all 137
all 138
imp 85 80
= 109 5
imp 141 80
all 142
imp 143 80
imp 140 144
imp 89 145
all 146
all 147
= 8 0
imp 149 123
all 150
all 151
* 17 125
* 5 125
= 153 154
imp 155 37
imp 98 156
all 157
all 158
all 159
all 156
all 161
all 162
= 56 0
= 5 0
imp 124 165
imp 164 166
all 167
all 168
+ 51 0
* 170 170
+ 171 51
+ 0 0
* 173 173
+ 174 0
+ 172 175
* 176 176
+ 177 172
s 178
+ 179 1
* 51 5
s 181
= 180 182
imp 183 80
all 184
imp 185 80
* 1 182
+ 187 178
= 17 188
imp 189 80
all 190
imp 191 80
imp 192 80
imp 186 193
imp 194 80
v n6
v n5
+ 196 197
* 198 198
+ 199 196
v n4
+ 201 93
* 202 202
+ 203 201
+ 200 204
* 205 205
+ 206 200
s 207
+ 208 1
= 209 182
imp 210 80
all 211
imp 212 80
+ 187 207
= 17 214
imp 215 80
all 216
imp 217 80
imp 218 80
imp 213 219
imp 220 80
s 93
+ 222 1
= 223 0
imp 224 80
all 225
imp 226 80
* 222 201
s 228
= 109 229
imp 230 80
all 231
imp 232 80
* 1 229
+ 234 17
= 197 235
imp 236 80
all 237
imp 238 80
imp 239 80
imp 233 240
imp 241 80
s 222
* 243 201
s 244
= 7 245
imp 246 80
all 247
imp 248 80
* 1 245
+ 250 5
= 197 251
imp 252 80
all 253
imp 254 80
imp 255 80
imp 249 256
imp 257 80
v n9
v n7
+ 260 196
* 261 261
+ 262 260
+ 197 201
* 264 264
+ 265 197
+ 263 266
* 267 267
+ 268 263
= 259 269
v n8
+ 93 17
* 272 272
+ 273 93
* 8 8
+ 275 5
+ 274 276
* 277 277
+ 278 274
= 271 279
* 93 17
= 281 0
v n20
* 260 283
v n19
* 196 285
+ 284 286
v n22
v n18
* 197 289
v n17
* 201 291
+ 290 292
* 288 293
v n21
* 201 289
* 197 291
+ 296 297
* 295 298
+ 294 299
+ 287 300
+ 301 17
* 196 283
* 260 285
+ 303 304
* 295 293
* 288 298
+ 306 307
+ 305 308
+ 309 93
= 302 310
* 260 289
* 196 291
+ 312 313
* 197 283
* 201 285
+ 315 316
+ 314 317
+ 318 1
* 196 289
* 260 291
+ 320 321
* 201 283
* 197 285
+ 323 324
+ 322 325
+ 326 5
= 319 327
imp 328 80
imp 164 329
imp 330 80
imp 331 80
imp 311 332
imp 333 80
imp 334 80
imp 282 335
imp 336 80
imp 337 80
imp 280 338
imp 339 80
imp 340 80
imp 270 341
imp 342 80
imp 343 80
all 344
imp 345 80
imp 346 80
all 347
imp 348 80
imp 349 80
all 350
imp 351 80
imp 352 80
all 353
imp 354 80
imp 355 80
all 356
imp 357 80
imp 358 80
all 359
imp 360 80
imp 361 80
all 362
imp 363 80
imp 364 80
all 365
imp 366 80
imp 258 367
imp 242 368
imp 227 369
all 370
all 371
all 372
imp 373 80
imp 221 374
imp 375 80
imp 376 80
imp 195 377
imp 378 80
imp 379 80
all 380
imp 381 80
imp 382 80
all 383
imp 384 80
= 51 93
= 0 17
= 0 5
= 0 1
imp 389 80
imp 388 390
imp 391 80
imp 392 80
imp 387 393
imp 394 80
imp 395 80
imp 386 396
imp 397 80
imp 385 398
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
s 260
s 410
* 411 5
s 412
= 209 413
imp 414 80
all 415
imp 416 80
* 1 413
+ 418 207
= 17 419
imp 420 80
all 421
imp 422 80
imp 423 80
imp 417 424
imp 425 80
v n10
s 427
= 223 428
imp 429 80
all 430
imp 431 80
* 260 295
+ 433 303
v n23
+ 324 296
* 435 436
+ 316 290
* 288 438
+ 437 439
+ 434 440
+ 441 17
* 196 295
+ 443 284
* 288 436
* 435 438
+ 445 446
+ 444 447
+ 448 93
= 442 449
+ 304 320
* 197 295
+ 452 323
+ 451 453
+ 454 1
+ 286 312
* 201 295
+ 457 315
+ 456 458
+ 459 5
= 455 460
imp 461 80
imp 164 462
imp 463 80
imp 464 80
imp 450 465
imp 466 80
imp 467 80
imp 282 468
imp 469 80
imp 470 80
imp 280 471
imp 472 80
imp 473 80
imp 270 474
imp 475 80
imp 476 80
all 477
imp 478 80
imp 479 80
all 480
imp 481 80
imp 482 80
all 483
imp 484 80
imp 485 80
all 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 491 80
all 492
imp 493 80
imp 494 80
all 495
imp 496 80
imp 497 80
all 498
imp 499 80
imp 258 500
imp 242 501
imp 432 502
all 503
all 504
all 505
imp 506 80
imp 426 507
imp 508 80
imp 509 80
imp 195 510
imp 511 80
imp 512 80
all 513
imp 514 80
imp 515 80
all 516
imp 517 80
v n11
s 519
* 520 5
s 521
= 209 522
imp 523 80
all 524
imp 525 80
* 1 522
+ 527 207
= 17 528
imp 529 80
all 530
imp 531 80
imp 532 80
imp 526 533
imp 534 80
v n14
= 223 536
imp 537 80
all 538
imp 539 80
v n25
* 260 541
v n24
* 196 543
+ 542 544
v n27
* 197 435
* 201 288
+ 547 548
* 546 549
v n26
* 201 435
* 197 288
+ 552 553
* 551 554
+ 550 555
+ 545 556
+ 557 17
* 196 541
* 260 543
+ 559 560
* 551 549
* 546 554
+ 562 563
+ 561 564
+ 565 93
= 558 566
* 260 435
* 196 288
+ 568 569
* 197 541
* 201 543
+ 571 572
+ 570 573
+ 574 1
* 196 435
* 260 288
+ 576 577
* 201 541
* 197 543
+ 579 580
+ 578 581
+ 582 5
= 575 583
imp 584 80
imp 164 585
imp 586 80
imp 587 80
imp 567 588
imp 589 80
imp 590 80
imp 282 591
imp 592 80
imp 593 80
imp 280 594
imp 595 80
imp 596 80
imp 270 597
imp 598 80
imp 599 80
all 600
imp 601 80
imp 602 80
all 603
imp 604 80
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
imp 611 80
all 612
imp 613 80
imp 614 80
all 615
imp 616 80
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 258 623
imp 242 624
imp 540 625
all 626
all 627
all 628
imp 629 80
imp 535 630
imp 631 80
imp 632 80
imp 195 633
imp 634 80
imp 635 80
all 636
imp 637 80
imp 638 80
all 639
imp 640 80
* 260 196
= 642 0
v n12
* 93 644
* 17 519
+ 645 646
* 5 427
* 1 259
+ 648 649
* 536 650
v n13
* 1 427
* 5 259
+ 653 654
* 652 655
+ 651 656
+ 647 657
+ 658 196
* 17 644
* 93 519
+ 660 661
* 652 650
* 536 655
+ 663 664
+ 662 665
+ 666 260
= 659 667
* 197 201
= 669 0
* 93 427
* 17 259
+ 671 672
* 5 644
* 1 519
+ 674 675
+ 673 676
+ 677 201
* 17 427
* 93 259
+ 679 680
* 1 644
* 5 519
+ 682 683
+ 681 684
+ 685 197
= 678 686
imp 687 80
imp 670 688
imp 689 80
imp 690 80
imp 668 691
imp 692 80
imp 693 80
imp 643 694
imp 695 80
imp 696 80
imp 641 697
imp 698 80
imp 699 80
all 700
imp 701 80
imp 702 80
all 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 518 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
+ 427 259
* 724 724
+ 725 427
+ 271 260
* 727 727
+ 728 271
+ 726 729
* 730 730
+ 731 726
s 732
+ 733 1
= 734 522
imp 735 80
all 736
imp 737 80
+ 527 732
= 17 739
imp 740 80
all 741
imp 742 80
imp 743 80
imp 738 744
imp 745 80
imp 746 630
imp 747 80
imp 748 80
imp 195 749
imp 750 80
imp 751 80
all 752
imp 753 80
imp 754 80
all 755
imp 756 80
* 260 644
* 196 519
+ 758 759
* 197 427
* 201 259
+ 761 762
* 536 763
* 201 427
* 197 259
+ 765 766
* 652 767
+ 764 768
+ 760 769
+ 770 17
* 196 644
* 260 519
+ 772 773
* 652 763
* 536 767
+ 775 776
+ 774 777
+ 778 93
= 771 779
* 260 427
* 196 259
+ 781 782
* 197 644
* 201 519
+ 784 785
+ 783 786
+ 787 1
* 196 427
* 260 259
+ 789 790
* 201 644
* 197 519
+ 792 793
+ 791 794
+ 795 5
= 788 796
imp 797 80
imp 164 798
imp 799 80
imp 800 80
imp 780 801
imp 802 80
imp 803 80
imp 282 804
imp 805 80
s 520
* 807 5
s 808
= 209 809
imp 810 80
all 811
imp 812 80
* 1 809
+ 814 207
= 17 815
imp 816 80
all 817
imp 818 80
imp 819 80
imp 813 820
imp 821 80
s 536
= 223 823
imp 824 80
all 825
imp 826 80
imp 827 625
all 828
all 829
all 830
imp 831 80
imp 822 832
imp 833 80
imp 834 80
imp 195 835
imp 836 80
imp 837 80
all 838
imp 839 80
imp 840 80
all 841
imp 842 80
imp 806 843
imp 757 844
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
all 856
all 857
all 858
all 859
* 410 5
s 861
= 209 862
imp 863 80
all 864
imp 865 80
* 1 862
+ 867 207
= 17 868
imp 869 80
all 870
imp 871 80
imp 872 80
imp 866 873
imp 874 80
= 223 427
imp 876 80
all 877
imp 878 80
imp 879 502
all 880
all 881
all 882
imp 883 80
imp 875 884
imp 885 80
imp 886 80
imp 195 887
imp 888 80
imp 889 80
all 890
imp 891 80
imp 892 80
all 893
imp 894 80
imp 895 80
all 896
imp 897 80
imp 898 80
all 899
imp 900 80
imp 901 80
all 902
imp 903 80
imp 904 80
all 905
imp 906 80
all 907
all 908
all 909
all 910
all 911
all 912
all 913
= 260 93
= 196 17
= 197 5
= 201 1
imp 918 80
imp 917 919
imp 920 80
imp 921 80
imp 916 922
imp 923 80
imp 924 80
imp 915 925
imp 926 80
imp 641 927
imp 757 928
all 929
all 930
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
all 941
all 942
all 943
imp 843 806
imp 757 945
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
all 956
all 957
all 958
all 959
all 960
imp 961 80
imp 944 962
imp 963 80
imp 964 80
imp 914 965
imp 966 80
imp 967 80
imp 860 968
imp 969 80
imp 970 80
imp 723 971
imp 972 80
imp 973 80
imp 409 974
imp 975 80
imp 976 914
* 427 259
= 978 0
* 271 260
= 980 0
* 196 197
= 982 0
* 271 271
* 260 260
+ 984 985
* 196 196
* 197 197
+ 987 988
* 259 989
* 197 196
+ 991 982
* 427 992
+ 990 993
+ 986 994
+ 995 0
* 260 271
+ 997 980
* 427 989
* 259 992
+ 999 1000
+ 998 1001
+ 1002 51
= 996 1003
+ 51 271
s 1005
+ 1006 1
= 1007 259
imp 1008 80
all 1009
imp 1010 80
s 196
+ 1012 1
= 1013 260
imp 1014 80
all 1015
imp 1016 80
+ 51 1
= 1018 197
imp 1019 80
all 1020
imp 1021 80
+ 259 271
+ 1023 1
= 1024 202
imp 1025 80
all 1026
imp 1027 80
imp 895 1028
imp 1022 1029
imp 1017 1030
imp 1011 1031
imp 1004 1032
imp 983 1033
imp 981 1034
imp 979 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
imp 1047 1047
imp 976 409
= 201 0
imp 1050 80
+ 724 1
= 1052 202
imp 1053 80
all 1054
imp 1055 80
hyp
= 197 0
* 260 551
+ 1059 559
v n28
+ 580 552
* 1061 1062
+ 572 547
* 546 1064
+ 1063 1065
+ 1060 1066
+ 1067 17
* 196 551
+ 1069 542
* 546 1062
* 1061 1064
+ 1071 1072
+ 1070 1073
+ 1074 93
= 1068 1075
+ 560 576
* 197 551
+ 1078 579
+ 1077 1079
+ 1080 1
+ 544 568
* 201 551
+ 1083 571
+ 1082 1084
+ 1085 5
= 1081 1086
imp 1087 80
imp 164 1088
imp 1089 80
imp 1090 80
imp 1076 1091
imp 1092 80
imp 1093 80
imp 282 1094
imp 1095 80
imp 1096 80
imp 280 1097
imp 1098 80
imp 1099 80
imp 270 1100
imp 1101 80
imp 1102 80
all 1103
imp 1104 80
imp 1105 80
all 1106
imp 1107 80
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
all 1112
imp 1113 80
imp 1114 80
all 1115
imp 1116 80
imp 1117 80
all 1118
imp 1119 80
imp 1120 80
all 1121
imp 1122 80
imp 1123 80
all 1124
imp 1125 80
imp 258 1126
imp 242 1127
imp 540 1128
all 1129
all 1130
all 1131
imp 1132 80
imp 535 1133
imp 1134 80
imp 1135 80
imp 195 1136
imp 1137 80
imp 1138 80
all 1139
imp 1140 80
imp 1141 80
all 1142
imp 1143 80
imp 1144 80
all 1145
imp 1146 80
imp 1147 80
all 1148
imp 1149 80
imp 1150 80
all 1151
imp 1152 80
imp 1153 80
all 1154
* 260 546
+ 1156 1069
v n29
* 1158 573
* 1061 581
+ 1159 1160
+ 1157 1161
+ 1162 17
* 196 546
+ 1164 1059
* 1061 573
* 1158 581
+ 1166 1167
+ 1165 1168
+ 1169 93
= 1163 1170
* 197 546
+ 1172 1083
+ 545 1173
+ 1174 1
* 201 546
+ 1176 1078
+ 561 1177
+ 1178 5
= 1175 1179
imp 1180 80
imp 164 1181
imp 1182 80
imp 1183 80
imp 1171 1184
imp 1185 80
imp 1186 80
imp 282 1187
imp 1188 80
imp 1189 80
imp 280 1190
imp 1191 80
imp 1192 80
imp 270 1193
imp 1194 80
imp 1195 80
all 1196
imp 1197 80
imp 1198 80
all 1199
imp 1200 80
imp 1201 80
all 1202
imp 1203 80
imp 1204 80
all 1205
imp 1206 80
imp 1207 80
all 1208
imp 1209 80
imp 1210 80
all 1211
imp 1212 80
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
all 1217
imp 1218 80
imp 258 1219
imp 242 1220
imp 879 1221
all 1222
all 1223
all 1224
imp 1225 80
imp 875 1226
imp 1227 80
imp 1228 80
imp 195 1229
imp 1230 80
imp 1231 80
all 1232
imp 1233 80
imp 1234 80
all 1235
imp 1236 80
imp 1237 80
all 1238
imp 1239 80
imp 1240 80
all 1241
imp 1242 80
imp 1243 80
all 1244
imp 1245 80
imp 1246 80
all 1247
imp 1248 80
* 260 1061
+ 1250 1164
v n30
+ 1078 296
* 1252 1253
+ 1083 290
* 1158 1255
+ 1254 1256
+ 1251 1257
+ 1258 17
* 196 1061
+ 1260 1156
* 1158 1253
* 1252 1255
+ 1262 1263
+ 1261 1264
+ 1265 93
= 1259 1266
+ 1059 320
* 197 1061
+ 1269 1176
+ 1268 1270
+ 1271 1
+ 1069 312
* 201 1061
+ 1274 1172
+ 1273 1275
+ 1276 5
= 1272 1277
imp 1278 80
imp 164 1279
imp 1280 80
imp 1281 80
imp 1267 1282
imp 1283 80
imp 1284 80
imp 282 1285
imp 1286 80
imp 1287 80
imp 280 1288
imp 1289 80
imp 1290 80
imp 270 1291
imp 1292 80
imp 1293 80
all 1294
imp 1295 80
imp 1296 80
all 1297
imp 1298 80
imp 1299 80
all 1300
imp 1301 80
imp 1302 80
all 1303
imp 1304 80
imp 1305 80
all 1306
imp 1307 80
imp 1308 80
all 1309
imp 1310 80
imp 1311 80
all 1312
imp 1313 80
imp 1314 80
all 1315
imp 1316 80
imp 258 1317
imp 242 1318
imp 879 1319
all 1320
all 1321
all 1322
imp 1323 80
imp 875 1324
imp 1325 80
imp 1326 80
imp 195 1327
imp 1328 80
imp 1329 80
all 1330
imp 1331 80
imp 1332 80
all 1333
imp 1334 80
imp 1335 80
all 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
all 1345
imp 1346 80
all 1347
* 260 1158
+ 1349 1260
v n31
* 1351 436
* 1252 438
+ 1352 1353
+ 1350 1354
+ 1355 17
* 196 1158
+ 1357 1250
* 1252 436
* 1351 438
+ 1359 1360
+ 1358 1361
+ 1362 93
= 1356 1363
* 197 1158
+ 1365 1274
+ 451 1366
+ 1367 1
* 201 1158
+ 1369 1269
+ 456 1370
+ 1371 5
= 1368 1372
imp 1373 80
imp 164 1374
imp 1375 80
imp 1376 80
imp 1364 1377
imp 1378 80
imp 1379 80
imp 282 1380
imp 1381 80
imp 1382 80
imp 280 1383
imp 1384 80
imp 1385 80
imp 270 1386
imp 1387 80
imp 1388 80
all 1389
imp 1390 80
imp 1391 80
all 1392
imp 1393 80
imp 1394 80
all 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
imp 1400 80
all 1401
imp 1402 80
imp 1403 80
all 1404
imp 1405 80
imp 1406 80
all 1407
imp 1408 80
imp 1409 80
all 1410
imp 1411 80
imp 258 1412
imp 242 1413
imp 879 1414
all 1415
all 1416
all 1417
imp 1418 80
imp 875 1419
imp 1420 80
imp 1421 80
imp 195 1422
imp 1423 80
imp 1424 80
all 1425
imp 1426 80
imp 1427 80
all 1428
imp 1429 80
imp 1430 80
all 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
all 1440
imp 1441 80
all 1442
all 1443
* 260 1252
+ 1445 303
v n32
* 1447 436
+ 1448 1360
+ 1446 1449
+ 1450 17
* 196 1252
+ 1452 284
* 1447 438
+ 1352 1454
+ 1453 1455
+ 1456 93
= 1451 1457
* 197 1252
+ 1459 323
+ 451 1460
+ 1461 1
* 201 1252
+ 1463 315
+ 456 1464
+ 1465 5
= 1462 1466
imp 1467 80
imp 164 1468
imp 1469 80
imp 1470 80
imp 1458 1471
imp 1472 80
imp 1473 80
imp 282 1474
imp 1475 80
imp 1476 80
imp 280 1477
imp 1478 80
imp 1479 80
imp 270 1480
imp 1481 80
imp 1482 80
all 1483
imp 1484 80
imp 1485 80
all 1486
imp 1487 80
imp 1488 80
all 1489
imp 1490 80
imp 1491 80
all 1492
imp 1493 80
imp 1494 80
all 1495
imp 1496 80
imp 1497 80
all 1498
imp 1499 80
imp 1500 80
all 1501
imp 1502 80
imp 1503 80
all 1504
imp 1505 80
imp 258 1506
imp 242 1507
imp 879 1508
all 1509
all 1510
all 1511
imp 1512 80
imp 875 1513
imp 1514 80
imp 1515 80
imp 195 1516
imp 1517 80
imp 1518 80
all 1519
imp 1520 80
imp 1521 80
all 1522
imp 1523 80
imp 1524 80
all 1525
imp 1526 80
imp 1527 80
all 1528
imp 1529 80
imp 1530 80
all 1531
imp 1532 80
imp 1533 80
all 1534
imp 1535 80
all 1536
all 1537
all 1538
v n33
* 1540 436
+ 1541 1454
+ 434 1542
+ 1543 17
* 1540 438
+ 1448 1545
+ 444 1546
+ 1547 93
= 1544 1548
imp 1549 465
imp 1550 80
imp 1551 80
imp 282 1552
imp 1553 80
imp 1554 80
imp 280 1555
imp 1556 80
imp 1557 80
imp 270 1558
imp 1559 80
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
imp 1566 80
all 1567
imp 1568 80
imp 1569 80
all 1570
imp 1571 80
imp 1572 80
all 1573
imp 1574 80
imp 1575 80
all 1576
imp 1577 80
imp 1578 80
all 1579
imp 1580 80
imp 1581 80
all 1582
imp 1583 80
imp 258 1584
imp 242 1585
imp 879 1586
all 1587
all 1588
all 1589
imp 1590 80
imp 875 1591
imp 1592 80
imp 1593 80
imp 195 1594
imp 1595 80
imp 1596 80
all 1597
imp 1598 80
imp 1599 80
all 1600
imp 1601 80
imp 1602 80
all 1603
imp 1604 80
imp 1605 80
all 1606
imp 1607 80
imp 1608 80
all 1609
imp 1610 80
imp 1611 80
all 1612
imp 1613 80
all 1614
all 1615
all 1616
all 1617
v n34
* 1619 436
+ 1620 439
+ 434 1621
+ 1622 17
* 1619 438
+ 445 1624
+ 444 1625
+ 1626 93
= 1623 1627
imp 1628 465
imp 1629 80
imp 1630 80
imp 282 1631
imp 1632 80
imp 1633 80
imp 280 1634
imp 1635 80
imp 1636 80
imp 270 1637
imp 1638 80
imp 1639 80
all 1640
imp 1641 80
imp 1642 80
all 1643
imp 1644 80
imp 1645 80
all 1646
imp 1647 80
imp 1648 80
all 1649
imp 1650 80
imp 1651 80
all 1652
imp 1653 80
imp 1654 80
all 1655
imp 1656 80
imp 1657 80
all 1658
imp 1659 80
imp 1660 80
all 1661
imp 1662 80
imp 258 1663
imp 242 1664
imp 879 1665
all 1666
all 1667
all 1668
imp 1669 80
imp 875 1670
imp 1671 80
imp 1672 80
imp 195 1673
imp 1674 80
imp 1675 80
all 1676
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
imp 1681 80
all 1682
imp 1683 80
imp 1684 80
all 1685
imp 1686 80
imp 1687 80
all 1688
imp 1689 80
imp 1690 80
all 1691
imp 1692 80
all 1693
all 1694
all 1695
all 1696
all 1697
mp 976 1057 1057
spec 913 519 1699
spec 1698 427 1700
spec 1618 259 1701
spec 1539 271 1702
spec 1444 260 1703
spec 1348 196 1704
spec 1249 201 1705
+ 519 427
+ 1707 1
= 1708 264
imp 1709 80
all 1710
imp 1711 80
+ 644 519
+ 1713 1
= 1714 198
imp 1715 80
all 1716
imp 1717 80
+ 652 644
+ 1719 1
= 1720 261
imp 1721 80
all 1722
imp 1723 80
+ 536 652
+ 1725 1
= 1726 727
imp 1727 80
all 1728
imp 1729 80
= 197 1
= 201 5
imp 1732 80
imp 1731 1733
imp 1734 80
imp 1735 80
imp 916 1736
imp 1737 80
imp 1738 80
imp 915 1739
imp 1740 80
= 1726 1725
imp 1742 80
all 1743
imp 1744 80
v n15
+ 1746 536
+ 1747 1
= 1748 1747
imp 1749 80
all 1750
imp 1751 80
= 1748 5
imp 1753 80
all 1754
imp 1755 80
imp 1756 1756
imp 1752 1757
v n16
+ 1759 1746
+ 1760 1
= 1761 17
imp 1762 80
all 1763
imp 1764 80
= 1761 5
imp 1766 80
all 1767
imp 1768 80
imp 89 1769
imp 1765 1770
all 1771
spec 106 1719 1057
spec 1772 1719 1773
spec 1758 261 1774
= 1719 1719
= 1725 1
imp 1777 1756
spec 91 1719 1057
spec 1778 1719 1779
refl 1719
law 1781
mp 1776 1780 1782
mp 1745 1775 1783
+ 202 1
= 1785 727
imp 1786 80
all 1787
imp 1788 80
= 1726 202
imp 1790 80
all 1791
imp 1792 80
= 1748 264
imp 1794 80
all 1795
imp 1796 80
+ 264 1
= 1798 5
imp 1799 80
all 1800
imp 1801 80
imp 1802 1756
imp 1797 1803
spec 1772 272 1773
spec 1804 261 1805
= 1018 259
imp 1807 80
all 1808
imp 1809 80
+ 520 1
= 1811 644
imp 1812 80
all 1813
imp 1814 80
+ 51 652
s 1816
+ 1817 1
= 1818 536
imp 1819 80
all 1820
imp 1821 80
* 652 652
* 644 644
+ 1823 1824
* 519 519
* 427 427
+ 1826 1827
* 536 1828
* 427 519
* 519 427
+ 1830 1831
* 1746 1832
+ 1829 1833
+ 1825 1834
+ 1835 0
* 644 652
* 652 644
+ 1837 1838
* 1746 1828
* 536 1832
+ 1840 1841
+ 1839 1842
+ 1843 51
= 1836 1844
= 1831 0
= 1838 0
* 1746 536
= 1848 0
* 1759 1746
= 1850 0
* 536 652
= 1852 0
* 644 519
= 1854 0
* 536 536
+ 1856 1823
+ 1824 1826
* 1746 1858
* 519 644
+ 1860 1854
* 1759 1861
+ 1859 1862
+ 1857 1863
+ 1864 0
* 652 536
+ 1866 1852
* 1759 1858
* 1746 1861
+ 1868 1869
+ 1867 1870
+ 1871 51
= 1865 1872
+ 51 536
s 1874
+ 1875 1
= 1876 1746
imp 1877 80
all 1878
imp 1879 80
s 644
+ 1881 1
= 1882 652
imp 1883 80
all 1884
imp 1885 80
= 1018 427
imp 1887 80
all 1888
imp 1889 80
+ 197 93
* 1891 1891
+ 1892 197
+ 263 1893
* 1894 1894
+ 1895 263
s 1896
+ 1897 1
* 1881 5
s 1899
= 1898 1900
imp 1901 80
all 1902
imp 1903 80
* 1 1900
+ 1905 1896
= 17 1906
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
imp 1904 1911
imp 1912 80
= 223 1746
imp 1914 80
all 1915
imp 1916 80
imp 1917 1221
all 1918
all 1919
all 1920
imp 1921 80
imp 1913 1922
imp 1923 80
imp 1924 80
imp 195 1925
imp 1926 80
imp 1927 80
all 1928
imp 1929 80
imp 1930 80
all 1931
imp 1932 80
imp 1933 1797
imp 1890 1934
imp 1886 1935
imp 1880 1936
imp 1873 1937
imp 1855 1938
imp 1853 1939
imp 1851 1940
* 291 1759
= 1942 0
* 1746 1746
+ 1944 1856
* 1759 1825
* 291 1839
+ 1946 1947
+ 1945 1948
+ 1949 0
* 536 1746
+ 1951 1848
* 291 1825
* 1759 1839
+ 1953 1954
+ 1952 1955
+ 1956 51
= 1950 1957
+ 51 1746
s 1959
+ 1960 1
= 1961 1759
imp 1962 80
all 1963
imp 1964 80
s 652
+ 1966 1
= 1967 536
imp 1968 80
all 1969
imp 1970 80
= 1018 519
imp 1972 80
all 1973
imp 1974 80
+ 729 204
* 1976 1976
+ 1977 729
s 1978
+ 1979 1
* 1966 5
s 1981
= 1980 1982
imp 1983 80
all 1984
imp 1985 80
* 1 1982
+ 1987 1978
= 17 1988
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
imp 1986 1993
imp 1994 80
= 223 1759
imp 1996 80
all 1997
imp 1998 80
* 1252 1079
* 1158 1084
+ 2000 2001
+ 1251 2002
+ 2003 17
* 1158 1079
* 1252 1084
+ 2005 2006
+ 1261 2007
+ 2008 93
= 2004 2009
+ 1060 1270
+ 2011 1
+ 1070 1275
+ 2013 5
= 2012 2014
imp 2015 80
imp 164 2016
imp 2017 80
imp 2018 80
imp 2010 2019
imp 2020 80
imp 2021 80
imp 282 2022
imp 2023 80
imp 2024 80
imp 280 2025
imp 2026 80
imp 2027 80
imp 270 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
imp 2033 80
all 2034
imp 2035 80
imp 2036 80
all 2037
imp 2038 80
imp 2039 80
all 2040
imp 2041 80
imp 2042 80
all 2043
imp 2044 80
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
imp 2051 80
all 2052
imp 2053 80
imp 258 2054
imp 242 2055
imp 1999 2056
all 2057
all 2058
all 2059
imp 2060 80
imp 1995 2061
imp 2062 80
imp 2063 80
imp 195 2064
imp 2065 80
imp 2066 80
all 2067
imp 2068 80
imp 2069 80
all 2070
imp 2071 80
= 1761 198
imp 2073 80
all 2074
imp 2075 80
imp 2072 2076
imp 1975 2077
imp 1971 2078
imp 1965 2079
imp 1958 2080
imp 1847 2081
imp 1849 2082
imp 1943 2083
all 2084
* 289 291
= 2086 0
* 1759 1759
+ 2088 1944
* 291 1857
* 289 1867
+ 2090 2091
+ 2089 2092
+ 2093 0
* 1746 1759
+ 2095 1850
* 289 1857
* 291 1867
+ 2097 2098
+ 2096 2099
+ 2100 51
= 2094 2101
+ 51 1759
s 2103
+ 2104 1
= 2105 291
imp 2106 80
all 2107
imp 2108 80
+ 823 1
= 2110 1746
imp 2111 80
all 2112
imp 2113 80
= 1018 644
imp 2115 80
all 2116
imp 2117 80
+ 259 197
* 2119 2119
+ 2120 259
+ 2121 204
* 2122 2122
+ 2123 2121
s 2124
+ 2125 1
* 823 5
s 2127
= 2126 2128
imp 2129 80
all 2130
imp 2131 80
* 1 2128
+ 2133 2124
= 17 2134
imp 2135 80
all 2136
imp 2137 80
imp 2138 80
imp 2132 2139
imp 2140 80
= 223 291
imp 2142 80
all 2143
imp 2144 80
* 1351 1173
* 1252 1177
+ 2146 2147
+ 1350 2148
+ 2149 17
* 1252 1173
* 1351 1177
+ 2151 2152
+ 1358 2153
+ 2154 93
= 2150 2155
+ 1157 1366
+ 2157 1
+ 1165 1370
+ 2159 5
= 2158 2160
imp 2161 80
imp 164 2162
imp 2163 80
imp 2164 80
imp 2156 2165
imp 2166 80
imp 2167 80
imp 282 2168
imp 2169 80
imp 2170 80
imp 280 2171
imp 2172 80
imp 2173 80
imp 270 2174
imp 2175 80
imp 2176 80
all 2177
imp 2178 80
imp 2179 80
all 2180
imp 2181 80
imp 2182 80
all 2183
imp 2184 80
imp 2185 80
all 2186
imp 2187 80
imp 2188 80
all 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
imp 258 2200
imp 242 2201
imp 2145 2202
all 2203
all 2204
all 2205
imp 2206 80
imp 2141 2207
imp 2208 80
imp 2209 80
imp 195 2210
imp 2211 80
imp 2212 80
all 2213
imp 2214 80
imp 2215 80
all 2216
imp 2217 80
+ 291 1759
+ 2219 1
+ 260 93
= 2220 2221
imp 2222 80
all 2223
imp 2224 80
imp 2218 2225
imp 2118 2226
imp 2114 2227
imp 2109 2228
imp 2102 2229
imp 1853 2230
imp 1851 2231
imp 2087 2232
all 2233
all 2234
* 285 289
= 2236 0
* 291 291
+ 2238 2088
* 289 1945
* 285 1952
+ 2240 2241
+ 2239 2242
+ 2243 0
* 1759 291
+ 2245 1942
* 285 1945
* 289 1952
+ 2247 2248
+ 2246 2249
+ 2250 51
= 2244 2251
+ 51 291
s 2253
+ 2254 1
= 2255 289
imp 2256 80
all 2257
imp 2258 80
s 1746
+ 2260 1
= 2261 1759
imp 2262 80
all 2263
imp 2264 80
= 1018 652
imp 2266 80
all 2267
imp 2268 80
* 2260 5
s 2270
= 209 2271
imp 2272 80
all 2273
imp 2274 80
* 1 2271
+ 2276 207
= 17 2277
imp 2278 80
all 2279
imp 2280 80
imp 2281 80
imp 2275 2282
imp 2283 80
= 223 289
imp 2285 80
all 2286
imp 2287 80
+ 1445 1357
* 1447 1270
* 1351 1275
+ 2290 2291
+ 2289 2292
+ 2293 17
+ 1452 1349
* 1351 1270
* 1447 1275
+ 2296 2297
+ 2295 2298
+ 2299 93
= 2294 2300
+ 1459 1369
+ 1251 2302
+ 2303 1
+ 1463 1365
+ 1261 2305
+ 2306 5
= 2304 2307
imp 2308 80
imp 164 2309
imp 2310 80
imp 2311 80
imp 2301 2312
imp 2313 80
imp 2314 80
imp 282 2315
imp 2316 80
imp 2317 80
imp 280 2318
imp 2319 80
imp 2320 80
imp 270 2321
imp 2322 80
imp 2323 80
all 2324
imp 2325 80
imp 2326 80
all 2327
imp 2328 80
imp 2329 80
all 2330
imp 2331 80
imp 2332 80
all 2333
imp 2334 80
imp 2335 80
all 2336
imp 2337 80
imp 2338 80
all 2339
imp 2340 80
imp 2341 80
all 2342
imp 2343 80
imp 2344 80
all 2345
imp 2346 80
imp 258 2347
imp 242 2348
imp 2288 2349
all 2350
all 2351
all 2352
imp 2353 80
imp 2284 2354
imp 2355 80
imp 2356 80
imp 195 2357
imp 2358 80
imp 2359 80
all 2360
imp 2361 80
imp 2362 80
all 2363
imp 2364 80
+ 289 291
+ 2366 1
= 2367 202
imp 2368 80
all 2369
imp 2370 80
imp 2365 2371
imp 2269 2372
imp 2265 2373
imp 2259 2374
imp 2252 2375
imp 1849 2376
imp 1943 2377
imp 2237 2378
all 2379
all 2380
all 2381
* 283 285
= 2383 0
* 289 289
+ 2385 2238
* 285 2089
* 283 2096
+ 2387 2388
+ 2386 2389
+ 2390 0
* 291 289
+ 2392 2086
* 283 2089
* 285 2096
+ 2394 2395
+ 2393 2396
+ 2397 51
= 2391 2398
+ 51 289
s 2400
+ 2401 1
= 2402 285
imp 2403 80
all 2404
imp 2405 80
s 1759
+ 2407 1
= 2408 291
imp 2409 80
all 2410
imp 2411 80
* 260 1351
+ 2413 1452
* 1540 1366
* 1447 1370
+ 2415 2416
+ 2414 2417
+ 2418 17
* 196 1351
+ 2420 1445
* 1447 1366
* 1540 1370
+ 2422 2423
+ 2421 2424
+ 2425 93
= 2419 2426
* 197 1351
+ 2428 1463
+ 1350 2429
+ 2430 1
* 201 1351
+ 2432 1459
+ 1358 2433
+ 2434 5
= 2431 2435
imp 2436 80
imp 164 2437
imp 2438 80
imp 2439 80
imp 2427 2440
imp 2441 80
imp 2442 80
imp 282 2443
imp 2444 80
imp 2445 80
imp 280 2446
imp 2447 80
imp 2448 80
imp 270 2449
imp 2450 80
imp 2451 80
all 2452
imp 2453 80
imp 2454 80
all 2455
imp 2456 80
imp 2457 80
all 2458
imp 2459 80
imp 2460 80
all 2461
imp 2462 80
imp 2463 80
all 2464
imp 2465 80
imp 2466 80
all 2467
imp 2468 80
imp 2469 80
all 2470
imp 2471 80
imp 2472 80
all 2473
imp 2474 80
imp 258 2475
imp 242 2476
imp 879 2477
all 2478
all 2479
all 2480
imp 2481 80
imp 875 2482
imp 2483 80
imp 2484 80
imp 195 2485
imp 2486 80
imp 2487 80
all 2488
imp 2489 80
imp 2490 80
all 2491
imp 2492 80
+ 285 289
+ 2494 1
= 2495 202
imp 2496 80
all 2497
imp 2498 80
imp 2493 2499
imp 1022 2500
imp 2412 2501
imp 2406 2502
imp 2399 2503
imp 1851 2504
imp 2087 2505
imp 2384 2506
all 2507
all 2508
all 2509
all 2510
* 295 283
= 2512 0
* 291 197
= 2514 0
* 285 285
+ 2516 2385
+ 2238 988
* 283 2518
+ 297 2514
* 295 2520
+ 2519 2521
+ 2517 2522
+ 2523 0
* 289 285
+ 2525 2236
* 295 2518
* 283 2520
+ 2527 2528
+ 2526 2529
+ 2530 51
= 2524 2531
+ 51 285
s 2533
+ 2534 1
= 2535 283
imp 2536 80
all 2537
imp 2538 80
= 1013 289
imp 2540 80
all 2541
imp 2542 80
* 260 1447
+ 2544 2420
+ 1459 296
* 1619 2546
+ 1463 290
* 1540 2548
+ 2547 2549
+ 2545 2550
+ 2551 17
* 196 1447
+ 2553 2413
* 1540 2546
* 1619 2548
+ 2555 2556
+ 2554 2557
+ 2558 93
= 2552 2559
+ 1445 320
* 197 1447
+ 2562 2432
+ 2561 2563
+ 2564 1
+ 1452 312
* 201 1447
+ 2567 2428
+ 2566 2568
+ 2569 5
= 2565 2570
imp 2571 80
imp 164 2572
imp 2573 80
imp 2574 80
imp 2560 2575
imp 2576 80
imp 2577 80
imp 282 2578
imp 2579 80
imp 2580 80
imp 280 2581
imp 2582 80
imp 2583 80
imp 270 2584
imp 2585 80
imp 2586 80
all 2587
imp 2588 80
imp 2589 80
all 2590
imp 2591 80
imp 2592 80
all 2593
imp 2594 80
imp 2595 80
all 2596
imp 2597 80
imp 2598 80
all 2599
imp 2600 80
imp 2601 80
all 2602
imp 2603 80
imp 2604 80
all 2605
imp 2606 80
imp 2607 80
all 2608
imp 2609 80
imp 258 2610
imp 242 2611
imp 879 2612
all 2613
all 2614
all 2615
imp 2616 80
imp 875 2617
imp 2618 80
imp 2619 80
imp 195 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
imp 2625 80
all 2626
imp 2627 80
+ 283 285
+ 2629 1
= 2630 202
imp 2631 80
all 2632
imp 2633 80
imp 2628 2634
imp 1022 2635
imp 2543 2636
imp 2539 2637
imp 2532 2638
imp 2515 2639
imp 2237 2640
imp 2513 2641
all 2642
all 2643
all 2644
all 2645
all 2646
* 288 295
= 2648 0
* 283 283
+ 2650 2516
* 295 989
* 288 992
+ 2652 2653
+ 2651 2654
+ 2655 0
* 285 283
+ 2657 2383
* 288 989
* 295 992
+ 2659 2660
+ 2658 2661
+ 2662 51
= 2656 2663
+ 51 283
s 2665
+ 2666 1
= 2667 295
imp 2668 80
all 2669
imp 2670 80
* 260 1540
+ 2672 2553
v n35
* 2674 436
+ 2675 1624
+ 2673 2676
+ 2677 17
* 196 1540
+ 2679 2544
* 2674 438
+ 1620 2681
+ 2680 2682
+ 2683 93
= 2678 2684
* 197 1540
+ 2686 2567
+ 451 2687
+ 2688 1
* 201 1540
+ 2690 2562
+ 456 2691
+ 2692 5
= 2689 2693
imp 2694 80
imp 164 2695
imp 2696 80
imp 2697 80
imp 2685 2698
imp 2699 80
imp 2700 80
imp 282 2701
imp 2702 80
imp 2703 80
imp 280 2704
imp 2705 80
imp 2706 80
imp 270 2707
imp 2708 80
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
all 2719
imp 2720 80
imp 2721 80
all 2722
imp 2723 80
imp 2724 80
all 2725
imp 2726 80
imp 2727 80
all 2728
imp 2729 80
imp 2730 80
all 2731
imp 2732 80
imp 258 2733
imp 242 2734
imp 879 2735
all 2736
all 2737
all 2738
imp 2739 80
imp 875 2740
imp 2741 80
imp 2742 80
imp 195 2743
imp 2744 80
imp 2745 80
all 2746
imp 2747 80
imp 2748 80
all 2749
imp 2750 80
+ 295 283
+ 2752 1
= 2753 202
imp 2754 80
all 2755
imp 2756 80
imp 2751 2757
imp 1022 2758
imp 1017 2759
imp 2671 2760
imp 2664 2761
imp 983 2762
imp 2384 2763
imp 2649 2764
all 2765
all 2766
all 2767
all 2768
all 2769
all 2770
* 435 288
= 2772 0
* 295 260
= 2774 0
* 295 295
+ 2776 985
* 435 992
+ 2659 2778
+ 2777 2779
+ 2780 0
+ 433 2774
* 435 989
+ 2783 2653
+ 2782 2784
+ 2785 51
= 2781 2786
= 1007 288
imp 2788 80
all 2789
imp 2790 80
* 260 1619
+ 2792 303
v n36
* 2794 436
+ 2795 2681
+ 2793 2796
+ 2797 17
* 196 1619
+ 2799 284
* 2794 438
+ 2675 2801
+ 2800 2802
+ 2803 93
= 2798 2804
* 197 1619
+ 2806 323
+ 451 2807
+ 2808 1
* 201 1619
+ 2810 315
+ 456 2811
+ 2812 5
= 2809 2813
imp 2814 80
imp 164 2815
imp 2816 80
imp 2817 80
imp 2805 2818
imp 2819 80
imp 2820 80
imp 282 2821
imp 2822 80
imp 2823 80
imp 280 2824
imp 2825 80
imp 2826 80
imp 270 2827
imp 2828 80
imp 2829 80
all 2830
imp 2831 80
imp 2832 80
all 2833
imp 2834 80
imp 2835 80
all 2836
imp 2837 80
imp 2838 80
all 2839
imp 2840 80
imp 2841 80
all 2842
imp 2843 80
imp 2844 80
all 2845
imp 2846 80
imp 2847 80
all 2848
imp 2849 80
imp 2850 80
all 2851
imp 2852 80
imp 258 2853
imp 242 2854
imp 879 2855
all 2856
all 2857
all 2858
imp 2859 80
imp 875 2860
imp 2861 80
imp 2862 80
imp 195 2863
imp 2864 80
imp 2865 80
all 2866
imp 2867 80
imp 2868 80
all 2869
imp 2870 80
+ 288 271
+ 2872 1
= 2873 202
imp 2874 80
all 2875
imp 2876 80
imp 2871 2877
imp 1022 2878
imp 1017 2879
imp 2791 2880
imp 2787 2881
imp 983 2882
imp 2775 2883
imp 2773 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
* 543 435
= 2893 0
* 543 992
+ 2783 2895
+ 986 2896
+ 2897 0
* 543 989
+ 2899 2778
+ 998 2900
+ 2901 51
= 2898 2902
v n37
* 2904 436
+ 2905 2801
+ 434 2906
+ 2907 17
* 2904 438
+ 2795 2909
+ 444 2910
+ 2911 93
= 2908 2912
imp 2913 465
imp 2914 80
imp 2915 80
imp 282 2916
imp 2917 80
imp 2918 80
imp 280 2919
imp 2920 80
imp 2921 80
imp 270 2922
imp 2923 80
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
all 2928
imp 2929 80
imp 2930 80
all 2931
imp 2932 80
imp 2933 80
all 2934
imp 2935 80
imp 2936 80
all 2937
imp 2938 80
imp 2939 80
all 2940
imp 2941 80
imp 2942 80
all 2943
imp 2944 80
imp 2945 80
all 2946
imp 2947 80
imp 258 2948
imp 242 2949
imp 879 2950
all 2951
all 2952
all 2953
imp 2954 80
imp 875 2955
imp 2956 80
imp 2957 80
imp 195 2958
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
imp 2963 80
all 2964
imp 2965 80
imp 2966 1028
imp 1022 2967
imp 1017 2968
imp 1011 2969
imp 2903 2970
imp 983 2971
imp 981 2972
imp 2894 2973
all 2974
all 2975
all 2976
all 2977
all 2978
all 2979
all 2980
all 2981
* 541 259
= 2983 0
* 541 992
+ 990 2985
+ 986 2986
+ 2987 0
* 541 989
+ 2989 1000
+ 998 2990
+ 2991 51
= 2988 2992
v n38
* 2994 436
+ 2995 439
+ 434 2996
+ 2997 17
* 2994 438
+ 445 2999
+ 444 3000
+ 3001 93
= 2998 3002
imp 3003 465
imp 3004 80
imp 3005 80
imp 282 3006
imp 3007 80
imp 3008 80
imp 280 3009
imp 3010 80
imp 3011 80
imp 270 3012
imp 3013 80
imp 3014 80
all 3015
imp 3016 80
imp 3017 80
all 3018
imp 3019 80
imp 3020 80
all 3021
imp 3022 80
imp 3023 80
all 3024
imp 3025 80
imp 3026 80
all 3027
imp 3028 80
imp 3029 80
all 3030
imp 3031 80
imp 3032 80
all 3033
imp 3034 80
imp 3035 80
all 3036
imp 3037 80
imp 258 3038
imp 242 3039
imp 879 3040
all 3041
all 3042
all 3043
imp 3044 80
imp 875 3045
imp 3046 80
imp 3047 80
imp 195 3048
imp 3049 80
imp 3050 80
all 3051
imp 3052 80
imp 3053 80
all 3054
imp 3055 80
imp 3056 1028
imp 1022 3057
imp 1017 3058
imp 1011 3059
imp 2993 3060
imp 983 3061
imp 981 3062
imp 2984 3063
all 3064
all 3065
all 3066
all 3067
all 3068
all 3069
all 3070
all 3071
all 3072
mp 1047 1057 1057
spec 1046 1746 3074
spec 3073 536 3075
spec 2982 652 3076
spec 2892 644 3077
spec 2771 519 3078
spec 2647 427 3079
spec 2511 271 3080
spec 2382 93 3081
spec 2235 17 3082
spec 2085 5 3083
spec 1941 1 3084
mp 1849 3085 1057
mp 1847 3086 1057
mp 1846 3087 1057
mp 1845 3088 1057
mp 1822 3089 1057
mp 1815 3090 1057
mp 1810 3091 1057
mp 1144 3092 1057
mp 1793 1806 3093
= 272 261
= 202 1
imp 3096 1802
spec 91 272 1057
spec 3097 261 3098
+ 1 260
= 202 3100
= 1 271
refl 260
law 3103
subst 3102 260 93 1057 3104
+ 201 1
= 202 3106
= 1 260
refl 196
law 3109
subst 3108 196 17 1057 3110
refl 272
law 3112
subst 3107 17 196 3111 3113
subst 3101 93 260 3105 3114
mp 3095 3099 3115
mp 1789 3094 3116
mp 1730 1784 3117
intro 3118
mp 1732 1057 1057
intro 3120
intro 3121
mp 1734 1057 3122
intro 3123
dne 3124
mp 1732 3119 3125
intro 3126
mp 1731 1057 1057
intro 3128
intro 3129
mp 1734 1057 3130
intro 3131
dne 3132
mp 1731 3127 3133
intro 3134
mp 1735 1057 1057
intro 3136
intro 3137
mp 1737 1057 3138
intro 3139
dne 3140
mp 1735 3135 3141
intro 3142
mp 916 1057 1057
intro 3144
intro 3145
mp 1737 1057 3146
intro 3147
dne 3148
mp 916 3143 3149
intro 3150
mp 1738 1057 1057
intro 3152
intro 3153
mp 1740 1057 3154
intro 3155
dne 3156
mp 1738 3151 3157
intro 3158
mp 915 1057 1057
intro 3160
intro 3161
mp 1740 1057 3162
intro 3163
dne 3164
mp 915 3159 3165
intro 3166
= 271 201
= 196 1
= 197 17
imp 3170 80
imp 3169 3171
imp 3172 80
imp 3173 80
imp 915 3174
imp 3175 80
imp 3176 80
imp 3168 3177
imp 3178 80
imp 1933 3179
= 259 197
= 260 1
= 196 5
imp 3183 80
imp 3182 3184
imp 3185 80
imp 3186 80
imp 3168 3187
imp 3188 80
imp 3189 80
imp 3181 3190
imp 3191 80
imp 2072 3192
all 3193
= 427 196
= 259 17
= 271 1
= 260 5
imp 3198 80
imp 3197 3199
imp 3200 80
imp 3201 80
imp 3196 3202
imp 3203 80
imp 3204 80
imp 3195 3205
imp 3206 80
imp 2218 3207
all 3208
all 3209
= 519 93
= 427 17
= 259 1
= 271 5
imp 3214 80
imp 3213 3215
imp 3216 80
imp 3217 80
imp 3212 3218
imp 3219 80
imp 3220 80
imp 3211 3221
imp 3222 80
imp 2365 3223
all 3224
all 3225
all 3226
= 259 0
= 271 0
= 734 1900
imp 3230 80
all 3231
imp 3232 80
+ 1905 732
= 17 3234
imp 3235 80
all 3236
imp 3237 80
imp 3238 80
imp 3233 3239
imp 3240 80
imp 1917 1128
all 3242
all 3243
all 3244
imp 3245 80
imp 3241 3246
imp 3247 80
imp 3248 80
imp 195 3249
imp 3250 80
imp 3251 80
all 3252
imp 3253 80
imp 3254 80
all 3255
imp 3256 80
imp 3229 3257
all 3227
imp 1810 3259
imp 3228 3260
imp 3261 80
imp 3258 3262
mp 3261 1057 1057
intro 3264
intro 3265
mp 3263 1057 3266
intro 3267
dne 3268
mp 3228 3269 1057
mp 1810 3270 1057
spec 3227 93 3271
spec 3210 17 3272
spec 3194 5 3273
spec 3180 1 3274
mp 1144 3275 1057
mp 1741 3167 3276
mp 1730 1057 3277
intro 3278
gen 3279
mp 1146 1057 3280
intro 3281
dne 3282
mp 1724 1057 3283
intro 3284
gen 3285
mp 1149 1057 3286
intro 3287
dne 3288
mp 1718 1057 3289
intro 3290
gen 3291
mp 1152 1057 3292
intro 3293
dne 3294
mp 1712 1057 3295
intro 3296
gen 3297
mp 1155 1706 3298
intro 3299
dne 3300
intro 3301
= 0 201
imp 3303 80
= 2 197
imp 3305 80
all 3306
imp 3307 80
= 1018 5
imp 3309 80
all 3310
imp 3311 80
imp 390 3312
imp 83 3313
spec 147 0 1057
spec 3314 201 3315
spec 83 201 1057
mp 3308 3316 3317
refl 0
law 3319
subst 123 0 201 1057 3320
mp 1050 1057 3321
intro 3322
mp 3304 3318 3323
mp 1022 3302 3324
intro 3325
* 196 1
= 3327 0
= 196 0
imp 124 3329
imp 3328 3330
spec 168 197 1057
spec 3331 201 3332
mp 670 3333 1057
mp 1051 3334 1057
mp 1058 3326 3335
mp 1056 1057 3336
intro 3337
imp 1058 80
= 1018 196
imp 3340 80
all 3341
imp 3342 80
s 271
* 3344 5
s 3345
= 209 3346
imp 3347 80
all 3348
imp 3349 80
* 1 3346
+ 3351 207
= 17 3352
imp 3353 80
all 3354
imp 3355 80
imp 3356 80
imp 3350 3357
imp 3358 80
= 223 519
imp 3360 80
all 3361
imp 3362 80
+ 577 443
* 543 317
* 435 325
+ 3365 3366
+ 3364 3367
+ 3368 17
+ 569 433
* 435 317
* 543 325
+ 3371 3372
+ 3370 3373
+ 3374 93
= 3369 3375
+ 553 457
+ 287 3377
+ 3378 1
+ 548 452
+ 305 3380
+ 3381 5
= 3379 3382
imp 3383 80
imp 164 3384
imp 3385 80
imp 3386 80
imp 3376 3387
imp 3388 80
imp 3389 80
imp 282 3390
imp 3391 80
imp 3392 80
imp 280 3393
imp 3394 80
imp 3395 80
imp 270 3396
imp 3397 80
imp 3398 80
all 3399
imp 3400 80
imp 3401 80
all 3402
imp 3403 80
imp 3404 80
all 3405
imp 3406 80
imp 3407 80
all 3408
imp 3409 80
imp 3410 80
all 3411
imp 3412 80
imp 3413 80
all 3414
imp 3415 80
imp 3416 80
all 3417
imp 3418 80
imp 3419 80
all 3420
imp 3421 80
imp 258 3422
imp 242 3423
imp 3363 3424
all 3425
all 3426
all 3427
imp 3428 80
imp 3359 3429
imp 3430 80
imp 3431 80
imp 195 3432
imp 3433 80
imp 3434 80
all 3435
imp 3436 80
imp 3437 80
all 3438
imp 3439 80
+ 410 1
= 3441 271
imp 3442 80
all 3443
imp 3444 80
+ 51 259
s 3446
+ 3447 1
= 3448 427
imp 3449 80
all 3450
imp 3451 80
* 259 259
+ 3453 984
+ 985 987
* 427 3455
* 196 260
+ 3457 642
* 519 3458
+ 3456 3459
+ 3454 3460
+ 3461 0
* 271 259
* 259 271
+ 3463 3464
* 519 3455
* 427 3458
+ 3466 3467
+ 3465 3468
+ 3469 51
= 3462 3470
= 3464 0
+ 1827 3453
* 519 986
* 644 998
+ 3474 3475
+ 3473 3476
+ 3477 0
* 259 427
+ 3479 978
* 644 986
* 519 998
+ 3481 3482
+ 3480 3483
+ 3484 51
= 3478 3485
+ 51 427
s 3487
+ 3488 1
= 3489 519
imp 3490 80
all 3491
imp 3492 80
+ 3344 1
= 3494 259
imp 3495 80
all 3496
imp 3497 80
= 1018 260
imp 3499 80
all 3500
imp 3501 80
s 259
* 3503 5
s 3504
= 1898 3505
imp 3506 80
all 3507
imp 3508 80
* 1 3505
+ 3510 1896
= 17 3511
imp 3512 80
all 3513
imp 3514 80
imp 3515 80
imp 3509 3516
imp 3517 80
= 223 644
imp 3519 80
all 3520
imp 3521 80
* 541 453
* 543 458
+ 3523 3524
+ 570 3525
+ 3526 17
* 543 453
* 541 458
+ 3528 3529
+ 578 3530
+ 3531 93
= 3527 3532
+ 434 549
+ 3534 1
+ 444 554
+ 3536 5
= 3535 3537
imp 3538 80
imp 164 3539
imp 3540 80
imp 3541 80
imp 3533 3542
imp 3543 80
imp 3544 80
imp 282 3545
imp 3546 80
imp 3547 80
imp 280 3548
imp 3549 80
imp 3550 80
imp 270 3551
imp 3552 80
imp 3553 80
all 3554
imp 3555 80
imp 3556 80
all 3557
imp 3558 80
imp 3559 80
all 3560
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
imp 258 3577
imp 242 3578
imp 3522 3579
all 3580
all 3581
all 3582
imp 3583 80
imp 3518 3584
imp 3585 80
imp 3586 80
imp 195 3587
imp 3588 80
imp 3589 80
all 3590
imp 3591 80
imp 3592 80
all 3593
imp 3594 80
imp 3595 1712
imp 3502 3596
imp 3498 3597
imp 3493 3598
imp 3486 3599
imp 981 3600
imp 979 3601
imp 1855 3602
* 644 3454
* 652 3465
+ 3604 3605
+ 1828 3606
+ 3607 0
* 652 3454
* 644 3465
+ 3609 3610
+ 1832 3611
+ 3612 51
= 3608 3613
+ 51 519
s 3615
+ 3616 1
= 3617 644
imp 3618 80
all 3619
imp 3620 80
+ 3503 1
= 3622 427
imp 3623 80
all 3624
imp 3625 80
= 1018 271
imp 3627 80
all 3628
imp 3629 80
* 428 5
s 3631
= 1980 3632
imp 3633 80
all 3634
imp 3635 80
* 1 3632
+ 3637 1978
= 17 3638
imp 3639 80
all 3640
imp 3641 80
imp 3642 80
imp 3636 3643
imp 3644 80
= 223 652
imp 3646 80
all 3647
imp 3648 80
* 551 3377
* 541 3380
+ 3650 3651
+ 1077 3652
+ 3653 17
* 541 3377
* 551 3380
+ 3655 3656
+ 1082 3657
+ 3658 93
= 3654 3659
+ 3364 1062
+ 3661 1
+ 3370 1064
+ 3663 5
= 3662 3664
imp 3665 80
imp 164 3666
imp 3667 80
imp 3668 80
imp 3660 3669
imp 3670 80
imp 3671 80
imp 282 3672
imp 3673 80
imp 3674 80
imp 280 3675
imp 3676 80
imp 3677 80
imp 270 3678
imp 3679 80
imp 3680 80
all 3681
imp 3682 80
imp 3683 80
all 3684
imp 3685 80
imp 3686 80
all 3687
imp 3688 80
imp 3689 80
all 3690
imp 3691 80
imp 3692 80
all 3693
imp 3694 80
imp 3695 80
all 3696
imp 3697 80
imp 3698 80
all 3699
imp 3700 80
imp 3701 80
all 3702
imp 3703 80
imp 258 3704
imp 242 3705
imp 3649 3706
all 3707
all 3708
all 3709
imp 3710 80
imp 3645 3711
imp 3712 80
imp 3713 80
imp 195 3714
imp 3715 80
imp 3716 80
all 3717
imp 3718 80
imp 3719 80
all 3720
imp 3721 80
imp 3722 1718
imp 3630 3723
imp 3626 3724
imp 3621 3725
imp 3614 3726
imp 3472 3727
imp 1846 3728
imp 1847 3729
all 3730
* 652 3473
* 536 3480
+ 3732 3733
+ 1858 3734
+ 3735 0
* 536 3473
* 652 3480
+ 3737 3738
+ 1861 3739
+ 3740 51
= 3736 3741
+ 51 644
s 3743
+ 3744 1
= 3745 652
imp 3746 80
all 3747
imp 3748 80
+ 428 1
= 3750 519
imp 3751 80
all 3752
imp 3753 80
= 2126 522
imp 3755 80
all 3756
imp 3757 80
+ 527 2124
= 17 3759
imp 3760 80
all 3761
imp 3762 80
imp 3763 80
imp 3758 3764
imp 3765 80
imp 3766 630
imp 3767 80
imp 3768 80
imp 195 3769
imp 3770 80
imp 3771 80
all 3772
imp 3773 80
imp 3774 80
all 3775
imp 3776 80
= 1720 2221
imp 3778 80
all 3779
imp 3780 80
imp 3777 3781
imp 1810 3782
imp 3754 3783
imp 3749 3784
imp 3742 3785
imp 979 3786
imp 1855 3787
imp 1853 3788
all 3789
all 3790
= 209 1900
imp 3792 80
all 3793
imp 3794 80
+ 1905 207
= 17 3796
imp 3797 80
all 3798
imp 3799 80
imp 3800 80
imp 3795 3801
imp 3802 80
imp 3803 3246
imp 3804 80
imp 3805 80
imp 195 3806
imp 3807 80
imp 3808 80
all 3809
imp 3810 80
imp 3811 80
all 3812
imp 3813 80
imp 3814 1793
imp 1890 3815
imp 1815 3816
imp 1822 3817
imp 1845 3818
imp 1846 3819
imp 1847 3820
imp 1849 3821
all 3822
all 3823
all 3824
= 1748 202
imp 3826 80
all 3827
imp 3828 80
imp 1237 3829
imp 1022 3830
imp 1886 3831
imp 1880 3832
imp 1873 3833
imp 1855 3834
imp 1853 3835
imp 1851 3836
all 3837
all 3838
all 3839
all 3840
* 652 197
= 3842 0
+ 1823 988
* 1759 3844
* 197 652
+ 3846 3842
* 291 3847
+ 3845 3848
+ 1945 3849
+ 3850 0
* 291 3844
* 1759 3847
+ 3852 3853
+ 1952 3854
+ 3855 51
= 3851 3856
= 1013 536
imp 3858 80
all 3859
imp 3860 80
= 1761 202
imp 3862 80
all 3863
imp 3864 80
imp 1335 3865
imp 1022 3866
imp 3861 3867
imp 1965 3868
imp 3857 3869
imp 3843 3870
imp 1849 3871
imp 1943 3872
all 3873
all 3874
all 3875
all 3876
all 3877
* 291 989
* 289 992
+ 3879 3880
+ 2089 3881
+ 3882 0
* 289 989
* 291 992
+ 3884 3885
+ 2096 3886
+ 3887 51
= 3883 3888
= 2220 202
imp 3890 80
all 3891
imp 3892 80
imp 1430 3893
imp 1022 3894
imp 1017 3895
imp 2109 3896
imp 3889 3897
imp 983 3898
imp 1851 3899
imp 2087 3900
all 3901
all 3902
all 3903
all 3904
all 3905
all 3906
* 291 260
= 3908 0
+ 2238 985
* 285 992
+ 3884 3911
+ 3910 3912
+ 3913 0
+ 321 3908
* 285 989
+ 3916 3880
+ 3915 3917
+ 3918 51
= 3914 3919
= 1007 289
imp 3921 80
all 3922
imp 3923 80
+ 289 271
+ 3925 1
= 3926 202
imp 3927 80
all 3928
imp 3929 80
imp 1524 3930
imp 1022 3931
imp 1017 3932
imp 3924 3933
imp 3920 3934
imp 983 3935
imp 3909 3936
imp 2237 3937
all 3938
all 3939
all 3940
all 3941
all 3942
all 3943
all 3944
* 283 992
+ 3916 3946
+ 986 3947
+ 3948 0
* 283 989
+ 3950 3911
+ 998 3951
+ 3952 51
= 3949 3953
imp 1602 1028
imp 1022 3955
imp 1017 3956
imp 1011 3957
imp 3954 3958
imp 983 3959
imp 981 3960
imp 2384 3961
all 3962
all 3963
all 3964
all 3965
all 3966
all 3967
all 3968
all 3969
* 295 259
= 3971 0
+ 990 2660
+ 986 3973
+ 3974 0
+ 2652 1000
+ 998 3976
+ 3977 51
= 3975 3978
imp 1681 1028
imp 1022 3980
imp 1017 3981
imp 1011 3982
imp 3979 3983
imp 983 3984
imp 981 3985
imp 3972 3986
all 3987
all 3988
all 3989
all 3990
all 3991
all 3992
all 3993
all 3994
all 3995
spec 1046 519 3074
spec 3996 427 3997
spec 3970 259 3998
spec 3945 271 3999
spec 3907 260 4000
spec 3878 196 4001
spec 3841 197 4002
spec 3825 93 4003
spec 3791 17 4004
spec 3731 5 4005
spec 3603 1 4006
mp 1846 4007 1057
mp 3472 4008 1057
mp 643 4009 1057
mp 3471 4010 1057
mp 3452 4011 1057
mp 3445 4012 1057
mp 3343 4013 1057
imp 1050 3440
imp 1144 1741
all 4016
all 4017
all 4018
all 4019
imp 1022 4020
imp 1058 4021
imp 4022 80
imp 4015 4023
mp 4015 1057 1057
intro 4025
intro 4026
mp 4024 1057 4027
intro 4028
dne 4029
mp 1050 4030 1057
mp 3440 4014 4031
intro 4032
= 0 197
imp 4034 80
= 2 196
imp 4036 80
all 4037
imp 4038 80
spec 3314 197 3315
spec 83 197 1057
mp 4039 4040 4041
subst 123 0 197 1057 3320
mp 1058 1057 4043
intro 4044
mp 4035 4042 4045
mp 3343 4033 4046
mp 1056 1057 4047
intro 4048
+ 51 93
s 4050
+ 4051 1
= 4052 4050
imp 4053 80
all 4054
imp 4055 80
+ 51 17
spec 121 4057 1057
= 3106 4050
imp 4059 80
all 4060
imp 4061 80
= 4052 201
imp 4063 80
all 4064
imp 4065 80
+ 51 201
s 4067
+ 4068 1
= 4069 197
imp 4070 80
all 4071
imp 4072 80
+ 197 1
= 4074 5
imp 4075 80
all 4076
imp 4077 80
= 4069 5
imp 4079 80
all 4080
imp 4081 80
imp 4078 4082
imp 4073 4083
+ 51 197
s 4085
+ 4086 1
= 4087 17
imp 4088 80
all 4089
imp 4090 80
= 4087 5
imp 4092 80
all 4093
imp 4094 80
imp 89 4095
imp 4091 4096
all 4097
s 4057
spec 106 4099 1057
spec 4098 93 4100
spec 4084 4057 4101
mp 4066 4102 1057
= 93 4057
imp 918 4078
spec 91 93 1057
spec 4105 4057 4106
= 51 1018
= 1 93
subst 123 0 17 1057 3320
refl 17
law 4111
subst 4109 17 0 4110 4112
= 1 170
add0 51
law 4115
refl 170
law 4117
subst 4114 170 51 4116 4118
subst 4108 0 17 4113 4119
= 1 51
refl 51
law 4122
subst 4121 51 93 1057 4123
subst 918 51 4057 4120 4124
mp 4104 4107 4125
mp 4062 4103 4126
mp 4056 4058 4127
intro 4128
dne 4129
intro 4130
mp 389 1057 1057
intro 4132
intro 4133
mp 391 1057 4134
intro 4135
dne 4136
mp 389 4131 4137
intro 4138
mp 388 1057 1057
intro 4140
intro 4141
mp 391 1057 4142
intro 4143
dne 4144
mp 388 4139 4145
intro 4146
mp 392 1057 1057
intro 4148
intro 4149
mp 394 1057 4150
intro 4151
dne 4152
mp 392 4147 4153
intro 4154
mp 387 1057 1057
intro 4156
intro 4157
mp 394 1057 4158
intro 4159
dne 4160
mp 387 4155 4161
intro 4162
mp 395 1057 1057
intro 4164
intro 4165
mp 397 1057 4166
intro 4167
dne 4168
mp 395 4163 4169
intro 4170
mp 386 1057 1057
intro 4172
intro 4173
mp 397 1057 4174
intro 4175
dne 4176
mp 386 4171 4177
intro 4178
imp 227 3424
all 4180
all 4181
all 4182
imp 4183 80
imp 221 4184
imp 4185 80
imp 4186 80
imp 195 4187
imp 4188 80
imp 4189 80
all 4190
imp 4191 80
imp 4192 80
all 4193
imp 4194 80
= 1898 182
imp 4196 80
all 4197
imp 4198 80
+ 187 1896
= 17 4200
imp 4201 80
all 4202
imp 4203 80
imp 4204 80
imp 4199 4205
imp 4206 80
imp 227 3579
all 4208
all 4209
all 4210
imp 4211 80
imp 4207 4212
imp 4213 80
imp 4214 80
imp 195 4215
imp 4216 80
imp 4217 80
all 4218
imp 4219 80
imp 4220 80
all 4221
imp 4222 80
= 51 201
= 0 93
imp 387 390
imp 4226 80
imp 4227 80
imp 4225 4228
imp 4229 80
imp 4230 80
imp 4224 4231
imp 4232 80
imp 4223 4233
= 1980 182
imp 4235 80
all 4236
imp 4237 80
+ 187 1978
= 17 4239
imp 4240 80
all 4241
imp 4242 80
imp 4243 80
imp 4238 4244
imp 4245 80
imp 227 3706
all 4247
all 4248
all 4249
imp 4250 80
imp 4246 4251
imp 4252 80
imp 4253 80
imp 195 4254
imp 4255 80
imp 4256 80
all 4257
imp 4258 80
imp 4259 80
all 4260
imp 4261 80
= 51 197
imp 3303 393
imp 4264 80
imp 4265 80
imp 4263 4266
imp 4267 80
imp 4262 4268
all 4269
= 2126 182
imp 4271 80
all 4272
imp 4273 80
+ 187 2124
= 17 4275
imp 4276 80
all 4277
imp 4278 80
imp 4279 80
imp 4274 4280
imp 4281 80
imp 227 625
all 4283
all 4284
all 4285
imp 4286 80
imp 4282 4287
imp 4288 80
imp 4289 80
imp 195 4290
imp 4291 80
imp 4292 80
all 4293
imp 4294 80
imp 4295 80
all 4296
imp 4297 80
= 51 196
imp 4299 396
imp 4300 80
imp 4298 4301
all 4302
all 4303
imp 227 1128
all 4305
all 4306
all 4307
imp 4308 80
imp 221 4309
imp 4310 80
imp 4311 80
imp 195 4312
imp 4313 80
imp 4314 80
all 4315
imp 4316 80
imp 4317 80
all 4318
imp 4319 80
imp 4320 398
all 4321
all 4322
all 4323
+ 571 292
* 1158 4325
+ 579 297
* 1061 4327
+ 4326 4328
+ 1157 4329
+ 4330 17
* 1061 4325
* 1158 4327
+ 4332 4333
+ 1165 4334
+ 4335 93
= 4331 4336
+ 542 313
+ 4338 1173
+ 4339 1
+ 559 321
+ 4341 1177
+ 4342 5
= 4340 4343
imp 4344 80
imp 164 4345
imp 4346 80
imp 4347 80
imp 4337 4348
imp 4349 80
imp 4350 80
imp 282 4351
imp 4352 80
imp 4353 80
imp 280 4354
imp 4355 80
imp 4356 80
imp 270 4357
imp 4358 80
imp 4359 80
all 4360
imp 4361 80
imp 4362 80
all 4363
imp 4364 80
imp 4365 80
all 4366
imp 4367 80
imp 4368 80
all 4369
imp 4370 80
imp 4371 80
all 4372
imp 4373 80
imp 4374 80
all 4375
imp 4376 80
imp 4377 80
all 4378
imp 4379 80
imp 4380 80
all 4381
imp 4382 80
imp 258 4383
imp 242 4384
imp 227 4385
all 4386
all 4387
all 4388
imp 4389 80
imp 221 4390
imp 4391 80
imp 4392 80
imp 195 4393
imp 4394 80
imp 4395 80
all 4396
imp 4397 80
imp 4398 80
all 4399
imp 4400 80
imp 4401 398
all 4402
all 4403
all 4404
all 4405
* 1252 293
* 1158 298
+ 4407 4408
+ 1251 4409
+ 4410 17
* 1158 293
* 1252 298
+ 4412 4413
+ 1261 4414
+ 4415 93
= 4411 4416
+ 314 1270
+ 4418 1
+ 322 1275
+ 4420 5
= 4419 4421
imp 4422 80
imp 164 4423
imp 4424 80
imp 4425 80
imp 4417 4426
imp 4427 80
imp 4428 80
imp 282 4429
imp 4430 80
imp 4431 80
imp 280 4432
imp 4433 80
imp 4434 80
imp 270 4435
imp 4436 80
imp 4437 80
all 4438
imp 4439 80
imp 4440 80
all 4441
imp 4442 80
imp 4443 80
all 4444
imp 4445 80
imp 4446 80
all 4447
imp 4448 80
imp 4449 80
all 4450
imp 4451 80
imp 4452 80
all 4453
imp 4454 80
imp 4455 80
all 4456
imp 4457 80
imp 4458 80
all 4459
imp 4460 80
imp 258 4461
imp 242 4462
imp 227 4463
all 4464
all 4465
all 4466
imp 4467 80
imp 221 4468
imp 4469 80
imp 4470 80
imp 195 4471
imp 4472 80
imp 4473 80
all 4474
imp 4475 80
imp 4476 80
all 4477
imp 4478 80
imp 4479 398
all 4480
all 4481
all 4482
all 4483
all 4484
+ 1349 286
* 1351 293
+ 4487 4413
+ 4486 4488
+ 4489 17
+ 1357 304
* 1351 298
+ 4407 4492
+ 4491 4493
+ 4494 93
= 4490 4495
+ 1365 316
+ 314 4497
+ 4498 1
+ 1369 324
+ 322 4500
+ 4501 5
= 4499 4502
imp 4503 80
imp 164 4504
imp 4505 80
imp 4506 80
imp 4496 4507
imp 4508 80
imp 4509 80
imp 282 4510
imp 4511 80
imp 4512 80
imp 280 4513
imp 4514 80
imp 4515 80
imp 270 4516
imp 4517 80
imp 4518 80
all 4519
imp 4520 80
imp 4521 80
all 4522
imp 4523 80
imp 4524 80
all 4525
imp 4526 80
imp 4527 80
all 4528
imp 4529 80
imp 4530 80
all 4531
imp 4532 80
imp 4533 80
all 4534
imp 4535 80
imp 4536 80
all 4537
imp 4538 80
imp 4539 80
all 4540
imp 4541 80
imp 258 4542
imp 242 4543
imp 227 4544
all 4545
all 4546
all 4547
imp 4548 80
imp 221 4549
imp 4550 80
imp 4551 80
imp 195 4552
imp 4553 80
imp 4554 80
all 4555
imp 4556 80
imp 4557 80
all 4558
imp 4559 80
imp 4560 398
all 4561
all 4562
all 4563
all 4564
all 4565
all 4566
* 1447 293
+ 4568 4492
+ 287 4569
+ 4570 17
* 1447 298
+ 4487 4572
+ 305 4573
+ 4574 93
= 4571 4575
imp 4576 332
imp 4577 80
imp 4578 80
imp 282 4579
imp 4580 80
imp 4581 80
imp 280 4582
imp 4583 80
imp 4584 80
imp 270 4585
imp 4586 80
imp 4587 80
all 4588
imp 4589 80
imp 4590 80
all 4591
imp 4592 80
imp 4593 80
all 4594
imp 4595 80
imp 4596 80
all 4597
imp 4598 80
imp 4599 80
all 4600
imp 4601 80
imp 4602 80
all 4603
imp 4604 80
imp 4605 80
all 4606
imp 4607 80
imp 4608 80
all 4609
imp 4610 80
imp 258 4611
imp 242 4612
imp 227 4613
all 4614
all 4615
all 4616
imp 4617 80
imp 221 4618
imp 4619 80
imp 4620 80
imp 195 4621
imp 4622 80
imp 4623 80
all 4624
imp 4625 80
imp 4626 80
all 4627
imp 4628 80
imp 4629 398
all 4630
all 4631
all 4632
all 4633
all 4634
all 4635
all 4636
* 1540 293
+ 4638 299
+ 287 4639
+ 4640 17
* 1540 298
+ 306 4642
+ 305 4643
+ 4644 93
= 4641 4645
imp 4646 332
imp 4647 80
imp 4648 80
imp 282 4649
imp 4650 80
imp 4651 80
imp 280 4652
imp 4653 80
imp 4654 80
imp 270 4655
imp 4656 80
imp 4657 80
all 4658
imp 4659 80
imp 4660 80
all 4661
imp 4662 80
imp 4663 80
all 4664
imp 4665 80
imp 4666 80
all 4667
imp 4668 80
imp 4669 80
all 4670
imp 4671 80
imp 4672 80
all 4673
imp 4674 80
imp 4675 80
all 4676
imp 4677 80
imp 4678 80
all 4679
imp 4680 80
imp 258 4681
imp 242 4682
imp 227 4683
all 4684
all 4685
all 4686
imp 4687 80
imp 221 4688
imp 4689 80
imp 4690 80
imp 195 4691
imp 4692 80
imp 4693 80
all 4694
imp 4695 80
imp 4696 80
all 4697
imp 4698 80
imp 4699 398
all 4700
all 4701
all 4702
all 4703
all 4704
all 4705
all 4706
all 4707
spec 408 519 1699
spec 4708 427 4709
spec 4637 259 4710
spec 4567 271 4711
spec 4485 260 4712
spec 4406 196 4713
spec 4324 93 4714
spec 4304 17 4715
spec 4270 5 4716
spec 4234 1 4717
s 269
+ 4719 1
* 222 5
s 4721
= 4720 4722
imp 4723 80
all 4724
imp 4725 80
* 1 4722
+ 4727 269
= 17 4728
imp 4729 80
all 4730
imp 4731 80
imp 4732 80
imp 4726 4733
imp 4734 80
= 223 196
imp 4736 80
all 4737
imp 4738 80
imp 4739 3579
all 4740
all 4741
all 4742
imp 4743 80
imp 4735 4744
imp 4745 80
imp 4746 80
imp 195 4747
imp 4748 80
imp 4749 80
all 4750
imp 4751 80
imp 4752 80
all 4753
imp 4754 80
subst 4755 197 0 1057 4031
mp 4195 4718 4756
mp 398 4179 4757
mp 1056 1057 4758
intro 4759
mp 3339 4049 4760
intro 4761
dne 4762
mp 1056 1057 4763
intro 4764
mp 1051 3338 4765
intro 4766
dne 4767
intro 4768
intro 4769
intro 4770
intro 4771
intro 4772
intro 4773
intro 4774
intro 4775
intro 4776
gen 4777
gen 4778
gen 4779
gen 4780
gen 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
gen 4787
gen 4788
intro 4789
intro 4790
intro 4791
mp 409 1057 1057
intro 4793
intro 4794
mp 975 1057 4795
intro 4796
dne 4797
intro 4798
mp 1049 4792 4799
intro 4800
intro 1057
mp 1048 4801 4802
intro 4803
mp 973 1057 1057
intro 4805
intro 4806
mp 975 1057 4807
intro 4808
dne 4809
mp 970 1057 1057
intro 4811
intro 4812
mp 972 4810 4813
intro 4814
dne 4815
mp 967 1057 1057
intro 4817
intro 4818
mp 969 4816 4819
intro 4820
dne 4821
mp 914 1057 1057
intro 4823
intro 4824
mp 966 4822 4825
intro 4826
dne 4827
intro 4828
mp 977 4804 4829
intro 4830
spec 130 1 1057
mp 124 4832 1057
= 17 0
* 0 125
= 153 4835
* 93 125
= 4837 4835
= 93 0
imp 4838 4839
* 201 125
= 4841 154
imp 4842 1732
all 4843
spec 162 17 1057
spec 4844 0 4845
spec 4840 1 4846
mp 4836 4847 1057
intro 4848
* 93 6
= 4850 1
= 281 1
* 0 6
= 1 4853
spec 49 125 1057
refl 4835
law 4856
subst 4854 4835 0 4855 4857
subst 4852 0 4835 4858 1057
* 93 1
= 4850 4860
= 1 17
refl 5
law 4863
subst 4862 5 125 1057 4864
refl 153
law 4866
subst 4861 125 5 4865 4867
subst 4851 66 4835 4859 4868
mp 4836 4849 4869
mp 4834 1057 4870
intro 4871
gen 4872
mp 128 4833 4873
intro 4874
dne 4875
intro 4876
intro 4877
gen 4878
gen 4879
mp 169 4831 4880
intro 4881
imp 98 80
= 154 153
= 25 93
imp 4885 80
all 4886
imp 4887 80
= 94 201
imp 4889 80
all 4890
imp 4891 80
= 153 4837
= 17 93
imp 4893 4894
imp 4892 4895
= 3106 17
imp 4897 80
all 4898
imp 4899 80
= 4837 154
= 93 5
imp 4901 4902
imp 4900 4903
all 4904
spec 159 5 1057
spec 4905 17 4906
spec 4896 1 4907
= 3106 5
imp 4909 80
all 4910
imp 4911 80
imp 4912 80
= 8 201
imp 4914 80
all 4915
imp 4916 80
imp 4913 4917
spec 138 17 1057
spec 4918 5 4919
mp 4883 4920 1057
mp 4888 4908 4921
= 1 4850
subst 4923 153 154 1057 4867
mp 4884 4922 4924
subst 4862 5 17 4925 4864
mp 37 1057 4926
intro 4927
= 3106 93
imp 4929 80
all 4930
imp 4931 80
= 4837 153
= 93 17
imp 4933 4934
imp 4932 4935
= 4074 17
imp 4937 80
all 4938
imp 4939 80
imp 4940 4843
all 4941
spec 159 17 1057
spec 4942 5 4943
spec 4936 1 4944
mp 98 4945 1057
mp 155 4946 1057
mp 37 1057 4947
intro 4948
mp 4883 4928 4949
intro 4950
dne 4951
intro 4952
gen 4953
gen 4954
gen 4955
mp 163 4882 4956
intro 4957
* 1 6
= 4959 0
= 201 3106
= 1 5
refl 1
law 4963
subst 4962 1 0 1057 4964
+ 201 0
= 1 4966
+ 93 0
add0 93
law 4969
refl 4968
law 4971
subst 4967 4968 93 4970 4972
subst 4961 0 1 4965 4973
subst 918 94 17 1057 4974
intro 4975
+ 61 1
= 4977 0
* 5 17
+ 4979 1
= 4980 0
imp 4981 123
spec 151 61 1057
spec 4982 1 4983
+ 4979 5
= 4985 1
* 5 108
= 1 4987
mulS 1 5
law 4989
refl 4959
law 4991
subst 4988 4959 4977 4990 4992
subst 4986 4959 0 1057 4993
mp 4978 4984 4994
mp 123 4976 4995
intro 4996
+ 4850 4959
+ 4850 0
= 4998 4999
+ 1 4987
+ 1 0
= 5001 5002
= 4987 0
imp 5003 5004
* 17 222
+ 1 5006
= 5007 13
= 5006 5
imp 5008 5009
all 5010
spec 46 4959 1057
spec 5011 0 5012
spec 5005 4850 5013
* 201 108
+ 5015 4987
= 5016 1
* 94 6
+ 201 5
* 5019 108
= 5020 1
* 17 6
* 93 108
= 5023 1
+ 5015 0
= 1 5025
add0 4850
law 5027
refl 4999
law 5029
subst 5026 4999 4850 5028 5030
= 1 5015
refl 4850
law 5033
subst 5032 4850 5022 1057 5034
subst 5024 4850 4999 5031 5035
* 1 108
= 5020 5037
refl 5018
law 5039
subst 5038 94 17 1057 5040
subst 5021 5022 4999 5036 5041
* 5 93
+ 5043 93
+ 61 5044
+ 1 5045
= 1 5020
+ 1 93
+ 51 5
* 5048 5049
+ 5 201
* 5051 4057
= 5052 1
+ 1 61
+ 5054 5044
+ 5 4979
+ 5056 1
+ 5 4980
= 5057 5058
spec 23 1 1057
spec 22 61 5060
spec 5059 5044 5061
* 1 5049
* 93 5049
+ 5063 5064
* 5 4057
* 201 4057
+ 5066 5067
= 5068 1
+ 5054 5064
+ 5056 5067
= 5071 5057
= 5067 1
+ 93 5043
+ 1 201
= 3106 5075
spec 15 93 1057
spec 5076 5043 5077
* 93 51
* 93 5
+ 5079 5080
* 201 51
* 201 17
+ 5082 5083
= 5084 1
+ 93 5080
+ 201 5083
= 5087 3106
* 201 1
* 1 201
= 5089 5090
spec 63 93 1057
spec 5091 5 5092
refl 5086
law 5094
subst 5088 5080 5043 5093 5095
+ 1 5083
= 5084 5097
spec 53 93 1057
refl 5081
law 5100
subst 5098 5079 93 5099 5101
subst 5085 5086 5074 5096 5102
* 201 1018
+ 5082 5089
= 5104 5105
* 197 8
* 197 5
* 197 1
+ 5108 5109
= 5107 5110
all 5111
spec 71 93 1057
spec 5112 51 5113
spec 5106 5 5114
subst 5073 5081 5074 5103 5115
subst 5073 5074 5044 5078 5116
refl 5070
law 5118
subst 5072 5064 5044 5117 5119
+ 1 5067
= 5068 5121
= 5066 1
+ 52 61
* 5 51
+ 5125 4979
+ 1 4979
= 5126 5127
spec 53 1 1057
refl 5124
law 5130
subst 5128 52 1 5129 5131
* 5 1018
+ 5125 56
= 5133 5134
spec 71 1 1057
spec 70 51 5136
spec 5135 5 5137
subst 5123 5124 5054 5132 5138
refl 5065
law 5140
subst 5122 5063 5054 5139 5141
subst 5069 5070 5055 5120 5142
* 5051 1
+ 56 5089
= 5144 5145
spec 77 1 1057
spec 76 93 5147
spec 5146 5049 5148
subst 5053 5065 5055 5143 5149
subst 5053 5055 5046 5062 5150
* 5048 6
* 5051 108
= 5153 5144
= 108 1
+ 5 51
= 25 42
spec 15 5 1057
spec 5157 51 5158
+ 17 51
= 1 5160
= 5160 1
+ 5 0
s 5163
+ 17 0
s 5165
= 5166 125
add0 5
law 5168
refl 5164
law 5170
subst 5167 5163 5 5169 5171
addS 5 0
law 5173
subst 5162 5164 6 5172 5174
refl 5156
law 5176
subst 5161 5156 6 5175 5177
subst 5155 5156 5049 5159 5178
refl 5152
law 5180
subst 5154 6 5049 5179 5181
spec 5076 1 5077
subst 5038 94 5048 5183 5040
subst 5021 5152 5050 5182 5184
subst 5021 5050 5046 5151 5185
subst 5047 5018 5046 5186 5040
+ 5044 5054
* 17 201
+ 5189 201
+ 5190 5056
= 5191 1
+ 61 93
+ 1 5193
+ 5043 5194
+ 4979 201
+ 5 5196
+ 5189 5197
= 5198 1
+ 5043 5193
+ 1 5200
+ 5189 5196
+ 5 5202
= 5203 8
+ 5189 4980
+ 5189 1
+ 4979 5206
= 5205 5207
* 93 197
+ 5209 8
+ 5209 1
+ 5 5211
= 5210 5212
all 5213
spec 34 5043 1057
spec 5214 61 5215
spec 5208 93 5216
refl 5201
law 5218
subst 5204 5200 5045 5217 5219
+ 5189 8
+ 5 5206
= 5221 5222
spec 5214 1 5215
spec 5223 5193 5224
subst 5199 5201 5046 5220 5225
+ 93 5054
+ 5043 5227
+ 201 5056
+ 5189 5229
= 5230 5206
= 5229 1
+ 93 61
+ 1 5233
+ 201 4979
+ 5 5235
= 5236 8
spec 5076 61 5077
refl 5234
law 5239
subst 5237 5233 5193 5238 5240
+ 201 8
+ 5 3106
= 5242 5243
+ 197 8
+ 5 4074
= 5245 5246
all 5247
spec 34 93 1057
spec 5248 1 5249
spec 5244 61 5250
subst 5232 5234 5194 5241 5251
refl 5228
law 5253
subst 5231 5227 5194 5252 5254
+ 5190 1
+ 5189 3106
= 5256 5257
+ 5209 5
+ 5259 1
= 5260 5210
all 5261
spec 23 5043 1057
spec 5262 93 5263
spec 5258 5054 5264
subst 5192 5228 5195 5255 5265
subst 5192 5195 5046 5226 5266
+ 5044 4959
+ 5190 4987
= 5269 5256
= 4987 1
= 4987 56
subst 5272 6 5049 5179 4992
subst 5271 5063 5054 5139 5273
refl 5268
law 5275
subst 5270 4959 5054 5274 5276
= 5016 5001
= 5015 1
= 5015 5089
subst 5280 6 5049 5179 5034
subst 5279 5064 5044 5117 5281
refl 4998
law 5283
subst 5278 4850 5044 5282 5284
subst 5017 5268 5188 5277 5285
subst 5017 5188 5046 5267 5286
subst 5017 5046 5018 5187 5287
subst 5017 5018 4999 5042 5288
mp 5000 5014 5289
mp 4960 4997 5290
mp 4934 1057 5291
intro 5292
gen 5293
mp 97 1057 5294
intro 5295
dne 5296
intro 5297
intro 5298
gen 5299
gen 5300
gen 5301
mp 160 4958 5302
intro 5303
+ 5 125
= 5305 0
= 125 0
imp 5306 5307
imp 150 5308
all 5309
= 5002 0
= 0 0
imp 5311 5312
ind 150
intro 3320
mp 5313 5314 5315
= 9 0
nz 8
law 5318
s 18
= 5320 1
+ 17 6
= 1 5322
addS 5 1
law 5324
refl 5305
law 5326
subst 5323 5305 9 5325 5327
subst 5321 5305 0 1057 5328
mp 5317 5319 5329
intro 5330
dne 5331
intro 5332
intro 5333
gen 5334
mp 5310 5316 5335
gen 5336
mp 152 5304 5337
intro 5338
= 223 17
imp 5340 80
all 5341
imp 5342 80
s 201
+ 5344 1
= 5345 93
imp 5346 80
all 5347
imp 5348 80
spec 5347 1 1057
+ 5344 5
= 5351 1
+ 93 5
+ 201 17
= 1 5354
refl 5353
law 5356
subst 5355 5353 17 1057 5357
subst 4109 17 5353 5358 4112
= 5351 3106
+ 51 5048
+ 93 125
+ 201 6
= 1 5363
= 5363 1
+ 93 1018
+ 201 5049
= 5367 1
+ 51 94
+ 51 5019
= 5370 1018
refl 5369
law 5372
subst 5371 94 5048 5183 5373
+ 201 1018
+ 51 3106
= 5375 5376
spec 5248 51 5249
spec 5377 1 5378
subst 5368 5369 5361 5374 5379
= 5363 3106
= 6 1
+ 1 51
spec 15 1 1057
spec 14 51 5384
= 1 5156
= 5156 1
s 5002
= 5164 125
add0 1
law 5390
refl 5388
law 5392
subst 5389 5002 1 5391 5393
addS 1 0
law 5395
subst 5387 5388 125 5394 5396
refl 5383
law 5398
subst 5386 5383 125 5397 5399
subst 5382 5383 1018 5385 5400
refl 5362
law 5402
subst 5381 125 1018 5401 5403
subst 5365 5366 5361 5380 5404
subst 5364 5362 5361 5405 5403
+ 4050 1
+ 4067 5
= 5408 1
+ 4067 1
= 5410 5376
+ 5049 1
+ 51 8
= 5412 5413
all 5414
spec 23 51 1057
spec 5415 93 5416
spec 5411 1 5417
subst 5409 5369 5361 5374 5418
= 5351 13
= 5344 1
+ 93 51
spec 5076 51 5077
+ 201 51
= 1 5424
= 5424 1
s 4968
s 4966
= 5428 125
refl 5427
law 5430
subst 5429 4968 93 4970 5431
addS 93 0
law 5433
subst 5426 5427 222 5432 5434
refl 5422
law 5436
subst 5425 5422 222 5435 5437
subst 5421 5422 4050 5423 5438
refl 223
law 5440
subst 5420 222 4050 5439 5441
subst 5352 5407 5361 5419 5442
subst 5352 5361 5362 5406 5443
subst 5360 125 5 4865 5444
subst 5352 5353 17 5359 5445
mp 5340 5350 5446
intro 5447
mp 5349 1057 5448
intro 5449
gen 5450
mp 128 4833 5451
intro 5452
dne 5453
mp 5343 1057 5454
intro 5455
= 93 1
= 93 94
= 1 4968
add0 17
law 5460
refl 5165
law 5462
subst 5459 5165 17 5461 5463
subst 5458 0 1 4965 5464
subst 5457 25 5 1057 5465
mp 37 1057 5466
intro 5467
dne 5468
mp 5343 1057 5469
intro 5470
mp 124 5456 5471
intro 5472
dne 5473
mp 5343 1057 5474
intro 5475
gen 5476
mp 88 1057 5477
intro 5478
dne 5479
intro 5480
intro 5481
gen 5482
gen 5483
mp 148 5339 5484
intro 5485
imp 144 80
= 8 108
imp 5488 80
all 5489
imp 5490 80
imp 5487 5491
all 5492
imp 138 5493
all 5494
imp 83 80
imp 149 80
all 5497
imp 5498 80
imp 5496 5499
all 5500
ind 138
spec 83 1 1057
mp 83 1057 5503
intro 5504
dne 5505
intro 5506
gen 5507
mp 5501 5502 5508
= 25 222
imp 5510 80
all 5511
imp 5512 80
= 8 5344
imp 5514 80
all 5515
imp 5516 80
= 8 93
imp 5518 80
all 5519
imp 5520 80
spec 115 1 1057
spec 114 17 5522
imp 102 80
spec 4918 1 1057
= 5345 5
imp 5526 80
all 5527
imp 5528 80
= 5345 6
imp 5530 80
all 5531
imp 5532 80
imp 4912 5533
spec 115 17 1057
spec 5534 1 5535
mp 102 5536 1057
subst 5529 125 5 4865 5537
mp 5343 1057 5538
intro 5539
mp 5524 5525 5540
mp 5521 5523 5541
subst 5517 125 5 4865 5542
mp 5513 1057 5543
intro 5544
gen 5545
mp 128 4833 5546
intro 5547
dne 5548
mp 5491 1057 5549
intro 5550
= 8 222
imp 5552 80
all 5553
imp 5554 80
spec 83 6 1057
subst 5555 0 1 4965 5556
mp 5491 1057 5557
intro 5558
mp 124 5551 5559
intro 5560
dne 5561
intro 5562
gen 5563
intro 5564
gen 5565
mp 5495 5509 5566
mp 139 5486 5567
intro 5568
imp 5307 80
= 6 125
imp 5571 80
all 5572
imp 5573 80
imp 5570 5574
imp 130 5575
all 5576
imp 5312 80
= 0 125
imp 5579 80
all 5580
imp 5581 80
imp 5578 5582
ind 130
mp 5312 1057 3320
intro 5585
dne 5586
intro 5587
mp 5583 5584 5588
= 125 125
spec 5572 1 1057
refl 125
law 5592
mp 5590 5591 5593
intro 5594
intro 5595
intro 5596
gen 5597
mp 5577 5589 5598
mp 131 5569 5599
intro 5600
nz 1
law 5602
= 5305 5163
+ 1 6
= 5605 5002
= 6 0
imp 5606 5607
+ 1 108
= 5609 13
= 108 5
imp 5610 5611
all 5612
spec 46 125 1057
spec 5613 0 5614
spec 5608 5 5615
= 5322 1
+ 108 5
= 5618 1
= 1 5165
refl 5163
law 5621
subst 5620 5163 5 5169 5622
subst 5619 5 5163 5623 1057
+ 51 13
= 1 5618
+ 4057 5
= 5627 1
+ 51 18
= 5629 1018
spec 5157 1 5158
refl 5413
law 5632
subst 5630 8 13 5631 5633
+ 4057 1
+ 51 25
= 5635 5636
spec 5415 5 5416
spec 5637 1 5638
subst 5628 5413 5625 5634 5639
= 5618 13
refl 7
law 5642
subst 5641 6 5049 5179 5643
subst 5619 5412 5625 5640 5644
subst 5626 7 5625 5645 5643
+ 5 1018
+ 17 5049
= 5648 1
+ 17 1018
= 5650 5636
+ 93 8
+ 5 94
= 5652 5653
all 5654
spec 34 5 1057
spec 5655 51 5656
spec 5651 1 5657
subst 5649 5413 5625 5634 5658
= 5322 25
subst 5660 125 1018 5401 5327
subst 5617 5647 5625 5659 5661
subst 5617 5625 7 5646 5662
subst 5617 7 5163 5624 5663
mp 5604 5616 5664
mp 5307 5603 5665
mp 80 1057 5666
intro 5667
gen 5668
mp 119 1057 5669
intro 5670
dne 5671
intro 5672
gen 5673
mp 122 5601 5674
intro 5675
= 223 108
imp 5677 80
all 5678
imp 5679 80
spec 5678 1 1057
+ 222 5
= 5682 125
= 1 5353
refl 25
law 5685
subst 5684 25 5 1057 5686
subst 4862 5 25 5687 4864
= 5682 1
+ 51 42
s 25
s 5353
= 1 5692
= 5692 1
+ 42 51
+ 5 93
+ 5696 51
= 5697 1
+ 1 4057
= 5647 5413
spec 34 1 1057
spec 33 51 5701
spec 5700 17 5702
+ 1 5160
+ 5 5422
= 5705 8
= 94 5048
spec 15 17 1057
spec 5707 51 5708
refl 5704
law 5710
subst 5706 5160 4057 5709 5711
+ 5696 1
= 5713 5653
spec 22 17 5060
spec 5714 51 5715
subst 5698 5704 5699 5712 5716
subst 5698 5699 5690 5703 5717
s 42
= 1 5697
+ 42 0
s 5721
+ 5696 0
s 5723
= 5724 125
add0 42
law 5726
refl 5722
law 5728
subst 5725 5721 42 5727 5729
addS 42 0
law 5731
subst 5698 5722 5719 5730 5732
refl 5695
law 5734
subst 5720 5695 5719 5733 5735
= 5692 125
spec 5707 1 5708
refl 5691
law 5739
subst 5737 25 42 5738 5740
subst 5694 5719 5695 5736 5741
subst 5694 5695 5690 5718 5742
subst 5693 5691 5690 5743 5740
+ 4050 5
= 5745 1
+ 51 5353
= 5747 1018
refl 5636
law 5749
subst 5748 25 42 5738 5750
= 5407 5369
spec 5415 17 5416
spec 5752 1 5753
subst 5746 5636 5690 5751 5754
= 5682 13
= 222 1
= 1 5422
= 5422 1
= 5427 125
refl 5166
law 5761
subst 5760 5165 17 5461 5762
addS 17 0
law 5764
subst 5759 5166 108 5763 5765
refl 5160
law 5767
subst 5758 5160 108 5766 5768
subst 5757 5160 4057 5709 5769
refl 109
law 5771
subst 5756 108 4057 5770 5772
subst 5689 5635 5690 5755 5773
subst 5689 5690 5691 5744 5774
subst 5683 25 5 5688 5775
mp 110 5681 5776
intro 5777
mp 5680 1057 5778
intro 5779
gen 5780
mp 88 1057 5781
intro 5782
dne 5783
intro 5784
gen 5785
gen 5786
mp 116 5676 5787
intro 5788
= 4074 93
imp 5790 80
all 5791
imp 5792 80
= 5242 17
spec 5791 8 1057
+ 197 18
= 5796 1
= 1 5019
refl 94
law 5799
subst 5798 94 17 1057 5800
subst 4109 17 94 5801 4112
= 5796 13
= 1 201
+ 197 17
= 1 5805
refl 5019
law 5807
subst 5806 5019 93 1057 5808
refl 93
law 5810
subst 5804 93 5019 5809 5811
+ 1 5051
+ 5019 1
+ 5805 5
= 1 5815
= 5815 1
+ 5051 1
+ 17 197
+ 5819 5
= 5820 1
+ 5 5075
spec 5655 1 5656
spec 32 201 5823
+ 197 5
+ 17 5825
= 5826 25
+ 1 197
= 4074 5828
spec 15 201 1057
spec 5829 1 5830
refl 5243
law 5832
subst 5827 3106 5075 5831 5833
+ 5819 1
+ 17 4074
= 5835 5836
+ 5353 1
= 5838 5652
all 5839
spec 23 5 1057
spec 5840 201 5841
spec 5837 1 5842
subst 5821 5243 5822 5834 5843
subst 5821 5822 5813 5824 5844
= 5815 13
spec 5829 5 5830
refl 5814
law 5848
subst 5846 5019 5051 5847 5849
subst 5817 5818 5813 5845 5850
subst 5816 5814 5813 5851 5849
+ 201 13
+ 5 17
+ 197 5854
= 5855 1
+ 1 5019
+ 5 5805
= 5858 8
refl 5857
law 5860
subst 5859 5019 5051 5847 5861
+ 196 8
+ 196 1
+ 5 5864
= 5863 5865
all 5866
spec 34 201 1057
spec 5867 1 5868
spec 5247 5 5869
subst 5856 5857 5813 5862 5870
= 5796 4074
refl 5242
law 5873
subst 5872 8 13 5631 5874
subst 5797 5853 5813 5871 5875
subst 5797 5813 5814 5852 5876
subst 5803 5019 93 5812 5877
subst 5797 94 17 5802 5878
mp 5794 5795 5879
intro 5880
mp 5793 1057 5881
intro 5882
gen 5883
mp 97 1057 5884
intro 5885
dne 5886
mp 4900 1057 5887
intro 5888
gen 5889
mp 97 1057 5890
intro 5891
dne 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
mp 107 5789 5898
intro 5899
= 5163 1
spec 87 0 1057
= 5165 1
subst 5903 5 1 1057 5169
mp 5901 5902 5904
intro 5905
intro 5906
gen 5907
gen 5908
mp 92 5900 5909
intro 5910
spec 81 1 1057
spec 3 1 1057
mp 3 5912 5913
intro 5914
gen 5915
mp 84 5911 5916
intro 5917
* 272 5
= 5919 1
* 1 18
* 5 272
= 5922 1
* 1 17
+ 5924 61
+ 5043 4979
= 5926 1
+ 67 61
+ 5080 4979
+ 5080 1
= 5929 5930
spec 63 1 1057
spec 62 5 5932
refl 5928
law 5934
subst 5931 61 56 5933 5935
= 5926 5127
spec 62 17 5932
refl 5925
law 5939
subst 5937 5924 67 5938 5940
subst 5927 5928 74 5936 5941
* 5 94
+ 5043 56
= 5943 5944
spec 70 17 5136
spec 5945 5 5946
subst 5923 5925 74 5942 5947
* 272 1
* 1 272
= 5949 5950
spec 63 18 1057
spec 5951 1 5952
subst 5920 5921 74 5948 5953
gen 5954
gen 5955
gen 5956
mp 78 5918 5957
intro 5958
* 17 5305
+ 66 153
= 5960 5961
imp 69 5962
all 5963
* 5 5002
* 5 0
+ 56 5966
= 5965 5967
ind 69
* 17 5163
= 5970 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5974 5975
* 17 0
= 1 5977
mul0 5
law 5979
refl 5966
law 5981
subst 5978 5966 0 5980 5982
refl 5973
law 5984
subst 5976 0 5966 5983 5985
= 1 5974
add0 56
law 5988
subst 5987 5973 56 5989 5985
subst 5972 5973 5967 5986 5990
= 5970 67
refl 5965
law 5993
subst 5992 5002 1 5391 5994
subst 5971 56 5967 5991 5995
mp 5968 5969 5996
* 93 5322
= 5998 1
* 17 9
* 93 5320
= 6001 1
+ 65 17
* 93 18
+ 6004 93
= 6005 1
+ 68 17
+ 281 5080
+ 6008 93
= 6009 1
+ 67 17
+ 66 6011
+ 5080 93
+ 281 6013
+ 281 1
= 6014 6015
mulS 17 1
law 6017
subst 4923 153 6011 6018 4867
refl 6012
law 6020
subst 6016 6011 153 6019 6021
+ 6008 1
+ 281 5930
= 6023 6024
* 201 93
+ 6026 5
+ 6027 1
+ 6026 8
= 6028 6029
all 6030
spec 23 66 1057
spec 6031 67 6032
spec 6025 17 6033
subst 6010 6012 5961 6022 6034
= 6005 5048
refl 6003
law 6037
subst 6036 65 68 1057 6038
subst 6006 6007 5961 6035 6039
mulS 17 8
law 6041
subst 6002 6003 5961 6040 6042
= 5998 4860
refl 5960
law 6045
subst 6044 5305 9 5325 6046
subst 5999 6000 5961 6043 6047
intro 6048
gen 6049
mp 5964 5997 6050
gen 6051
gen 6052
mp 72 5959 6053
intro 6054
* 125 5
= 154 6056
imp 62 6057
all 6058
* 1 0
= 6060 48
ind 62
= 5966 1
* 0 5
= 1 6064
spec 49 1 1057
refl 48
law 6067
subst 6065 48 0 6066 6068
mul0 1
law 6070
subst 6063 0 48 6069 6071
mp 6061 6062 6072
= 5022 1
+ 56 5
+ 66 17
= 6076 1
+ 61 5
* 6 17
= 1 6079
spec 59 1 1057
spec 58 5 6081
refl 6056
law 6083
subst 6080 6056 6078 6082 6084
= 6076 42
refl 6075
law 6087
subst 6086 56 61 1057 6088
subst 6077 6078 6056 6085 6089
mulS 5 1
law 6091
subst 6074 6075 6056 6090 6092
intro 6093
gen 6094
mp 6059 6073 6095
gen 6096
mp 64 6055 6097
intro 6098
* 6 125
+ 154 125
= 6100 6101
imp 58 6102
all 6103
* 125 0
+ 6060 0
= 6105 6106
ind 58
* 6 0
= 6109 1
+ 5966 0
= 1 6111
add0 6060
law 6113
refl 6106
law 6115
subst 6112 6106 6060 6114 6116
= 1 5966
refl 6060
law 6119
subst 6118 6060 0 6071 6120
subst 389 6060 6106 6117 6121
mul0 125
law 6123
subst 6110 0 6106 6122 6124
mp 6107 6108 6125
* 108 6
= 6127 1
+ 55 6
* 108 5
+ 6130 108
= 6131 1
+ 57 6
+ 66 5
+ 6134 108
= 6135 1
+ 57 5
s 6137
+ 6134 17
s 6139
= 6140 1
+ 6075 1
s 6142
+ 6076 5
s 6144
= 6145 1
+ 6075 125
+ 6076 6
= 6148 5605
= 1 5022
refl 154
law 6151
subst 6150 154 6075 6092 6152
refl 6147
law 6154
subst 6149 6075 154 6153 6155
= 1 6148
addS 6075 1
law 6158
subst 6157 6147 6143 6159 6155
subst 6146 6147 6101 6156 6160
= 6140 125
+ 6134 1
+ 5975 5
= 6163 6164
+ 281 5
+ 6166 1
+ 6015 5
= 6167 6168
all 6169
spec 29 56 1057
spec 6170 1 6171
spec 6165 5 6172
refl 6138
law 6174
subst 6162 6137 6142 6173 6175
subst 6141 6143 6101 6161 6176
addS 57 5
law 6178
subst 6136 6138 6101 6177 6179
= 6131 5609
refl 6129
law 6182
subst 6181 55 57 1057 6183
subst 6132 6133 6101 6180 6184
mulS 6 1
law 6186
subst 6128 6129 6101 6185 6187
intro 6188
gen 6189
mp 6104 6126 6190
gen 6191
mp 60 6099 6192
intro 6193
= 5125 1
+ 6060 1
+ 5966 5
= 6197 1
= 6197 13
refl 6196
law 6200
subst 6199 6060 0 6071 6201
subst 6198 2 1 5913 6202
mulS 1 0
law 6204
subst 6195 6196 1 6203 6205
gen 6206
mp 54 6194 6207
intro 6208
= 4835 0
imp 49 6210
all 6211
* 0 0
= 6213 0
ind 49
mul0 0
law 6216
mp 6214 6215 6217
= 4853 1
+ 48 0
+ 6064 0
= 6221 1
add0 48
law 6223
subst 6222 48 0 1057 6224
mulS 0 1
law 6226
subst 6219 6220 0 6225 6227
intro 6228
gen 6229
mp 6212 6218 6230
mp 50 6209 6231
intro 6232
= 94 25
imp 6234 4934
= 3106 8
imp 6236 1732
all 6237
spec 40 17 1057
spec 6238 5 6239
spec 6235 1 6240
= 5353 1
= 5696 1
spec 14 5 5384
subst 6243 13 8 6244 1057
subst 6242 42 8 6245 5738
mp 36 6241 6246
intro 6247
gen 6248
gen 6249
gen 6250
mp 47 6233 6251
intro 6252
+ 17 125
= 6254 5305
imp 6255 37
imp 38 6256
all 6257
= 5163 5002
imp 6259 85
ind 38
= 17 1
subst 5903 5002 1 5391 1057
subst 6262 5163 1 6263 5623
intro 6264
mp 6260 6261 6265
= 5691 9
inj 25 8
law 6268
+ 93 6
= 6270 1
subst 6271 5305 9 5325 1057
= 1 6270
addS 17 1
law 6274
refl 6254
law 6276
subst 6273 6254 5691 6275 6277
subst 5694 6254 9 6272 6278
mp 6267 6269 6279
mp 36 1057 6280
intro 6281
intro 6282
gen 6283
mp 6258 6266 6284
gen 6285
gen 6286
mp 41 6253 6287
intro 6288
+ 93 18
= 6290 1
+ 272 5
= 6292 1
+ 5854 1
+ 17 93
+ 6295 1
+ 17 94
= 6296 6297
spec 5840 17 5841
spec 6298 1 6299
= 6292 13
spec 5707 5 5708
refl 19
law 6303
subst 6301 18 5854 6302 6304
subst 6293 6294 31 6300 6305
= 1 6292
+ 272 1
+ 93 25
= 6308 6309
= 5814 5242
all 6311
spec 23 17 1057
spec 6312 5 6313
spec 6310 1 6314
subst 6307 19 20 6315 6304
subst 6291 19 31 6306 6316
gen 6317
gen 6318
gen 6319
mp 35 6289 6320
intro 6321
+ 17 13
+ 5353 17
= 1 6324
spec 6312 1 6313
spec 5839 5 6326
refl 26
law 6328
subst 6325 26 6323 6327 6329
= 6290 94
refl 20
law 6332
subst 6331 8 13 5631 6333
subst 6291 6323 26 6330 6334
subst 6293 20 26 6335 6315
gen 6336
gen 6337
gen 6338
mp 30 6322 6339
intro 6340
+ 18 125
+ 17 5305
= 6342 6343
imp 21 6344
all 6345
+ 8 0
+ 5 5002
= 6347 6348
ind 21
+ 18 0
= 6351 1
= 18 25
= 1 5163
refl 5002
law 6355
subst 6354 5002 1 5391 6356
refl 8
law 6358
subst 6353 1 5002 6357 6359
add0 8
law 6361
subst 6352 8 6348 6360 6362
mp 6349 6350 6363
+ 272 6
= 6365 1
s 19
s 6292
= 6368 1
s 20
s 6290
= 6371 1
+ 17 9
+ 93 5320
= 6374 94
refl 6373
law 6376
subst 6375 9 5305 5328 6377
= 1 6374
addS 17 8
law 6380
subst 6379 6373 6370 6381 6377
subst 6372 6373 6343 6378 6382
= 6368 125
refl 6367
law 6385
subst 6384 19 20 1057 6386
subst 6369 6370 6343 6383 6387
addS 18 1
law 6389
subst 6366 6367 6343 6388 6390
intro 6391
gen 6392
mp 6346 6364 6393
gen 6394
gen 6395
mp 24 6341 6396
intro 6397
+ 125 5
= 5305 6399
imp 14 6400
all 6401
= 5002 2
ind 14
+ 0 5
= 1 6405
refl 2
law 6407
subst 6406 2 1 5913 6408
subst 5901 1 2 6409 5391
mp 6403 6404 6410
s 13
+ 6 17
= 1 6413
spec 11 1 1057
spec 10 5 6415
refl 6399
law 6417
subst 6414 6399 6412 6416 6418
= 5320 125
refl 9
law 6421
subst 6420 8 13 1057 6422
subst 5321 6412 6399 6419 6423
subst 5617 9 6399 6424 5325
intro 6425
gen 6426
mp 6402 6411 6427
gen 6428
mp 16 6398 6429
intro 6430
+ 6 125
s 5305
= 6432 6433
imp 10 6434
all 6435
+ 125 0
= 6437 5388
ind 10
+ 6 0
= 6440 1
subst 5571 1 5002 6357 5593
add0 125
law 6443
subst 6441 125 5388 6442 6444
mp 6438 6439 6445
+ 108 6
= 6447 1
s 7
s 5618
= 6450 1
s 9
s 5320
= 6453 125
refl 6452
law 6455
subst 6454 9 5305 5328 6456
= 6450 125
refl 6449
law 6459
subst 6458 7 9 1057 6460
subst 6451 6452 6433 6457 6461
addS 6 1
law 6463
subst 6448 6449 6433 6462 6464
intro 6465
gen 6466
mp 6436 6446 6467
gen 6468
mp 12 6431 6469
intro 6470
+ 0 125
= 6472 125
imp 3 6473
all 6474
= 173 0
ind 3
add0 0
law 6478
mp 6476 6477 6479
+ 0 6
= 6481 1
s 2
s 6405
= 6484 125
refl 6483
law 6486
subst 6485 2 1 1057 6487
addS 0 1
law 6489
subst 6482 6483 125 6488 6490
intro 6491
gen 6492
mp 6475 6480 6493
mp 4 6471 6494"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((n2 + n3) + n11) = (n7 + n8)) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n12 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ ((Nat.succ 0) + n9)) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, ((((n2 + n3) + n12) = (n8 + n9)) → False)) → False)))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n6)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((n2 + n3) + n11) = (n7 + n8)))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ 0) + n9)) + n12) = n8)) → (∃ n12 : Nat, (((n2 + n3) + n12) = (n8 + n9)))))))))))))))))))))))))) :=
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
