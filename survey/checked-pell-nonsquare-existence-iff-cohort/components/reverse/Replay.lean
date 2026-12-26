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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
v n2
* 11 11
= 10 12
v n1
= 3 14
imp 15 6
all 16
imp 17 6
* 14 14
* 2 2
* 10 20
+ 21 1
= 19 22
imp 23 6
imp 18 24
imp 13 25
imp 9 26
all 27
all 28
all 29
all 30"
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
= 7 17
imp 198 89
all 199
imp 200 89
imp 186 201
all 202
all 203
+ 51 1
= 205 17
imp 206 89
all 207
imp 208 89
= 205 5
imp 210 89
all 211
imp 212 89
= 205 69
imp 214 89
all 215
imp 216 89
imp 213 217
imp 209 218
all 219
all 220
* 5 5
* 70 70
+ 223 51
= 222 224
s 143
+ 226 1
= 227 17
imp 228 89
all 229
imp 230 89
* 143 143
+ 232 51
s 233
+ 234 1
= 235 233
imp 236 89
all 237
imp 238 89
hyp
spec 167 224 240
* 17 17
+ 242 1
= 243 233
imp 244 89
all 245
imp 246 89
= 235 242
imp 248 89
all 249
imp 250 89
* 141 141
+ 252 51
s 253
+ 254 1
* 107 107
= 255 256
imp 257 89
all 258
imp 259 89
+ 256 1
= 261 5
imp 262 89
all 263
imp 264 89
= 255 5
imp 266 89
all 267
imp 268 89
imp 265 269
imp 260 270
v n5
* 272 107
* 273 273
+ 274 51
s 275
+ 276 1
= 277 17
imp 278 89
all 279
imp 280 89
= 277 5
imp 282 89
all 283
imp 284 89
imp 103 285
imp 281 286
all 287
s 224
spec 120 289 240
spec 288 222 290
spec 271 224 291
* 226 226
+ 293 1
= 294 242
imp 295 89
all 296
imp 297 89
= 235 293
imp 299 89
all 300
imp 301 89
s 141
* 303 303
= 255 304
imp 305 89
all 306
imp 307 89
+ 304 1
= 309 5
imp 310 89
all 311
imp 312 89
imp 313 269
imp 308 314
s 70
* 316 316
spec 288 317 290
spec 315 222 318
+ 233 51
+ 320 1
= 321 293
imp 322 89
all 323
imp 324 89
= 235 320
imp 326 89
all 327
imp 328 89
+ 253 51
= 255 330
imp 331 89
all 332
imp 333 89
+ 330 1
= 335 5
imp 336 89
all 337
imp 338 89
imp 339 269
imp 334 340
+ 224 51
spec 288 342 290
spec 341 317 343
= 289 342
= 234 1
imp 346 269
spec 105 289 240
spec 347 342 348
* 1 242
* 1 350
+ 51 351
+ 51 352
= 1 320
= 320 1
+ 352 51
* 5 256
* 5 357
+ 51 358
+ 359 51
= 360 1
+ 351 51
+ 51 362
+ 358 51
+ 51 364
= 365 205
+ 358 1
+ 1 358
= 367 368
spec 15 351 240
spec 369 51 370
refl 363
law 372
subst 366 362 352 371 373
+ 359 1
+ 51 367
= 375 376
+ 51 5
+ 378 1
+ 51 8
= 379 380
all 381
spec 23 51 240
spec 382 351 383
spec 377 51 384
subst 361 363 353 374 385
+ 1 51
= 320 387
= 233 1
= 233 387
= 232 1
* 1 17
* 392 392
* 5 107
* 394 394
= 395 1
* 17 392
* 1 397
* 107 394
* 5 399
= 400 59
= 399 1
* 392 17
* 394 1
* 107 1
* 5 405
= 404 406
spec 86 1 240
spec 85 17 408
spec 407 17 409
* 70 17
* 143 107
* 1 107
= 412 413
= 405 413
spec 66 17 240
spec 415 1 416
refl 411
law 418
subst 414 70 392 417 419
= 1 412
* 143 1
* 107 59
= 422 423
* 122 5
* 425 1
* 122 59
= 426 427
all 428
spec 86 17 240
spec 429 1 430
spec 424 17 431
subst 421 411 397 432 419
subst 402 411 403 420 433
subst 402 403 350 410 434
refl 398
law 436
subst 401 397 350 435 437
spec 407 392 409
subst 396 398 351 438 439
* 392 70
* 394 143
= 442 404
refl 441
law 444
subst 443 70 392 417 445
* 1 143
= 232 447
refl 223
law 449
subst 448 70 392 417 450
subst 391 441 393 446 451
subst 391 393 351 440 452
refl 224
law 454
subst 390 223 351 453 455
subst 389 362 352 371 456
refl 342
law 458
subst 388 224 352 457 459
subst 355 356 353 386 460
subst 354 342 353 461 459
s 352
= 1 360
+ 352 0
s 465
+ 359 0
s 467
= 468 179
add0 352
law 470
refl 466
law 472
subst 469 465 352 471 473
addS 352 0
law 475
subst 361 466 463 474 476
refl 356
law 478
subst 464 356 463 477 479
= 234 179
refl 289
law 482
subst 481 224 352 457 483
subst 346 463 356 480 484
subst 346 356 353 386 485
subst 346 353 342 462 486
mp 345 349 487
mp 329 344 488
s 51
* 490 143
+ 233 491
+ 492 1
= 493 293
imp 494 89
all 495
imp 496 89
= 321 492
imp 498 89
all 499
imp 500 89
* 490 141
+ 253 502
= 335 503
imp 504 89
all 505
imp 506 89
+ 503 1
= 508 5
imp 509 89
all 510
imp 511 89
imp 512 339
imp 507 513
+ 275 51
+ 515 1
= 516 17
imp 517 89
all 518
imp 519 89
= 516 5
imp 521 89
all 522
imp 523 89
imp 103 524
imp 520 525
all 526
* 490 70
+ 224 528
spec 120 342 240
spec 527 529 530
spec 514 317 531
= 205 491
imp 533 89
all 534
imp 535 89
+ 233 1
= 537 233
imp 538 89
all 539
imp 540 89
+ 253 1
= 542 253
imp 543 89
all 544
imp 545 89
+ 253 5
= 335 547
imp 548 89
all 549
imp 550 89
imp 213 551
imp 546 552
+ 275 1
= 554 275
imp 555 89
all 556
imp 557 89
+ 275 17
+ 559 1
+ 275 5
= 560 561
imp 562 89
all 563
imp 564 89
imp 103 565
imp 558 566
all 567
v n6
* 569 122
* 570 570
+ 571 51
+ 572 1
= 573 107
imp 574 89
all 575
imp 576 89
+ 572 17
+ 578 1
= 579 130
imp 580 89
all 581
imp 582 89
imp 103 583
imp 577 584
all 585
all 586
spec 139 224 240
spec 587 224 588
spec 568 51 589
spec 553 528 590
spec 92 224 240
mp 541 591 592
+ 143 1
= 594 491
imp 595 89
all 596
imp 597 89
= 205 143
imp 599 89
all 600
imp 601 89
= 205 141
imp 603 89
all 604
imp 605 89
= 142 5
imp 607 89
all 608
imp 609 89
imp 610 213
imp 606 611
imp 103 213
imp 209 613
all 614
spec 120 51 240
spec 615 70 616
spec 612 528 617
= 205 107
imp 619 89
all 620
imp 621 89
= 205 122
imp 623 89
all 624
imp 625 89
= 205 425
imp 627 89
all 628
imp 629 89
imp 213 630
imp 626 631
spec 220 17 240
spec 632 1 633
= 0 17
imp 635 89
= 2 107
imp 637 89
all 638
imp 639 89
= 0 1
imp 641 89
imp 642 213
imp 97 643
spec 196 0 240
spec 644 17 645
spec 97 17 240
mp 640 646 647
= 0 107
imp 213 642
spec 175 0 240
spec 650 107 651
mp 626 652 240
= 1 122
= 122 1
* 1 1
= 656 0
= 1 107
refl 0
law 659
subst 177 0 17 240 660
refl 17
law 662
subst 658 17 0 661 663
mul0 0
law 665
subst 657 0 17 664 666
subst 655 242 0 667 240
refl 107
law 669
subst 654 107 0 668 670
mp 649 653 671
intro 672
mp 636 648 673
mp 622 634 674
mp 213 675 240
mp 602 618 676
* 51 143
+ 678 1
= 679 491
imp 680 89
all 681
imp 682 89
= 594 678
imp 684 89
all 685
imp 686 89
* 51 141
= 142 688
imp 689 89
all 690
imp 691 89
+ 688 1
= 693 5
imp 694 89
all 695
imp 696 89
imp 697 610
imp 692 698
+ 273 1
= 700 17
imp 701 89
all 702
imp 703 89
= 700 5
imp 705 89
all 706
imp 707 89
imp 103 708
imp 704 709
all 710
* 51 70
spec 120 70 240
spec 711 712 713
spec 699 528 714
= 70 712
= 143 1
imp 717 610
spec 105 70 240
spec 718 712 719
= 1 678
= 678 1
* 51 392
spec 56 392 240
= 678 55
refl 712
law 726
subst 725 70 392 417 727
subst 722 723 392 724 728
subst 721 712 392 729 727
subst 717 392 712 730 417
mp 716 720 731
mp 687 715 732
+ 491 1
= 734 491
imp 735 89
all 736
imp 737 89
= 693 502
imp 739 89
all 740
imp 741 89
+ 502 1
= 743 5
imp 744 89
all 745
imp 746 89
imp 747 697
imp 742 748
* 51 273
+ 750 1
= 751 17
imp 752 89
all 753
imp 754 89
= 751 5
imp 756 89
all 757
imp 758 89
imp 103 759
imp 755 760
all 761
spec 120 712 240
spec 762 528 763
spec 749 528 764
= 594 143
imp 766 89
all 767
imp 768 89
= 205 490
imp 770 89
all 771
imp 772 89
* 490 5
= 693 774
imp 775 89
all 776
imp 777 89
imp 610 778
imp 773 779
* 51 17
+ 781 1
= 782 774
imp 783 89
all 784
imp 785 89
imp 103 786
imp 773 787
all 788
= 782 143
imp 790 89
all 791
imp 792 89
imp 103 793
imp 622 794
all 795
all 796
spec 152 51 240
spec 797 490 798
spec 789 70 799
spec 780 70 800
+ 51 51
= 802 490
spec 771 51 240
= 1 490
= 1 802
= 802 1
+ 51 0
s 808
= 809 179
add0 51
law 811
refl 809
law 813
subst 810 808 51 812 814
addS 51 0
law 816
subst 807 809 490 815 817
refl 802
law 819
subst 806 802 490 818 820
refl 490
law 822
subst 805 490 802 821 823
mp 803 804 824
intro 825
mp 773 801 826
spec 92 70 240
mp 769 827 828
mp 683 765 829
= 528 528
= 491 1
imp 832 747
spec 105 528 240
spec 833 528 834
refl 528
law 836
mp 831 835 837
mp 738 830 838
mp 683 733 839
mp 598 677 840
mp 536 593 841
mp 501 532 842
= 529 317
= 492 1
imp 845 512
spec 105 529 240
spec 846 317 847
+ 392 392
+ 351 849
+ 51 850
= 1 293
= 293 1
+ 51 392
* 854 854
+ 51 394
* 856 856
= 857 1
+ 351 392
+ 854 859
+ 358 394
+ 856 861
= 862 1
+ 392 859
+ 51 864
+ 394 861
+ 51 866
= 867 205
+ 394 367
+ 394 1
+ 358 870
= 869 871
* 17 122
+ 873 8
+ 873 1
+ 5 875
= 874 876
all 877
spec 34 392 240
spec 878 351 879
spec 872 392 880
refl 865
law 882
subst 868 864 850 881 883
+ 856 1
+ 51 870
= 885 886
spec 382 392 383
spec 887 859 888
subst 863 865 851 884 889
* 51 854
* 392 854
+ 891 892
* 51 856
* 394 856
+ 894 895
= 896 1
+ 854 892
+ 856 895
= 899 885
= 895 1
+ 392 351
+ 1 394
= 870 903
spec 15 392 240
spec 904 351 905
* 392 51
+ 907 393
* 394 51
+ 909 395
= 910 1
+ 392 393
+ 394 395
= 913 870
refl 912
law 915
subst 914 393 351 440 916
+ 1 395
= 910 918
spec 53 392 240
refl 908
law 921
subst 919 907 392 920 922
subst 911 912 902 917 923
* 394 205
+ 909 404
= 925 926
* 873 8
* 873 5
* 873 1
+ 929 930
= 928 931
all 932
spec 74 392 240
spec 933 51 934
spec 927 392 935
subst 901 908 902 924 936
subst 901 902 859 906 937
refl 898
law 939
subst 900 892 859 938 940
+ 1 895
= 896 942
= 894 1
* 51 51
+ 945 723
* 51 394
+ 945 947
= 948 1
+ 51 723
+ 51 947
= 951 205
refl 950
law 953
subst 952 723 392 724 954
+ 1 947
= 948 956
spec 56 51 240
refl 946
law 959
subst 957 945 51 958 960
subst 949 950 854 955 961
* 51 205
+ 945 55
= 963 964
* 51 8
* 51 5
+ 967 55
= 966 968
all 969
spec 74 51 240
spec 970 51 971
spec 965 392 972
subst 944 946 854 962 973
refl 893
law 975
subst 943 891 854 974 976
subst 897 898 860 941 977
* 856 1
+ 55 404
= 979 980
* 378 1
+ 55 59
= 982 983
all 984
spec 80 51 240
spec 985 392 986
spec 981 854 987
subst 858 893 860 978 988
subst 858 860 851 890 989
* 854 316
* 856 226
= 992 979
= 226 1
+ 392 51
spec 904 51 905
s 392
+ 394 51
= 1 998
= 998 1
+ 392 0
s 1001
+ 394 0
s 1003
= 1004 179
add0 392
law 1006
refl 1002
law 1008
subst 1005 1001 392 1007 1009
addS 392 0
law 1011
subst 1000 1002 997 1010 1012
refl 995
law 1014
subst 999 995 997 1013 1015
= 226 179
refl 316
law 1018
subst 1017 70 392 417 1019
subst 994 997 995 1016 1020
subst 994 995 854 996 1021
refl 991
law 1023
subst 993 316 854 1022 1024
* 1 226
= 293 1026
refl 317
law 1028
subst 1027 316 854 1022 1029
subst 853 991 855 1025 1030
subst 853 855 851 990 1031
subst 852 317 851 1032 1029
+ 352 849
spec 377 849 384
+ 352 528
+ 359 491
= 1037 375
* 802 392
* 802 394
= 1040 1
+ 723 723
+ 947 947
= 1043 1
+ 392 723
+ 394 947
= 1046 870
refl 1045
law 1048
subst 1047 723 392 724 1049
= 1043 956
refl 1042
law 1052
subst 1051 723 392 724 1053
subst 1044 1045 849 1050 1054
* 802 1
+ 55 55
= 1056 1057
spec 985 51 986
spec 1058 392 1059
subst 1041 1042 849 1055 1060
* 802 70
* 802 143
= 1063 1056
refl 1062
law 1065
subst 1064 70 392 417 1066
= 491 447
subst 1068 490 802 821 837
subst 832 1062 1039 1067 1069
subst 832 1039 849 1061 1070
refl 1036
law 1072
subst 1038 528 849 1071 1073
+ 1 491
= 492 1075
refl 529
law 1077
subst 1076 224 352 457 1078
subst 845 1036 1034 1074 1079
subst 845 1034 851 1035 1080
subst 845 851 317 1033 1081
mp 844 848 1082
mp 497 843 1083
mp 325 489 1084
mp 302 319 1085
+ 303 1
= 1087 107
imp 1088 89
all 1089
imp 1090 89
= 1087 5
imp 1092 89
all 1093
imp 1094 89
= 309 143
imp 1096 89
all 1097
imp 1098 89
imp 1095 1099
imp 1091 1100
s 273
+ 1102 1
= 1103 122
imp 1104 89
all 1105
imp 1106 89
* 1102 17
+ 1108 1
= 1109 425
imp 1110 89
all 1111
imp 1112 89
imp 103 1113
imp 1107 1114
all 1115
s 570
+ 1117 1
= 1118 107
imp 1119 89
all 1120
imp 1121 89
* 1117 17
+ 1123 1
= 1124 143
imp 1125 89
all 1126
imp 1127 89
imp 103 1128
imp 1122 1129
all 1130
all 1131
spec 152 316 240
spec 1132 5 1133
spec 1116 316 1134
spec 1101 5 1135
mp 231 1136 240
mp 231 1137 240
mp 298 1086 1138
mp 251 292 1139
= 242 1
imp 1141 265
spec 105 222 240
spec 1142 224 1143
mp 225 1144 240
mp 247 1140 1145
mp 239 241 1146
intro 1147
dne 1148
intro 1149
= 25 143
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 116 89
= 7 107
imp 1157 89
all 1158
imp 1159 89
imp 1156 1160
spec 203 5 240
spec 1161 70 1162
s 232
+ 1164 1
= 1165 232
imp 1166 89
all 1167
imp 1168 89
spec 167 223 240
= 243 232
imp 1171 89
all 1172
imp 1173 89
= 1165 242
imp 1175 89
all 1176
imp 1177 89
s 252
+ 1179 1
= 1180 256
imp 1181 89
all 1182
imp 1183 89
= 1180 5
imp 1185 89
all 1186
imp 1187 89
imp 265 1188
imp 1184 1189
s 274
+ 1191 1
= 1192 17
imp 1193 89
all 1194
imp 1195 89
= 1192 5
imp 1197 89
all 1198
imp 1199 89
imp 103 1200
imp 1196 1201
all 1202
s 223
spec 120 1204 240
spec 1203 222 1205
spec 1190 223 1206
= 537 242
imp 1208 89
all 1209
imp 1210 89
= 1165 233
imp 1212 89
all 1213
imp 1214 89
= 1180 253
imp 1216 89
all 1217
imp 1218 89
= 542 5
imp 1220 89
all 1221
imp 1222 89
imp 1223 1188
imp 1219 1224
spec 1203 224 1205
spec 1225 222 1226
= 1204 224
= 1164 1
imp 1229 1188
spec 105 1204 240
spec 1230 224 1231
= 1 233
subst 1233 224 352 457 455
s 351
= 1 364
= 364 1
+ 351 0
s 1238
+ 358 0
s 1240
= 1241 179
add0 351
law 1243
refl 1239
law 1245
subst 1242 1238 351 1244 1246
addS 351 0
law 1248
subst 1237 1239 1235 1247 1249
refl 362
law 1251
subst 1236 362 1235 1250 1252
= 1164 179
refl 1204
law 1255
subst 1254 223 351 453 1256
subst 1229 1235 362 1253 1257
subst 1229 362 352 371 1258
subst 1229 352 224 1234 1259
mp 1228 1232 1260
mp 1215 1227 1261
= 243 242
imp 1263 89
all 1264
imp 1265 89
= 542 256
imp 1267 89
all 1268
imp 1269 89
imp 265 1223
imp 1270 1271
= 554 17
imp 1273 89
all 1274
imp 1275 89
= 554 5
imp 1277 89
all 1278
imp 1279 89
imp 103 1280
imp 1276 1281
all 1282
spec 120 224 240
spec 1283 222 1284
spec 1272 222 1285
= 224 222
imp 389 1223
spec 105 224 240
spec 1288 222 1289
= 1 242
refl 222
law 1292
subst 1291 222 224 240 1293
mp 1287 1290 1294
mp 1211 1286 1295
= 222 222
spec 1142 222 1143
mp 1297 1298 1293
mp 1266 1296 1299
mp 1211 1262 1300
mp 1178 1207 1301
= 108 141
imp 1303 89
all 1304
imp 1305 89
* 141 5
= 261 1307
imp 1308 89
all 1309
imp 1310 89
imp 116 1311
imp 1306 1312
= 123 273
imp 1314 89
all 1315
imp 1316 89
* 273 5
= 142 1318
imp 1319 89
all 1320
imp 1321 89
imp 103 1322
imp 1317 1323
all 1324
+ 272 1
= 1326 107
imp 1327 89
all 1328
imp 1329 89
* 272 17
+ 1331 1
= 1332 143
imp 1333 89
all 1334
imp 1335 89
imp 103 1336
imp 1330 1337
all 1338
all 1339
spec 152 5 240
spec 1340 70 1341
spec 1325 5 1342
spec 1313 70 1343
mp 1154 1344 240
mp 1154 1345 240
mp 1174 1302 1346
mp 1169 1170 1347
intro 1348
mp 1155 1163 1349
mp 231 1150 1350
intro 1351
* 107 656
+ 1353 51
* 1 222
+ 1355 51
= 1356 233
subst 654 107 242 240 670
* 256 222
+ 1359 51
= 1360 1
= 1360 387
* 242 656
= 1359 1
* 1 392
* 17 1365
* 5 394
* 107 1367
= 1368 1
* 70 392
* 143 394
* 1 394
= 1371 1372
refl 1370
law 1374
subst 1373 70 392 417 1375
= 1 1371
spec 424 392 431
subst 1377 1370 1366 1378 1375
subst 1369 1370 393 1376 1379
subst 1369 393 398 439 1380
subst 1369 398 351 438 1381
* 17 656
* 17 1383
* 107 222
* 107 1385
= 1386 405
= 1385 1
* 1 70
* 5 143
= 1390 59
refl 1389
law 1392
subst 1391 70 392 417 1393
* 392 1
spec 407 1 409
* 70 1
* 143 5
= 1398 64
refl 1397
law 1400
subst 1399 70 392 417 1401
= 1 1398
spec 424 1 431
subst 1403 1397 1383 1404 1401
subst 1388 1397 1395 1402 1405
subst 1388 1395 1389 1396 1406
subst 1388 1389 1365 1394 1407
refl 1384
law 1409
subst 1387 1383 1365 1408 1410
* 256 1
* 107 405
= 1412 1413
spec 429 17 430
spec 1414 656 1415
subst 1364 1384 1366 1411 1416
subst 1364 1366 351 1382 1417
+ 1363 51
refl 1419
law 1420
subst 1362 1363 351 1418 1421
subst 1361 362 352 371 1422
subst 1361 352 224 1234 1423
subst 1357 242 107 1358 1424
subst 1141 1354 224 1425 240
mp 225 1352 1426
intro 1427
intro 1428
intro 1429
intro 1430
gen 1431
gen 1432
gen 1433
gen 1434
intro 1435
+ 945 1
= 1437 69
imp 1438 89
all 1439
imp 1440 89
= 205 945
imp 1442 89
all 1443
imp 1444 89
= 1437 5
imp 1446 89
all 1447
imp 1448 89
imp 1449 213
imp 1445 1450
spec 615 945 616
spec 1451 59 1452
= 51 945
= 51 1
imp 1455 213
spec 105 51 240
spec 1456 945 1457
= 1 945
refl 945
law 1460
subst 1459 945 51 958 1461
mp 1454 1458 1462
mp 1445 1453 1463
= 1437 143
imp 1465 89
all 1466
imp 1467 89
imp 213 1468
imp 622 1469
= 782 425
imp 1471 89
all 1472
imp 1473 89
imp 103 1474
imp 626 1475
all 1476
spec 797 5 798
spec 1477 51 1478
spec 1470 1 1479
mp 209 1480 240
mp 213 1481 240
mp 1441 1464 1482
intro 1483
intro 1484
gen 1485
gen 1486
mp 221 1436 1487
intro 1488
= 1 5
imp 1490 89
spec 196 1 240
spec 195 5 1492
= 8 107
imp 1494 89
all 1495
imp 1496 89
imp 1156 1497
spec 192 5 240
spec 1498 1 1499
mp 186 1500 240
mp 190 1493 1501
= 17 1
imp 1503 116
spec 105 5 240
spec 1504 1 1505
refl 1
law 1507
subst 1490 1 5 240 1508
mp 99 1506 1509
mp 103 240 1510
intro 1511
mp 1491 1502 1512
intro 1513
gen 1514
gen 1515
mp 204 1489 1516
intro 1517
s 107
+ 1519 1
= 1520 17
imp 1521 89
all 1522
imp 1523 89
spec 184 1 240
mp 178 1525 240
s 122
+ 1527 1
= 1528 107
imp 1529 89
all 1530
imp 1531 89
spec 1530 1 240
+ 1527 5
= 1534 1
= 1 128
refl 130
law 1537
subst 1536 130 17 240 1538
subst 658 17 130 1539 663
= 1534 123
= 1 17
refl 5
law 1543
subst 1542 5 179 240 1544
+ 1 107
+ 51 1546
+ 107 179
+ 122 6
= 1 1549
= 1549 1
+ 107 205
+ 122 378
= 1553 1
+ 51 108
+ 122 5
+ 51 1556
= 1557 205
+ 1 122
= 123 1559
spec 15 107 240
spec 1560 1 1561
refl 1555
law 1563
subst 1558 108 1546 1562 1564
+ 122 205
+ 51 123
= 1566 1567
+ 272 8
+ 5 1326
= 1569 1570
all 1571
spec 34 107 240
spec 1572 51 1573
spec 1568 1 1574
subst 1554 1555 1547 1565 1575
= 1549 123
= 6 1
spec 15 1 240
spec 14 51 1579
+ 5 51
= 1 1581
= 1581 1
+ 1 0
s 1584
+ 5 0
s 1586
= 1587 179
add0 1
law 1589
refl 1585
law 1591
subst 1588 1584 1 1590 1592
addS 1 0
law 1594
subst 1583 1585 179 1593 1595
refl 387
law 1597
subst 1582 387 179 1596 1598
subst 1578 387 205 1580 1599
refl 1548
law 1601
subst 1577 179 205 1600 1602
subst 1551 1552 1547 1576 1603
subst 1550 1548 1547 1604 1602
+ 51 107
+ 1606 1
+ 51 122
+ 1608 5
= 1609 1
+ 1608 1
= 1611 1567
spec 382 107 383
spec 1612 1 1613
subst 1610 1555 1547 1565 1614
= 1534 13
= 1527 1
+ 107 51
spec 1560 51 1561
+ 122 51
= 1 1620
= 1620 1
+ 107 0
s 1623
+ 122 0
s 1625
= 1626 179
add0 107
law 1628
refl 1624
law 1630
subst 1627 1623 107 1629 1631
addS 107 0
law 1633
subst 1622 1624 1519 1632 1634
refl 1618
law 1636
subst 1621 1618 1519 1635 1637
subst 1617 1618 1606 1619 1638
refl 1520
law 1640
subst 1616 1519 1606 1639 1641
subst 1535 1607 1547 1615 1642
subst 1535 1547 1548 1605 1643
subst 1541 179 5 1545 1644
subst 1535 130 17 1540 1645
mp 1521 1533 1646
intro 1647
mp 1532 240 1648
intro 1649
gen 1650
mp 182 1526 1651
intro 1652
dne 1653
mp 1524 240 1654
intro 1655
= 107 1
= 107 108
subst 1490 1 0 240 1508
= 1 1623
+ 17 0
add0 17
law 1662
refl 1661
law 1664
subst 1660 1661 17 1663 1665
subst 1658 0 1 1659 1666
subst 1657 25 5 240 1667
mp 37 240 1668
intro 1669
dne 1670
mp 1524 240 1671
intro 1672
mp 178 1656 1673
intro 1674
dne 1675
mp 1524 240 1676
intro 1677
gen 1678
mp 102 240 1679
intro 1680
dne 1681
intro 1682
intro 1683
gen 1684
gen 1685
mp 197 1518 1686
intro 1687
imp 172 89
= 8 154
imp 1690 89
all 1691
imp 1692 89
imp 1689 1693
all 1694
imp 192 1695
all 1696
imp 97 89
= 8 0
imp 1699 89
all 1700
imp 1701 89
imp 1698 1702
all 1703
ind 192
spec 97 1 240
mp 97 240 1706
intro 1707
dne 1708
intro 1709
gen 1710
mp 1704 1705 1711
= 25 1519
imp 1713 89
all 1714
imp 1715 89
= 8 1527
imp 1717 89
all 1718
imp 1719 89
spec 161 1 240
spec 160 17 1721
= 123 5
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
= 8 122
imp 1728 89
all 1729
imp 1730 89
imp 1727 1731
spec 1732 1 240
= 1528 5
imp 1734 89
all 1735
imp 1736 89
= 1528 6
imp 1738 89
all 1739
imp 1740 89
imp 1726 1741
spec 161 17 240
spec 1742 1 1743
mp 116 1744 240
subst 1737 179 5 1545 1745
mp 1524 240 1746
intro 1747
mp 1156 1733 1748
mp 1497 1722 1749
subst 1720 179 5 1545 1750
mp 1716 240 1751
intro 1752
gen 1753
mp 182 1526 1754
intro 1755
dne 1756
mp 1693 240 1757
intro 1758
= 8 1519
imp 1760 89
all 1761
imp 1762 89
spec 97 6 240
subst 1763 0 1 1659 1764
mp 1693 240 1765
intro 1766
mp 178 1759 1767
intro 1768
dne 1769
intro 1770
gen 1771
intro 1772
gen 1773
mp 1697 1712 1774
mp 193 1688 1775
intro 1776
= 179 0
imp 1778 89
= 6 179
imp 1780 89
all 1781
imp 1782 89
imp 1779 1783
imp 184 1784
all 1785
= 0 0
imp 1787 89
= 0 179
imp 1789 89
all 1790
imp 1791 89
imp 1788 1792
ind 184
mp 1787 240 660
intro 1795
dne 1796
intro 1797
mp 1793 1794 1798
= 179 179
spec 1781 1 240
refl 179
law 1802
mp 1800 1801 1803
intro 1804
intro 1805
intro 1806
gen 1807
mp 1786 1799 1808
mp 185 1777 1809
intro 1810
= 155 17
imp 1812 89
all 1813
imp 1814 89
spec 167 5 240
= 1520 5
imp 1817 89
all 1818
imp 1819 89
imp 103 1820
imp 1524 1821
= 1528 17
imp 1823 89
all 1824
imp 1825 89
imp 103 1737
imp 1826 1827
all 1828
spec 120 6 240
spec 1829 1 1830
spec 1822 5 1831
mp 172 1832 240
spec 105 1 240
spec 104 5 1834
subst 1542 5 1 240 1544
mp 1490 1835 1836
mp 190 1833 1837
mp 1815 1816 1838
intro 1839
intro 1840
gen 1841
gen 1842
mp 176 1811 1843
intro 1844
nz 1
law 1846
+ 5 179
= 1848 1586
+ 1 6
= 1850 1584
= 6 0
imp 1851 1852
+ 1 154
= 1854 13
= 154 5
imp 1855 1856
all 1857
spec 46 179 240
spec 1858 0 1859
spec 1853 5 1860
+ 17 6
= 1862 1
+ 154 5
= 1864 1
= 1 1661
add0 5
law 1867
refl 1586
law 1869
subst 1866 1586 5 1868 1870
subst 1865 5 1586 1871 240
+ 51 13
= 1 1864
+ 51 17
+ 1875 5
= 1876 1
+ 51 18
= 1878 205
= 25 42
spec 15 5 240
spec 1880 1 1881
refl 380
law 1883
subst 1879 8 13 1882 1884
+ 1875 1
+ 51 25
= 1886 1887
spec 382 5 383
spec 1888 1 1889
subst 1877 380 1873 1885 1890
= 1864 13
= 154 1
spec 1880 51 1881
+ 17 51
= 1 1895
= 1895 1
s 1661
= 1898 179
refl 1587
law 1900
subst 1899 1586 5 1868 1901
addS 5 0
law 1903
subst 1897 1587 6 1902 1904
refl 1581
law 1906
subst 1896 1581 6 1905 1907
subst 1893 1581 378 1894 1908
refl 7
law 1910
subst 1892 6 378 1909 1911
subst 1865 379 1873 1891 1912
subst 1874 7 1873 1913 1911
+ 5 205
+ 17 378
= 1916 1
+ 17 205
= 1918 1887
+ 107 8
+ 5 108
= 1920 1921
all 1922
spec 34 5 240
spec 1923 51 1924
spec 1919 1 1925
subst 1917 380 1873 1885 1926
= 1862 25
refl 1848
law 1929
subst 1928 179 205 1600 1930
subst 1863 1915 1873 1927 1931
subst 1863 1873 7 1914 1932
subst 1863 7 1586 1872 1933
mp 1849 1861 1934
mp 1778 1847 1935
mp 89 240 1936
intro 1937
gen 1938
mp 165 240 1939
intro 1940
dne 1941
intro 1942
gen 1943
mp 168 1845 1944
intro 1945
= 1520 154
imp 1947 89
all 1948
imp 1949 89
spec 1948 1 240
+ 1519 5
= 1952 179
= 1 130
refl 25
law 1955
subst 1954 25 5 240 1956
subst 1542 5 25 1957 1544
= 1952 1
+ 51 42
s 25
s 130
= 1 1962
= 1962 1
+ 42 51
+ 5 107
+ 1966 51
= 1967 1
+ 1 1875
= 1915 380
spec 34 1 240
spec 33 51 1971
spec 1970 17 1972
+ 1 1895
+ 5 1618
= 1975 8
= 108 1546
spec 15 17 240
spec 1977 51 1978
refl 1974
law 1980
subst 1976 1895 1875 1979 1981
+ 1966 1
= 1983 1921
spec 23 1 240
spec 22 17 1985
spec 1984 51 1986
subst 1968 1974 1969 1982 1987
subst 1968 1969 1960 1973 1988
s 42
= 1 1967
+ 42 0
s 1992
+ 1966 0
s 1994
= 1995 179
add0 42
law 1997
refl 1993
law 1999
subst 1996 1992 42 1998 2000
addS 42 0
law 2002
subst 1968 1993 1990 2001 2003
refl 1965
law 2005
subst 1991 1965 1990 2004 2006
= 1962 179
spec 1977 1 1978
refl 1961
law 2010
subst 2008 25 42 2009 2011
subst 1964 1990 1965 2007 2012
subst 1964 1965 1960 1989 2013
subst 1963 1961 1960 2014 2011
+ 1606 5
= 2016 1
+ 51 130
= 2018 205
refl 1887
law 2020
subst 2019 25 42 2009 2021
= 1607 1555
spec 382 17 383
spec 2023 1 2024
subst 2017 1887 1960 2022 2025
= 1952 13
= 1519 1
= 1 1618
= 1618 1
= 1624 179
refl 1898
law 2032
subst 2031 1661 17 1663 2033
addS 17 0
law 2035
subst 2030 1898 154 2034 2036
refl 1895
law 2038
subst 2029 1895 154 2037 2039
subst 2028 1895 1875 1979 2040
refl 155
law 2042
subst 2027 154 1875 2041 2043
subst 1959 1886 1960 2026 2044
subst 1959 1960 1961 2015 2045
subst 1953 25 5 1958 2046
mp 156 1951 2047
intro 2048
mp 1950 240 2049
intro 2050
gen 2051
mp 102 240 2052
intro 2053
dne 2054
intro 2055
gen 2056
gen 2057
mp 162 1946 2058
intro 2059
= 700 141
imp 2061 89
all 2062
imp 2063 89
+ 570 1
= 2065 273
imp 2066 89
all 2067
imp 2068 89
* 122 1
+ 394 2070
+ 273 2071
= 2072 141
spec 2067 2071 240
+ 873 64
+ 570 2075
= 2076 413
+ 272 5
= 1 272
+ 569 17
= 1 2080
refl 2078
law 2082
subst 2081 2078 122 240 2083
refl 122
law 2085
subst 2079 122 2078 2084 2086
* 2080 5
+ 873 2088
+ 570 2089
* 2080 1
= 2090 2091
= 1 1556
refl 108
law 2094
subst 2093 108 17 240 2095
subst 658 17 108 2096 663
= 2090 1
* 1 272
* 107 272
+ 394 2100
+ 2099 2101
+ 64 2102
* 2078 108
* 2080 1556
= 1 2105
= 2105 1
+ 5 272
* 2108 1546
+ 17 569
+ 5 122
* 2110 2111
= 2112 1
+ 64 394
+ 2099 2100
+ 2114 2115
* 5 17
+ 2117 873
* 5 569
* 122 569
+ 2119 2120
+ 2118 2121
= 2122 1
+ 394 2115
+ 64 2124
+ 873 2121
+ 2117 2126
+ 2117 1
= 2127 2128
+ 2119 1
+ 873 2130
+ 2119 875
= 2131 2132
+ 2100 8
+ 2100 1
+ 5 2135
= 2134 2136
all 2137
spec 34 394 240
spec 2138 2099 2139
spec 2133 2100 2140
refl 2125
law 2142
subst 2129 2124 2102 2141 2143
+ 2118 1
+ 2117 875
= 2145 2146
* 17 107
+ 2148 5
+ 2149 1
+ 2148 8
= 2150 2151
all 2152
spec 23 64 240
spec 2153 394 2154
spec 2147 2115 2155
subst 2123 2125 2103 2144 2156
* 5 1546
* 272 1546
+ 2158 2159
* 17 2111
* 569 2111
+ 2161 2162
= 2163 1
+ 2114 2159
+ 2118 2162
= 2166 2145
= 2162 1
* 272 1
+ 2169 273
* 569 5
+ 2171 570
= 2172 1
+ 2099 273
+ 2119 570
= 2175 2130
* 569 1
* 1 569
= 2177 2178
spec 66 272 240
spec 2179 107 2180
refl 2174
law 2182
subst 2176 273 2100 2181 2183
+ 1 570
= 2172 2185
spec 2179 1 2180
refl 2170
law 2188
subst 2186 2169 2099 2187 2189
subst 2173 2174 2115 2184 2190
* 569 8
+ 2171 2177
= 2192 2193
v n7
* 2195 8
* 2195 5
* 2195 1
+ 2197 2198
= 2196 2199
all 2200
spec 74 272 240
spec 2201 1 2202
spec 2194 107 2203
subst 2168 2170 2115 2191 2204
refl 2165
law 2206
subst 2167 2159 2115 2205 2207
+ 1 2162
= 2163 2209
= 2161 1
+ 59 394
+ 69 873
+ 1 873
= 2213 2214
= 70 392
spec 66 5 240
spec 2216 1 2217
refl 2212
law 2219
subst 2215 59 64 2218 2220
* 107 8
+ 143 405
= 2222 2223
all 2224
spec 74 5 240
spec 2225 1 2226
spec 72 107 2227
subst 2211 2212 2114 2221 2228
refl 2160
law 2230
subst 2210 2158 2114 2229 2231
subst 2164 2165 2116 2208 2232
* 2110 1
+ 70 2177
= 2234 2235
* 130 1
+ 405 59
= 2237 2238
all 2239
spec 80 5 240
spec 2240 272 2241
spec 2236 1546 2242
subst 2113 2160 2116 2233 2243
subst 2113 2116 2103 2157 2244
* 2108 108
* 2110 1556
= 2247 2234
refl 2246
law 2249
subst 2248 108 1546 1562 2250
* 1 1556
= 2105 2252
+ 569 1
+ 1 569
= 2254 2255
spec 15 272 240
spec 2256 5 2257
refl 2104
law 2259
subst 2253 2078 2108 2258 2260
subst 2107 2246 2109 2251 2261
subst 2107 2109 2103 2245 2262
subst 2106 2104 2103 2263 2260
+ 2099 394
+ 64 2265
+ 2100 2266
+ 2119 873
+ 2117 2268
+ 2120 2269
= 2270 1
+ 2100 2265
+ 64 2272
+ 2120 2268
+ 2117 2274
= 2275 2128
= 2274 1
+ 2100 394
+ 2099 2278
+ 2120 873
+ 2119 2280
= 2281 2130
+ 2120 1
+ 1 2120
= 2283 2284
spec 15 2100 240
spec 2285 394 2286
refl 2279
law 2288
subst 2282 2278 2101 2287 2289
+ 2120 2130
+ 2119 2283
= 2291 2292
* 272 2195
+ 2294 8
+ 2294 1
+ 5 2296
= 2295 2297
all 2298
spec 34 2100 240
spec 2299 2099 2300
spec 2293 394 2301
subst 2277 2279 2102 2290 2302
refl 2273
law 2304
subst 2276 2272 2102 2303 2305
+ 2120 2128
+ 2117 2283
= 2307 2308
spec 2299 64 2300
spec 2309 2265 2310
subst 2271 2273 2103 2306 2311
* 2078 1
+ 394 2313
+ 2100 2314
+ 2120 2089
= 2316 2283
= 2089 1
+ 64 2099
+ 394 2319
+ 2117 2119
+ 873 2321
= 2322 1
+ 394 2099
+ 64 2324
+ 873 2119
+ 2117 2326
= 2327 2128
= 875 2214
spec 15 394 240
spec 2329 2099 2330
refl 2325
law 2332
subst 2328 2324 2265 2331 2333
+ 873 2128
= 2335 2146
spec 2138 64 2139
spec 2336 2099 2337
subst 2323 2325 2266 2334 2338
= 2089 875
= 2088 1
* 2108 1
* 2110 5
= 2343 1
+ 59 2169
+ 69 2171
= 2346 1
+ 64 2169
+ 2117 2171
= 2349 2128
refl 2348
law 2351
subst 2350 2169 2099 2187 2352
+ 1 2171
= 2346 2354
refl 2345
law 2356
subst 2355 59 64 2218 2357
subst 2347 2348 2319 2353 2358
spec 2236 1 2242
subst 2344 2345 2319 2359 2360
= 2088 64
refl 2313
law 2363
subst 2362 2078 2108 2258 2364
subst 2341 2342 2319 2361 2365
refl 2314
law 2367
subst 2340 2313 2319 2366 2368
subst 2318 2320 2266 2339 2369
refl 2315
law 2371
subst 2317 2314 2266 2370 2372
+ 1 2089
= 2090 2374
+ 273 2314
refl 2376
law 2377
subst 2375 273 2100 2181 2378
subst 2098 2315 2267 2373 2379
subst 2098 2267 2103 2312 2380
subst 2098 2103 2104 2264 2381
subst 2092 108 17 2097 2382
subst 2077 2078 122 2087 2383
mp 2073 2074 2384
intro 2385
mp 2069 240 2386
intro 2387
gen 2388
mp 111 240 2389
intro 2390
dne 2391
mp 2064 240 2392
intro 2393
gen 2394
mp 126 240 2395
intro 2396
dne 2397
intro 2398
intro 2399
gen 2400
gen 2401
gen 2402
gen 2403
mp 153 2060 2404
intro 2405
+ 272 107
+ 2407 1
= 2408 128
imp 2409 89
all 2410
imp 2411 89
+ 569 122
+ 2413 1
= 2414 2407
imp 2415 89
all 2416
imp 2417 89
+ 2407 8
= 2419 128
spec 2416 8 240
+ 2413 18
= 2422 1546
+ 2080 1
= 2422 2424
= 2422 1
+ 107 272
+ 5 2427
+ 1 2428
+ 2078 108
+ 2080 1556
= 1 2431
= 2431 1
+ 2108 1546
+ 2110 2111
= 2435 1
+ 1 2427
+ 5 2437
spec 1923 1 1924
spec 32 2427 2439
+ 272 1546
+ 5 2441
+ 569 2111
+ 17 2443
= 2444 25
= 2443 1
+ 1 2407
+ 5 2413
= 2448 8
spec 2256 107 2257
refl 2447
law 2451
subst 2449 2407 2427 2450 2452
+ 569 8
+ 5 2254
= 2454 2455
+ 2195 8
+ 2195 1
+ 5 2458
= 2457 2459
all 2460
spec 34 272 240
spec 2461 1 2462
spec 2456 107 2463
subst 2446 2447 2437 2453 2464
refl 2442
law 2466
subst 2445 2441 2437 2465 2467
+ 2110 1
+ 17 2254
= 2469 2470
+ 130 1
= 2472 1920
all 2473
spec 23 5 240
spec 2474 272 2475
spec 2471 1546 2476
subst 2436 2442 2438 2468 2477
subst 2436 2438 2429 2440 2478
+ 2108 108
+ 2110 1556
= 2481 2469
refl 2480
law 2483
subst 2482 108 1546 1562 2484
+ 1 1556
= 2431 2486
refl 2430
law 2488
subst 2487 2078 2108 2258 2489
subst 2433 2480 2434 2485 2490
subst 2433 2434 2429 2479 2491
subst 2432 2430 2429 2492 2489
+ 2427 13
+ 122 569
+ 5 17
+ 2495 2496
= 2497 1
+ 1 2108
+ 107 2499
+ 5 2110
+ 122 2501
= 2502 1
+ 107 2108
+ 1 2504
+ 122 2110
+ 5 2506
= 2507 8
+ 122 25
+ 17 123
= 2509 2510
spec 1572 5 1573
spec 2511 272 2512
refl 2505
law 2514
subst 2508 2504 2428 2513 2515
+ 122 8
+ 5 123
= 2517 2518
spec 1572 1 1573
spec 2519 2108 2520
subst 2503 2505 2429 2516 2521
+ 272 13
+ 107 2523
+ 569 2496
+ 122 2525
= 2526 123
= 2525 1
+ 1 2078
+ 5 2080
= 2530 8
refl 2529
law 2532
subst 2531 2078 2108 2258 2533
spec 2456 5 2463
subst 2528 2529 2499 2534 2535
refl 2524
law 2537
subst 2527 2523 2499 2536 2538
+ 2495 1
+ 122 2254
= 2540 2541
+ 2078 1
= 2543 1569
all 2544
spec 23 107 240
spec 2545 272 2546
spec 2542 13 2547
subst 2498 2524 2500 2539 2548
subst 2498 2500 2429 2522 2549
+ 2427 8
+ 2495 18
= 2552 2540
refl 2551
law 2554
subst 2553 8 13 1882 2555
+ 1 18
= 2422 2557
refl 2419
law 2559
subst 2558 2407 2427 2450 2560
subst 2426 2551 2494 2556 2561
subst 2426 2494 2429 2550 2562
subst 2426 2429 2430 2493 2563
subst 2425 108 17 2097 2564
subst 2423 2078 122 2087 2565
mp 2420 2421 2566
intro 2567
mp 2418 240 2568
intro 2569
gen 2570
mp 111 240 2571
intro 2572
dne 2573
mp 2412 240 2574
intro 2575
gen 2576
mp 126 240 2577
intro 2578
dne 2579
intro 2580
intro 2581
gen 2582
gen 2583
gen 2584
gen 2585
mp 140 2406 2586
intro 2587
= 123 17
imp 2589 89
all 2590
imp 2591 89
= 2517 17
spec 1328 8 240
+ 272 18
= 2595 1
= 2595 13
+ 272 17
= 1 2598
refl 1556
law 2600
subst 2599 1556 107 240 2601
subst 654 107 1556 2602 670
+ 1 2111
+ 1556 1
+ 2598 5
= 1 2606
= 2606 1
+ 2111 1
+ 17 272
+ 2610 5
= 2611 1
+ 5 1559
spec 32 122 2439
+ 17 2078
= 2615 25
+ 1 272
= 1326 2617
spec 15 122 240
spec 2618 1 2619
refl 2518
law 2621
subst 2616 123 1559 2620 2622
+ 2610 1
+ 17 1326
= 2624 2625
spec 2474 122 2475
spec 2626 1 2627
subst 2612 2518 2613 2623 2628
subst 2612 2613 2604 2614 2629
= 2606 13
spec 2618 5 2619
refl 2605
law 2633
subst 2631 1556 2111 2632 2634
subst 2608 2609 2604 2630 2635
subst 2607 2605 2604 2636 2634
+ 122 13
+ 272 2496
= 2639 1
+ 5 2598
= 2641 8
refl 2486
law 2643
subst 2642 1556 2111 2632 2644
all 2456
spec 34 122 240
spec 2646 1 2647
spec 1571 5 2648
subst 2640 2486 2604 2645 2649
= 2595 1326
refl 2517
law 2652
subst 2651 8 13 1882 2653
subst 2596 2638 2604 2650 2654
subst 2596 2604 2605 2637 2655
subst 2597 1556 107 2603 2656
subst 2596 108 17 2097 2657
mp 2593 2594 2658
intro 2659
mp 1330 240 2660
intro 2661
gen 2662
mp 111 240 2663
intro 2664
dne 2665
mp 2592 240 2666
intro 2667
gen 2668
mp 111 240 2669
intro 2670
dne 2671
intro 2672
intro 2673
gen 2674
gen 2675
gen 2676
mp 121 2588 2677
intro 2678
= 1586 1
spec 101 0 240
= 1661 1
subst 2682 5 1 240 1868
mp 2680 2681 2683
intro 2684
intro 2685
gen 2686
gen 2687
mp 106 2679 2688
intro 2689
spec 95 1 240
spec 3 1 240
mp 3 2691 2692
intro 2693
gen 2694
mp 98 2690 2695
intro 2696
= 1584 1
spec 90 0 240
mp 2698 2699 1590
intro 2700
gen 2701
mp 93 2697 2702
intro 2703
* 69 179
* 5 179
* 17 2706
= 2705 2707
imp 84 2708
all 2709
* 59 0
* 1 0
* 5 2712
= 2711 2713
ind 84
* 69 0
= 2716 1
* 5 0
* 17 0
= 2719 70
= 1 2718
mul0 1
law 2722
refl 2712
law 2724
subst 2721 2712 0 2723 2725
refl 2718
law 2727
subst 2720 0 2712 2726 2728
= 1 2719
mul0 5
law 2731
subst 2730 2718 0 2732 2728
subst 641 2718 2713 2729 2733
mul0 59
law 2735
subst 2717 0 2713 2734 2736
mp 2714 2715 2737
* 107 17
* 2739 6
= 2740 1
+ 82 69
* 2739 5
+ 2743 2739
= 2744 1
+ 83 69
* 107 69
+ 2747 2739
= 2748 1
+ 59 5
* 17 2750
+ 69 17
* 107 2752
= 2753 405
* 17 6
= 1 2755
mulS 5 1
law 2757
refl 2706
law 2759
subst 2756 2706 2750 2758 2760
refl 2751
law 2762
subst 2754 2750 2706 2761 2763
= 1 2753
+ 69 1
* 107 2766
+ 2747 405
= 2767 2768
* 122 8
+ 425 2070
= 2770 2771
all 2772
spec 74 17 240
spec 2773 59 2774
spec 2769 5 2775
subst 2765 2751 2746 2776 2763
subst 2749 2751 2707 2764 2777
+ 1 2739
= 2744 2779
refl 2742
law 2781
subst 2780 82 83 240 2782
subst 2745 2746 2707 2778 2783
mulS 69 1
law 2785
subst 2741 2742 2707 2784 2786
intro 2787
gen 2788
mp 2710 2738 2789
gen 2790
gen 2791
mp 87 2704 2792
intro 2793
+ 107 17
* 2795 5
= 2796 1
* 1 18
* 5 2795
= 2799 1
+ 392 64
+ 394 2117
= 2802 1
+ 70 64
+ 143 2117
= 2805 594
spec 66 1 240
spec 65 5 2807
refl 2804
law 2809
subst 2806 64 59 2808 2810
+ 1 2117
= 2802 2812
spec 65 17 2807
refl 2801
law 2815
subst 2813 392 70 2814 2816
subst 2803 2804 77 2811 2817
* 5 108
+ 394 59
= 2819 2820
spec 74 1 240
spec 73 17 2822
spec 2821 5 2823
subst 2800 2801 77 2818 2824
* 2795 1
* 1 2795
= 2826 2827
spec 66 18 240
spec 2828 1 2829
subst 2797 2798 77 2825 2830
gen 2831
gen 2832
gen 2833
mp 81 2794 2834
intro 2835
* 17 1848
* 17 179
+ 69 2838
= 2837 2839
imp 72 2840
all 2841
* 5 1584
+ 59 2718
= 2843 2844
ind 72
* 17 1586
= 2847 1
= 69 1
+ 59 0
+ 69 0
= 2851 2766
refl 2850
law 2853
subst 2852 0 2718 2733 2854
= 1 2851
add0 59
law 2857
subst 2856 2850 59 2858 2854
subst 2849 2850 2844 2855 2859
= 2847 70
refl 2843
law 2862
subst 2861 1584 1 1590 2863
subst 2848 59 2844 2860 2864
mp 2845 2846 2865
* 107 1862
= 2867 1
* 17 9
s 18
* 107 2870
= 2871 1
+ 68 17
* 107 18
+ 2874 107
= 2875 1
+ 71 17
+ 2739 143
+ 2878 107
= 2879 1
+ 70 17
+ 69 2881
+ 143 107
+ 2739 2883
+ 2739 1
= 2884 2885
* 107 6
= 1 2887
mulS 17 1
law 2889
refl 2838
law 2891
subst 2888 2838 2881 2890 2892
refl 2882
law 2894
subst 2886 2881 2838 2893 2895
+ 2878 1
+ 2739 594
= 2897 2898
* 122 107
+ 2900 5
+ 2901 1
+ 2900 8
= 2902 2903
all 2904
spec 23 69 240
spec 2905 70 2906
spec 2899 17 2907
subst 2880 2882 2839 2896 2908
= 2875 1546
refl 2873
law 2911
subst 2910 68 71 240 2912
subst 2876 2877 2839 2909 2913
mulS 17 8
law 2915
subst 2872 2873 2839 2914 2916
= 2867 405
addS 5 1
law 2919
refl 2837
law 2921
subst 2918 1848 9 2920 2922
subst 2868 2869 2839 2917 2923
intro 2924
gen 2925
mp 2842 2866 2926
gen 2927
gen 2928
mp 75 2836 2929
intro 2930
* 179 5
= 2706 2932
imp 65 2933
all 2934
= 2712 48
ind 65
= 2718 1
* 0 5
= 1 2939
spec 49 1 240
refl 48
law 2942
subst 2940 48 0 2941 2943
subst 2938 0 48 2944 2723
mp 2936 2937 2945
= 2755 1
= 2752 1
+ 64 5
* 6 17
= 1 2950
spec 62 1 240
spec 61 5 2952
refl 2932
law 2954
subst 2951 2932 2949 2953 2955
= 2752 42
refl 2750
law 2958
subst 2957 59 64 240 2959
subst 2948 2949 2932 2956 2960
subst 2947 2750 2932 2961 2758
intro 2962
gen 2963
mp 2935 2946 2964
gen 2965
mp 67 2931 2966
intro 2967
* 6 179
+ 2706 179
= 2969 2970
imp 61 2971
all 2972
* 179 0
+ 2712 0
= 2974 2975
ind 61
* 6 0
= 2978 1
+ 2718 0
= 1 2980
add0 2712
law 2982
refl 2975
law 2984
subst 2981 2975 2712 2983 2985
subst 641 2712 2975 2986 2726
mul0 179
law 2988
subst 2979 0 2975 2987 2989
mp 2976 2977 2990
* 154 6
= 2992 1
+ 58 6
* 154 5
+ 2995 154
= 2996 1
+ 60 6
+ 69 5
+ 2999 154
= 3000 1
+ 60 5
s 3002
+ 2999 17
s 3004
= 3005 1
+ 2750 1
s 3007
+ 2752 5
s 3009
= 3010 1
+ 2750 179
+ 2752 6
= 3013 1850
refl 3012
law 3015
subst 3014 2750 2706 2761 3016
= 1 3013
addS 2750 1
law 3019
subst 3018 3012 3008 3020 3016
subst 3011 3012 2970 3017 3021
= 3005 179
+ 2999 1
+ 2766 5
= 3024 3025
+ 2739 5
+ 3027 1
+ 2885 5
= 3028 3029
all 3030
spec 29 59 240
spec 3031 1 3032
spec 3026 5 3033
refl 3003
law 3035
subst 3023 3002 3007 3034 3036
subst 3006 3008 2970 3022 3037
addS 60 5
law 3039
subst 3001 3003 2970 3038 3040
= 2996 1854
refl 2994
law 3043
subst 3042 58 60 240 3044
subst 2997 2998 2970 3041 3045
mulS 6 1
law 3047
subst 2993 2994 2970 3046 3048
intro 3049
gen 3050
mp 2973 2991 3051
gen 3052
mp 63 2968 3053
intro 3054
* 51 179
= 3056 179
imp 56 3057
all 3058
* 51 0
= 3060 0
ind 56
mul0 51
law 3063
mp 3061 3062 3064
* 51 6
= 3066 1
+ 55 51
+ 967 51
= 3069 1
+ 55 0
s 3071
+ 967 0
s 3073
= 3074 1
s 55
s 967
= 3077 179
refl 3076
law 3079
subst 3078 55 1 240 3080
= 3074 179
add0 55
law 3083
refl 3072
law 3085
subst 3082 3071 55 3084 3086
subst 3075 3076 179 3081 3087
addS 55 0
law 3089
subst 3070 3072 179 3088 3090
mulS 51 1
law 3092
subst 3067 3068 179 3091 3093
intro 3094
gen 3095
mp 3059 3065 3096
mp 57 3055 3097
intro 3098
* 5 51
= 3100 1
+ 2712 1
+ 2718 5
= 3103 1
= 3103 13
refl 3102
law 3106
subst 3105 2712 0 2723 3107
subst 3104 2 1 2692 3108
mulS 1 0
law 3110
subst 3101 3102 1 3109 3111
gen 3112
mp 54 3099 3113
intro 3114
* 0 179
= 3116 0
imp 49 3117
all 3118
* 0 0
= 3120 0
ind 49
mp 3121 3122 666
* 0 6
= 3124 1
+ 48 0
+ 2939 0
= 3127 1
add0 48
law 3129
subst 3128 48 0 240 3130
mulS 0 1
law 3132
subst 3125 3126 0 3131 3133
intro 3134
gen 3135
mp 3119 3123 3136
mp 50 3115 3137
intro 3138
= 108 25
= 107 17
imp 3140 3141
= 123 8
= 122 5
imp 3143 3144
all 3145
spec 40 17 240
spec 3146 5 3147
spec 3142 1 3148
= 130 1
= 1966 1
spec 14 5 1579
subst 3151 13 8 3152 240
subst 3150 42 8 3153 2009
mp 36 3149 3154
intro 3155
gen 3156
gen 3157
gen 3158
mp 47 3139 3159
intro 3160
+ 17 179
= 3162 1848
imp 3163 37
imp 38 3164
all 3165
= 1586 1584
imp 3167 99
ind 38
subst 2682 1584 1 1590 240
subst 1503 1586 1 3170 1871
intro 3171
mp 3168 3169 3172
= 1961 9
inj 25 8
law 3175
+ 107 6
= 3177 1
subst 3178 1848 9 2920 240
= 1 3177
addS 17 1
law 3181
refl 3162
law 3183
subst 3180 3162 1961 3182 3184
subst 1964 3162 9 3179 3185
mp 3174 3176 3186
mp 36 240 3187
intro 3188
intro 3189
gen 3190
mp 3166 3173 3191
gen 3192
gen 3193
mp 41 3161 3194
intro 3195
+ 107 18
= 3197 1
+ 2795 5
= 3199 1
+ 2496 1
+ 17 107
+ 3202 1
+ 17 108
= 3203 3204
spec 2474 17 2475
spec 3205 1 3206
= 3199 13
spec 1977 5 1978
refl 19
law 3210
subst 3208 18 2496 3209 3211
subst 3200 3201 31 3207 3212
= 1 3199
+ 2795 1
+ 107 25
= 3215 3216
= 2605 2517
all 3218
spec 23 17 240
spec 3219 5 3220
spec 3217 1 3221
subst 3214 19 20 3222 3211
subst 3198 19 31 3213 3223
gen 3224
gen 3225
gen 3226
mp 35 3196 3227
intro 3228
+ 17 13
+ 130 17
= 1 3231
spec 3219 1 3220
spec 2473 5 3233
refl 26
law 3235
subst 3232 26 3230 3234 3236
= 3197 108
refl 20
law 3239
subst 3238 8 13 1882 3240
subst 3198 3230 26 3237 3241
subst 3200 20 26 3242 3222
gen 3243
gen 3244
gen 3245
mp 30 3229 3246
intro 3247
+ 18 179
+ 17 1848
= 3249 3250
imp 21 3251
all 3252
+ 8 0
+ 5 1584
= 3254 3255
ind 21
+ 18 0
= 3258 1
= 18 25
= 1 1586
refl 1584
law 3262
subst 3261 1584 1 1590 3263
refl 8
law 3265
subst 3260 1 1584 3264 3266
add0 8
law 3268
subst 3259 8 3255 3267 3269
mp 3256 3257 3270
+ 2795 6
= 3272 1
s 19
s 3199
= 3275 1
s 20
s 3197
= 3278 1
+ 17 9
+ 107 2870
= 3281 108
= 1 1862
subst 3283 1848 9 2920 1930
refl 3280
law 3285
subst 3282 9 1848 3284 3286
= 1 3281
addS 17 8
law 3289
subst 3288 3280 3277 3290 3286
subst 3279 3280 3250 3287 3291
= 3275 179
refl 3274
law 3294
subst 3293 19 20 240 3295
subst 3276 3277 3250 3292 3296
addS 18 1
law 3298
subst 3273 3274 3250 3297 3299
intro 3300
gen 3301
mp 3253 3271 3302
gen 3303
gen 3304
mp 24 3248 3305
intro 3306
+ 179 5
= 1848 3308
imp 14 3309
all 3310
= 1584 2
ind 14
+ 0 5
= 1 3314
refl 2
law 3316
subst 3315 2 1 2692 3317
subst 2680 1 2 3318 1590
mp 3312 3313 3319
= 2870 1
s 13
+ 6 17
= 1 3323
spec 11 1 240
spec 10 5 3325
refl 3308
law 3327
subst 3324 3308 3322 3326 3328
= 2870 179
refl 9
law 3331
subst 3330 8 13 240 3332
subst 3321 3322 3308 3329 3333
subst 1863 9 3308 3334 2920
intro 3335
gen 3336
mp 3311 3320 3337
gen 3338
mp 16 3307 3339
intro 3340
+ 6 179
s 1848
= 3342 3343
imp 10 3344
all 3345
+ 179 0
= 3347 1585
ind 10
+ 6 0
= 3350 1
subst 1780 1 1584 3264 1803
add0 179
law 3353
subst 3351 179 1585 3352 3354
mp 3348 3349 3355
+ 154 6
= 3357 1
s 7
s 1864
= 3360 1
s 9
s 2870
= 3363 179
refl 3362
law 3365
subst 3364 9 1848 3284 3366
= 3360 179
refl 3359
law 3369
subst 3368 7 9 240 3370
subst 3361 3362 3343 3367 3371
addS 6 1
law 3373
subst 3358 3359 3343 3372 3374
intro 3375
gen 3376
mp 3346 3356 3377
gen 3378
mp 12 3341 3379
intro 3380
+ 0 179
= 3382 179
imp 3 3383
all 3384
+ 0 0
= 3386 0
ind 3
add0 0
law 3389
mp 3387 3388 3390
+ 0 6
= 3392 1
s 2
s 3314
= 3395 179
refl 3394
law 3397
subst 3396 2 1 240 3398
addS 0 1
law 3400
subst 3393 3394 179 3399 3401
intro 3402
gen 3403
mp 3385 3391 3404
mp 4 3381 3405"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((n0 = (n1 * n1)) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((n0 = (n1 * n1)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)))))))) :=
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
