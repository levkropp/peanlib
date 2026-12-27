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
s 1
v n0
+ 2 3
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
= 4 31
imp 204 9
all 205
imp 206 9
* 24 24
+ 3 1
= 208 209
* 3 3
* 31 208
+ 212 1
= 211 213
v n8
= 42 215
imp 216 9
all 217
imp 218 9
imp 219 131
all 220
all 221
all 222
* 154 5
s 224
= 137 225
imp 226 9
all 227
imp 228 9
* 3 225
+ 230 50
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 229 236
imp 237 9
+ 138 3
* 154 24
s 240
= 239 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 57
= 31 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 238 255
imp 256 9
imp 257 9
imp 223 258
imp 259 9
imp 260 9
imp 40 261
imp 262 9
imp 263 9
imp 22 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 214 281
all 282
all 283
imp 210 284
imp 207 285
all 286
all 287
imp 288 9
imp 203 289
imp 290 9
= 4 50
imp 292 9
all 293
imp 294 9
* 75 75
+ 13 1
= 296 297
* 5 31
= 299 0
* 24 3
= 301 0
= 31 0
imp 303 9
= 3 0
imp 304 305
* 6 5
+ 307 3
* 75 31
* 309 31
= 308 310
imp 311 9
all 312
imp 313 9
imp 304 314
imp 305 9
* 75 24
* 317 24
+ 318 3
* 1 13
* 320 13
= 319 321
imp 322 9
all 323
imp 324 9
imp 316 325
imp 326 9
imp 315 327
imp 328 9
imp 329 9
imp 306 330
imp 331 9
* 41 41
* 31 31
+ 333 334
* 3 24
+ 301 336
* 13 337
+ 335 338
* 41 31
* 31 41
+ 340 341
+ 208 211
* 13 343
+ 344 1
+ 342 345
= 339 346
v n14
* 31 348
v n13
* 350 24
+ 349 351
s 352
+ 353 3
= 354 94
imp 355 9
all 356
imp 357 9
+ 99 352
= 57 359
imp 360 9
all 361
imp 362 9
imp 363 9
imp 358 364
imp 365 9
* 24 348
+ 31 367
s 368
+ 369 3
= 370 113
imp 371 9
all 372
imp 373 9
+ 118 368
= 75 375
imp 376 9
all 377
imp 378 9
imp 379 9
imp 374 380
imp 381 9
imp 382 9
imp 366 383
imp 384 9
imp 84 385
imp 66 386
imp 219 387
all 388
all 389
all 390
v n9
s 392
s 393
+ 394 3
= 395 225
imp 396 9
all 397
imp 398 9
+ 230 393
= 13 400
imp 401 9
all 402
imp 403 9
imp 404 9
imp 399 405
imp 406 9
imp 407 255
imp 408 9
imp 409 9
imp 391 410
imp 411 9
imp 412 9
imp 40 413
imp 414 9
imp 415 9
imp 22 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 421 9
all 422
imp 423 9
imp 424 9
all 425
imp 426 9
imp 427 9
all 428
imp 429 9
imp 430 9
all 431
imp 432 9
imp 433 9
imp 305 434
imp 435 9
imp 436 9
imp 303 437
imp 438 9
imp 347 439
imp 332 440
imp 302 441
imp 300 442
imp 298 443
imp 295 444
all 445
all 446
all 447
all 448
all 449
all 450
imp 291 451"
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
imp 173 172
imp 103 186
all 187
all 188
+ 51 1
= 190 17
imp 191 89
all 192
imp 193 89
= 190 5
imp 195 89
all 196
imp 197 89
= 190 69
imp 199 89
all 200
imp 201 89
imp 198 202
imp 194 203
all 204
all 205
s 122
+ 207 1
= 208 107
imp 209 89
all 210
imp 211 89
s 128
+ 213 1
= 214 130
imp 215 89
all 216
imp 217 89
imp 103 218
imp 212 219
all 220
all 221
all 222
all 223
= 190 6
imp 225 89
all 226
imp 227 89
all 228
v n5
= 190 230
imp 231 89
all 232
imp 233 89
* 107 17
= 235 0
= 59 0
= 17 0
imp 238 89
imp 239 177
* 51 107
* 241 107
+ 242 1
* 230 17
* 244 17
= 243 245
imp 246 89
all 247
imp 248 89
imp 239 249
* 230 5
* 251 5
+ 252 1
* 51 122
* 254 122
= 253 255
imp 256 89
all 257
imp 258 89
imp 178 259
imp 260 89
imp 250 261
imp 262 89
imp 263 89
imp 240 264
imp 265 89
s 107
* 267 267
* 17 17
+ 268 269
+ 59 64
* 122 271
+ 270 272
* 267 17
* 17 267
+ 274 275
* 5 5
* 1 1
+ 277 278
* 122 279
+ 280 51
+ 276 281
= 273 282
* 122 277
+ 284 51
= 268 285
imp 286 89
imp 177 287
imp 288 89
imp 289 89
imp 238 290
imp 291 89
imp 283 292
imp 266 293
imp 237 294
imp 236 295
imp 234 296
all 297
all 298
all 299
all 300
all 301
s 51
+ 303 1
= 304 17
imp 305 89
all 306
imp 307 89
+ 1 51
= 277 309
imp 310 198
imp 308 311
all 312
all 313
s 241
= 304 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 51
= 122 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 51 5
s 329
= 190 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 0
= 17 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
+ 267 1
v n10
= 344 345
imp 346 89
all 347
imp 348 89
v n6
* 267 350
s 351
= 155 352
imp 353 89
all 354
imp 355 89
v n7
* 1 352
+ 358 17
= 357 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 356 364
imp 365 89
* 267 122
s 367
= 7 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 5
= 230 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
v n12
* 17 382
v n11
* 384 5
+ 383 385
s 386
+ 387 1
s 267
* 389 350
s 390
= 388 391
imp 392 89
all 393
imp 394 89
* 1 391
+ 396 386
= 357 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
* 5 382
+ 17 405
s 406
+ 407 1
* 389 122
s 409
= 408 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 406
= 230 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
imp 404 424
imp 425 89
imp 381 426
imp 366 427
imp 349 428
all 429
all 430
all 431
s 350
+ 433 1
s 357
* 435 107
s 436
= 434 437
imp 438 89
all 439
imp 440 89
* 1 437
+ 442 350
= 122 443
imp 444 89
all 445
imp 446 89
imp 447 89
imp 441 448
imp 449 89
s 230
+ 451 1
* 435 5
s 453
= 452 454
imp 455 89
all 456
imp 457 89
* 1 454
+ 459 230
= 17 460
imp 461 89
all 462
imp 463 89
imp 464 89
imp 458 465
imp 466 89
imp 467 89
imp 450 468
imp 469 89
imp 470 89
imp 432 471
imp 472 89
imp 473 89
imp 343 474
imp 475 89
imp 476 89
imp 328 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
all 499
* 17 277
+ 501 51
= 278 502
v n8
= 344 504
imp 505 89
all 506
imp 507 89
imp 508 428
all 509
all 510
all 511
* 451 107
s 513
= 434 514
imp 515 89
all 516
imp 517 89
* 1 514
+ 519 350
= 122 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 518 525
imp 526 89
+ 435 1
* 451 5
s 529
= 528 530
imp 531 89
all 532
imp 533 89
* 1 530
+ 535 357
= 17 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 534 541
imp 542 89
imp 543 89
imp 527 544
imp 545 89
imp 546 89
imp 512 547
imp 548 89
imp 549 89
imp 343 550
imp 551 89
imp 552 89
imp 328 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 503 570
all 571
all 572
imp 310 573
imp 308 574
all 575
all 576
imp 577 89
imp 500 578
imp 579 89
imp 580 577
v n14
* 17 582
v n13
* 584 5
+ 583 585
s 586
+ 587 1
= 588 391
imp 589 89
all 590
imp 591 89
+ 396 586
= 357 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 592 598
imp 599 89
* 5 582
+ 17 601
s 602
+ 603 1
= 604 410
imp 605 89
all 606
imp 607 89
+ 415 602
= 230 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 608 614
imp 615 89
imp 616 89
imp 600 617
imp 618 89
imp 381 619
imp 366 620
imp 508 621
all 622
all 623
all 624
v n9
s 626
s 627
+ 628 1
= 629 514
imp 630 89
all 631
imp 632 89
+ 519 627
= 122 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 633 639
imp 640 89
imp 641 544
imp 642 89
imp 643 89
imp 625 644
imp 645 89
imp 646 89
imp 343 647
imp 648 89
imp 649 89
imp 328 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 667 89
imp 177 668
imp 669 89
hyp
mp 238 671 671
mp 177 671 671
* 230 269
+ 674 51
= 278 675
v n15
* 17 677
* 582 5
+ 678 679
s 680
+ 681 1
= 682 391
imp 683 89
all 684
imp 685 89
+ 396 680
= 357 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 686 692
imp 693 89
* 5 677
+ 17 695
s 696
+ 697 1
= 698 410
imp 699 89
all 700
imp 701 89
+ 415 696
= 230 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 89
imp 694 711
imp 712 89
imp 381 713
imp 366 714
imp 508 715
all 716
all 717
all 718
s 504
+ 720 1
= 721 530
imp 722 89
all 723
imp 724 89
+ 535 504
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 725 731
imp 732 89
imp 733 89
imp 527 734
imp 735 89
imp 736 89
imp 719 737
imp 738 89
imp 739 89
imp 343 740
imp 741 89
imp 742 89
imp 328 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 676 760
* 350 277
+ 762 51
= 278 763
v n16
* 17 765
* 677 5
+ 766 767
s 768
+ 769 1
= 770 391
imp 771 89
all 772
imp 773 89
+ 396 768
= 357 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 774 780
imp 781 89
* 5 765
+ 17 783
s 784
+ 785 1
= 786 410
imp 787 89
all 788
imp 789 89
+ 415 784
= 230 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 790 796
imp 797 89
imp 798 89
imp 782 799
imp 800 89
imp 381 801
imp 366 802
imp 508 803
all 804
all 805
all 806
imp 807 547
imp 808 89
imp 809 89
imp 343 810
imp 811 89
imp 812 89
imp 328 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 764 830
all 831
* 230 230
+ 122 51
= 833 834
= 304 350
imp 836 89
all 837
imp 838 89
= 304 357
imp 840 89
all 841
imp 842 89
* 350 350
= 844 309
v n17
* 17 846
+ 847 385
s 848
+ 849 1
= 850 391
imp 851 89
all 852
imp 853 89
+ 396 848
= 357 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 854 860
imp 861 89
* 5 846
+ 17 863
s 864
+ 865 1
= 866 410
imp 867 89
all 868
imp 869 89
+ 415 864
= 230 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 870 876
imp 877 89
imp 878 89
imp 862 879
imp 880 89
imp 381 881
imp 366 882
imp 508 883
all 884
all 885
all 886
imp 887 547
imp 888 89
imp 889 89
imp 343 890
imp 891 89
imp 892 89
imp 328 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 503 910
all 911
all 912
imp 845 913
imp 843 914
mp 580 671 671
spec 576 230 916
spec 915 122 917
mp 839 918 671
mp 835 919 671
spec 832 5 920
spec 761 267 921
mp 286 922 671
mp 667 673 923
intro 924
mp 670 672 925
intro 926
intro 927
mp 286 671 671
intro 929
intro 930
mp 288 671 931
intro 932
dne 933
mp 286 928 934
intro 935
intro 673
intro 937
mp 288 671 938
intro 939
dne 940
mp 177 936 941
intro 942
mp 289 671 671
intro 944
intro 945
mp 291 671 946
intro 947
dne 948
mp 289 943 949
intro 950
intro 672
intro 952
mp 291 671 953
intro 954
dne 955
mp 238 951 956
intro 957
= 190 350
imp 959 89
all 960
imp 961 89
* 122 107
= 963 0
= 70 0
= 107 0
imp 966 89
imp 967 177
+ 255 1
* 350 107
* 970 107
= 969 971
imp 972 89
all 973
imp 974 89
imp 967 975
* 350 5
* 977 5
+ 978 1
* 51 230
* 980 230
= 979 981
imp 982 89
all 983
imp 984 89
imp 178 985
imp 986 89
imp 976 987
imp 988 89
imp 989 89
imp 968 990
imp 991 89
* 207 207
* 107 107
+ 993 994
* 1 17
+ 70 996
* 230 997
+ 995 998
* 207 107
* 107 207
+ 1000 1001
+ 269 278
* 230 1003
+ 1004 51
+ 1002 1005
= 999 1006
= 993 675
imp 1008 89
imp 177 1009
imp 1010 89
imp 1011 89
imp 966 1012
imp 1013 89
imp 1007 1014
imp 992 1015
imp 965 1016
imp 964 1017
imp 962 1018
= 190 357
imp 1020 89
all 1021
imp 1022 89
* 230 122
= 1024 0
= 122 0
imp 1026 89
imp 1027 177
+ 981 1
* 357 17
* 1030 17
= 1029 1031
imp 1032 89
all 1033
imp 1034 89
imp 1027 1035
* 357 5
* 1037 5
+ 1038 1
* 51 350
* 1040 350
= 1039 1041
imp 1042 89
all 1043
imp 1044 89
imp 178 1045
imp 1046 89
imp 1036 1047
imp 1048 89
imp 1049 89
imp 1028 1050
imp 1051 89
* 451 451
* 122 122
+ 1053 1054
* 350 271
+ 1055 1056
* 451 122
* 122 451
+ 1058 1059
* 350 279
+ 1061 51
+ 1060 1062
= 1057 1063
= 1053 763
imp 1065 89
imp 177 1066
imp 1067 89
imp 1068 89
imp 1026 1069
imp 1070 89
imp 1064 1071
imp 1052 1072
imp 237 1073
imp 1025 1074
imp 1023 1075
all 1076
= 190 504
imp 1078 89
all 1079
imp 1080 89
* 350 17
= 1082 0
* 504 17
* 1084 17
= 243 1085
imp 1086 89
all 1087
imp 1088 89
imp 239 1089
* 504 5
* 1091 5
+ 1092 1
* 51 357
* 1094 357
= 1093 1095
imp 1096 89
all 1097
imp 1098 89
imp 178 1099
imp 1100 89
imp 1090 1101
imp 1102 89
imp 1103 89
imp 240 1104
imp 1105 89
* 433 433
+ 1107 269
* 357 271
+ 1108 1109
* 433 17
* 17 433
+ 1111 1112
* 357 279
+ 1114 51
+ 1113 1115
= 1110 1116
* 357 277
+ 1118 51
= 1107 1119
imp 1120 89
imp 177 1121
imp 1122 89
imp 1123 89
imp 238 1124
imp 1125 89
imp 1117 1126
imp 1106 1127
imp 237 1128
imp 1083 1129
imp 1081 1130
all 1131
all 1132
= 190 626
imp 1134 89
all 1135
imp 1136 89
* 626 17
* 1138 17
= 243 1139
imp 1140 89
all 1141
imp 1142 89
imp 239 1143
* 626 5
* 1145 5
+ 1146 1
= 1147 255
imp 1148 89
all 1149
imp 1150 89
imp 178 1151
imp 1152 89
imp 1144 1153
imp 1154 89
imp 1155 89
imp 240 1156
imp 1157 89
* 504 271
+ 270 1159
* 504 279
+ 1161 51
+ 276 1162
= 1160 1163
* 504 277
+ 1165 51
= 268 1166
imp 1167 89
imp 177 1168
imp 1169 89
imp 1170 89
imp 238 1171
imp 1172 89
imp 1164 1173
imp 1158 1174
imp 237 1175
imp 236 1176
imp 1137 1177
all 1178
all 1179
all 1180
spec 301 122 671
spec 1181 107 1182
spec 1133 17 1183
spec 1077 5 1184
spec 1019 1 1185
imp 845 198
imp 843 1187
spec 313 230 671
spec 1188 122 1189
mp 839 1190 671
mp 835 1191 671
mp 234 1186 1192
mp 236 1193 671
mp 237 1194 671
mp 266 1195 671
mp 283 1196 671
mp 292 958 1197
intro 1198
intro 1199
intro 1200
intro 1201
intro 1202
intro 1203
gen 1204
gen 1205
gen 1206
gen 1207
gen 1208
gen 1209
intro 1210
intro 1211
mp 577 671 671
intro 1213
intro 1214
mp 579 671 1215
intro 1216
dne 1217
intro 1218
mp 581 1212 1219
intro 1220
= 0 1
imp 1222 89
imp 1223 198
imp 97 1224
spec 188 0 671
spec 1225 1 1226
spec 97 1 671
mp 97 1227 1228
= 277 51
= 304 51
imp 1231 89
all 1232
imp 1233 89
spec 167 51 671
+ 269 1
= 1236 51
imp 1237 89
all 1238
imp 1239 89
= 304 269
imp 1241 89
all 1242
imp 1243 89
= 304 994
imp 1245 89
all 1246
imp 1247 89
+ 994 1
= 1249 5
imp 1250 89
all 1251
imp 1252 89
= 304 5
imp 1254 89
all 1255
imp 1256 89
imp 1253 1257
imp 1248 1258
imp 103 1257
imp 308 1260
all 1261
spec 120 303 671
spec 1262 277 1263
spec 1259 51 1264
s 303
s 1266
+ 1267 1
= 1268 269
imp 1269 89
all 1270
imp 1271 89
= 304 1267
imp 1273 89
all 1274
imp 1275 89
= 1268 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 1257
imp 1276 1281
spec 1262 1267 1263
spec 1282 277 1283
+ 303 303
= 1285 1267
spec 1274 303 671
= 1285 1
+ 51 51
+ 51 1289
+ 51 1290
= 1 1267
= 1267 1
+ 1290 51
= 1294 1
+ 1289 51
+ 51 1296
= 1297 190
+ 1289 1
+ 51 190
= 1299 1300
+ 51 5
+ 1302 1
+ 51 8
= 1303 1304
all 1305
spec 23 51 671
spec 1306 51 1307
spec 1301 51 1308
refl 1297
law 1310
subst 1298 1296 1290 1309 1311
+ 1290 1
+ 51 1299
= 1313 1314
spec 1306 1289 1307
spec 1315 51 1316
subst 1295 1297 1291 1312 1317
s 1290
= 1 1294
+ 1290 0
s 1321
= 1322 179
add0 1290
law 1324
refl 1322
law 1326
subst 1323 1321 1290 1325 1327
addS 1290 0
law 1329
subst 1295 1322 1319 1328 1330
refl 1294
law 1332
subst 1320 1294 1319 1331 1333
= 1267 179
= 1266 1
s 1289
= 1 1296
= 1296 1
+ 1289 0
s 1340
= 1341 179
add0 1289
law 1343
refl 1341
law 1345
subst 1342 1340 1289 1344 1346
addS 1289 0
law 1348
subst 1339 1341 1337 1347 1349
refl 1296
law 1351
subst 1338 1296 1337 1350 1352
= 1266 179
= 1 1289
= 1289 1
+ 51 0
s 1357
= 1358 179
add0 51
law 1360
refl 1358
law 1362
subst 1359 1357 51 1361 1363
addS 51 0
law 1365
subst 1356 1358 303 1364 1366
refl 1289
law 1368
subst 1355 1289 303 1367 1369
refl 1266
law 1371
subst 1354 303 1289 1370 1372
subst 1336 1337 1296 1353 1373
subst 1336 1296 1290 1309 1374
refl 1267
law 1376
subst 1335 1266 1290 1375 1377
subst 1293 1319 1294 1334 1378
subst 1293 1294 1291 1318 1379
subst 1292 1267 1291 1380 1377
+ 1289 1289
spec 1301 1289 1308
+ 1289 303
= 1384 1299
refl 1384
law 1386
subst 1385 303 1289 1370 1387
+ 1 303
= 1285 1389
refl 1285
law 1391
subst 1390 303 1289 1370 1392
subst 1288 1384 1382 1388 1393
subst 1288 1382 1291 1383 1394
subst 1288 1291 1267 1381 1395
mp 1286 1287 1396
intro 1397
mp 1276 1284 1398
* 303 303
+ 1400 1
= 1401 269
imp 1402 89
all 1403
imp 1404 89
= 1268 1400
imp 1406 89
all 1407
imp 1408 89
= 1401 5
imp 1410 89
all 1411
imp 1412 89
imp 1413 1280
imp 1409 1414
= 1268 17
imp 1416 89
all 1417
imp 1418 89
imp 103 1280
imp 1419 1420
all 1421
spec 120 1267 671
spec 1422 1400 1423
spec 1415 277 1424
= 1267 1400
imp 1293 1280
spec 105 1267 671
spec 1427 1400 1428
= 1 1400
= 1400 1
* 1289 1289
= 1432 1
* 51 1289
+ 1434 1434
= 1435 1
+ 1289 1434
= 1437 1299
= 1434 1
* 51 51
+ 1440 1440
= 1441 1
+ 51 1440
= 1443 190
spec 56 51 671
refl 1443
law 1446
subst 1444 1440 51 1445 1447
+ 1 1440
= 1441 1449
refl 1441
law 1451
subst 1450 1440 51 1445 1452
subst 1442 1443 1289 1448 1453
* 51 190
+ 1440 55
= 1455 1456
* 51 8
+ 329 55
= 1458 1459
all 1460
spec 74 51 671
spec 1461 51 1462
spec 1457 51 1463
subst 1439 1441 1289 1454 1464
refl 1437
law 1466
subst 1438 1434 1289 1465 1467
+ 1 1434
= 1435 1469
refl 1435
law 1471
subst 1470 1434 1289 1465 1472
subst 1436 1437 1382 1468 1473
* 1289 1
+ 55 55
= 1475 1476
* 1302 1
+ 55 59
= 1478 1479
all 1480
spec 80 51 671
spec 1481 51 1482
spec 1477 1289 1483
subst 1433 1435 1382 1474 1484
subst 1433 1382 1291 1383 1485
* 1289 303
= 1487 1475
refl 1487
law 1489
subst 1488 303 1289 1370 1490
* 1 303
= 1400 1492
refl 1400
law 1494
subst 1493 303 1289 1370 1495
subst 1431 1487 1432 1491 1496
subst 1431 1432 1291 1486 1497
subst 1430 1400 1291 1498 1495
subst 1293 1291 1400 1499 1380
mp 1426 1429 1500
mp 1409 1425 1501
= 1236 269
imp 1503 89
all 1504
imp 1505 89
= 1401 994
imp 1507 89
all 1508
imp 1509 89
imp 1253 1413
imp 1510 1511
= 1401 17
imp 1513 89
all 1514
imp 1515 89
imp 103 1413
imp 1516 1517
all 1518
spec 120 1400 671
spec 1519 277 1520
spec 1512 277 1521
= 304 107
imp 1523 89
all 1524
imp 1525 89
= 1401 143
imp 1527 89
all 1528
imp 1529 89
imp 1257 1530
imp 1526 1531
= 304 122
imp 1533 89
all 1534
imp 1535 89
* 303 17
+ 1537 1
* 122 5
= 1538 1539
imp 1540 89
all 1541
imp 1542 89
imp 103 1543
imp 1536 1544
all 1545
= 1538 143
imp 1547 89
all 1548
imp 1549 89
imp 103 1550
imp 1526 1551
all 1552
all 1553
spec 152 303 671
spec 1554 5 1555
spec 1546 303 1556
spec 1532 5 1557
mp 308 1558 671
mp 308 1559 671
mp 1405 1522 1560
= 277 277
= 269 1
imp 1563 1253
spec 105 277 671
spec 1564 277 1565
refl 277
law 1567
mp 1562 1566 1568
mp 1506 1561 1569
mp 1405 1502 1570
mp 1272 1399 1571
mp 1244 1265 1572
spec 1564 51 1565
mp 1230 1574 671
mp 1240 1573 1575
mp 1234 1235 1576
intro 1577
dne 1578
intro 1579
= 309 51
= 1 5
refl 1
law 1583
subst 1582 1 0 671 1584
spec 3 51 671
subst 1581 0 1 1585 1586
subst 1563 309 51 1587 671
mp 1230 1580 1588
intro 1589
refl 0
law 1591
subst 177 0 1 671 1592
mp 177 1590 1593
intro 1594
mp 1223 1229 1595
intro 1596
intro 1597
gen 1598
gen 1599
mp 314 1221 1600
intro 1601
= 993 1
* 5 17
+ 69 1604
* 230 1605
+ 995 1606
= 1607 1
* 207 1
* 1 207
+ 1609 1610
+ 269 277
* 230 1612
+ 1613 51
+ 1611 1614
= 1615 675
= 1 107
refl 17
law 1618
subst 1617 17 0 671 1619
* 207 0
* 0 207
+ 1621 1622
+ 1623 1005
= 1624 675
* 0 0
+ 269 1626
* 230 1627
+ 1628 51
+ 1623 1629
= 1630 1
* 5 122
* 5 1632
+ 51 1633
= 1 675
= 675 1
+ 1633 51
* 17 230
* 17 1638
+ 1639 1
+ 1 1639
= 1640 1641
spec 15 1633 671
spec 1642 51 1643
= 675 309
= 674 1
* 5 1539
* 17 244
= 1648 70
* 230 1
* 1 230
= 1650 1651
spec 66 122 671
spec 1652 5 1653
refl 1647
law 1655
subst 1649 1539 1632 1654 1656
* 1632 5
* 1638 1
* 17 1650
= 1659 1660
* 143 1
* 107 59
= 1662 1663
all 1664
spec 86 5 671
spec 1665 122 1666
spec 1661 5 1667
* 1539 5
= 245 996
refl 1669
law 1671
subst 1670 1539 1632 1654 1672
= 1 245
* 244 1
* 230 70
= 1675 1676
* 977 1
* 350 59
= 1678 1679
all 1680
spec 86 122 671
spec 1681 5 1682
spec 1677 5 1683
subst 1674 1669 284 1684 1672
subst 1646 1669 1658 1673 1685
subst 1646 1658 1647 1668 1686
subst 1646 1647 1633 1657 1687
refl 285
law 1689
subst 1645 284 1633 1688 1690
subst 1636 1637 1634 1644 1691
subst 1635 285 1634 1692 1690
+ 0 1634
spec 3 1634 671
+ 277 1626
* 122 1696
+ 1697 51
+ 0 1698
+ 0 1629
= 1700 2
= 1629 1
= 1629 309
= 1628 1
= 1628 1650
= 1627 1
+ 277 0
add0 277
law 1708
= 1627 1236
mul0 0
law 1711
refl 1696
law 1713
subst 1710 1626 0 1712 1714
subst 1706 1707 277 1709 1715
refl 1697
law 1717
subst 1705 1696 277 1716 1718
subst 1704 284 1633 1688 1719
refl 1698
law 1721
subst 1703 1697 1633 1720 1722
subst 1702 1637 1634 1644 1723
refl 1699
law 1725
subst 1701 1698 1634 1724 1726
+ 1 1629
= 1630 1728
* 267 0
* 0 267
+ 1730 1731
= 1623 1
+ 0 0
add0 0
law 1735
+ 0 1731
+ 0 1622
= 1738 2
= 1622 1
+ 51 107
* 0 1741
spec 49 1741 671
= 1622 48
= 207 1
+ 107 51
+ 1 122
= 123 1747
spec 15 107 671
spec 1748 51 1749
= 1 834
= 834 1
+ 107 0
s 1753
+ 122 0
s 1755
= 1756 179
add0 107
law 1758
refl 1754
law 1760
subst 1757 1753 107 1759 1761
addS 107 0
law 1763
subst 1752 1754 267 1762 1764
refl 1746
law 1766
subst 1751 1746 267 1765 1767
subst 1745 1746 1741 1750 1768
refl 1731
law 1770
subst 1744 267 1741 1769 1771
subst 1740 1742 0 1743 1772
refl 1737
law 1774
subst 1739 1731 0 1773 1775
+ 1 1622
= 1623 1777
= 1621 1
* 1741 0
mul0 1741
law 1781
* 1 0
= 1621 1783
refl 1730
law 1785
subst 1784 267 1741 1769 1786
subst 1779 1780 0 1782 1787
refl 1732
law 1789
subst 1778 1730 0 1788 1790
subst 1733 1737 1734 1776 1791
subst 1733 1734 0 1736 1792
+ 1732 1698
refl 1794
law 1795
subst 1729 1732 0 1793 1796
subst 1631 1699 1694 1727 1797
subst 1631 1694 1634 1695 1798
subst 1631 1634 285 1693 1799
subst 1625 0 1 1585 1800
subst 1616 0 17 1620 1801
subst 1608 282 285 1802 671
= 1 1607
+ 993 278
+ 1805 1606
= 1806 993
+ 993 1626
+ 1808 998
= 1809 993
* 17 0
* 0 17
+ 1811 1812
* 230 1813
+ 1808 1814
= 1815 1
+ 107 994
+ 107 1817
+ 51 1818
= 1 993
* 1741 1741
+ 51 122
* 1822 1822
= 1823 1
+ 1741 1817
+ 1822 1
+ 51 123
= 1826 1827
spec 1306 107 1307
spec 1828 1817 1829
* 51 1741
* 107 1741
+ 1831 1832
* 51 1822
* 122 1822
+ 1834 1835
= 1836 1
+ 1741 1832
+ 1822 1835
= 1839 1826
= 1835 1
* 107 51
+ 1842 994
* 122 51
+ 1844 1054
+ 1 1054
= 1845 1846
spec 53 107 671
refl 1843
law 1849
subst 1847 1842 107 1848 1850
* 122 190
* 122 1
+ 1844 1853
= 1852 1854
* 230 8
+ 251 1650
= 1856 1857
all 1858
spec 74 107 671
spec 1859 51 1860
spec 1855 107 1861
subst 1841 1843 1817 1851 1862
refl 1838
law 1864
subst 1840 1832 1817 1863 1865
+ 1 1835
= 1836 1867
= 1834 1
+ 1440 241
+ 1440 254
= 1871 1
+ 51 241
+ 51 254
= 1874 190
spec 56 107 671
refl 1873
law 1877
subst 1875 241 107 1876 1878
+ 1 254
= 1871 1880
refl 1870
law 1882
subst 1881 1440 51 1445 1883
subst 1872 1873 1741 1879 1884
spec 1457 107 1463
subst 1869 1870 1741 1885 1886
refl 1833
law 1888
subst 1868 1831 1741 1887 1889
subst 1837 1838 1825 1866 1890
* 1822 1
+ 55 1853
= 1892 1893
spec 1481 107 1482
spec 1894 1741 1895
subst 1824 1833 1825 1891 1896
subst 1824 1825 1819 1830 1897
* 1741 267
* 1822 207
= 1900 1892
refl 1899
law 1902
subst 1901 267 1741 1769 1903
= 993 1610
refl 268
law 1906
subst 1905 267 1741 1769 1907
subst 1603 1899 1821 1904 1908
subst 1603 1821 1819 1898 1909
subst 1820 268 1819 1910 1907
+ 1819 0
add0 1819
law 1913
* 5 0
* 0 5
+ 1915 1916
* 122 1917
+ 1819 1918
+ 122 1054
+ 122 1920
+ 51 1921
+ 1922 1814
+ 1922 1
= 1923 1924
= 1814 1
* 122 0
mul0 122
law 1928
= 1814 1650
= 1813 1
+ 0 1916
+ 0 1812
= 1933 2
spec 49 5 671
refl 1932
law 1936
subst 1934 1916 0 1935 1937
+ 1 1812
= 1813 1939
mul0 5
law 1941
refl 1917
law 1943
subst 1940 1915 0 1942 1944
subst 1931 1932 1734 1938 1945
subst 1931 1734 0 1736 1946
refl 1918
law 1948
subst 1930 1917 0 1947 1949
subst 1926 1927 0 1929 1950
refl 1919
law 1952
subst 1925 1918 0 1951 1953
+ 1 1814
= 1815 1955
+ 268 1626
= 1808 1
+ 1819 1626
+ 1922 1626
= 1960 1924
refl 1959
law 1962
subst 1961 1626 0 1712 1963
+ 1 1626
= 1808 1965
refl 1957
law 1967
subst 1966 268 1819 1910 1968
subst 1958 1959 1912 1964 1969
subst 1958 1912 1819 1914 1970
+ 1957 1918
refl 1972
law 1973
subst 1956 1957 1819 1971 1974
subst 1816 1919 1912 1954 1975
subst 1816 1912 1819 1914 1976
subst 1816 1819 268 1911 1977
subst 1810 0 1 1585 1978
subst 1807 0 17 1620 1979
refl 273
law 1981
subst 1804 273 268 1980 1982
subst 1603 273 285 1803 1983
mp 286 673 1984
intro 1985
mp 289 672 1986
intro 1987
intro 1988
= 5 0
* 122 278
= 0 1991
* 230 277
= 190 1993
imp 1994 89
all 1995
imp 1996 89
imp 198 1223
spec 175 0 671
spec 1998 1991 1999
= 190 277
imp 2001 89
all 2002
imp 2003 89
= 190 977
imp 2005 89
all 2006
imp 2007 89
imp 198 2008
imp 962 2009
spec 205 122 671
spec 2010 278 2011
mp 234 2012 671
spec 205 1 671
spec 204 1 2014
mp 177 671 1593
intro 2016
mp 1223 1229 2017
mp 198 2015 2018
mp 198 2019 2018
mp 2004 2013 2020
mp 1997 2000 2021
= 1 1993
= 1993 1
* 303 107
+ 994 2025
* 303 1
+ 278 2027
= 2028 0
= 1 122
refl 107
law 2031
subst 2030 107 0 671 2032
* 303 0
+ 1626 2034
= 2035 1
+ 0 2034
= 2037 2
= 2034 1
* 1289 0
mul0 1289
law 2041
= 2034 1783
refl 2034
law 2044
subst 2043 303 1289 1370 2045
subst 2039 2040 0 2042 2046
refl 2037
law 2048
subst 2038 2034 0 2047 2049
+ 1 2034
= 2035 2051
refl 2035
law 2053
subst 2052 1626 0 1712 2054
subst 2036 2037 1734 2050 2055
subst 2036 1734 0 1736 2056
subst 2029 0 107 2033 2057
* 303 122
+ 1054 2059
= 1 2060
+ 2026 51
+ 1991 51
= 2062 2063
+ 2060 1
+ 1993 1
= 2065 2066
= 2060 1993
imp 2067 2068
* 303 230
+ 833 2070
+ 2071 1
= 2072 8
= 2071 5
imp 2073 2074
all 2075
spec 40 2026 671
spec 2076 1991 2077
spec 2069 51 2078
+ 2060 51
= 2080 1
+ 1993 51
= 1615 2082
+ 278 277
* 230 2084
+ 2085 51
+ 1623 2086
= 2087 2082
= 1 17
refl 5
law 2090
subst 2089 5 0 671 2091
+ 1626 277
* 230 2093
+ 2094 51
+ 1623 2095
= 2096 1
* 1 122
* 1 2098
+ 51 2099
= 1 2082
= 2082 1
+ 2099 51
* 5 230
* 5 2104
+ 2105 1
+ 1 2105
= 2106 2107
spec 15 2099 671
spec 2108 51 2109
= 2082 309
* 1 1853
* 5 251
= 2113 59
spec 1652 1 1653
refl 2112
law 2116
subst 2114 1853 2098 2115 2117
* 2098 1
* 2104 1
* 5 1650
= 2120 2121
spec 86 1 671
spec 85 122 2123
spec 2122 1 2124
* 1853 1
= 252 64
refl 2126
law 2128
subst 2127 1853 2098 2115 2129
= 1 252
* 251 1
* 230 59
= 2132 2133
spec 1681 1 1682
spec 2134 1 2135
subst 2131 2126 1991 2136 2129
subst 2024 2126 2119 2130 2137
subst 2024 2119 2112 2125 2138
subst 2024 2112 2099 2118 2139
refl 2063
law 2141
subst 2111 1991 2099 2140 2142
subst 2102 2103 2100 2110 2143
subst 2101 2063 2100 2144 2142
+ 0 2100
spec 3 2100 671
+ 1626 278
* 122 2148
+ 2149 51
+ 0 2150
+ 0 2095
= 2152 2
= 2095 1
= 2095 309
= 2094 1
= 2094 1650
= 2093 1
+ 0 278
spec 3 278 671
+ 1 277
= 2093 2161
refl 2148
law 2163
subst 2162 1626 0 1712 2164
subst 2158 2159 278 2160 2165
refl 2149
law 2167
subst 2157 2148 278 2166 2168
subst 2156 1991 2099 2140 2169
refl 2150
law 2171
subst 2155 2149 2099 2170 2172
subst 2154 2103 2100 2110 2173
refl 2151
law 2175
subst 2153 2150 2100 2174 2176
+ 1 2095
= 2096 2178
+ 1732 2150
refl 2180
law 2181
subst 2179 1732 0 1793 2182
subst 2097 2151 2146 2177 2183
subst 2097 2146 2100 2147 2184
subst 2097 2100 2063 2145 2185
subst 2088 0 5 2092 2186
subst 2083 0 17 1620 2187
subst 1608 282 2063 2188 671
= 1806 2080
+ 64 59
* 230 2191
+ 1808 2192
= 2193 2080
+ 1916 1915
* 230 2195
+ 1808 2196
= 2197 1
= 1 2080
+ 1818 51
+ 1921 51
= 2201 1
+ 51 1817
+ 107 2203
+ 122 190
= 2205 1827
+ 230 8
+ 230 1
+ 5 2208
= 2207 2209
all 2210
spec 34 107 671
spec 2211 51 2212
spec 2206 1817 2213
+ 1817 51
+ 107 2215
+ 1920 51
+ 122 2217
= 2218 123
= 2217 1
+ 51 994
+ 107 2221
spec 2206 994 2213
+ 994 51
+ 107 2224
+ 1054 51
+ 122 2226
= 2227 123
+ 1054 1
= 2229 1846
spec 15 994 671
spec 2230 51 2231
refl 2225
law 2233
subst 2228 2224 2221 2232 2234
+ 1920 1
+ 122 2229
= 2236 2237
+ 230 5
+ 2239 1
= 2240 2207
all 2241
spec 23 107 671
spec 2242 994 2243
spec 2238 51 2244
subst 2220 2225 2222 2235 2245
subst 2220 2222 2203 2223 2246
refl 2216
law 2248
subst 2219 2215 2203 2247 2249
+ 1921 1
+ 122 2236
= 2251 2252
spec 2242 1817 2243
spec 2253 51 2254
subst 2202 2216 2204 2250 2255
subst 2202 2204 1819 2214 2256
= 2080 309
= 2060 1
+ 107 107
+ 994 2260
+ 122 122
+ 1054 2262
= 2263 1
+ 994 107
+ 107 2265
+ 1054 122
+ 122 2267
= 2268 123
spec 2230 107 2231
refl 2266
law 2271
subst 2269 2265 1817 2270 2272
+ 1054 123
= 2274 2237
+ 833 8
+ 833 1
+ 5 2277
= 2276 2278
all 2279
spec 34 994 671
spec 2280 107 2281
spec 2275 107 2282
subst 2264 2266 1818 2273 2283
= 2060 2229
= 2059 1
* 1289 107
* 1289 122
= 2288 1
+ 241 241
+ 254 254
= 2291 1
+ 107 241
+ 122 254
= 2294 123
refl 2293
law 2296
subst 2295 241 107 1876 2297
= 2291 1880
refl 2290
law 2300
subst 2299 241 107 1876 2301
subst 2292 2293 2260 2298 2302
spec 1477 107 1483
subst 2289 2290 2260 2303 2304
= 2059 2098
refl 2025
law 2307
subst 2306 303 1289 1370 2308
subst 2286 2287 2260 2305 2309
refl 2026
law 2311
subst 2285 2025 2260 2310 2312
subst 2259 2261 1818 2284 2313
refl 2062
law 2315
subst 2258 2026 1818 2314 2316
subst 2081 2200 1819 2257 2317
subst 2199 2062 1819 2318 2316
+ 48 1783
* 122 2320
+ 1819 2321
+ 1922 2196
= 2323 1924
= 2196 1
= 2196 1650
= 2195 1
+ 0 1783
+ 0 1915
= 2329 2
mul0 1
law 2331
refl 2328
law 2333
subst 2330 1783 0 2332 2334
+ 1 1915
= 2195 2336
spec 49 1 671
refl 2320
law 2339
subst 2337 48 0 2338 2340
subst 2327 2328 1734 2335 2341
subst 2327 1734 0 1736 2342
refl 2321
law 2344
subst 2326 2320 0 2343 2345
subst 2325 1927 0 1929 2346
refl 2322
law 2348
subst 2324 2321 0 2347 2349
+ 1 2196
= 2197 2351
+ 1957 2321
refl 2353
law 2354
subst 2352 1957 1819 1971 2355
subst 2198 2322 1912 2350 2356
subst 2198 1912 1819 1914 2357
subst 2198 1819 2062 2319 2358
subst 2194 0 5 2092 2359
subst 2190 0 17 1620 2360
subst 1804 273 2062 2361 1982
subst 2081 273 2063 2189 2362
mp 2064 2079 2363
subst 2061 2026 1991 2364 2312
subst 2024 2026 0 2058 2365
refl 1991
law 2367
subst 2023 1991 0 2366 2368
mp 1992 2022 2369
intro 2370
dne 2371
intro 2372
s 1054
+ 2374 1
= 2375 1054
imp 2376 89
all 2377
imp 2378 89
spec 167 994 671
= 2066 1054
imp 2381 89
all 2382
imp 2383 89
= 2375 1993
imp 2385 89
all 2386
imp 2387 89
s 833
+ 2389 1
* 350 269
= 2390 2391
imp 2392 89
all 2393
imp 2394 89
+ 2391 1
= 2396 5
imp 2397 89
all 2398
imp 2399 89
= 2390 5
imp 2401 89
all 2402
imp 2403 89
imp 2400 2404
imp 2395 2405
s 844
+ 2407 1
= 2408 17
imp 2409 89
all 2410
imp 2411 89
= 2408 5
imp 2413 89
all 2414
imp 2415 89
imp 103 2416
imp 2412 2417
all 2418
s 994
spec 120 2420 671
spec 2419 1991 2421
spec 2406 994 2422
+ 0 1054
s 2424
+ 2425 1
= 2426 2060
imp 2427 89
all 2428
imp 2429 89
= 2375 2425
imp 2431 89
all 2432
imp 2433 89
+ 0 833
s 2435
= 2390 2436
imp 2437 89
all 2438
imp 2439 89
+ 2436 1
= 2441 5
imp 2442 89
all 2443
imp 2444 89
imp 2445 2404
imp 2440 2446
+ 0 994
s 2448
spec 2419 2449 2421
spec 2447 2026 2450
= 2420 2449
= 2374 1
imp 2453 2404
spec 105 2420 671
spec 2454 2449 2455
= 1 2425
= 2425 1
= 1 2226
= 2226 1
+ 994 0
s 2461
+ 1054 0
s 2463
= 2464 179
add0 994
law 2466
refl 2462
law 2468
subst 2465 2461 994 2467 2469
addS 994 0
law 2471
subst 2460 2462 2420 2470 2472
refl 2224
law 2474
subst 2459 2224 2420 2473 2475
= 2425 179
spec 3 994 671
refl 2449
law 2479
subst 2477 2448 994 2478 2480
subst 2458 2420 2224 2476 2481
subst 2458 2224 2221 2232 2482
subst 2457 2449 2221 2483 2480
subst 2453 2224 2221 2232 2476
subst 2453 2221 2449 2484 2485
mp 2452 2456 2486
mp 2434 2451 2487
+ 2059 1054
+ 2489 1
= 2490 2060
imp 2491 89
all 2492
imp 2493 89
= 2426 2489
imp 2495 89
all 2496
imp 2497 89
+ 2070 833
= 2441 2499
imp 2500 89
all 2501
imp 2502 89
+ 2499 1
= 2504 5
imp 2505 89
all 2506
imp 2507 89
imp 2508 2445
imp 2503 2509
+ 0 844
s 2511
+ 2512 1
= 2513 17
imp 2514 89
all 2515
imp 2516 89
= 2513 5
imp 2518 89
all 2519
imp 2520 89
imp 103 2521
imp 2517 2522
all 2523
+ 2025 994
spec 120 2449 671
spec 2524 2525 2526
spec 2510 2026 2527
= 2229 1054
imp 2529 89
all 2530
imp 2531 89
= 190 2059
imp 2533 89
all 2534
imp 2535 89
= 190 2070
imp 2537 89
all 2538
imp 2539 89
= 2277 5
imp 2541 89
all 2542
imp 2543 89
+ 2070 5
= 2441 2545
imp 2546 89
all 2547
imp 2548 89
imp 2544 2549
imp 2540 2550
* 303 350
= 190 2552
imp 2553 89
all 2554
imp 2555 89
+ 0 17
s 2557
+ 2558 1
+ 2552 5
= 2559 2560
imp 2561 89
all 2562
imp 2563 89
imp 103 2564
imp 2556 2565
all 2566
= 190 107
imp 2568 89
all 2569
imp 2570 89
= 2559 130
imp 2572 89
all 2573
imp 2574 89
imp 103 2575
imp 2571 2576
all 2577
all 2578
spec 223 0 671
spec 2579 2025 2580
spec 2567 994 2581
spec 2551 994 2582
= 190 122
imp 2584 89
all 2585
imp 2586 89
= 190 303
imp 2588 89
all 2589
imp 2590 89
* 303 5
= 190 2592
imp 2593 89
all 2594
imp 2595 89
imp 198 2596
imp 2591 2597
spec 205 303 671
spec 2598 107 2599
spec 228 51 671
mp 2591 2600 2601
= 0 107
imp 2603 89
= 2 122
imp 2605 89
all 2606
imp 2607 89
spec 1225 107 1226
spec 97 107 671
mp 2608 2609 2610
subst 177 0 107 671 1592
mp 966 671 2612
intro 2613
mp 2604 2611 2614
mp 2587 2602 2615
mp 2536 2583 2616
spec 92 994 671
mp 2532 2617 2618
mp 2498 2528 2619
= 2525 2026
= 2489 1
imp 2622 2508
spec 105 2525 671
spec 2623 2026 2624
subst 2061 2026 1818 2314 2312
+ 2260 994
+ 2262 1
+ 122 123
= 2628 2629
spec 2242 107 2243
spec 2630 994 2631
= 2489 1846
refl 2525
law 2634
subst 2633 2025 2260 2310 2635
subst 2622 2627 1818 2632 2636
subst 2622 1818 2026 2626 2637
mp 2621 2625 2638
mp 2494 2620 2639
mp 2430 2488 2640
subst 2404 2026 1991 2364 2641
mp 2388 2423 2642
= 253 1054
imp 2644 89
all 2645
imp 2646 89
= 2066 252
imp 2648 89
all 2649
imp 2650 89
* 1082 17
= 2396 2652
imp 2653 89
all 2654
imp 2655 89
+ 2652 1
= 2657 5
imp 2658 89
all 2659
imp 2660 89
imp 2661 2400
imp 2656 2662
* 357 994
+ 2664 1
= 2665 17
imp 2666 89
all 2667
imp 2668 89
= 2665 5
imp 2670 89
all 2671
imp 2672 89
imp 103 2673
imp 2669 2674
all 2675
spec 120 1991 671
spec 2676 2126 2677
spec 2663 994 2678
= 1991 2126
imp 2024 2400
spec 105 1991 671
spec 2681 2126 2682
= 252 1
* 2104 5
= 2685 1
subst 2686 2112 2099 2118 2125
subst 2684 2119 2099 2687 2130
subst 2131 2126 2099 2688 2129
subst 2024 2099 2126 2689 2140
mp 2680 2683 2690
mp 2651 2679 2691
= 969 1054
imp 2693 89
all 2694
imp 2695 89
= 2657 981
imp 2697 89
all 2698
imp 2699 89
= 1029 5
imp 2701 89
all 2702
imp 2703 89
imp 2704 2661
imp 2700 2705
* 357 107
* 2707 107
+ 2708 1
= 2709 17
imp 2710 89
all 2711
imp 2712 89
= 2709 5
imp 2714 89
all 2715
imp 2716 89
imp 103 2717
imp 2713 2718
all 2719
spec 120 2126 671
spec 2720 242 2721
spec 2706 994 2722
mp 178 671 671
mp 259 2723 2724
= 242 994
= 255 1
imp 2727 2704
spec 105 242 671
spec 2728 994 2729
= 255 2098
refl 242
law 2732
subst 2731 241 107 1876 2733
mp 2726 2730 2734
mp 2696 2725 2735
mp 2647 2692 2736
mp 2384 2643 2737
mp 2379 2380 2738
intro 2739
dne 2740
intro 2741
dne 2742
mp 966 2373 2743
intro 2744
= 0 59
spec 1998 59 1999
= 190 143
imp 2748 89
all 2749
imp 2750 89
imp 198 2751
imp 2571 2752
spec 205 5 671
spec 2753 1 2754
= 0 5
imp 2756 89
= 2 17
imp 2758 89
all 2759
imp 2760 89
spec 1225 5 1226
spec 97 5 671
mp 2761 2762 2763
subst 177 0 5 671 1592
mp 1990 671 2765
intro 2766
mp 2757 2764 2767
mp 194 2755 2768
mp 198 2769 2018
mp 202 2747 2770
= 1 69
refl 59
law 2773
subst 2772 59 0 671 2774
mp 2746 2771 2775
intro 2776
dne 2777
mp 1990 2745 2778
intro 2779
dne 2780
mp 177 1989 2781
intro 2782
s 674
+ 2784 1
= 2785 674
imp 2786 89
all 2787
imp 2788 89
spec 167 284 671
= 1249 674
imp 2791 89
all 2792
imp 2793 89
= 2785 994
imp 2795 89
all 2796
imp 2797 89
* 350 994
s 2799
+ 2800 1
= 2801 1054
imp 2802 89
all 2803
imp 2804 89
= 2229 5
imp 2806 89
all 2807
imp 2808 89
= 2801 5
imp 2810 89
all 2811
imp 2812 89
imp 2809 2813
imp 2805 2814
* 357 1054
s 2816
+ 2817 1
= 2818 17
imp 2819 89
all 2820
imp 2821 89
= 2818 5
imp 2823 89
all 2824
imp 2825 89
imp 103 2826
imp 2822 2827
all 2828
s 284
spec 120 2830 671
spec 2829 269 2831
spec 2815 284 2832
+ 1537 284
= 1 994
+ 269 51
+ 2834 51
= 2836 2837
+ 2025 674
+ 2839 1
= 1249 2840
= 994 2839
imp 2841 2842
= 2229 8
= 1054 5
imp 2844 2845
all 2846
spec 40 269 671
spec 2847 2834 2848
spec 2843 51 2849
= 2224 1
* 179 107
* 107 179
+ 2852 2853
+ 2854 1614
+ 2839 51
= 2855 2856
+ 241 1842
+ 2858 1005
= 2859 2856
+ 2858 1629
= 2861 1
+ 17 17
+ 1633 2863
+ 51 2864
= 1 2856
= 2856 1
+ 2864 51
+ 1639 2260
+ 2869 51
= 2870 1
+ 51 2863
+ 1633 2872
+ 1639 190
+ 51 1640
= 2874 2875
* 107 350
* 107 2877
+ 2878 8
+ 2878 1
+ 5 2880
= 2879 2881
all 2882
spec 34 1633 671
spec 2883 51 2884
spec 2876 2863 2885
+ 2863 51
+ 1633 2887
+ 2260 51
+ 1639 2889
= 2890 1640
= 2889 1
+ 51 17
+ 17 2893
+ 107 190
+ 51 108
= 2895 2896
+ 122 8
+ 5 123
= 2898 2899
all 2900
spec 34 17 671
spec 2901 51 2902
spec 2897 17 2903
+ 17 51
+ 17 2905
+ 107 1746
= 2907 108
+ 1 107
= 108 2909
spec 15 17 671
spec 2910 51 2911
refl 2906
law 2913
subst 2908 2905 2893 2912 2914
+ 2260 1
+ 107 108
= 2916 2917
+ 122 5
+ 2919 1
= 2920 2898
all 2921
spec 23 17 671
spec 2922 17 2923
spec 2918 51 2924
subst 2892 2906 2894 2915 2925
subst 2892 2894 2872 2904 2926
refl 2888
law 2928
subst 2891 2887 2872 2927 2929
+ 2869 1
+ 1639 2916
= 2931 2932
+ 2878 5
+ 2934 1
= 2935 2879
all 2936
spec 23 1633 671
spec 2937 2863 2938
spec 2933 51 2939
subst 2871 2888 2873 2930 2940
subst 2871 2873 2865 2886 2941
= 2856 309
= 2839 1
+ 2863 1633
+ 2260 1639
= 2946 1
+ 1633 17
+ 17 2948
+ 107 1640
+ 1639 108
= 2950 2951
spec 2901 1633 2902
spec 2952 17 2953
+ 17 1633
+ 17 2955
+ 107 1639
+ 107 2957
= 2958 108
spec 2910 1633 2911
refl 2956
law 2961
subst 2959 2955 2948 2960 2962
spec 2918 1633 2924
subst 2947 2956 2949 2963 2964
subst 2947 2949 2864 2954 2965
+ 2863 284
+ 2260 674
= 2968 2916
refl 2967
law 2970
subst 2969 284 1633 1688 2971
+ 1 674
= 2839 2973
= 2025 1
* 1289 17
= 2287 1
* 51 17
+ 2978 2978
= 2290 1
+ 17 2978
= 2293 108
spec 56 17 671
refl 2981
law 2984
subst 2982 2978 17 2983 2985
+ 1 241
= 2290 2987
refl 2979
law 2989
subst 2988 2978 17 2983 2990
subst 2980 2981 2863 2986 2991
spec 1477 17 1483
subst 2977 2979 2863 2992 2993
* 1 107
= 2025 2995
refl 1537
law 2997
subst 2996 303 1289 1370 2998
subst 2975 2976 2863 2994 2999
refl 2834
law 3001
subst 2974 1537 2863 3000 3002
subst 2944 2967 2945 2972 3003
subst 2944 2945 2864 2966 3004
refl 2837
law 3006
subst 2943 2834 2864 3005 3007
subst 2867 2868 2865 2942 3008
subst 2866 2837 2865 3009 3007
+ 2863 1634
+ 51 1639
+ 2260 3012
= 3013 1
+ 51 2948
+ 17 3015
+ 1639 107
+ 51 3017
+ 107 3018
= 3019 1
+ 51 2949
+ 107 3017
+ 51 3022
= 3023 190
refl 3021
law 3025
subst 3024 2949 2864 2954 3026
spec 2897 2948 2903
subst 3020 3021 2865 3027 3028
+ 17 1634
+ 17 3030
+ 107 3012
+ 107 3032
= 3033 108
= 3032 1
+ 51 2955
+ 51 2957
= 3037 190
refl 3036
law 3039
subst 3038 2955 2948 2960 3040
spec 2897 1633 2903
subst 3035 3036 3015 3041 3042
refl 3031
law 3044
subst 3034 3030 3015 3043 3045
spec 2918 1634 2924
subst 3014 3031 3016 3046 3047
subst 3014 3016 2865 3029 3048
+ 2863 1698
+ 2260 1629
= 3051 2916
refl 3050
law 3053
subst 3052 1698 1634 1724 3054
= 2861 1728
* 17 51
+ 2978 3057
= 2858 1
+ 17 3057
+ 107 1842
= 3061 108
spec 53 17 671
refl 3060
law 3064
subst 3062 3057 17 3063 3065
+ 1 1842
= 2858 3067
refl 3058
law 3069
subst 3068 2978 17 2983 3070
subst 3059 3060 2863 3066 3071
+ 3058 1698
refl 3073
law 3074
subst 3056 3058 2863 3072 3075
subst 2862 3050 3011 3055 3076
subst 2862 3011 2865 3049 3077
subst 2862 2865 2837 3010 3078
subst 2860 0 1 1585 3079
subst 2857 0 107 2033 3080
subst 1608 282 2837 3081 671
* 179 179
+ 3083 994
+ 3084 1606
= 3085 2224
+ 1440 994
+ 3087 998
= 3088 2224
+ 3087 1814
= 3090 1
+ 51 269
= 1 2224
+ 1 994
= 1249 3094
spec 15 269 671
spec 3095 51 3096
refl 2836
law 3098
subst 3093 2836 3092 3097 3099
+ 3092 0
add0 3092
law 3102
+ 3092 1918
+ 2221 1814
+ 2221 1
= 3105 3106
refl 3104
law 3108
subst 3107 1918 0 1951 3109
= 3090 1955
+ 1440 269
= 3087 3094
refl 3112
law 3114
subst 3113 1440 51 1445 3115
+ 3112 1918
refl 3117
law 3118
subst 3111 3112 3092 3116 3119
subst 3091 3104 3101 3110 3120
subst 3091 3101 3092 3103 3121
subst 3091 3092 2836 3100 3122
subst 3089 0 1 1585 3123
subst 3086 0 107 2033 3124
subst 1804 273 2836 3125 1982
subst 2851 273 2837 3082 3126
mp 2838 2850 3127
refl 269
law 3129
subst 2835 269 2834 3128 3130
+ 0 674
s 3132
+ 3133 1
= 3134 2839
imp 3135 89
all 3136
imp 3137 89
= 2785 3133
imp 3139 89
all 3140
imp 3141 89
+ 0 2799
s 3143
= 2801 3144
imp 3145 89
all 3146
imp 3147 89
+ 3144 1
= 3149 5
imp 3150 89
all 3151
imp 3152 89
imp 3153 2813
imp 3148 3154
+ 0 284
s 3156
spec 2829 3157 2831
spec 3155 2834 3158
= 2830 3157
= 2784 1
imp 3161 2813
spec 105 2830 671
spec 3162 3157 3163
= 1 3133
= 3133 1
s 1633
+ 1639 51
= 1 3168
= 3168 1
+ 1633 0
s 3171
+ 1639 0
s 3173
= 3174 179
add0 1633
law 3176
refl 3172
law 3178
subst 3175 3171 1633 3177 3179
addS 1633 0
law 3181
subst 3170 3172 3167 3180 3182
refl 1637
law 3184
subst 3169 1637 3167 3183 3185
= 3133 179
= 3132 1
+ 0 1633
spec 3 1633 671
= 3132 2
refl 3156
law 3192
subst 3191 284 1633 1688 3193
subst 3188 3189 1633 3190 3194
refl 3157
law 3196
subst 3187 3156 1633 3195 3197
subst 3166 3167 1637 3186 3198
subst 3166 1637 1634 1644 3199
subst 3165 3157 1634 3200 3197
= 2784 179
refl 2830
law 3203
subst 3202 284 1633 1688 3204
subst 3161 3167 1637 3186 3205
subst 3161 1637 1634 1644 3206
subst 3161 1634 3157 3201 3207
mp 3160 3164 3208
mp 3142 3159 3209
= 2840 2839
imp 3211 89
all 3212
imp 3213 89
+ 2059 2799
= 3149 3215
imp 3216 89
all 3217
imp 3218 89
+ 3215 1
= 3220 5
imp 3221 89
all 3222
imp 3223 89
imp 3224 3153
imp 3219 3225
+ 0 2816
s 3227
+ 3228 1
= 3229 17
imp 3230 89
all 3231
imp 3232 89
= 3229 5
imp 3234 89
all 3235
imp 3236 89
imp 103 3237
imp 3233 3238
all 3239
spec 120 3157 671
spec 3240 2834 3241
spec 3226 2834 3242
+ 674 1
= 3244 674
imp 3245 89
all 3246
imp 3247 89
= 190 2025
imp 3249 89
all 3250
imp 3251 89
+ 2799 1
= 3253 5
imp 3254 89
all 3255
imp 3256 89
+ 2059 5
= 3149 3258
imp 3259 89
all 3260
imp 3261 89
imp 3257 3262
imp 2536 3263
= 2559 2545
imp 3265 89
all 3266
imp 3267 89
imp 103 3268
imp 2540 3269
all 3270
spec 2579 1537 2580
spec 3271 284 3272
spec 3264 284 3273
spec 2598 17 2599
mp 2591 3275 2601
= 0 17
imp 3277 89
= 2 107
imp 3279 89
all 3280
imp 3281 89
spec 1225 17 1226
spec 97 17 671
mp 3282 3283 3284
subst 177 0 17 671 1592
mp 238 671 3286
intro 3287
mp 3278 3285 3288
mp 2571 3276 3289
mp 3252 3274 3290
spec 92 284 671
mp 3248 3291 3292
mp 3138 3243 3293
= 2834 2834
imp 2944 3224
spec 105 2834 671
spec 3296 2834 3297
mp 3295 3298 3002
mp 3214 3294 3299
mp 3138 3210 3300
subst 2813 2834 269 3131 3301
mp 2798 2833 3302
= 243 674
imp 3304 89
all 3305
imp 3306 89
= 1249 242
imp 3308 89
all 3309
imp 3310 89
= 2229 255
imp 3312 89
all 3313
imp 3314 89
= 969 5
imp 3316 89
all 3317
imp 3318 89
imp 3319 2809
imp 3315 3320
= 2277 17
imp 3322 89
all 3323
imp 3324 89
imp 103 2544
imp 3325 3326
all 3327
* 2978 17
spec 120 269 671
spec 3328 3329 3330
spec 3321 284 3331
= 269 3329
= 994 1
imp 3334 2809
spec 105 269 671
spec 3335 3329 3336
= 1 242
= 242 2995
refl 3329
law 3340
subst 3339 2978 17 2983 3341
subst 3338 3329 269 3342 3341
mp 3333 3337 3343
mp 3311 3332 3344
+ 245 1
= 3346 674
imp 3347 89
all 3348
imp 3349 89
+ 971 1
= 3351 5
imp 3352 89
all 3353
imp 3354 89
imp 3355 3319
imp 975 3356
= 1029 17
imp 3358 89
all 3359
imp 3360 89
imp 103 2704
imp 3361 3362
all 3363
spec 120 3329 671
spec 3364 1669 3365
spec 3357 284 3366
mp 239 671 671
mp 249 3367 3368
= 1669 284
= 245 1
imp 3371 3355
spec 105 1669 671
spec 3372 284 3373
= 1 674
refl 284
law 3376
subst 3375 284 1633 1688 3377
* 1638 17
= 3379 1
subst 3380 1647 1633 1657 1668
subst 3371 1658 1633 3381 1673
subst 3371 1633 284 3378 3382
mp 3370 3374 3383
mp 3350 3369 3384
mp 3307 3345 3385
mp 2794 3303 3386
mp 2789 2790 3387
intro 3388
dne 3389
intro 3390
mp 177 3391 3368
intro 3392
= 0 235
= 190 963
imp 3395 89
all 3396
imp 3397 89
spec 1998 235 1999
= 190 251
imp 3400 89
all 3401
imp 3402 89
imp 198 3403
imp 234 3404
spec 205 107 671
spec 3405 17 3406
mp 2587 3407 2615
mp 2571 3408 3289
mp 3398 3399 3409
= 1 963
refl 235
law 3412
subst 3411 235 0 671 3413
mp 3394 3410 3414
intro 3415
dne 3416
mp 966 3393 3417
intro 3418
dne 3419
mp 238 2783 3420
intro 3421
mp 260 671 671
intro 3423
intro 3424
mp 262 671 3425
intro 3426
dne 3427
mp 260 3422 3428
intro 3429
mp 250 671 671
intro 3431
intro 3432
mp 262 671 3433
intro 3434
dne 3435
mp 250 3430 3436
intro 3437
mp 263 671 671
intro 3439
intro 3440
mp 265 671 3441
intro 3442
dne 3443
mp 263 3438 3444
intro 3445
mp 240 671 671
intro 3447
intro 3448
mp 265 671 3449
intro 3450
dne 3451
mp 240 3446 3452
intro 3453
mp 266 3454 671
intro 3455
intro 3456
intro 3457
intro 3458
intro 3459
gen 3460
gen 3461
gen 3462
gen 3463
gen 3464
mp 302 1602 3465
intro 3466
imp 97 228
spec 161 0 671
spec 3468 1 3469
mp 97 3470 1228
gen 3471
mp 229 3467 3472
intro 3473
+ 207 17
+ 3475 1
= 3476 130
imp 3477 89
all 3478
imp 3479 89
= 214 3475
imp 3481 89
all 3482
imp 3483 89
+ 230 107
s 3485
+ 3486 1
+ 451 107
= 3487 3488
imp 3489 89
all 3490
imp 3491 89
+ 3488 1
= 3493 5
imp 3494 89
all 3495
imp 3496 89
= 3487 5
imp 3498 89
all 3499
imp 3500 89
imp 3497 3501
imp 3492 3502
+ 350 122
s 3504
+ 3505 1
= 3506 17
imp 3507 89
all 3508
imp 3509 89
= 3506 5
imp 3511 89
all 3512
imp 3513 89
imp 103 3514
imp 3510 3515
all 3516
+ 267 5
s 130
spec 120 3519 671
spec 3517 3518 3520
spec 3503 25 3521
= 3519 3518
= 213 1
imp 3524 3501
spec 105 3519 671
spec 3525 3518 3526
= 1 3475
s 123
= 208 3529
spec 11 107 671
spec 3530 5 3531
refl 3518
law 3533
subst 3528 3518 3519 3532 3534
mp 3523 3527 3535
mp 3484 3522 3536
= 452 122
imp 3538 89
all 3539
imp 3540 89
= 3493 2919
imp 3542 89
all 3543
imp 3544 89
imp 116 3545
imp 3541 3546
= 434 230
imp 3548 89
all 3549
imp 3550 89
+ 433 17
+ 3552 1
= 3553 2239
imp 3554 89
all 3555
imp 3556 89
imp 103 3557
imp 3551 3558
all 3559
= 528 107
imp 3561 89
all 3562
imp 3563 89
+ 435 17
+ 3565 1
= 3566 130
imp 3567 89
all 3568
imp 3569 89
imp 103 3570
imp 3564 3571
all 3572
all 3573
spec 139 267 671
spec 3574 17 3575
spec 3560 5 3576
spec 3547 1 3577
mp 212 3578 671
mp 103 3579 671
mp 3480 3537 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
gen 3586
mp 224 3474 3587
intro 3588
+ 1440 1
= 3590 69
imp 3591 89
all 3592
imp 3593 89
= 190 1440
imp 3595 89
all 3596
imp 3597 89
= 3590 5
imp 3599 89
all 3600
imp 3601 89
imp 3602 198
imp 3598 3603
imp 103 198
imp 194 3605
all 3606
spec 120 51 671
spec 3607 1440 3608
spec 3604 59 3609
= 51 1440
= 51 1
imp 3612 198
spec 105 51 671
spec 3613 1440 3614
= 1 1440
refl 1440
law 3617
subst 3616 1440 51 1445 3618
mp 3611 3615 3619
mp 3598 3610 3620
= 3590 143
imp 3622 89
all 3623
imp 3624 89
imp 198 3625
imp 2571 3626
+ 2978 1
= 3628 1539
imp 3629 89
all 3630
imp 3631 89
imp 103 3632
imp 2587 3633
all 3634
= 3628 143
imp 3636 89
all 3637
imp 3638 89
imp 103 3639
imp 2571 3640
all 3641
all 3642
spec 152 51 671
spec 3643 5 3644
spec 3635 51 3645
spec 3627 1 3646
mp 194 3647 671
mp 198 3648 671
mp 3594 3621 3649
intro 3650
intro 3651
gen 3652
gen 3653
mp 206 3589 3654
intro 3655
= 344 17
imp 3657 89
all 3658
imp 3659 89
spec 184 1 671
mp 178 3661 671
spec 210 1 671
+ 207 5
= 3664 1
= 1 128
refl 130
law 3667
subst 3666 130 17 671 3668
subst 1617 17 130 3669 1619
= 3664 123
subst 2089 5 179 671 2091
+ 51 2909
+ 107 179
+ 122 6
= 1 3675
= 3675 1
+ 122 1302
= 3678 1
+ 51 2919
= 3680 190
spec 1748 1 1749
refl 2896
law 3683
subst 3681 108 2909 3682 3684
spec 2206 1 2213
subst 3679 2896 3673 3685 3686
= 3675 123
= 6 1
spec 15 1 671
spec 14 51 3690
+ 5 51
= 1 3692
= 3692 1
+ 1 0
s 3695
+ 5 0
s 3697
= 3698 179
add0 1
law 3700
refl 3696
law 3702
subst 3699 3695 1 3701 3703
addS 1 0
law 3705
subst 3694 3696 179 3704 3706
refl 309
law 3708
subst 3693 309 179 3707 3709
subst 3689 309 190 3691 3710
refl 3674
law 3712
subst 3688 179 190 3711 3713
subst 3677 2895 3673 3687 3714
subst 3676 3674 3673 3715 3713
+ 1741 1
+ 1822 5
= 3718 1
spec 1828 1 1829
subst 3719 2896 3673 3685 3720
= 3664 13
refl 344
law 3723
subst 3722 267 1741 1769 3724
subst 3665 3717 3673 3721 3725
subst 3665 3673 3674 3716 3726
subst 3671 179 5 3672 3727
subst 3665 130 17 3670 3728
mp 3657 3663 3729
intro 3730
mp 212 671 3731
intro 3732
gen 3733
mp 182 3662 3734
intro 3735
dne 3736
mp 3660 671 3737
intro 3738
= 107 1
= 107 108
= 1 1753
+ 17 0
add0 17
law 3744
refl 3743
law 3746
subst 3742 3743 17 3745 3747
subst 3741 0 1 1585 3748
subst 3740 25 5 671 3749
mp 37 671 3750
intro 3751
dne 3752
mp 3660 671 3753
intro 3754
mp 178 3739 3755
intro 3756
dne 3757
mp 3660 671 3758
intro 3759
gen 3760
mp 102 671 3761
intro 3762
dne 3763
intro 3764
intro 3765
gen 3766
gen 3767
mp 189 3656 3768
intro 3769
= 179 0
imp 3771 89
= 6 179
imp 3773 89
all 3774
imp 3775 89
imp 3772 3776
imp 184 3777
all 3778
= 0 0
imp 3780 89
= 0 179
imp 3782 89
all 3783
imp 3784 89
imp 3781 3785
ind 184
mp 3780 671 1592
intro 3788
dne 3789
intro 3790
mp 3786 3787 3791
= 179 179
spec 3774 1 671
refl 179
law 3795
mp 3793 3794 3796
intro 3797
intro 3798
intro 3799
gen 3800
mp 3779 3792 3801
mp 185 3770 3802
intro 3803
= 155 17
imp 3805 89
all 3806
imp 3807 89
spec 167 5 671
= 8 17
imp 3810 89
all 3811
imp 3812 89
= 344 5
imp 3814 89
all 3815
imp 3816 89
imp 103 3817
imp 3660 3818
= 208 17
imp 3820 89
all 3821
imp 3822 89
= 208 5
imp 3824 89
all 3825
imp 3826 89
imp 103 3827
imp 3823 3828
all 3829
spec 120 6 671
spec 3830 1 3831
spec 3819 5 3832
mp 172 3833 671
spec 105 1 671
spec 104 5 3835
subst 2089 5 1 671 2091
mp 1582 3836 3837
mp 3813 3834 3838
mp 3808 3809 3839
intro 3840
intro 3841
gen 3842
gen 3843
mp 176 3804 3844
intro 3845
nz 1
law 3847
+ 5 179
= 3849 3697
+ 1 6
= 3851 3695
= 6 0
imp 3852 3853
+ 1 154
= 3855 13
= 154 5
imp 3856 3857
all 3858
spec 46 179 671
spec 3859 0 3860
spec 3854 5 3861
+ 17 6
= 3863 1
+ 154 5
= 3865 1
= 1 3743
add0 5
law 3868
refl 3697
law 3870
subst 3867 3697 5 3869 3871
subst 3866 5 3697 3872 671
+ 51 13
= 1 3865
+ 2893 5
= 3876 1
+ 51 18
= 3878 190
= 25 42
spec 15 5 671
spec 3880 1 3881
refl 1304
law 3883
subst 3879 8 13 3882 3884
+ 2893 1
+ 51 25
= 3886 3887
spec 1306 5 1307
spec 3888 1 3889
subst 3877 1304 3874 3885 3890
= 3865 13
= 154 1
spec 3880 51 3881
= 1 2905
= 2905 1
s 3743
= 3897 179
refl 3698
law 3899
subst 3898 3697 5 3869 3900
addS 5 0
law 3902
subst 3896 3698 6 3901 3903
refl 3692
law 3905
subst 3895 3692 6 3904 3906
subst 3893 3692 1302 3894 3907
refl 7
law 3909
subst 3892 6 1302 3908 3910
subst 3866 1303 3874 3891 3911
subst 3875 7 3874 3912 3910
+ 5 190
+ 17 1302
= 3915 1
+ 17 190
= 3917 3887
+ 107 8
+ 5 108
= 3919 3920
all 3921
spec 34 5 671
spec 3922 51 3923
spec 3918 1 3924
subst 3916 1304 3874 3885 3925
= 3863 25
refl 3849
law 3928
subst 3927 179 190 3711 3929
subst 3864 3914 3874 3926 3930
subst 3864 3874 7 3913 3931
subst 3864 7 3697 3873 3932
mp 3850 3862 3933
mp 3771 3848 3934
mp 89 671 3935
intro 3936
gen 3937
mp 165 671 3938
intro 3939
dne 3940
intro 3941
gen 3942
mp 168 3846 3943
intro 3944
= 344 154
imp 3946 89
all 3947
imp 3948 89
spec 3947 1 671
= 3518 179
= 1 130
refl 25
law 3953
subst 3952 25 5 671 3954
subst 2089 5 25 3955 2091
= 3518 1
+ 51 42
s 25
= 1 3519
= 3519 1
+ 42 51
+ 5 107
+ 3963 51
= 3964 1
+ 1 2893
= 3914 1304
spec 34 1 671
spec 33 51 3968
spec 3967 17 3969
+ 1 2905
+ 5 1746
= 3972 8
refl 3971
law 3974
subst 3973 2905 2893 2912 3975
+ 3963 1
= 3977 3920
spec 23 1 671
spec 22 17 3979
spec 3978 51 3980
subst 3965 3971 3966 3976 3981
subst 3965 3966 3958 3970 3982
s 42
= 1 3964
+ 42 0
s 3986
+ 3963 0
s 3988
= 3989 179
add0 42
law 3991
refl 3987
law 3993
subst 3990 3986 42 3992 3994
addS 42 0
law 3996
subst 3965 3987 3984 3995 3997
refl 3962
law 3999
subst 3985 3962 3984 3998 4000
= 3519 179
spec 2910 1 2911
refl 3959
law 4004
subst 4002 25 42 4003 4005
subst 3961 3984 3962 4001 4006
subst 3961 3962 3958 3983 4007
subst 3960 3959 3958 4008 4005
+ 1741 5
= 4010 1
+ 51 130
= 4012 190
refl 3887
law 4014
subst 4013 25 42 4003 4015
= 3717 2896
spec 1306 17 1307
spec 4017 1 4018
subst 4011 3887 3958 4016 4019
= 3518 13
= 267 1
= 1 1746
= 1746 1
= 1754 179
refl 3897
law 4026
subst 4025 3743 17 3745 4027
addS 17 0
law 4029
subst 4024 3897 154 4028 4030
refl 2905
law 4032
subst 4023 2905 154 4031 4033
subst 4022 2905 2893 2912 4034
refl 155
law 4036
subst 4021 154 2893 4035 4037
subst 3957 3886 3958 4020 4038
subst 3957 3958 3959 4009 4039
subst 3951 25 5 3956 4040
mp 156 3950 4041
intro 4042
mp 3949 671 4043
intro 4044
gen 4045
mp 102 671 4046
intro 4047
dne 4048
intro 4049
gen 4050
gen 4051
mp 162 3945 4052
intro 4053
* 230 107
+ 4055 1
= 4056 141
imp 4057 89
all 4058
imp 4059 89
* 350 122
+ 4061 1
= 4062 4055
imp 4063 89
all 4064
imp 4065 89
* 5 107
+ 4067 1853
+ 4055 4068
= 4069 141
spec 4064 4068 671
* 17 122
+ 4072 64
+ 4061 4073
= 4074 2995
= 1 230
+ 350 17
= 1 4077
refl 2239
law 4079
subst 4078 2239 122 671 4080
refl 122
law 4082
subst 4076 122 2239 4081 4083
* 4077 5
+ 4072 4085
+ 4061 4086
* 4077 1
= 4087 4088
= 1 2919
refl 108
law 4091
subst 4090 108 17 671 4092
subst 1617 17 108 4093 1619
= 4087 1
* 107 230
+ 4067 4096
+ 1651 4097
+ 64 4098
* 2239 108
* 4077 2919
= 1 4101
= 4101 1
+ 5 230
* 4104 2909
+ 17 350
+ 5 122
* 4106 4107
= 4108 1
+ 64 4067
+ 1651 4096
+ 4110 4111
+ 1604 4072
* 5 350
* 122 350
+ 4114 4115
+ 4113 4116
= 4117 1
+ 4067 4111
+ 64 4119
+ 4072 4116
+ 1604 4121
+ 1604 1
= 4122 4123
+ 4114 1
+ 4072 4125
+ 4072 1
+ 4114 4127
= 4126 4128
+ 4096 8
+ 4096 1
+ 5 4131
= 4130 4132
all 4133
spec 34 4067 671
spec 4134 1651 4135
spec 4129 4096 4136
refl 4120
law 4138
subst 4124 4119 4098 4137 4139
+ 4113 1
+ 1604 4127
= 4141 4142
* 17 107
+ 4144 5
+ 4145 1
+ 4144 8
= 4146 4147
all 4148
spec 23 64 671
spec 4149 4067 4150
spec 4143 4111 4151
subst 4118 4120 4099 4140 4152
* 5 2909
* 230 2909
+ 4154 4155
* 17 4107
* 350 4107
+ 4157 4158
= 4159 1
+ 4110 4155
+ 4113 4158
= 4162 4141
= 4158 1
+ 1650 4055
+ 977 4061
= 4166 1
+ 1651 4055
+ 4114 4061
= 4169 4125
* 350 1
* 1 350
= 4171 4172
spec 66 230 671
spec 4173 107 4174
refl 4168
law 4176
subst 4170 4055 4096 4175 4177
+ 1 4061
= 4166 4179
spec 4173 1 4174
refl 4165
law 4182
subst 4180 1650 1651 4181 4183
subst 4167 4168 4111 4178 4184
* 350 8
+ 977 4171
= 4186 4187
* 357 8
* 357 1
+ 1037 4190
= 4189 4191
all 4192
spec 74 230 671
spec 4193 1 4194
spec 4188 107 4195
subst 4164 4165 4111 4185 4196
refl 4161
law 4198
subst 4163 4155 4111 4197 4199
+ 1 4158
= 4159 4201
= 4157 1
+ 59 4067
+ 69 4072
+ 1 4072
= 4205 4206
= 70 996
spec 66 5 671
spec 4208 1 4209
refl 4204
law 4211
subst 4207 59 64 4210 4212
* 107 8
* 107 1
+ 143 4215
= 4214 4216
all 4217
spec 74 5 671
spec 4218 1 4219
spec 72 107 4220
subst 4203 4204 4110 4213 4221
refl 4156
law 4223
subst 4202 4154 4110 4222 4224
subst 4160 4161 4112 4200 4225
* 4106 1
+ 70 4171
= 4227 4228
* 130 1
+ 4215 59
= 4230 4231
all 4232
spec 80 5 671
spec 4233 230 4234
spec 4229 2909 4235
subst 4109 4156 4112 4226 4236
subst 4109 4112 4099 4153 4237
* 4104 108
* 4106 2919
= 4240 4227
refl 4239
law 4242
subst 4241 108 2909 3682 4243
* 1 2919
= 4101 4245
+ 350 1
+ 1 350
= 4247 4248
spec 15 230 671
spec 4249 5 4250
refl 4100
law 4252
subst 4246 2239 4104 4251 4253
subst 4103 4239 4105 4244 4254
subst 4103 4105 4099 4238 4255
subst 4102 4100 4099 4256 4253
+ 1651 4067
+ 64 4258
+ 4096 4259
+ 4114 4072
+ 1604 4261
+ 4115 4262
= 4263 1
+ 4096 4258
+ 64 4265
+ 4115 4261
+ 1604 4267
= 4268 4123
= 4267 1
+ 4096 4067
+ 1651 4271
+ 4115 4072
+ 4114 4273
= 4274 4125
+ 4115 1
+ 1 4115
= 4276 4277
spec 15 4096 671
spec 4278 4067 4279
refl 4272
law 4281
subst 4275 4271 4097 4280 4282
+ 4115 4125
+ 4114 4276
= 4284 4285
* 230 357
+ 4287 8
+ 4287 1
+ 5 4289
= 4288 4290
all 4291
spec 34 4096 671
spec 4292 1651 4293
spec 4286 4067 4294
subst 4270 4272 4098 4283 4295
refl 4266
law 4297
subst 4269 4265 4098 4296 4298
+ 4115 4123
+ 1604 4276
= 4300 4301
spec 4292 64 4293
spec 4302 4258 4303
subst 4264 4266 4099 4299 4304
* 2239 1
+ 4067 4306
+ 4096 4307
+ 4115 4086
= 4309 4276
= 4086 1
+ 64 1651
+ 4067 4312
+ 1604 4114
+ 4072 4314
= 4315 1
+ 4067 1651
+ 64 4317
+ 4072 4114
+ 1604 4319
= 4320 4123
= 4127 4206
spec 15 4067 671
spec 4322 1651 4323
refl 4318
law 4325
subst 4321 4317 4258 4324 4326
+ 4072 4123
= 4328 4142
spec 4134 64 4135
spec 4329 1651 4330
subst 4316 4318 4259 4327 4331
= 4086 4127
= 4085 1
* 4104 1
* 4106 5
= 4336 1
+ 59 1650
+ 69 977
= 4339 1
+ 64 1650
+ 1604 977
= 4342 4123
refl 4341
law 4344
subst 4343 1650 1651 4181 4345
+ 1 977
= 4339 4347
refl 4338
law 4349
subst 4348 59 64 4210 4350
subst 4340 4341 4312 4346 4351
spec 4229 1 4235
subst 4337 4338 4312 4352 4353
= 4085 64
refl 4306
law 4356
subst 4355 2239 4104 4251 4357
subst 4334 4335 4312 4354 4358
refl 4307
law 4360
subst 4333 4306 4312 4359 4361
subst 4311 4313 4259 4332 4362
refl 4308
law 4364
subst 4310 4307 4259 4363 4365
+ 1 4086
= 4087 4367
+ 4055 4307
refl 4369
law 4370
subst 4368 4055 4096 4175 4371
subst 4095 4308 4260 4366 4372
subst 4095 4260 4099 4305 4373
subst 4095 4099 4100 4257 4374
subst 4089 108 17 4094 4375
subst 4075 2239 122 4084 4376
mp 4070 4071 4377
intro 4378
mp 4066 671 4379
intro 4380
gen 4381
mp 111 671 4382
intro 4383
dne 4384
mp 4060 671 4385
intro 4386
gen 4387
mp 126 671 4388
intro 4389
dne 4390
intro 4391
intro 4392
gen 4393
gen 4394
gen 4395
gen 4396
mp 153 4054 4397
intro 4398
+ 3485 1
= 4400 128
imp 4401 89
all 4402
imp 4403 89
+ 3504 1
= 4405 3485
imp 4406 89
all 4407
imp 4408 89
+ 3485 8
= 4410 128
spec 4407 8 671
+ 3504 18
= 4413 2909
+ 4077 1
= 4413 4415
= 4413 1
+ 107 230
+ 5 4418
+ 1 4419
+ 2239 108
+ 4077 2919
= 1 4422
= 4422 1
+ 4104 2909
+ 4106 4107
= 4426 1
+ 1 4418
+ 5 4428
spec 3922 1 3923
spec 32 4418 4430
+ 230 2909
+ 5 4432
+ 350 4107
+ 17 4434
= 4435 25
= 4434 1
+ 1 3485
+ 5 3504
= 4439 8
spec 4249 107 4250
refl 4438
law 4442
subst 4440 3485 4418 4441 4443
+ 350 8
+ 5 4247
= 4445 4446
+ 357 8
+ 357 1
+ 5 4449
= 4448 4450
all 4451
spec 34 230 671
spec 4452 1 4453
spec 4447 107 4454
subst 4437 4438 4428 4444 4455
refl 4433
law 4457
subst 4436 4432 4428 4456 4458
+ 4106 1
+ 17 4247
= 4460 4461
+ 130 1
= 4463 3919
all 4464
spec 23 5 671
spec 4465 230 4466
spec 4462 2909 4467
subst 4427 4433 4429 4459 4468
subst 4427 4429 4420 4431 4469
+ 4104 108
+ 4106 2919
= 4472 4460
refl 4471
law 4474
subst 4473 108 2909 3682 4475
+ 1 2919
= 4422 4477
refl 4421
law 4479
subst 4478 2239 4104 4251 4480
subst 4424 4471 4425 4476 4481
subst 4424 4425 4420 4470 4482
subst 4423 4421 4420 4483 4480
+ 4418 13
+ 122 350
+ 5 17
+ 4486 4487
= 4488 1
+ 1 4104
+ 107 4490
+ 5 4106
+ 122 4492
= 4493 1
+ 107 4104
+ 1 4495
+ 122 4106
+ 5 4497
= 4498 8
+ 122 25
+ 17 123
= 4500 4501
spec 2211 5 2212
spec 4502 230 4503
refl 4496
law 4505
subst 4499 4495 4419 4504 4506
spec 2211 1 2212
spec 2900 4104 4508
subst 4494 4496 4420 4507 4509
+ 230 13
+ 107 4511
+ 350 4487
+ 122 4513
= 4514 123
= 4513 1
+ 1 2239
+ 5 4077
= 4518 8
refl 4517
law 4520
subst 4519 2239 4104 4251 4521
spec 4447 5 4454
subst 4516 4517 4490 4522 4523
refl 4512
law 4525
subst 4515 4511 4490 4524 4526
+ 4486 1
+ 122 4247
= 4528 4529
spec 2242 230 2243
spec 4530 13 4531
subst 4489 4512 4491 4527 4532
subst 4489 4491 4420 4510 4533
+ 4418 8
+ 4486 18
= 4536 4528
refl 4535
law 4538
subst 4537 8 13 3882 4539
+ 1 18
= 4413 4541
refl 4410
law 4543
subst 4542 3485 4418 4441 4544
subst 4417 4535 4485 4540 4545
subst 4417 4485 4420 4534 4546
subst 4417 4420 4421 4484 4547
subst 4416 108 17 4094 4548
subst 4414 2239 122 4084 4549
mp 4411 4412 4550
intro 4551
mp 4409 671 4552
intro 4553
gen 4554
mp 111 671 4555
intro 4556
dne 4557
mp 4404 671 4558
intro 4559
gen 4560
mp 126 671 4561
intro 4562
dne 4563
intro 4564
intro 4565
gen 4566
gen 4567
gen 4568
gen 4569
mp 140 4399 4570
intro 4571
= 123 17
imp 4573 89
all 4574
imp 4575 89
= 2208 107
imp 4577 89
all 4578
imp 4579 89
= 2898 17
spec 4578 8 671
+ 230 18
= 4583 1
= 4583 13
+ 230 17
= 1 4586
refl 2919
law 4588
subst 4587 2919 107 671 4589
subst 2030 107 2919 4590 2032
+ 1 4107
+ 4586 5
= 1 4593
= 4593 1
+ 4107 1
+ 17 230
+ 4597 5
= 4598 1
+ 5 1747
spec 32 122 4430
+ 17 2239
= 4602 25
+ 1 230
= 2208 4604
spec 15 122 671
spec 4605 1 4606
refl 2899
law 4608
subst 4603 123 1747 4607 4609
+ 4597 1
+ 17 2208
= 4611 4612
spec 4465 122 4466
spec 4613 1 4614
subst 4599 2899 4600 4610 4615
subst 4599 4600 4592 4601 4616
= 4593 13
spec 4605 5 4606
refl 2920
law 4620
subst 4618 2919 4107 4619 4621
subst 4595 4596 4592 4617 4622
subst 4594 2920 4592 4623 4621
+ 122 13
+ 230 4487
= 4626 1
+ 5 4586
= 4628 8
refl 4477
law 4630
subst 4629 2919 4107 4619 4631
all 4447
spec 34 122 671
spec 4633 1 4634
spec 2210 5 4635
subst 4627 4477 4592 4632 4636
= 4583 2208
refl 2898
law 4639
subst 4638 8 13 3882 4640
subst 4584 4625 4592 4637 4641
subst 4584 4592 2920 4624 4642
subst 4585 2919 107 4591 4643
subst 4584 108 17 4094 4644
mp 4581 4582 4645
intro 4646
mp 4580 671 4647
intro 4648
gen 4649
mp 111 671 4650
intro 4651
dne 4652
mp 4576 671 4653
intro 4654
gen 4655
mp 111 671 4656
intro 4657
dne 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
mp 121 4572 4664
intro 4665
= 3697 1
spec 101 0 671
= 3743 1
subst 4669 5 1 671 3869
mp 4667 4668 4670
intro 4671
intro 4672
gen 4673
gen 4674
mp 106 4666 4675
intro 4676
spec 95 1 671
spec 3 1 671
mp 3 4678 4679
intro 4680
gen 4681
mp 98 4677 4682
intro 4683
= 3695 1
spec 90 0 671
mp 4685 4686 3701
intro 4687
gen 4688
mp 93 4684 4689
intro 4690
* 69 179
* 5 179
* 17 4693
= 4692 4694
imp 84 4695
all 4696
* 59 0
* 5 1783
= 4698 4699
ind 84
* 69 0
= 4702 1
= 1811 70
= 1 1915
refl 1783
law 4706
subst 4705 1783 0 2332 4707
refl 1915
law 4709
subst 4704 0 1783 4708 4710
= 1 1811
subst 4712 1915 0 1942 4710
subst 1222 1915 4699 4711 4713
mul0 59
law 4715
subst 4703 0 4699 4714 4716
mp 4700 4701 4717
* 235 6
= 4719 1
+ 82 69
* 235 5
+ 4722 235
= 4723 1
+ 83 69
* 107 69
+ 4726 235
= 4727 1
+ 59 5
* 17 4729
+ 69 17
* 107 4731
= 4732 4215
* 17 6
= 1 4734
mulS 5 1
law 4736
refl 4693
law 4738
subst 4735 4693 4729 4737 4739
refl 4730
law 4741
subst 4733 4729 4693 4740 4742
= 1 4732
+ 69 1
* 107 4745
+ 4726 4215
= 4746 4747
* 122 8
+ 1539 1853
= 4749 4750
all 4751
spec 74 17 671
spec 4752 59 4753
spec 4748 5 4754
subst 4744 4730 4725 4755 4742
subst 4728 4730 4694 4743 4756
+ 1 235
= 4723 4758
refl 4721
law 4760
subst 4759 82 83 671 4761
subst 4724 4725 4694 4757 4762
mulS 69 1
law 4764
subst 4720 4721 4694 4763 4765
intro 4766
gen 4767
mp 4697 4718 4768
gen 4769
gen 4770
mp 87 4691 4771
intro 4772
+ 107 17
* 4774 5
= 4775 1
* 1 18
* 5 4774
= 4778 1
+ 996 64
+ 4067 1604
= 4781 1
+ 70 64
+ 143 1604
+ 143 1
= 4784 4785
spec 66 1 671
spec 65 5 4787
refl 4783
law 4789
subst 4786 64 59 4788 4790
+ 1 1604
= 4781 4792
spec 65 17 4787
refl 4780
law 4795
subst 4793 996 70 4794 4796
subst 4782 4783 77 4791 4797
* 5 108
+ 4067 59
= 4799 4800
spec 74 1 671
spec 73 17 4802
spec 4801 5 4803
subst 4779 4780 77 4798 4804
* 4774 1
* 1 4774
= 4806 4807
spec 66 18 671
spec 4808 1 4809
subst 4776 4777 77 4805 4810
gen 4811
gen 4812
gen 4813
mp 81 4773 4814
intro 4815
* 17 3849
* 17 179
+ 69 4818
= 4817 4819
imp 72 4820
all 4821
* 5 3695
+ 59 1915
= 4823 4824
ind 72
* 17 3697
= 4827 1
= 69 1
+ 59 0
+ 69 0
= 4831 4745
refl 4830
law 4833
subst 4832 0 1915 4713 4834
= 1 4831
add0 59
law 4837
subst 4836 4830 59 4838 4834
subst 4829 4830 4824 4835 4839
= 4827 70
refl 4823
law 4842
subst 4841 3695 1 3701 4843
subst 4828 59 4824 4840 4844
mp 4825 4826 4845
* 107 3863
= 4847 1
* 17 9
s 18
* 107 4850
= 4851 1
+ 68 17
* 107 18
+ 4854 107
= 4855 1
+ 71 17
+ 235 143
+ 4858 107
= 4859 1
+ 70 17
+ 69 4861
+ 143 107
+ 235 4863
+ 235 1
= 4864 4865
* 107 6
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
+ 235 4785
= 4877 4878
+ 963 5
+ 4880 1
+ 963 8
= 4881 4882
all 4883
spec 23 69 671
spec 4884 70 4885
spec 4879 17 4886
subst 4860 4862 4819 4876 4887
= 4855 2909
refl 4853
law 4890
subst 4889 68 71 671 4891
subst 4856 4857 4819 4888 4892
mulS 17 8
law 4894
subst 4852 4853 4819 4893 4895
= 4847 4215
addS 5 1
law 4898
refl 4817
law 4900
subst 4897 3849 9 4899 4901
subst 4848 4849 4819 4896 4902
intro 4903
gen 4904
mp 4822 4846 4905
gen 4906
gen 4907
mp 75 4816 4908
intro 4909
* 179 5
= 4693 4911
imp 65 4912
all 4913
= 1783 48
ind 65
= 1915 1
= 1 1916
refl 48
law 4919
subst 4918 48 0 2338 4920
subst 4917 0 48 4921 2332
mp 4915 4916 4922
= 4734 1
= 4731 1
+ 64 5
* 6 17
= 1 4927
spec 62 1 671
spec 61 5 4929
refl 4911
law 4931
subst 4928 4911 4926 4930 4932
= 4731 42
refl 4729
law 4935
subst 4934 59 64 671 4936
subst 4925 4926 4911 4933 4937
subst 4924 4729 4911 4938 4737
intro 4939
gen 4940
mp 4914 4923 4941
gen 4942
mp 67 4910 4943
intro 4944
* 6 179
+ 4693 179
= 4946 4947
imp 61 4948
all 4949
* 179 0
+ 1783 0
= 4951 4952
ind 61
* 6 0
= 4955 1
+ 1915 0
= 1 4957
add0 1783
law 4959
refl 4952
law 4961
subst 4958 4952 1783 4960 4962
subst 1222 1783 4952 4963 4708
mul0 179
law 4965
subst 4956 0 4952 4964 4966
mp 4953 4954 4967
* 154 6
= 4969 1
+ 58 6
* 154 5
+ 4972 154
= 4973 1
+ 60 6
+ 69 5
+ 4976 154
= 4977 1
+ 60 5
s 4979
+ 4976 17
s 4981
= 4982 1
+ 4729 1
s 4984
+ 4731 5
s 4986
= 4987 1
+ 4729 179
+ 4731 6
= 4990 3851
refl 4989
law 4992
subst 4991 4729 4693 4740 4993
= 1 4990
addS 4729 1
law 4996
subst 4995 4989 4985 4997 4993
subst 4988 4989 4947 4994 4998
= 4982 179
+ 4976 1
+ 4745 5
= 5001 5002
+ 235 5
+ 5004 1
+ 4865 5
= 5005 5006
all 5007
spec 29 59 671
spec 5008 1 5009
spec 5003 5 5010
refl 4980
law 5012
subst 5000 4979 4984 5011 5013
subst 4983 4985 4947 4999 5014
addS 60 5
law 5016
subst 4978 4980 4947 5015 5017
= 4973 3855
refl 4971
law 5020
subst 5019 58 60 671 5021
subst 4974 4975 4947 5018 5022
mulS 6 1
law 5024
subst 4970 4971 4947 5023 5025
intro 5026
gen 5027
mp 4950 4968 5028
gen 5029
mp 63 4945 5030
intro 5031
* 51 179
= 5033 179
imp 56 5034
all 5035
* 51 0
= 5037 0
ind 56
mul0 51
law 5040
mp 5038 5039 5041
* 51 6
= 5043 1
+ 55 51
+ 329 51
= 5046 1
+ 55 0
s 5048
+ 329 0
s 5050
= 5051 1
s 55
= 330 179
refl 5053
law 5055
subst 5054 55 1 671 5056
= 5051 179
add0 55
law 5059
refl 5049
law 5061
subst 5058 5048 55 5060 5062
subst 5052 5053 179 5057 5063
addS 55 0
law 5065
subst 5047 5049 179 5064 5066
mulS 51 1
law 5068
subst 5044 5045 179 5067 5069
intro 5070
gen 5071
mp 5036 5042 5072
mp 57 5032 5073
intro 5074
* 5 51
= 5076 1
+ 1783 1
+ 1915 5
= 5079 1
= 5079 13
refl 5078
law 5082
subst 5081 1783 0 2332 5083
subst 5080 2 1 4679 5084
mulS 1 0
law 5086
subst 5077 5078 1 5085 5087
gen 5088
mp 54 5075 5089
intro 5090
* 0 179
= 5092 0
imp 49 5093
all 5094
= 1626 0
ind 49
mp 5096 5097 1712
* 0 6
= 5099 1
+ 48 0
+ 1916 0
= 5102 1
add0 48
law 5104
subst 5103 48 0 671 5105
mulS 0 1
law 5107
subst 5100 5101 0 5106 5108
intro 5109
gen 5110
mp 5095 5098 5111
mp 50 5091 5112
intro 5113
= 108 25
= 107 17
imp 5115 5116
= 123 8
= 122 5
imp 5118 5119
all 5120
spec 40 17 671
spec 5121 5 5122
spec 5117 1 5123
= 130 1
= 3963 1
spec 14 5 3690
subst 5126 13 8 5127 671
subst 5125 42 8 5128 4003
mp 36 5124 5129
intro 5130
gen 5131
gen 5132
gen 5133
mp 47 5114 5134
intro 5135
+ 17 179
= 5137 3849
imp 5138 37
imp 38 5139
all 5140
= 3697 3695
imp 5142 99
ind 38
= 17 1
subst 4669 3695 1 3701 671
subst 5145 3697 1 5146 3872
intro 5147
mp 5143 5144 5148
= 3959 9
inj 25 8
law 5151
+ 107 6
= 5153 1
subst 5154 3849 9 4899 671
= 1 5153
addS 17 1
law 5157
refl 5137
law 5159
subst 5156 5137 3959 5158 5160
subst 3961 5137 9 5155 5161
mp 5150 5152 5162
mp 36 671 5163
intro 5164
intro 5165
gen 5166
mp 5141 5149 5167
gen 5168
gen 5169
mp 41 5136 5170
intro 5171
+ 107 18
= 5173 1
+ 4774 5
= 5175 1
+ 4487 1
+ 17 107
+ 5178 1
+ 17 108
= 5179 5180
spec 4465 17 4466
spec 5181 1 5182
= 5175 13
spec 2910 5 2911
refl 19
law 5186
subst 5184 18 4487 5185 5187
subst 5176 5177 31 5183 5188
= 1 5175
+ 4774 1
+ 107 25
= 5191 5192
spec 2922 5 2923
spec 5193 1 5194
subst 5190 19 20 5195 5187
subst 5174 19 31 5189 5196
gen 5197
gen 5198
gen 5199
mp 35 5172 5200
intro 5201
+ 17 13
+ 130 17
= 1 5204
spec 2922 1 2923
spec 4464 5 5206
refl 26
law 5208
subst 5205 26 5203 5207 5209
= 5173 108
refl 20
law 5212
subst 5211 8 13 3882 5213
subst 5174 5203 26 5210 5214
subst 5176 20 26 5215 5195
gen 5216
gen 5217
gen 5218
mp 30 5202 5219
intro 5220
+ 18 179
+ 17 3849
= 5222 5223
imp 21 5224
all 5225
+ 8 0
+ 5 3695
= 5227 5228
ind 21
+ 18 0
= 5231 1
= 18 25
= 1 3697
refl 3695
law 5235
subst 5234 3695 1 3701 5236
refl 8
law 5238
subst 5233 1 3695 5237 5239
add0 8
law 5241
subst 5232 8 5228 5240 5242
mp 5229 5230 5243
+ 4774 6
= 5245 1
s 19
s 5175
= 5248 1
s 20
s 5173
= 5251 1
+ 17 9
+ 107 4850
= 5254 108
= 1 3863
subst 5256 3849 9 4899 3929
refl 5253
law 5258
subst 5255 9 3849 5257 5259
= 1 5254
addS 17 8
law 5262
subst 5261 5253 5250 5263 5259
subst 5252 5253 5223 5260 5264
= 5248 179
refl 5247
law 5267
subst 5266 19 20 671 5268
subst 5249 5250 5223 5265 5269
addS 18 1
law 5271
subst 5246 5247 5223 5270 5272
intro 5273
gen 5274
mp 5226 5244 5275
gen 5276
gen 5277
mp 24 5221 5278
intro 5279
+ 179 5
= 3849 5281
imp 14 5282
all 5283
= 3695 2
ind 14
+ 0 5
= 1 5287
refl 2
law 5289
subst 5288 2 1 4679 5290
subst 4667 1 2 5291 3701
mp 5285 5286 5292
= 4850 1
s 13
+ 6 17
= 1 5296
spec 11 1 671
spec 10 5 5298
refl 5281
law 5300
subst 5297 5281 5295 5299 5301
= 4850 179
refl 9
law 5304
subst 5303 8 13 671 5305
subst 5294 5295 5281 5302 5306
subst 3864 9 5281 5307 4899
intro 5308
gen 5309
mp 5284 5293 5310
gen 5311
mp 16 5280 5312
intro 5313
+ 6 179
s 3849
= 5315 5316
imp 10 5317
all 5318
+ 179 0
= 5320 3696
ind 10
+ 6 0
= 5323 1
subst 3773 1 3695 5237 3796
add0 179
law 5326
subst 5324 179 3696 5325 5327
mp 5321 5322 5328
+ 154 6
= 5330 1
s 7
s 3865
= 5333 1
s 9
s 4850
= 5336 179
refl 5335
law 5338
subst 5337 9 3849 5257 5339
= 5333 179
refl 5332
law 5342
subst 5341 7 9 671 5343
subst 5334 5335 5316 5340 5344
addS 6 1
law 5346
subst 5331 5332 5316 5345 5347
intro 5348
gen 5349
mp 5319 5329 5350
gen 5351
mp 12 5314 5352
intro 5353
+ 0 179
= 5355 179
imp 3 5356
all 5357
= 1734 0
ind 3
mp 5359 5360 1736
+ 0 6
= 5362 1
s 2
s 5287
= 5365 179
refl 5364
law 5367
subst 5366 2 1 671 5368
addS 0 1
law 5370
subst 5363 5364 179 5369 5371
intro 5372
gen 5373
mp 5358 5361 5374
mp 4 5354 5375"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (((n3 * n3) = ((n1 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, ((((((Nat.succ 0) * n3) * n3) + n6) = ((n1 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n5) * n5) + n6) = (((Nat.succ 0) * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → ((((((Nat.succ n2) * (Nat.succ n2)) + (n3 * n3)) + (n1 * ((n4 * n5) + (n5 * n4)))) = ((((Nat.succ n2) * n3) + (n3 * (Nat.succ n2))) + ((n1 * ((n4 * n4) + (n5 * n5))) + (Nat.succ 0)))) → (((n3 = 0) → ((((n5 = 0) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n2)) + n11) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n6) * n8))) + (Nat.succ n2))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (((n3 * n3) = ((n1 * (n2 * n2)) + (Nat.succ 0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n2))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, (((((Nat.succ 0) * n3) * n3) + n6) = ((n1 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n1 * n5) * n5) + n6) = (((Nat.succ 0) * n2) * n2)))))) → ((((((Nat.succ n2) * (Nat.succ n2)) + (n3 * n3)) + (n1 * ((n4 * n5) + (n5 * n4)))) = ((((Nat.succ n2) * n3) + (n3 * (Nat.succ n2))) + ((n1 * ((n4 * n4) + (n5 * n5))) + (Nat.succ 0)))) → ((n3 = 0) ∧ ((n5 = 0) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ n2)) + n11) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n6) * n8))) + (Nat.succ n2))))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n4)))))))))))))))))))))))))))) :=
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
