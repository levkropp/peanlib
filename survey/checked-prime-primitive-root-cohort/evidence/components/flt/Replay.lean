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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
* 6 2
v n5
= 82 83
imp 84 10
all 85
imp 86 10
= 82 4
imp 88 10
all 89
imp 90 10
z
s 92
= 2 93
imp 91 94
imp 87 95
all 96
+ 93 2
* 93 6
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 92
= 14 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
= 25 40
imp 114 10
all 115
imp 116 10
v n9
= 82 118
imp 119 10
all 120
imp 121 10
= 82 0
imp 123 10
all 124
imp 125 10
imp 126 94
imp 122 127
all 128
s 31
+ 130 2
s 24
* 132 0
s 133
= 131 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 31
= 4 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 129 147
imp 129 10
= 32 134
imp 150 10
all 151
imp 152 10
+ 139 6
= 4 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 149 161
imp 162 10
imp 148 163
imp 164 10
imp 64 165
imp 117 166
all 167
all 168
+ 5 2
s 26
* 171 6
s 172
= 170 173
imp 174 10
all 175
imp 176 10
* 2 173
+ 178 4
= 14 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 177 184
imp 185 10
imp 186 10
imp 169 187
imp 188 10
imp 189 10
imp 113 190
imp 191 10
imp 192 10
all 193
imp 194 10
imp 195 10
all 196
imp 197 10
s 93
+ 199 2
= 200 100
imp 201 10
all 202
imp 203 10
+ 105 93
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
* 6 33
s 213
+ 214 2
= 215 134
imp 216 10
all 217
imp 218 10
+ 139 213
= 4 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 219 225
imp 226 10
imp 64 227
imp 30 228
all 229
all 230
imp 23 10
imp 231 232
imp 233 10
imp 234 10
imp 212 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
* 83 6
+ 14 244
* 83 2
+ 93 246
= 245 247
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 243 254
imp 198 255
imp 97 256
all 257
all 258
all 259
all 260
* 40 6
+ 4 262
* 40 2
+ 93 264
= 263 265
imp 266 10
all 267
imp 268 10
imp 269 10
all 270
imp 271 10
= 25 118
imp 273 10
all 274
imp 275 10
v n10
* 6 277
s 278
+ 279 2
= 280 134
imp 281 10
all 282
imp 283 10
+ 139 278
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 284 290
imp 291 10
imp 64 292
imp 276 293
all 294
all 295
s 83
+ 297 2
s 33
* 299 6
s 300
= 298 301
imp 302 10
all 303
imp 304 10
* 2 301
+ 306 83
= 14 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 305 312
imp 313 10
imp 314 10
imp 296 315
imp 316 10
imp 317 10
imp 212 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 117 293
all 327
all 328
imp 329 187
imp 330 10
imp 331 10
imp 212 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
+ 40 118
= 25 341
imp 342 10
all 343
imp 344 10
imp 345 293
all 346
all 347
+ 26 33
s 349
* 350 6
s 351
= 3 352
imp 353 10
all 354
imp 355 10
* 2 352
+ 357 0
= 14 358
imp 359 10
all 360
imp 361 10
imp 362 10
imp 356 363
imp 364 10
imp 365 10
imp 348 366
imp 367 10
imp 368 10
imp 212 369
imp 370 10
imp 371 10
all 372
imp 373 10
imp 374 10
all 375
imp 376 10
+ 14 262
+ 0 264
= 378 379
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 377 386
imp 340 387
imp 326 388
imp 272 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
* 33 6
+ 0 398
* 33 2
+ 93 400
= 399 401
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 6 118
s 409
+ 410 2
= 411 134
imp 412 10
all 413
imp 414 10
+ 139 409
= 4 416
imp 417 10
all 418
imp 419 10
imp 420 10
imp 415 421
imp 422 10
imp 64 423
imp 117 424
all 425
all 426
imp 427 187
imp 428 10
imp 429 10
imp 212 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
= 25 33
imp 439 10
all 440
imp 441 10
imp 442 424
all 443
all 444
* 297 6
s 446
= 3 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 0
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 445 461
imp 462 10
imp 463 10
imp 212 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 26 277
+ 118 473
= 25 474
imp 475 10
all 476
imp 477 10
v n11
* 6 479
s 480
+ 481 2
= 482 134
imp 483 10
all 484
imp 485 10
+ 139 480
= 4 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 486 492
imp 493 10
imp 64 494
imp 478 495
all 496
all 497
* 4 40
+ 33 499
s 500
* 501 6
s 502
= 3 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 0
= 14 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
imp 516 10
imp 498 517
imp 518 10
imp 519 10
imp 212 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
* 118 6
+ 14 529
* 118 2
+ 4 531
= 530 532
imp 533 10
all 534
imp 535 10
imp 536 10
all 537
imp 538 10
imp 528 539
all 540
all 541
imp 472 542
imp 438 543
imp 408 544
all 545
all 546
all 547
all 548
all 549
all 550
= 82 40
imp 552 10
all 553
imp 554 10
imp 555 94
imp 122 556
all 557
v n12
= 25 559
imp 560 10
all 561
imp 562 10
v n13
= 82 564
imp 565 10
all 566
imp 567 10
imp 568 127
all 569
imp 570 147
imp 570 10
imp 572 161
imp 573 10
imp 571 574
imp 575 10
imp 64 576
imp 563 577
all 578
all 579
s 40
+ 581 2
s 277
* 583 6
s 584
= 582 585
imp 586 10
all 587
imp 588 10
* 2 585
+ 590 40
= 14 591
imp 592 10
all 593
imp 594 10
imp 595 10
imp 589 596
imp 597 10
imp 598 10
imp 580 599
imp 600 10
imp 601 10
imp 113 602
imp 603 10
imp 604 10
all 605
imp 606 10
imp 607 10
all 608
imp 609 10
= 83 92
= 0 4
imp 611 612
= 98 26
imp 614 10
all 615
imp 616 10
= 170 26
imp 618 10
all 619
imp 620 10
* 26 2
+ 622 4
= 623 83
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
imp 617 630
imp 631 10
imp 613 632
imp 633 10
= 25 277
imp 635 10
all 636
imp 637 10
imp 638 495
all 639
all 640
* 581 6
s 642
= 298 643
imp 644 10
all 645
imp 646 10
* 2 643
+ 648 83
= 14 649
imp 650 10
all 651
imp 652 10
imp 653 10
imp 647 654
imp 655 10
imp 656 10
imp 641 657
imp 658 10
imp 659 10
imp 212 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
imp 276 495
all 669
all 670
= 170 301
imp 672 10
all 673
imp 674 10
+ 306 4
= 14 676
imp 677 10
all 678
imp 679 10
imp 680 10
imp 675 681
imp 682 10
imp 683 10
imp 671 684
imp 685 10
imp 686 10
imp 212 687
imp 688 10
imp 689 10
all 690
imp 691 10
imp 692 10
all 693
imp 694 10
imp 117 495
all 696
all 697
= 3 173
imp 699 10
all 700
imp 701 10
+ 178 0
= 14 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 702 708
imp 709 10
imp 710 10
imp 698 711
imp 712 10
imp 713 10
imp 212 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
+ 0 529
+ 14 531
= 723 724
imp 725 10
all 726
imp 727 10
imp 728 10
all 729
imp 730 10
imp 722 731
imp 695 732
imp 668 733
imp 634 734
imp 610 735
imp 558 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
imp 745 10
imp 551 746
imp 747 10
imp 748 10
imp 397 749
imp 750 10
imp 751 10
imp 261 752
imp 753 10
imp 754 10
imp 81 755
imp 756 10
= 200 24
imp 758 10
all 759
imp 760 10
= 82 1
imp 762 10
all 763
imp 764 10
imp 94 10
= 2 24
imp 766 767
imp 765 768
all 769
imp 770 10
imp 761 771
imp 772 10
= 98 6
imp 774 10
all 775
imp 776 10
= 32 24
imp 778 10
all 779
imp 780 10
* 6 26
s 782
+ 783 2
= 784 134
imp 785 10
all 786
imp 787 10
+ 139 782
= 4 789
imp 790 10
all 791
imp 792 10
imp 793 10
imp 788 794
imp 795 10
imp 64 796
imp 442 797
all 798
all 799
imp 800 461
imp 801 10
imp 802 10
imp 212 803
imp 804 10
imp 805 10
all 806
imp 807 10
imp 808 10
all 809
imp 810 10
+ 14 7
* 5 2
+ 93 813
= 812 814
imp 815 10
all 816
imp 817 10
imp 818 10
all 819
imp 820 10
imp 821 10
imp 811 822
imp 823 10
imp 824 10
all 825
imp 826 10
imp 781 827
imp 777 828
imp 773 829
all 830
all 831
imp 757 832"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 1 51
imp 584 924
imp 455 925
all 926
= 319 249
imp 928 89
all 929
imp 930 89
+ 254 0
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
= 184 777
imp 940 89
all 941
imp 942 89
= 59 810
imp 944 89
all 945
imp 946 89
imp 503 924
imp 947 948
all 949
s 6
+ 951 1
= 952 288
imp 953 89
all 954
imp 955 89
+ 293 6
= 142 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 956 962
imp 963 89
imp 950 964
imp 950 89
= 7 288
imp 967 89
all 968
imp 969 89
+ 293 5
= 142 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 966 978
imp 979 89
imp 965 980
imp 981 89
imp 281 982
imp 943 983
all 984
all 985
* 876 5
s 987
= 649 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 142
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 986 1002
imp 1003 89
imp 1004 89
imp 939 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
* 282 5
+ 17 1014
* 282 1
+ 51 1016
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 875 1024
imp 1013 1025
imp 927 1026
all 1027
all 1028
all 1029
all 1030
* 777 5
+ 142 1032
* 777 1
+ 51 1034
= 1033 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
= 184 810
imp 1043 89
all 1044
imp 1045 89
v n10
* 5 1047
s 1048
+ 1049 1
= 1050 288
imp 1051 89
all 1052
imp 1053 89
+ 293 1048
= 142 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 281 1062
imp 1046 1063
all 1064
all 1065
+ 650 1
s 606
* 1068 5
s 1069
= 1067 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 282
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
imp 1083 89
imp 1066 1084
imp 1085 89
imp 1086 89
imp 262 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 943 1063
all 1096
all 1097
imp 1098 1002
imp 1099 89
imp 1100 89
imp 262 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
+ 777 810
= 184 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 1063
all 1115
all 1116
+ 599 606
s 1118
* 1119 5
s 1120
= 752 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 127
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1117 1135
imp 1136 89
imp 1137 89
imp 262 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
+ 17 1032
+ 127 1034
= 1147 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1146 1155
imp 1109 1156
imp 1095 1157
imp 1042 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
* 606 5
+ 127 1167
* 606 1
+ 51 1169
= 1168 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 5 810
s 1178
+ 1179 1
= 1180 288
imp 1181 89
all 1182
imp 1183 89
+ 293 1178
= 142 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 281 1192
imp 943 1193
all 1194
all 1195
imp 1196 1002
imp 1197 89
imp 1198 89
imp 262 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
= 184 606
imp 1208 89
all 1209
imp 1210 89
imp 1211 1193
all 1212
all 1213
* 650 5
s 1215
= 752 1216
imp 1217 89
all 1218
imp 1219 89
* 1 1216
+ 1221 127
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1220 1227
imp 1228 89
imp 1229 89
imp 1214 1230
imp 1231 89
imp 1232 89
imp 262 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
* 599 1047
+ 810 1242
= 184 1243
imp 1244 89
all 1245
imp 1246 89
v n11
* 5 1248
s 1249
+ 1250 1
= 1251 288
imp 1252 89
all 1253
imp 1254 89
+ 293 1249
= 142 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 281 1263
imp 1247 1264
all 1265
all 1266
* 142 777
+ 606 1268
s 1269
* 1270 5
s 1271
= 752 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 127
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 1285 89
imp 1267 1286
imp 1287 89
imp 1288 89
imp 262 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
* 810 5
+ 17 1298
* 810 1
+ 142 1300
= 1299 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1297 1308
all 1309
all 1310
imp 1241 1311
imp 1207 1312
imp 1177 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
= 59 777
imp 1321 89
all 1322
imp 1323 89
imp 1324 924
imp 947 1325
all 1326
v n12
= 184 1328
imp 1329 89
all 1330
imp 1331 89
v n13
= 59 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 948
all 1338
imp 1339 964
imp 1339 89
imp 1341 978
imp 1342 89
imp 1340 1343
imp 1344 89
imp 281 1345
imp 1332 1346
all 1347
all 1348
s 777
+ 1350 1
s 1047
* 1352 5
s 1353
= 1351 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 777
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
imp 1367 89
imp 1349 1368
imp 1369 89
imp 1370 89
imp 939 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
= 282 0
= 127 142
imp 1380 1381
= 319 599
imp 1383 89
all 1384
imp 1385 89
= 649 599
imp 1387 89
all 1388
imp 1389 89
* 599 1
+ 1391 142
= 1392 282
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1386 1399
imp 1400 89
imp 1382 1401
imp 1402 89
= 184 1047
imp 1404 89
all 1405
imp 1406 89
imp 1407 1264
all 1408
all 1409
* 1350 5
s 1411
= 1067 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 282
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1410 1426
imp 1427 89
imp 1428 89
imp 262 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1046 1264
all 1438
all 1439
= 649 1070
imp 1441 89
all 1442
imp 1443 89
+ 1075 142
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1440 1453
imp 1454 89
imp 1455 89
imp 262 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 943 1264
all 1465
all 1466
= 752 988
imp 1468 89
all 1469
imp 1470 89
+ 993 127
= 17 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
imp 1479 89
imp 1467 1480
imp 1481 89
imp 1482 89
imp 262 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
+ 127 1298
+ 17 1300
= 1492 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1491 1500
imp 1464 1501
imp 1437 1502
imp 1403 1503
imp 1379 1504
imp 1327 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
imp 1514 89
imp 1320 1515
imp 1516 89
imp 1517 89
imp 1166 1518
imp 1519 89
imp 1520 89
imp 1031 1521
imp 1522 89
imp 1523 89
imp 803 1524
imp 1525 89
imp 1526 1027
all 1527
all 1528
all 1529
all 1530
= 70 5
imp 1532 89
all 1533
imp 1534 89
imp 207 123
imp 1535 1536
all 1537
all 1538
= 59 599
imp 1540 89
all 1541
imp 1542 89
imp 1543 948
all 1544
imp 1545 964
imp 1545 89
imp 1547 978
imp 1548 89
imp 1546 1549
imp 1550 89
imp 281 1551
imp 266 1552
all 1553
all 1554
imp 939 89
imp 1555 1556
imp 1557 89
imp 1558 89
imp 939 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
all 1567
imp 1324 948
all 1569
imp 1570 964
imp 1570 89
imp 1572 978
imp 1573 89
imp 1571 1574
imp 1575 89
imp 281 1576
imp 770 1577
all 1578
all 1579
imp 1580 864
imp 1581 89
imp 1582 89
imp 939 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 584 948
all 1592
imp 1593 89
imp 880 1577
all 1595
all 1596
= 752 889
imp 1598 89
all 1599
imp 1600 89
+ 894 127
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
imp 1609 89
imp 1597 1610
imp 1611 89
imp 1612 89
imp 939 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1594 1621
imp 1591 1622
all 1623
all 1624
all 1625
s 386
+ 1627 1
= 1628 889
imp 1629 89
all 1630
imp 1631 89
+ 894 386
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1597 1641
imp 1642 89
imp 1643 89
imp 939 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1593 1652
imp 1591 1653
all 1654
all 1655
all 1656
imp 1591 89
all 1658
imp 1659 89
all 1660
all 1661
= 59 606
imp 1663 89
all 1664
imp 1665 89
imp 1666 948
all 1667
imp 1668 964
imp 1668 89
imp 1670 978
imp 1671 89
imp 1669 1672
imp 1673 89
imp 281 1674
imp 266 1675
all 1676
all 1677
= 752 249
imp 1679 89
all 1680
imp 1681 89
+ 254 127
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 1690 89
imp 1678 1691
imp 1692 89
imp 1693 89
imp 939 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 206
all 1703
all 1704
imp 1211 983
all 1706
all 1707
imp 1708 1230
imp 1709 89
imp 1710 89
imp 939 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 927 209
imp 927 89
imp 1721 119
imp 1722 89
imp 1720 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1621 1731
all 1732
all 1733
all 1734
= 649 1216
imp 1736 89
all 1737
imp 1738 89
+ 1221 142
= 17 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 1747 89
imp 1708 1748
imp 1749 89
imp 1750 89
imp 939 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1719 119
imp 1759 1760
all 1761
all 1762
all 1763
all 1764
= 184 1068
imp 1766 89
all 1767
imp 1768 89
imp 1769 983
all 1770
all 1771
s 650
* 1773 5
s 1774
= 752 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 127
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
imp 1788 89
imp 1772 1789
imp 1790 89
imp 1791 89
imp 939 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 1 6
imp 927 1801
= 1 5
imp 1721 1803
imp 1804 89
imp 1802 1805
imp 1806 89
imp 1800 1807
imp 1759 1808
all 1809
all 1810
all 1811
all 1812
= 341 5
imp 1814 89
all 1815
imp 1816 89
imp 1535 1817
imp 345 1818
all 1819
all 1820
all 1821
imp 371 924
imp 503 1823
all 1824
imp 584 1823
all 1826
imp 1825 1827
imp 345 1828
all 1829
all 1830
all 1831
imp 371 948
all 1833
imp 1825 1834
all 1835
all 1836
imp 231 89
all 1838
imp 1839 89
imp 1840 206
all 1841
imp 371 371
imp 102 1843
all 1844
imp 1845 89
imp 92 1846
imp 1847 89
imp 1848 89
imp 102 1849
imp 1850 89
all 1851
+ 69 1
= 1853 127
imp 1854 89
imp 510 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 332 1863
all 1864
all 1865
= 17 0
= 1 127
imp 1867 1868
+ 341 5
= 1870 142
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 510 1875
imp 1876 89
imp 580 1877
imp 1878 89
imp 1869 1879
imp 1880 89
imp 1857 1881
all 1882
all 1883
all 1884
all 1885
= 5 0
= 1 17
imp 1887 1888
+ 70 5
= 1890 127
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 466 1895
imp 1896 89
imp 328 1897
imp 1898 89
imp 1889 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
all 1904
all 1905
imp 503 371
imp 584 1907
all 1908
imp 1909 89
imp 371 1910
imp 1911 89
imp 1912 89
imp 503 1913
imp 1914 89
imp 584 371
imp 503 1916
all 1917
imp 1918 89
imp 503 1919
imp 1920 89
imp 1921 89
imp 371 1922
imp 1923 89
imp 1915 1924
all 1925
all 1926
all 1927
= 341 18
imp 1929 89
all 1930
imp 1931 89
imp 1932 1817
imp 345 1933
all 1934
all 1935
all 1936
imp 1932 345
imp 1817 1938
all 1939
all 1940
all 1941
+ 17 163
+ 0 341
= 1943 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 1535
all 1952
all 1953
+ 142 1014
+ 127 1016
= 1955 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
+ 127 1014
+ 17 1016
= 1964 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 1955 1965
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1972 1979
imp 1963 1980
all 1981
all 1982
all 1983
all 1984
* 142 5
+ 127 1986
* 142 1
+ 17 1988
= 1987 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
+ 17 1986
+ 127 1988
= 1997 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 1996 2005
all 2006
all 2007
all 2008
= 1988 127
imp 2010 89
all 2011
imp 2012 89
imp 1996 1972
imp 2013 2014
all 2015
all 2016
all 2017
all 2018
imp 1535 1951
all 2020
all 2021
imp 455 371
imp 584 2023
all 2024
imp 2025 89
imp 584 2026
imp 2027 89
imp 2028 89
imp 503 2029
imp 2030 89
imp 503 2023
all 2032
imp 2033 89
imp 584 2034
imp 2035 89
imp 2036 89
imp 371 2037
imp 2038 89
imp 2031 2039
imp 1963 2040
all 2041
all 2042
all 2043
all 2044
imp 1867 1887
= 7 142
imp 2047 89
all 2048
imp 2049 89
+ 436 1
= 2051 142
imp 2052 89
imp 2050 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 580 2058
imp 2059 89
imp 2046 2060
imp 2061 89
imp 1857 2062
all 2063
all 2064
all 2065
all 2066
imp 1887 206
imp 328 1860
imp 2069 89
imp 2068 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
all 2075
all 2076
= 752 282
imp 2078 89
all 2079
imp 2080 89
* 142 127
+ 2082 17
= 2083 282
imp 2084 89
imp 2081 2085
imp 2086 89
= 7 282
imp 2088 89
all 2089
imp 2090 89
+ 1986 1
= 2092 282
imp 2093 89
imp 2091 2094
imp 2095 89
= 127 5
= 17 1
imp 2098 89
imp 2097 2099
imp 2100 89
imp 2096 2101
imp 2087 2102
all 2103
all 2104
all 2105
all 2106
all 2107
all 2108
imp 1881 1857
imp 2062 2110
imp 580 2111
all 2112
all 2113
all 2114
all 2115
imp 1881 1854
imp 2062 2117
all 2118
all 2119
all 2120
all 2121
+ 142 341
= 1943 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1901 2130
all 2131
all 2132
all 2133
= 127 0
= 5 17
imp 2135 2136
= 184 142
imp 2138 89
all 2139
imp 2140 89
+ 1988 17
= 2142 127
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 447 2149
imp 2150 89
imp 2137 2151
imp 2152 89
imp 455 1916
all 2154
imp 2155 89
imp 503 2156
imp 2157 89
imp 2158 89
imp 584 2159
imp 2160 89
imp 2039 2161
imp 2153 2162
all 2163
all 2164
all 2165
all 2166
imp 1915 89
all 2168
imp 2169 89
imp 462 2170
all 2171
all 2172
all 2173
all 2170
all 2175
* 436 1
= 2177 163
imp 2178 89
all 2179
imp 2180 89
imp 1535 2181
all 2182
all 2183
all 2184
imp 1867 89
imp 2181 1535
imp 2186 2187
all 2188
all 2189
all 2190
= 341 282
imp 2192 89
all 2193
imp 2194 89
= 341 142
imp 2196 89
all 2197
imp 2198 89
imp 455 584
imp 1543 2200
all 2201
imp 2202 89
imp 2199 2203
imp 2204 89
imp 2205 89
imp 2195 2206
imp 2207 89
* 17 282
= 59 2209
imp 2210 89
all 2211
imp 2212 89
* 17 142
= 59 2214
imp 2215 89
all 2216
imp 2217 89
* 17 127
= 59 2219
imp 2220 89
all 2221
imp 2222 89
imp 2218 2223
imp 2213 2224
imp 2208 2225
all 2226
all 2227
all 2228
all 2229
all 2230
imp 119 1535
all 2232
all 2233
= 55 17
imp 2235 89
all 2236
imp 2237 89
= 59 51
imp 2239 89
all 2240
imp 2241 89
imp 371 2242
imp 503 2243
all 2244
imp 2245 89
imp 97 2246
imp 2247 89
imp 2248 89
imp 2238 2249
imp 2250 89
imp 1825 2251
all 2252
all 2253
= 59 436
imp 2255 89
all 2256
imp 2257 89
imp 2258 503
imp 503 2258
imp 2260 89
imp 2259 2261
imp 2262 89
imp 1834 2263
all 2264
all 2265
all 2266
imp 371 925
all 2268
imp 2258 371
imp 371 2258
imp 2271 89
imp 2270 2272
imp 2273 89
imp 2269 2274
all 2275
all 2276
all 2277
= 59 2082
imp 2279 89
all 2280
imp 2281 89
imp 2282 1823
all 2283
imp 1825 89
imp 1827 2285
imp 2286 89
imp 2284 2287
imp 2287 2284
imp 2289 89
imp 2288 2290
imp 2291 89
all 2292
all 2293
all 2294
= 247 127
imp 2296 89
all 2297
imp 2298 89
imp 924 89
imp 2300 1868
imp 584 2301
all 2302
imp 2303 89
imp 2299 2304
imp 2305 89
imp 345 89
* 810 606
= 184 2308
imp 2309 89
all 2310
imp 2311 89
* 1047 810
= 59 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 948
all 2318
imp 2319 964
imp 2319 89
imp 2321 978
imp 2322 89
imp 2320 2323
imp 2324 89
imp 281 2325
imp 2312 2326
all 2327
all 2328
* 606 282
s 2330
* 2331 5
s 2332
= 649 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 142
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2329 2347
imp 2348 89
imp 2349 89
imp 939 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2312 983
all 2359
all 2360
+ 142 127
s 2362
+ 2363 1
= 2364 2333
imp 2365 89
all 2366
imp 2367 89
+ 2338 2362
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 2361 2377
imp 2378 89
imp 2379 89
imp 939 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 1719 2388
imp 2358 2389
all 2390
all 2391
s 2308
= 184 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 2326
all 2398
all 2399
s 2331
* 2401 5
s 2402
= 649 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 142
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2416 89
imp 2400 2417
imp 2418 89
imp 2419 89
imp 939 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2397 983
all 2429
all 2430
= 2364 2403
imp 2432 89
all 2433
imp 2434 89
+ 2408 2362
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 89
imp 2431 2444
imp 2445 89
imp 2446 89
imp 939 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 1800 2455
imp 2428 2456
all 2457
all 2458
imp 2392 2459
imp 2307 2460
imp 2306 2461
all 2462
all 2463
all 2464
imp 455 948
all 2466
* 1248 1047
= 59 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 948
all 2473
imp 2474 964
imp 2474 89
imp 2476 978
imp 2477 89
imp 2475 2478
imp 2479 89
imp 281 2480
imp 943 2481
all 2482
all 2483
imp 2484 1002
imp 2485 89
imp 2486 89
imp 939 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
= 59 1047
imp 2496 89
all 2497
imp 2498 89
imp 2499 948
all 2500
imp 2501 964
imp 2501 89
imp 2503 978
imp 2504 89
imp 2502 2505
imp 2506 89
imp 281 2507
imp 1211 2508
all 2509
all 2510
imp 2511 1230
imp 2512 89
imp 2513 89
imp 939 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 943 2508
all 2523
all 2524
= 2364 988
imp 2526 89
all 2527
imp 2528 89
+ 993 2362
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 2537 89
imp 2525 2538
imp 2539 89
imp 2540 89
imp 939 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2522 2549
imp 2495 2550
all 2551
all 2552
= 184 1350
imp 2554 89
all 2555
imp 2556 89
imp 2557 2481
all 2558
all 2559
s 876
* 2561 5
s 2562
= 649 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 142
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
imp 2560 2577
imp 2578 89
imp 2579 89
imp 939 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2557 2508
all 2589
all 2590
= 2364 2563
imp 2592 89
all 2593
imp 2594 89
+ 2568 2362
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 2603 89
imp 2591 2604
imp 2605 89
imp 2606 89
imp 939 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2522 2615
imp 2588 2616
all 2617
all 2618
imp 2553 2619
imp 2467 2620
all 2621
all 2622
all 2623
all 2624
* 1047 777
+ 2626 1068
= 184 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 2481
all 2632
all 2633
* 777 599
+ 2635 650
s 2636
* 2637 5
s 2638
= 649 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 142
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2634 2653
imp 2654 89
imp 2655 89
imp 939 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 752 2563
imp 2665 89
all 2666
imp 2667 89
+ 2568 127
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2591 2677
imp 2678 89
imp 2679 89
imp 939 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2631 2508
all 2689
all 2690
= 2364 2639
imp 2692 89
all 2693
imp 2694 89
+ 2644 2362
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 89
imp 2691 2704
imp 2705 89
imp 2706 89
imp 939 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2688 2715
imp 2664 2716
all 2717
all 2718
imp 2050 2719
all 2720
imp 2392 2721
imp 2307 2722
imp 2306 2723
all 2724
all 2725
all 2726
= 247 17
imp 2728 89
all 2729
imp 2730 89
imp 2300 1888
imp 503 2732
all 2733
imp 2734 89
imp 2731 2735
imp 2736 89
imp 1535 89
all 2392
imp 2738 2739
imp 2737 2740
all 2741
all 2742
imp 1817 1932
imp 345 2744
all 2745
all 2746
all 2747
+ 127 17
= 59 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 924
imp 503 2754
all 2755
imp 2756 1825
imp 1825 2756
imp 2758 89
imp 2757 2759
imp 2760 89
all 2761
all 2762
imp 770 1675
all 2764
all 2765
imp 2766 864
imp 2767 89
imp 2768 89
imp 939 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 770 983
all 2778
all 2779
imp 2780 864
imp 2781 89
imp 2782 89
imp 939 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
+ 777 599
= 184 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 983
all 2797
all 2798
+ 282 127
s 2800
+ 2801 1
+ 599 142
s 2803
* 2804 5
s 2805
= 2802 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 2800
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 89
imp 2799 2820
imp 2821 89
imp 2822 89
imp 939 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2791 2831
all 2832
all 2833
imp 2777 2834
all 2835
all 2836
* 282 606
= 184 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 1577
all 2843
all 2844
* 127 142
s 2846
+ 2847 1
* 885 5
s 2849
= 2848 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 2846
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
imp 2863 89
imp 2845 2864
imp 2865 89
imp 2866 89
imp 939 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
all 2875
imp 2777 2876
all 2877
all 2878
= 247 142
imp 2880 89
all 2881
imp 2882 89
= 1 142
imp 2300 2884
imp 455 2885
all 2886
imp 2887 89
imp 2883 2888
imp 2889 89
imp 2013 89
imp 1211 1577
all 2892
all 2893
imp 2894 1748
imp 2895 89
imp 2896 89
imp 939 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
* 777 606
= 184 2906
imp 2907 89
all 2908
imp 2909 89
* 810 777
= 59 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 948
all 2916
imp 2917 964
imp 2917 89
imp 2919 978
imp 2920 89
imp 2918 2921
imp 2922 89
imp 281 2923
imp 2910 2924
all 2925
all 2926
* 599 282
s 2928
* 2929 5
s 2930
= 752 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2927 2945
imp 2946 89
imp 2947 89
imp 939 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
= 13 163
imp 2956 2957
imp 2905 2958
imp 2891 2959
imp 2890 2960
all 2961
all 2962
all 2963
all 2964
= 208 127
= 2848 2931
imp 2967 89
all 2968
imp 2969 89
+ 2936 2846
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 2927 2979
imp 2980 89
imp 2981 89
imp 939 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2966 2990
imp 2905 2991
imp 2891 2992
imp 2890 2993
all 2994
all 2995
all 2996
all 2997
= 48 5
imp 2999 89
all 3000
imp 3001 89
imp 3002 206
all 3003
imp 371 119
imp 1535 3005
all 3006
all 3007
imp 2242 924
all 3009
= 247 5
imp 3011 89
all 3012
imp 3013 89
imp 2300 1803
imp 371 3015
all 3016
imp 3017 89
imp 3014 3018
imp 3019 89
imp 2242 89
imp 3020 3021
all 3022
imp 2242 1823
all 3024
imp 89 89
imp 3025 3026
imp 3026 3025
imp 3028 89
imp 3027 3029
imp 3030 89
all 3031
= 247 183
imp 3033 89
all 3034
imp 3035 89
= 59 386
imp 3037 89
all 3038
imp 3039 89
= 1 183
imp 2300 3041
imp 3040 3042
all 3043
imp 3044 89
imp 3036 3045
imp 3046 89
= 7 183
imp 3048 89
all 3049
imp 3050 89
* 5 599
s 3052
+ 3053 1
= 3054 288
imp 3055 89
all 3056
imp 3057 89
+ 293 3052
= 142 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 281 3066
imp 1211 3067
all 3068
all 3069
imp 3070 1230
imp 3071 89
imp 3072 89
imp 262 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
+ 17 655
+ 51 658
= 3082 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3081 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3051 3096
imp 332 3097
imp 3047 3098
imp 1526 3099
all 3100
all 3101
= 247 386
imp 3103 89
all 3104
imp 3105 89
= 59 648
imp 3107 89
all 3108
imp 3109 89
= 1 386
imp 2300 3111
imp 3110 3112
all 3113
imp 3114 89
imp 3106 3115
imp 3116 89
imp 943 3067
all 3118
all 3119
imp 3120 1480
imp 3121 89
imp 3122 89
imp 262 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
+ 17 1215
* 650 1
+ 51 3133
= 3132 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3131 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 390 3147
imp 332 3148
imp 3117 3149
imp 1526 3150
hyp
spec 3101 5 3152
spec 3151 1 3153
mp 1526 3154 3152
gen 3155
gen 3156
intro 3157
intro 3158
imp 3081 89
all 3160
spec 922 1 3152
spec 921 5 3162
imp 943 860
all 3164
all 3165
imp 3166 1480
imp 3167 89
imp 3168 89
imp 262 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 3142
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
spec 3180 1 3152
mp 3081 3152 3152
= 59 1350
imp 3185 89
all 3186
imp 3187 89
imp 3188 948
all 3189
imp 3190 964
imp 3190 89
imp 3192 978
imp 3193 89
imp 3191 3194
imp 3195 89
imp 281 3196
imp 1769 3197
all 3198
all 3199
= 1067 1775
imp 3201 89
all 3202
imp 3203 89
+ 1780 282
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 3200 3213
imp 3214 89
imp 3215 89
imp 939 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3110 948
all 3225
= 59 650
imp 3227 89
all 3228
imp 3229 89
imp 3230 925
all 3231
s 810
= 59 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 948
all 3238
imp 3239 964
imp 3239 89
imp 3241 978
imp 3242 89
imp 3240 3243
imp 3244 89
imp 281 3245
imp 2557 3246
all 3247
all 3248
+ 876 1
= 3250 2563
imp 3251 89
all 3252
imp 3253 89
+ 2568 599
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 3249 3263
imp 3264 89
imp 3265 89
imp 939 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3177 3141
imp 3274 3275
imp 3232 3276
imp 1526 3277
= 59 876
imp 3279 89
all 3280
imp 3281 89
imp 455 924
imp 3282 3283
all 3284
= 184 3233
imp 3286 89
all 3287
imp 3288 89
= 59 1352
imp 3290 89
all 3291
imp 3292 89
imp 3293 948
all 3294
imp 3295 964
imp 3295 89
imp 3297 978
imp 3298 89
imp 3296 3299
imp 3300 89
imp 281 3301
imp 3289 3302
all 3303
all 3304
s 1068
* 3306 5
s 3307
= 649 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 142
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3305 3322
imp 3323 89
imp 3324 89
imp 939 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
* 5 777
s 3334
+ 3335 1
= 3336 288
imp 3337 89
all 3338
imp 3339 89
+ 293 3334
= 142 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
imp 281 3348
imp 770 3349
all 3350
all 3351
imp 3352 864
imp 3353 89
imp 3354 89
imp 262 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
+ 17 987
* 876 1
+ 51 3365
= 3364 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3363 3373
imp 3333 3374
imp 3285 3375
imp 1526 3376
all 3377
= 59 1068
imp 3379 89
all 3380
imp 3381 89
imp 3382 925
all 3383
= 184 1352
imp 3385 89
all 3386
imp 3387 89
s 1248
= 59 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 948
all 3394
imp 3395 964
imp 3395 89
imp 3397 978
imp 3398 89
imp 3396 3399
imp 3400 89
imp 281 3401
imp 3388 3402
all 3403
all 3404
s 1350
* 3406 5
s 3407
= 649 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 142
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 89
imp 3405 3422
imp 3423 89
imp 3424 89
imp 939 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
+ 17 1069
* 1068 1
+ 51 3435
= 3434 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 875 3443
imp 3433 3444
imp 3384 3445
imp 1526 3446
all 3447
all 3448
spec 1530 183 3152
spec 3449 5 3450
spec 3378 17 3451
spec 3278 1 3452
mp 1526 3453 3152
= 658 127
imp 3455 89
all 3456
imp 3457 89
= 752 127
imp 3459 89
all 3460
imp 3461 89
spec 196 17 3152
= 649 127
imp 3464 89
all 3465
imp 3466 89
= 752 648
imp 3468 89
all 3469
imp 3470 89
= 1067 5
imp 3472 89
all 3473
imp 3474 89
= 649 5
imp 3476 89
all 3477
imp 3478 89
imp 3475 3479
imp 654 3480
= 1067 17
imp 3482 89
all 3483
imp 3484 89
imp 123 3475
imp 3485 3486
all 3487
spec 140 183 3152
spec 3488 386 3489
spec 3481 17 3490
mp 3471 3491 3152
= 3133 5
imp 3493 89
all 3494
imp 3495 89
imp 207 3475
imp 3496 3497
spec 1538 386 3152
spec 3498 17 3499
mp 3458 3500 3152
= 0 17
= 0 1
imp 3503 89
imp 332 3504
spec 204 0 3152
spec 3505 17 3506
mp 580 3507 3152
refl 17
law 3509
subst 1868 17 0 3152 3510
mp 3502 3508 3511
intro 3512
mp 2186 3501 3513
mp 3467 3492 3514
mp 3462 3463 3515
intro 3516
= 1 648
imp 2300 3518
imp 3230 3519
= 247 648
imp 3521 89
all 3522
imp 3523 89
all 3520
imp 3525 89
imp 3524 3526
mp 3525 3152 3152
intro 3528
intro 3529
mp 3527 3152 3530
intro 3531
dne 3532
spec 3520 1 3533
mp 3110 3534 3152
mp 2300 3535 3152
subst 584 1 386 3536 3152
mp 3458 3517 3537
intro 3538
dne 3539
intro 3540
intro 3541
gen 3542
mp 3226 3454 3543
imp 598 1552
all 3545
all 3546
* 386 5
s 3548
= 3250 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 599
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
imp 3562 89
imp 3547 3563
imp 3564 89
imp 3565 89
imp 939 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
* 183 51
* 386 51
= 3576 1
+ 51 17
= 386 1
+ 17 51
+ 1 127
= 128 3581
spec 15 17 3152
spec 3582 51 3583
+ 127 51
= 1 3585
= 3585 1
+ 17 0
s 3588
+ 127 0
s 3590
= 3591 208
add0 17
law 3593
refl 3589
law 3595
subst 3592 3588 17 3594 3596
addS 17 0
law 3598
subst 3587 3589 183 3597 3599
refl 3580
law 3601
subst 3586 3580 183 3600 3602
subst 3579 3580 3578 3584 3603
refl 183
law 3605
subst 3111 183 3578 3604 3606
* 3578 51
+ 51 127
* 3609 51
= 3610 1
* 51 51
* 17 51
+ 3612 3613
* 127 51
+ 3612 3615
= 3616 1
+ 51 3613
+ 51 3615
= 3619 319
spec 53 17 3152
refl 3618
law 3622
subst 3620 3613 17 3621 3623
+ 1 3615
= 3616 3625
spec 56 51 3152
refl 3614
law 3628
subst 3626 3612 51 3627 3629
subst 3617 3618 3578 3624 3630
* 3609 1
+ 55 341
= 3632 3633
+ 51 5
* 3635 1
+ 55 59
= 3636 3637
all 3638
spec 80 51 3152
spec 3639 17 3640
spec 3634 51 3641
subst 3611 3614 3578 3631 3642
= 3576 52
refl 3575
law 3645
subst 3644 183 3578 3604 3646
subst 3577 3608 3578 3643 3647
subst 3577 3578 183 3607 3648
* 1350 51
= 184 3650
imp 3651 89
all 3652
imp 3653 89
* 3233 51
= 59 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 948
all 3660
imp 3661 964
imp 3661 89
imp 3663 978
imp 3664 89
imp 3662 3665
imp 3666 89
imp 281 3667
imp 3654 3668
all 3669
all 3670
* 876 51
s 3672
* 3673 5
s 3674
= 752 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 127
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 89
imp 3671 3689
imp 3690 89
imp 3691 89
imp 939 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
= 183 183
= 184 51
imp 3702 89
all 3703
imp 3704 89
imp 2242 948
all 3706
imp 3707 964
imp 3707 89
imp 3709 978
imp 3710 89
imp 3708 3711
imp 3712 89
imp 281 3713
imp 3705 3714
all 3715
all 3716
* 246 5
s 3718
= 247 3719
imp 3720 89
all 3721
imp 3722 89
* 1 3719
+ 3724 51
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3723 3730
imp 3731 89
imp 3732 89
imp 3717 3733
imp 3734 89
imp 3735 89
imp 939 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
= 391 51
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3527 89
= 658 51
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
= 208 386
s 3615
+ 3757 1
= 3758 3675
imp 3759 89
all 3760
imp 3761 89
+ 3680 3615
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 89
imp 3671 3771
imp 3772 89
imp 3773 89
imp 939 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3756 3782
imp 3744 3783
imp 3755 3784
imp 3750 3785
= 247 650
imp 3787 89
all 3788
imp 3789 89
= 1 650
imp 2300 3791
imp 3282 3792
all 3793
imp 3794 89
imp 3790 3795
imp 3796 89
= 3133 51
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
= 649 3719
imp 3803 89
all 3804
imp 3805 89
+ 3724 142
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 89
imp 3717 3815
imp 3816 89
imp 3817 89
imp 939 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
= 208 648
= 184 3655
imp 3828 89
all 3829
imp 3830 89
* 1352 51
= 59 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 948
all 3837
imp 3838 964
imp 3838 89
imp 3840 978
imp 3841 89
imp 3839 3842
imp 3843 89
imp 281 3844
imp 3831 3845
all 3846
all 3847
* 1068 51
s 3849
* 3850 5
s 3851
= 2848 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 2846
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
imp 3848 3866
imp 3867 89
imp 3868 89
imp 939 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3827 3877
imp 3826 3878
imp 3802 3879
imp 3797 3880
all 3881
= 247 876
imp 3883 89
all 3884
imp 3885 89
= 1 876
imp 2300 3887
imp 3382 3888
all 3889
imp 3890 89
imp 3886 3891
imp 3892 89
= 3365 127
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
= 208 650
* 1352 606
= 184 3900
imp 3901 89
all 3902
imp 3903 89
* 3389 777
= 59 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 948
all 3910
imp 3911 964
imp 3911 89
imp 3913 978
imp 3914 89
imp 3912 3915
imp 3916 89
imp 281 3917
imp 3904 3918
all 3919
all 3920
* 1350 282
s 3922
* 3923 5
s 3924
= 2848 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 2846
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3921 3939
imp 3940 89
imp 3941 89
imp 939 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3899 3950
imp 2905 3951
imp 3898 3952
imp 3893 3953
all 3954
all 3955
spec 2997 183 3152
spec 3956 51 3957
spec 3882 51 3958
spec 3786 17 3959
mp 3117 3960 3152
spec 3022 183 3152
mp 3117 3962 3152
mp 3749 3961 3963
imp 102 924
imp 2242 3965
all 3966
imp 266 3714
all 3968
all 3969
imp 3970 1556
imp 3971 89
imp 3972 89
imp 939 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3970 1691
imp 3982 89
imp 3983 89
imp 939 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
= 1628 3719
imp 3993 89
all 3994
imp 3995 89
+ 3724 386
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 3717 4005
imp 4006 89
imp 4007 89
imp 939 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 3967 4016
imp 3992 4017
imp 770 3714
all 4019
all 4020
imp 4021 864
imp 4022 89
imp 4023 89
imp 939 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 880 3714
all 4033
all 4034
imp 4035 1641
imp 4036 89
imp 4037 89
imp 939 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 3707 4046
imp 4032 4047
all 4048
spec 1656 51 3152
spec 4049 0 4050
spec 4018 0 4051
spec 1567 51 3152
mp 3981 4052 4053
imp 3967 3026
imp 3026 3967
imp 4056 89
imp 4055 4057
spec 3031 0 3152
mp 4056 3152 3152
intro 4060
intro 4061
mp 4058 4059 4062
intro 4063
dne 4064
intro 3152
mp 3026 4065 4066
mp 3967 4054 4067
mp 3744 3964 4068
mp 3701 4069 3606
subst 3700 3613 17 3621 4070
subst 3574 3575 183 3649 4071
mp 3224 3544 4072
mp 3081 4073 3152
mp 3090 3184 4074
intro 4075
mp 3093 3183 4076
intro 4077
mp 3182 3152 4078
intro 4079
gen 4080
mp 3161 3163 4081
intro 4082
dne 4083
intro 4084
intro 4085
intro 4086
intro 4087
gen 4088
gen 4089
mp 3102 3159 4090
intro 4091
intro 4066
mp 3027 3152 4093
spec 3009 1 3152
mp 2242 4095 3152
intro 4096
intro 4097
gen 4098
intro 4099
mp 3028 4094 4100
intro 4101
gen 4102
mp 3032 4092 4103
intro 4104
= 51 1
imp 4106 89
imp 3014 4107
spec 204 51 3152
spec 4108 1 4109
mp 3014 3152 3152
intro 4111
intro 4112
mp 3019 3152 4113
intro 4114
dne 4115
mp 3014 4110 4116
refl 1
law 4118
subst 1803 1 51 3152 4119
mp 4106 4117 4120
intro 4121
mp 924 4122 4096
intro 4123
intro 4124
gen 4125
mp 3023 4105 4126
intro 4127
spec 3007 1 3152
spec 3006 51 4129
mp 2242 4130 3152
spec 97 1 3152
mp 97 4131 4132
intro 4133
gen 4134
mp 3010 4128 4135
intro 4136
imp 1887 89
imp 367 2098
imp 136 4139
spec 229 5 3152
spec 4140 1 4141
imp 207 136
imp 1817 4143
spec 1538 5 3152
spec 4144 1 4145
mp 1535 4146 3152
mp 207 4147 3152
mp 123 4142 4148
spec 1538 1 3152
spec 1537 5 4150
mp 371 4151 3152
mp 4138 4152 3152
mp 219 4149 4153
mp 119 3152 4154
intro 4155
refl 5
law 4157
subst 1888 5 0 3152 4158
subst 119 0 5 4159 3152
intro 4160
= 48 17
imp 4162 89
all 4163
imp 4164 89
spec 3003 5 3152
subst 503 1 0 3152 3152
mp 4165 4166 4167
mp 1887 4161 4168
subst 1803 1 5 4169 4119
mp 119 3152 4170
intro 4171
mp 207 4156 4172
intro 4173
dne 4174
mp 119 3152 4175
intro 4176
subst 1803 1 0 3152 4119
subst 2098 0 1 4178 3152
intro 4179
spec 3003 1 3152
subst 371 5 0 3152 3152
mp 3002 4181 4182
mp 206 4180 4183
mp 119 3152 4184
intro 4185
mp 4138 4177 4186
intro 4187
dne 4188
intro 4189
intro 4190
gen 4191
gen 4192
mp 3008 4137 4193
intro 4194
spec 49 1 3152
* 0 5
= 1 4197
refl 48
law 4199
subst 4198 48 5 3152 4200
subst 2098 48 0 4196 4201
mp 1887 3152 4202
intro 4203
gen 4204
mp 3001 3152 4205
intro 4206
dne 4207
intro 4208
gen 4209
mp 3004 4195 4210
intro 4211
= 184 2911
imp 4213 89
all 4214
imp 4215 89
imp 4216 2326
all 4217
all 4218
* 606 599
s 4220
* 4221 5
s 4222
= 752 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 127
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 4219 4237
imp 4238 89
imp 4239 89
imp 939 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 770 2481
all 4251
all 4252
imp 4253 864
imp 4254 89
imp 4255 89
imp 939 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
spec 1661 436 3152
spec 4267 436 4268
* 142 282
s 4270
+ 4271 1
= 4272 4223
imp 4273 89
all 4274
imp 4275 89
+ 4228 4270
= 17 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 4284 89
imp 4219 4285
imp 4286 89
imp 4287 89
imp 939 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
= 184 2313
imp 4297 89
all 4298
imp 4299 89
imp 4300 2481
all 4301
all 4302
s 2906
* 4304 5
s 4305
= 752 4306
imp 4307 89
all 4308
imp 4309 89
* 1 4306
+ 4311 127
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4310 4317
imp 4318 89
imp 4319 89
imp 4303 4320
imp 4321 89
imp 4322 89
imp 939 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
* 5 17
+ 4332 17
= 42 4333
+ 2219 1
= 8 4335
= 5 2219
imp 4336 4337
spec 40 1 3152
spec 39 4332 4339
spec 4338 17 4340
+ 5 127
= 4342 1
* 1 127
+ 2219 127
= 4344 4345
= 1 282
refl 6
law 4348
subst 3041 6 142 3152 4349
refl 142
law 4351
subst 4347 142 6 4350 4352
= 267 1
* 3635 17
* 3578 127
= 4356 1
+ 17 4332
spec 3582 4332 3583
* 51 17
+ 4360 4332
* 51 127
+ 4362 2219
+ 1 2219
= 4363 4364
spec 56 17 3152
refl 4361
law 4367
subst 4365 4360 17 4366 4368
* 3578 1
+ 55 70
= 4370 4371
spec 3639 5 3640
spec 4372 17 4373
subst 4357 4361 4358 4369 4374
subst 4357 4358 4333 4359 4375
= 267 4344
= 183 1
+ 5 51
= 25 42
spec 15 5 3152
spec 4380 51 4381
= 1 3580
= 3580 1
+ 5 0
s 4385
= 3589 208
add0 5
law 4388
refl 4386
law 4390
subst 4387 4385 5 4389 4391
addS 5 0
law 4393
subst 4384 4386 6 4392 4394
refl 4379
law 4396
subst 4383 4379 6 4395 4397
subst 4378 4379 3635 4382 4398
* 6 17
refl 4400
law 4401
subst 4377 6 3635 4399 4402
subst 4354 4355 4333 4376 4403
subst 4346 6 142 4353 4404
= 1067 988
imp 4406 89
all 4407
imp 4408 89
+ 993 282
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
imp 4417 89
imp 986 4418
imp 4419 89
imp 4420 89
imp 939 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
= 1016 142
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
= 247 282
imp 4435 89
all 4436
imp 4437 89
imp 2300 4347
imp 1543 4439
all 4440
imp 4441 89
imp 4438 4442
imp 4443 89
= 247 599
imp 4445 89
all 4446
imp 4447 89
= 1 599
imp 2300 4449
imp 1666 4450
all 4451
imp 4452 89
imp 4448 4453
imp 4454 89
= 1391 282
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 1046 2508
all 4461
all 4462
= 3250 1070
imp 4464 89
all 4465
imp 4466 89
+ 1075 599
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 89
imp 4463 4476
imp 4477 89
imp 4478 89
imp 939 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
* 282 127
= 3581 4488
imp 4331 4489
imp 4487 4490
imp 4460 4491
imp 4455 4492
= 247 606
imp 4494 89
all 4495
imp 4496 89
= 1 606
imp 2300 4498
imp 1324 4499
all 4500
imp 4501 89
imp 4497 4502
imp 4503 89
= 1169 599
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
= 59 1248
imp 4510 89
all 4511
imp 4512 89
imp 4513 948
all 4514
imp 4515 964
imp 4515 89
imp 4517 978
imp 4518 89
imp 4516 4519
imp 4520 89
imp 281 4521
imp 1407 4522
all 4523
all 4524
= 649 1412
imp 4526 89
all 4527
imp 4528 89
+ 1417 142
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
imp 4525 4538
imp 4539 89
imp 4540 89
imp 939 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 184 2468
imp 4550 89
all 4551
imp 4552 89
* 1328 1248
= 59 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 948
all 4559
imp 4560 964
imp 4560 89
imp 4562 978
imp 4563 89
imp 4561 4564
imp 4565 89
imp 281 4566
imp 4553 4567
all 4568
all 4569
s 2911
* 4571 5
s 4572
= 752 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 127
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
imp 4586 89
imp 4570 4587
imp 4588 89
imp 4589 89
imp 939 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
* 599 5
= 13 4599
imp 4598 4600
imp 4549 4601
imp 4509 4602
imp 4504 4603
all 4604
= 247 777
imp 4606 89
all 4607
imp 4608 89
= 1 777
imp 2300 4610
imp 947 4611
all 4612
imp 4613 89
imp 4609 4614
imp 4615 89
= 1034 127
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
* 1328 606
= 184 4622
imp 4623 89
all 4624
imp 4625 89
* 1333 777
= 59 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 948
all 4632
imp 4633 964
imp 4633 89
imp 4635 978
imp 4636 89
imp 4634 4637
imp 4638 89
imp 281 4639
imp 4626 4640
all 4641
all 4642
* 1047 282
s 4644
* 4645 5
s 4646
= 752 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 127
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
imp 4660 89
imp 4643 4661
imp 4662 89
imp 4663 89
imp 939 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
= 13 1167
imp 4672 4673
imp 2905 4674
imp 4621 4675
imp 4616 4676
all 4677
all 4678
spec 2964 142 3152
spec 4679 127 4680
spec 4605 17 4681
spec 4493 1 4682
mp 4444 4683 3152
mp 4434 4684 3152
mp 4429 4685 3152
mp 4248 4686 3152
subst 4343 161 4333 4405 4687
mp 4334 4341 4688
subst 4331 1 4332 4689 3152
mp 4296 3152 4690
intro 4691
gen 4692
mp 4250 4269 4693
intro 4694
dne 4695
intro 4696
intro 4697
intro 4698
intro 4699
gen 4700
gen 4701
gen 4702
gen 4703
mp 2998 4212 4704
intro 4705
imp 2910 1577
all 4707
all 4708
* 599 142
s 4710
+ 4711 1
= 4712 2931
imp 4713 89
all 4714
imp 4715 89
+ 2936 4710
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 4724 89
imp 4709 4725
imp 4726 89
imp 4727 89
imp 939 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
+ 127 142
s 4737
+ 4738 1
= 4739 2931
imp 4740 89
all 4741
imp 4742 89
+ 2936 4737
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 89
imp 4709 4752
imp 4753 89
imp 4754 89
imp 939 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4216 983
all 4764
all 4765
+ 142 282
s 4767
+ 4768 1
= 4769 4223
imp 4770 89
all 4771
imp 4772 89
+ 4228 4767
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
imp 4781 89
imp 4766 4782
imp 4783 89
imp 4784 89
imp 939 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4766 4237
imp 4794 89
imp 4795 89
imp 939 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
+ 5 17
= 4805 1
imp 4804 4806
imp 4793 4807
imp 4300 2508
all 4809
all 4810
= 649 4306
imp 4812 89
all 4813
imp 4814 89
+ 4311 142
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 4811 4824
imp 4825 89
imp 4826 89
imp 939 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4811 4320
imp 4836 89
imp 4837 89
imp 939 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 119
imp 4835 4847
all 4848
imp 1211 4522
all 4850
all 4851
imp 4852 1748
imp 4853 89
imp 4854 89
imp 939 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4852 1230
imp 4864 89
imp 4865 89
imp 939 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 119
imp 4863 4875
all 4876
all 4877
spec 1764 17 3152
spec 4878 436 4879
spec 4849 13 4880
spec 4808 163 4881
= 649 4223
imp 4883 89
all 4884
imp 4885 89
+ 4228 142
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
imp 4219 4895
imp 4896 89
imp 4897 89
imp 939 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 986 1480
imp 4907 89
imp 4908 89
imp 939 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
= 2364 4223
imp 4918 89
all 4919
imp 4920 89
+ 4228 2362
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
imp 4766 4930
imp 4931 89
imp 4932 89
imp 939 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4917 4941
imp 4906 4942
imp 4303 4824
imp 4944 89
imp 4945 89
imp 939 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
= 752 1070
imp 4955 89
all 4956
imp 4957 89
+ 1075 127
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 4463 4967
imp 4968 89
imp 4969 89
imp 939 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
= 2364 4306
imp 4979 89
all 4980
imp 4981 89
+ 4311 2362
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 4811 4991
imp 4992 89
imp 4993 89
imp 939 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4978 5002
imp 4954 5003
all 5004
* 1248 606
= 184 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 4567
all 5011
all 5012
* 810 282
s 5014
* 5015 5
s 5016
= 649 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 142
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
imp 5030 89
imp 5013 5031
imp 5032 89
imp 5033 89
imp 939 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5010 4522
all 5043
all 5044
= 2364 5017
imp 5046 89
all 5047
imp 5048 89
+ 5022 2362
= 17 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
imp 5057 89
imp 5045 5058
imp 5059 89
imp 5060 89
imp 939 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 4874 5069
imp 5042 5070
all 5071
all 5072
= 1016 5
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
* 1333 810
= 59 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 948
all 5084
imp 5085 964
imp 5085 89
imp 5087 978
imp 5088 89
imp 5086 5089
imp 5090 89
imp 281 5091
imp 4626 5092
all 5093
all 5094
= 649 4647
imp 5096 89
all 5097
imp 5098 89
+ 4652 142
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 5095 5108
imp 5109 89
imp 5110 89
imp 939 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 4626 983
all 5120
all 5121
= 2364 4647
imp 5123 89
all 5124
imp 5125 89
+ 4652 2362
= 17 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
imp 5122 5135
imp 5136 89
imp 5137 89
imp 939 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 1719 5146
imp 5119 5147
all 5148
all 5149
all 5150
imp 5078 5151
imp 4444 5152
spec 2742 127 3152
spec 5153 17 5154
mp 2890 5155 3152
mp 2891 5156 3152
spec 5073 17 5157
spec 5005 1 5158
spec 4943 5 5159
mp 2956 5160 3152
mp 2905 5161 3152
mp 4763 4882 5162
* 282 777
= 184 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 983
all 5169
all 5170
* 127 599
s 5172
* 5173 5
s 5174
= 886 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 884
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 5188 89
imp 5171 5189
imp 5190 89
imp 5191 89
imp 939 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
* 282 810
= 184 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 2508
all 5206
all 5207
* 127 606
s 5209
* 5210 5
s 5211
= 2848 5212
imp 5213 89
all 5214
imp 5215 89
* 1 5212
+ 5217 2846
= 17 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5216 5223
imp 5224 89
imp 5225 89
imp 5208 5226
imp 5227 89
imp 5228 89
imp 939 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
all 5237
imp 4917 5238
spec 2878 17 3152
spec 5239 5 5240
mp 2905 5241 3152
spec 5200 127 5242
mp 4736 5163 5243
intro 5244
intro 5245
intro 5246
intro 5247
gen 5248
gen 5249
gen 5250
gen 5251
mp 2965 4706 5252
intro 5253
* 650 606
= 184 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 1577
all 5260
all 5261
+ 515 1
* 471 5
s 5264
= 5263 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 514
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5262 5279
imp 5280 89
imp 5281 89
imp 939 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 2875 5290
all 5291
* 0 599
= 184 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 1675
all 5298
all 5299
* 0 127
s 5301
+ 5302 1
* 0 142
s 5304
* 5305 5
s 5306
= 5303 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 5301
= 17 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
imp 5320 89
imp 5300 5321
imp 5322 89
imp 5323 89
imp 939 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
ind 2875
imp 598 1577
all 5334
all 5335
+ 5305 1
= 5337 3549
imp 5338 89
all 5339
imp 5340 89
+ 3554 5304
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5336 5350
imp 5351 89
imp 5352 89
imp 939 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
* 0 17
= 1 5362
spec 49 5 3152
refl 4197
law 5365
subst 5363 4197 0 5364 5366
imp 266 1577
all 5368
all 5369
imp 5370 1691
imp 5371 89
imp 5372 89
imp 939 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
subst 4198 48 0 4196 4200
spec 1567 5 3152
subst 5381 0 48 5382 5383
subst 5361 0 4197 5367 5384
mp 5332 5333 5385
imp 598 983
all 5387
all 5388
* 648 282
s 5390
+ 5391 1
= 5392 3549
imp 5393 89
all 5394
imp 5395 89
+ 3554 5390
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5404 89
imp 5389 5405
imp 5406 89
imp 5407 89
imp 939 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
* 1 17
+ 17 5417
* 208 17
* 5 127
+ 127 5420
= 5421 1
+ 5417 17
* 6 127
= 1 5424
= 5424 1
* 319 17
* 3635 127
= 5428 1
spec 3582 5417 3583
+ 4360 5417
+ 4362 5420
+ 1 5420
= 5432 5433
refl 5431
law 5435
subst 5434 4360 17 4366 5436
spec 3639 1 3640
spec 3638 17 5438
subst 5429 5431 5418 5437 5439
subst 5429 5418 5423 5430 5440
= 5424 4344
= 6 1
+ 1 51
spec 15 1 3152
spec 14 51 5445
= 1 4379
= 4379 1
+ 1 0
s 5449
= 4386 208
add0 1
law 5452
refl 5450
law 5454
subst 5451 5449 1 5453 5455
addS 1 0
law 5457
subst 5448 5450 208 5456 5458
refl 5444
law 5460
subst 5447 5444 208 5459 5461
subst 5443 5444 319 5446 5462
refl 5419
law 5464
subst 5442 208 319 5463 5465
subst 5426 5427 5423 5441 5466
subst 5425 5419 5423 5467 5465
subst 5422 5423 5419 5468 5430
* 599 777
+ 777 5470
= 184 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 983
all 5476
all 5477
* 142 599
+ 599 5479
s 5480
* 5481 5
s 5482
= 752 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 127
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
imp 5496 89
imp 5478 5497
imp 5498 89
imp 5499 89
imp 939 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
+ 5 64
* 208 5
= 4358 1
+ 64 5
= 1 4400
= 4400 1
* 319 5
= 4355 1
spec 4380 64 4381
+ 248 64
+ 1 4332
= 4361 5519
spec 56 5 3152
refl 5518
law 5522
subst 5520 248 5 5521 5523
spec 3638 5 5438
subst 5516 5518 5509 5524 5525
subst 5516 5509 5512 5517 5526
= 4400 5417
refl 5510
law 5529
subst 5528 208 319 5463 5530
subst 5514 5515 5512 5527 5531
subst 5513 5510 5512 5532 5530
subst 5511 5512 5510 5533 5517
= 184 5470
imp 5535 89
all 5536
imp 5537 89
imp 5538 983
all 5539
all 5540
s 5479
* 5542 5
s 5543
= 752 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 127
= 17 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
imp 5557 89
imp 5541 5558
imp 5559 89
imp 5560 89
imp 939 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
= 2802 5483
imp 5570 89
all 5571
imp 5572 89
+ 5488 2800
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 89
imp 5478 5582
imp 5583 89
imp 5584 89
imp 939 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5569 5593
imp 770 2508
all 5595
all 5596
imp 5597 864
imp 5598 89
imp 5599 89
imp 939 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
+ 810 599
= 184 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 2508
all 5614
all 5615
+ 599 127
s 5617
+ 5618 1
+ 606 142
s 5620
* 5621 5
s 5622
= 5619 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5617
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5636 89
imp 5616 5637
imp 5638 89
imp 5639 89
imp 939 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5608 5648
all 5649
imp 770 4522
all 5651
all 5652
imp 5653 864
imp 5654 89
imp 5655 89
imp 939 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
+ 1047 599
= 184 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 4522
all 5670
all 5671
+ 777 142
s 5673
* 5674 5
s 5675
= 2802 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 2800
= 17 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
imp 5689 89
imp 5672 5690
imp 5691 89
imp 5692 89
imp 939 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5664 5701
all 5702
all 5703
imp 4917 5704
spec 2836 17 3152
spec 5705 5 5706
mp 2905 5707 3152
spec 5650 5417 5708
spec 5594 64 5709
mp 2875 5710 3152
subst 5508 5509 5510 5534 5711
subst 5416 5418 5419 5469 5712
intro 5713
gen 5714
mp 5292 5386 5715
intro 5716
gen 5717
gen 5718
mp 2879 5254 5719
intro 5720
imp 880 983
all 5722
all 5723
imp 5724 1610
imp 5725 89
imp 5726 89
imp 939 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
+ 777 876
= 184 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 983
all 5741
all 5742
+ 599 648
s 5744
* 5745 5
s 5746
= 2802 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 2800
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5760 89
imp 5743 5761
imp 5762 89
imp 5763 89
imp 939 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5735 5772
all 5773
imp 2833 5774
all 5775
+ 606 0
= 184 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 1577
all 5782
all 5783
+ 282 0
s 5785
* 5786 5
s 5787
= 2364 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 2362
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
imp 5801 89
imp 5784 5802
imp 5803 89
imp 5804 89
imp 939 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5381 5813
all 5814
ind 2833
+ 777 0
= 184 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 983
all 5822
all 5823
+ 599 0
s 5825
* 5826 5
s 5827
= 2802 5828
imp 5829 89
all 5830
imp 5831 89
* 1 5828
+ 5833 2800
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5832 5839
imp 5840 89
imp 5841 89
imp 5824 5842
imp 5843 89
imp 5844 89
imp 939 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5370 1556
imp 5854 89
imp 5855 89
imp 939 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 266 983
all 5865
all 5866
imp 5867 1556
imp 5868 89
imp 5869 89
imp 939 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5867 1691
imp 5879 89
imp 5880 89
imp 939 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 3503
imp 5878 5890
imp 266 2508
all 5892
all 5893
= 649 249
imp 5895 89
all 5896
imp 5897 89
+ 254 142
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5898 5904
imp 5905 89
imp 5906 89
imp 5894 5907
imp 5908 89
imp 5909 89
imp 939 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5894 1691
imp 5919 89
imp 5920 89
imp 939 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 119
imp 5918 5930
all 5931
spec 4878 0 4879
spec 5932 0 5933
spec 5891 1 5934
spec 1567 17 3152
mp 5864 5935 5936
mp 5381 5937 3152
+ 5786 1
= 5939 3549
imp 5940 89
all 5941
imp 5942 89
+ 3554 5785
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 89
imp 5389 5952
imp 5953 89
imp 5954 89
imp 939 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 1 3590
refl 3588
law 5965
subst 5964 3588 17 3594 5966
= 1 3588
refl 4385
law 5969
subst 5968 4385 5 4389 5970
subst 4917 5 4385 5971 3152
subst 5963 17 3588 5967 5972
subst 5853 0 1 5938 5973
intro 5974
gen 5975
mp 5815 5816 5976
imp 2522 89
all 5978
imp 5664 89
all 5980
imp 5981 89
spec 1661 127 3152
spec 5982 5 5983
+ 810 1068
= 184 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 2508
all 5990
all 5991
+ 2804 1
+ 606 650
s 5994
* 5995 5
s 5996
= 5993 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 2803
= 17 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
imp 6010 89
imp 5992 6011
imp 6012 89
imp 6013 89
imp 939 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
+ 810 606
= 184 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 2508
all 6028
all 6029
+ 606 282
s 6031
* 6032 5
s 6033
= 5619 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 5617
= 17 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
imp 6047 89
imp 6030 6048
imp 6049 89
imp 6050 89
imp 939 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 1543 925
all 6060
imp 6061 89
+ 1047 1350
= 184 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 4522
all 6068
all 6069
+ 606 127
s 6071
+ 6072 1
s 5736
* 6074 5
s 6075
= 6073 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 6071
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
imp 6089 89
imp 6070 6090
imp 6091 89
imp 6092 89
imp 939 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6061 209
imp 6062 119
imp 6103 89
imp 6102 6104
imp 1769 2508
all 6106
all 6107
= 649 1775
imp 6109 89
all 6110
imp 6111 89
+ 1780 142
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 6108 6121
imp 6122 89
imp 6123 89
imp 939 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 943 4522
all 6133
all 6134
imp 6135 1002
imp 6136 89
imp 6137 89
imp 939 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 2557 4522
all 6147
all 6148
imp 6149 2677
imp 6150 89
imp 6151 89
imp 939 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 1666 3283
all 6161
imp 6162 1801
imp 6162 89
imp 6164 1803
imp 6165 89
imp 6163 6166
imp 6167 89
imp 6160 6168
imp 6146 6169
= 59 1328
imp 6171 89
all 6172
imp 6173 89
imp 6174 948
all 6175
imp 6176 964
imp 6176 89
imp 6178 978
imp 6179 89
imp 6177 6180
imp 6181 89
imp 281 6182
imp 1046 6183
all 6184
all 6185
imp 6186 1453
imp 6187 89
imp 6188 89
imp 939 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 3289 6183
all 6198
all 6199
= 752 3308
imp 6201 89
all 6202
imp 6203 89
+ 3313 127
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 89
imp 6200 6213
imp 6214 89
imp 6215 89
imp 939 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 1543 924
imp 1324 6225
all 6226
imp 6227 1801
imp 6227 89
imp 6229 1803
imp 6230 89
imp 6228 6231
imp 6232 89
imp 6224 6233
imp 6197 6234
all 6235
imp 1211 1346
all 6237
all 6238
imp 6239 1748
imp 6240 89
imp 6241 89
imp 939 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 1769 1346
all 6251
all 6252
imp 6253 1789
imp 6254 89
imp 6255 89
imp 939 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 947 925
all 6265
imp 6266 1801
imp 6266 89
imp 6268 1803
imp 6269 89
imp 6267 6270
imp 6271 89
imp 6264 6272
imp 6250 6273
all 6274
all 6275
spec 1812 142 3152
spec 6276 17 6277
spec 6236 1 6278
spec 6170 5 6279
mp 2522 6280 3152
mp 6132 6281 3152
mp 6103 3152 3152
intro 6283
intro 6284
mp 6105 6282 6285
intro 6286
dne 6287
mp 6062 6288 3152
subst 1888 5 1 6289 4158
imp 598 4522
all 6291
all 6292
+ 5621 1
= 6294 3549
imp 6295 89
all 6296
imp 6297 89
+ 3554 5620
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 6293 6307
imp 6308 89
imp 6309 89
imp 939 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
s 148
+ 142 183
= 2801 1
+ 17 142
+ 51 6322
+ 282 386
= 1 6324
= 6324 1
+ 142 3578
+ 282 3609
= 6328 1
+ 51 148
+ 51 2800
= 6331 319
+ 282 1
+ 1 282
= 6333 6334
spec 15 142 3152
spec 6335 17 6336
refl 6330
law 6338
subst 6332 148 6322 6337 6339
+ 282 319
+ 51 6333
= 6341 6342
+ 599 8
+ 599 1
+ 5 6345
= 6344 6346
all 6347
spec 34 142 3152
spec 6348 51 6349
spec 6343 17 6350
subst 6329 6330 6323 6340 6351
= 6324 6333
refl 6320
law 6354
subst 6353 183 3578 3604 6355
subst 6326 6327 6323 6352 6356
subst 6325 6320 6323 6357 6355
+ 6322 51
+ 127 282
+ 6360 51
= 6361 1
+ 51 142
+ 17 6363
+ 127 319
+ 51 128
= 6365 6366
+ 142 8
+ 5 143
= 6368 6369
all 6370
spec 34 17 3152
spec 6371 51 6372
spec 6367 142 6373
+ 142 51
+ 17 6375
+ 282 51
+ 127 6377
= 6378 128
spec 6335 51 6336
refl 6376
law 6381
subst 6379 6375 6363 6380 6382
+ 6360 1
+ 127 6333
= 6384 6385
+ 142 5
+ 6387 1
= 6388 6368
all 6389
spec 23 17 3152
spec 6390 142 6391
spec 6386 51 6392
subst 6362 6376 6364 6383 6393
subst 6362 6364 6323 6374 6394
s 6322
= 1 6361
+ 6322 0
s 6398
+ 6360 0
s 6400
= 6401 208
add0 6322
law 6403
refl 6399
law 6405
subst 6402 6398 6322 6404 6406
addS 6322 0
law 6408
subst 6362 6399 6396 6407 6409
refl 6359
law 6411
subst 6397 6359 6396 6410 6412
= 2801 208
refl 6319
law 6415
subst 6414 148 6322 6337 6416
subst 6321 6396 6359 6413 6417
subst 6321 6359 6323 6395 6418
subst 6321 6323 6320 6358 6419
+ 1047 777
s 6421
= 184 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 4522
all 6427
all 6428
s 2792
s 6430
* 6431 5
s 6432
= 752 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 127
= 17 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
imp 6446 89
imp 6429 6447
imp 6448 89
imp 6449 89
imp 939 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
refl 128
law 6459
= 59 2803
imp 6461 89
all 6462
imp 6463 89
imp 6464 924
imp 1543 6465
all 6466
imp 6467 89
= 184 6421
imp 6469 89
all 6470
imp 6471 89
imp 6472 4522
all 6473
all 6474
* 6430 5
s 6476
= 752 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 127
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 89
imp 6475 6491
imp 6492 89
imp 6493 89
imp 939 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 59 6031
imp 6503 89
all 6504
imp 6505 89
imp 6506 924
imp 1666 6507
all 6508
imp 6509 89
imp 6510 6458
imp 6502 6511
imp 770 6183
all 6513
all 6514
imp 6515 864
imp 6516 89
imp 6517 89
imp 939 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 880 6183
all 6527
all 6528
imp 6529 1610
imp 6530 89
imp 6531 89
imp 939 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 1572 6540
imp 6526 6541
all 6542
spec 1625 142 3152
spec 6543 148 6544
spec 6512 128 6545
mp 6059 6546 3152
imp 6467 6061
imp 6061 6467
imp 6549 89
imp 6548 6550
+ 606 17
= 59 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 924
imp 1666 6557
all 6558
imp 1666 1823
all 6560
imp 6559 6561
imp 6561 6559
imp 6563 89
imp 6562 6564
imp 6565 89
spec 2762 142 3152
spec 6566 17 6567
mp 6548 3152 3152
intro 6569
intro 6570
mp 6551 6568 6571
intro 6572
dne 6573
mp 6467 6574 3152
mp 6061 3152 6575
intro 6576
mp 6468 6547 6577
subst 6458 128 128 6460 6578
subst 6318 6319 6320 6420 6579
subst 6101 1 5 6290 6580
mp 6022 3152 6581
intro 6582
mp 6102 3152 3152
intro 6584
intro 6585
mp 6105 6282 6586
intro 6587
dne 6588
mp 6061 6589 3152
subst 1888 5 208 6590 4158
+ 606 648
s 6592
+ 6593 1
= 6594 3549
imp 6595 89
all 6596
imp 6597 89
+ 3554 6592
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 6293 6607
imp 6608 89
imp 6609 89
imp 939 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
s 128
+ 127 208
s 6387
= 6621 1
+ 51 3581
+ 142 6
= 1 6624
= 6624 1
+ 142 3635
= 6627 1
+ 51 6387
= 6629 319
+ 1 142
= 143 6631
spec 15 127 3152
spec 6632 1 6633
refl 6366
law 6635
subst 6630 128 3581 6634 6636
+ 142 319
+ 51 143
= 6638 6639
+ 282 8
+ 5 6333
= 6641 6642
all 6643
spec 34 127 3152
spec 6644 51 6645
spec 6640 1 6646
subst 6628 6366 6623 6637 6647
= 6624 143
refl 6620
law 6650
subst 6649 208 319 5463 6651
subst 6626 6365 6623 6648 6652
subst 6625 6620 6623 6653 6651
+ 3581 51
+ 5 142
+ 6656 51
= 6657 1
+ 1 3609
+ 5 319
+ 51 8
= 6660 6661
spec 34 1 3152
spec 33 51 6663
spec 6662 127 6664
+ 1 3585
+ 5 6375
= 6667 8
spec 6632 51 6633
refl 6666
law 6670
subst 6668 3585 3609 6669 6671
+ 6656 1
= 6673 6369
spec 23 1 3152
spec 22 127 6675
spec 6674 51 6676
subst 6658 6666 6659 6672 6677
subst 6658 6659 6623 6665 6678
s 3581
= 1 6657
+ 3581 0
s 6682
+ 6656 0
s 6684
= 6685 208
add0 3581
law 6687
refl 6683
law 6689
subst 6686 6682 3581 6688 6690
addS 3581 0
law 6692
subst 6658 6683 6680 6691 6693
refl 6655
law 6695
subst 6681 6655 6680 6694 6696
= 6621 208
refl 6619
law 6699
subst 6698 128 3581 6634 6700
subst 6622 6680 6655 6697 6701
subst 6622 6655 6623 6679 6702
subst 6622 6623 6620 6654 6703
= 1628 6433
imp 6705 89
all 6706
imp 6707 89
+ 6438 386
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 89
imp 6429 6717
imp 6718 89
imp 6719 89
imp 939 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6509 6728
imp 6502 6729
imp 6529 1641
imp 6731 89
imp 6732 89
imp 939 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 1570 6741
imp 6526 6742
all 6743
spec 1656 142 3152
spec 6744 148 6745
spec 6730 128 6746
mp 6059 6747 3152
mp 6549 3152 3152
intro 6749
intro 6750
mp 6551 6568 6751
intro 6752
dne 6753
mp 6061 6754 3152
mp 6467 6748 6755
subst 6458 6619 6620 6704 6756
subst 6618 6319 6320 6420 6757
subst 6101 208 5 6591 6758
mp 6022 3152 6759
intro 6760
mp 6062 6583 6761
intro 6762
dne 6763
intro 6764
imp 6135 1480
imp 6766 89
imp 6767 89
imp 939 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
= 6073 6477
imp 6777 89
all 6778
imp 6779 89
+ 6482 6071
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 89
imp 6475 6789
imp 6790 89
imp 6791 89
imp 939 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6776 6800
spec 6801 1 3152
mp 2522 6802 3152
mp 6059 6765 6803
mp 6022 3152 6804
intro 6805
gen 6806
mp 5979 5984 6807
intro 6808
dne 6809
intro 6810
gen 6811
intro 6812
gen 6813
mp 5776 5977 6814
intro 6815
gen 6816
gen 6817
mp 2837 5721 6818
intro 6819
= 59 2362
imp 6821 89
all 6822
imp 6823 89
imp 6824 924
imp 584 6825
spec 6826 1 3152
mp 503 6827 3152
= 70 142
imp 6829 89
all 6830
imp 6831 89
= 70 6387
imp 6833 89
all 6834
imp 6835 89
imp 1535 6836
imp 6832 6837
spec 2747 1 3152
spec 2746 17 6839
spec 6838 5 6840
mp 503 6841 3152
mp 371 6842 3152
mp 2753 6828 6843
intro 6844
intro 6845
gen 6846
intro 6847
mp 2757 3152 6848
spec 1592 1 3152
mp 503 6850 3152
imp 6836 1535
imp 6832 6852
spec 1936 1 3152
spec 1935 17 6854
spec 6853 5 6855
mp 503 6856 3152
mp 2753 6857 3152
mp 371 6851 6858
intro 6859
intro 6860
gen 6861
intro 6862
mp 2758 6849 6863
intro 6864
gen 6865
gen 6866
mp 2763 6820 6867
intro 6868
= 1988 2749
imp 6870 89
all 6871
imp 6872 89
= 1988 17
imp 6874 89
all 6875
= 1016 2362
imp 6877 89
all 6878
imp 6879 89
* 142 8
= 6881 2749
spec 6878 8 3152
* 282 18
= 6884 1
+ 1986 1988
* 282 17
+ 6887 1014
= 6888 1
= 1955 143
refl 1998
law 6891
subst 6890 1988 17 3152 6892
+ 1 1014
= 6888 6894
refl 6886
law 6896
subst 6895 1986 127 3152 6897
subst 6889 1998 2749 6893 6898
* 282 25
+ 6887 1016
= 6900 6901
* 599 8
+ 4599 1391
= 6903 6904
all 6905
spec 74 142 3152
spec 6906 5 6907
spec 6902 1 6908
subst 6885 6886 2749 6899 6909
mp 6882 6883 6910
intro 6911
mp 6880 3152 6912
intro 6913
gen 6914
mp 6876 3152 6915
intro 6916
dne 6917
mp 6873 3152 6918
intro 6919
gen 6920
mp 344 3152 6921
intro 6922
dne 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 2748 6869 6929
intro 6930
* 810 1068
= 184 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 2326
all 6937
all 6938
* 606 650
s 6940
* 6941 5
s 6942
= 649 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 142
= 17 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
imp 6956 89
imp 6939 6957
imp 6958 89
imp 6959 89
imp 939 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6936 983
all 6969
all 6970
= 2364 6943
imp 6972 89
all 6973
imp 6974 89
+ 6948 2362
= 17 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6975 6981
imp 6982 89
imp 6983 89
imp 6971 6984
imp 6985 89
imp 6986 89
imp 939 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 1800 6995
imp 6968 6996
all 6997
all 6998
imp 2392 6999
all 7000
* 777 0
= 184 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 2924
all 7007
all 7008
* 599 0
s 7010
* 7011 5
s 7012
= 649 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 142
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
imp 7026 89
imp 7009 7027
imp 7028 89
imp 7029 89
imp 939 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7006 1577
all 7039
all 7040
= 2364 7013
imp 7042 89
all 7043
imp 7044 89
+ 7018 2362
= 17 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7045 7051
imp 7052 89
imp 7053 89
imp 7041 7054
imp 7055 89
imp 7056 89
imp 939 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 5381 7065
imp 7038 7066
all 7067
all 7068
ind 2392
imp 1211 2326
all 7071
all 7072
imp 7073 1748
imp 7074 89
imp 7075 89
imp 939 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 2364 1216
imp 7085 89
all 7086
imp 7087 89
+ 1221 2362
= 17 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 89
imp 1708 7097
imp 7098 89
imp 7099 89
imp 939 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 5889 7108
imp 7084 7109
all 7110
all 7111
* 5 0
* 17 0
= 1 7114
mul0 5
law 7116
refl 7113
law 7118
subst 7115 7113 0 7117 7119
= 1 18
= 13 5
imp 266 2924
all 7123
all 7124
imp 7125 5907
imp 7126 89
imp 7127 89
imp 939 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 266 2326
all 7137
all 7138
imp 7139 1691
imp 7140 89
imp 7141 89
imp 939 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 206
spec 1704 436 3152
spec 7151 5 7152
mp 7136 7153 3152
subst 1888 5 0 7154 4158
spec 3 1 3152
subst 7122 0 5 7155 7156
refl 8
law 7158
subst 7121 8 1 7157 7159
subst 5889 1 8 7160 3152
intro 7161
intro 7162
gen 7163
gen 7164
subst 7112 0 7113 7120 7165
mp 7069 7070 7166
= 127 208
imp 7168 89
all 7169
spec 213 17 3152
= 319 246
imp 7172 89
all 7173
imp 7174 89
imp 3014 332
imp 7175 7176
imp 123 332
imp 328 7178
all 7179
spec 140 51 3152
spec 7180 246 7181
spec 7177 17 7182
spec 117 51 3152
mp 7175 7183 7184
mp 2299 3152 3152
intro 7186
intro 7187
mp 2305 3152 7188
intro 7189
dne 7190
mp 2299 7185 7191
mp 580 3507 7192
mp 3502 7193 3511
intro 7194
mp 2186 7171 7195
* 1047 1350
= 184 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 2481
all 7202
all 7203
* 777 876
s 7205
* 7206 5
s 7207
= 649 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 142
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
imp 7221 89
imp 7204 7222
imp 7223 89
imp 7224 89
imp 939 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7201 2508
all 7234
all 7235
= 2364 7208
imp 7237 89
all 7238
imp 7239 89
+ 7213 2362
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 89
imp 7236 7249
imp 7250 89
imp 7251 89
imp 939 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 2688 7260
imp 7233 7261
all 7262
all 7263
imp 1211 4567
all 7265
all 7266
imp 7267 1748
imp 7268 89
imp 7269 89
imp 939 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 3289 4522
all 7279
all 7280
imp 7281 6213
imp 7282 89
imp 7283 89
imp 939 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 4852 7097
imp 7293 89
imp 7294 89
imp 939 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7292 7303
imp 7278 7304
all 7305
all 7306
+ 163 208
* 127 6
+ 5417 6
* 1 183
= 7310 7311
refl 127
law 7313
subst 2884 127 208 3152 7314
+ 4400 6
= 7316 1
+ 1 5512
+ 51 7318
* 208 6
* 6 183
= 1 7321
= 7321 1
* 319 3635
* 3635 3578
= 7325 1
+ 1 64
+ 3635 7327
+ 5 4332
+ 3578 7329
= 7330 1
+ 5 7327
+ 51 7332
+ 17 7329
+ 51 7334
= 7335 319
= 7334 1
+ 1 5509
+ 5 4358
= 7339 8
refl 7338
law 7341
subst 7340 5509 5512 5517 7342
+ 127 8
+ 5 128
= 7344 7345
all 7346
spec 34 5 3152
spec 7347 1 7348
spec 32 64 7349
subst 7337 7338 7318 7343 7350
refl 7333
law 7352
subst 7336 7332 7318 7351 7353
+ 3578 1
+ 51 25
= 7355 7356
+ 3635 1
= 7358 6661
all 7359
spec 23 51 3152
spec 7360 5 7361
spec 7357 7327 7362
subst 7331 7333 7319 7354 7363
* 51 3635
* 1 3635
+ 7365 7366
* 51 3578
* 5 3578
+ 7368 7369
= 7370 1
+ 3635 7366
+ 3578 7369
= 7373 7355
= 7369 1
+ 52 64
* 5 51
+ 7377 4332
= 7378 5519
spec 53 1 3152
refl 7376
law 7381
subst 7379 52 1 7380 7382
* 5 319
+ 7377 59
= 7384 7385
spec 74 1 3152
spec 73 51 7387
spec 7386 5 7388
subst 7375 7376 7327 7383 7389
refl 7372
law 7391
subst 7374 7366 7327 7390 7392
+ 1 7369
= 7370 7394
= 7368 1
+ 3612 248
+ 3612 4360
= 7398 1
+ 51 248
+ 51 4360
= 7401 319
refl 7400
law 7403
subst 7402 248 5 5521 7404
+ 1 4360
= 7398 7406
refl 7397
law 7408
subst 7407 3612 51 3627 7409
subst 7399 7400 3635 7405 7410
* 51 319
+ 3612 55
= 7412 7413
* 51 8
+ 248 55
= 7415 7416
all 7417
spec 74 51 3152
spec 7418 51 7419
spec 7414 5 7420
subst 7396 7397 3635 7411 7421
refl 7367
law 7423
subst 7395 7365 3635 7422 7424
subst 7371 7372 7328 7393 7425
spec 3638 3635 5438
subst 7326 7367 7328 7426 7427
subst 7326 7328 7319 7364 7428
* 319 6
* 3635 183
= 7431 3636
refl 7430
law 7433
subst 7432 6 3635 4399 7434
= 7321 7311
refl 7320
law 7437
subst 7436 208 319 5463 7438
subst 7323 7430 7324 7435 7439
subst 7323 7324 7319 7429 7440
subst 7322 7320 7319 7441 7438
+ 5512 319
+ 4333 3635
= 7444 1
+ 51 13
+ 64 7446
+ 51 4805
+ 4332 7448
= 7449 1
+ 64 13
+ 51 7451
+ 4332 4805
+ 51 7453
= 7454 319
+ 4332 8
+ 4332 1
+ 5 7457
= 7456 7458
+ 2219 8
+ 5 4335
= 7460 7461
all 7462
spec 34 64 3152
spec 7463 1 7464
spec 7459 5 7465
refl 7452
law 7467
subst 7455 7451 7318 7466 7468
+ 4332 319
+ 51 7457
= 7470 7471
spec 7463 51 7464
spec 7472 13 7473
subst 7450 7452 7319 7469 7474
+ 64 6660
+ 17 3635
+ 4332 7477
= 7478 7457
= 7477 1
+ 51 18
= 7481 319
spec 4380 1 4381
refl 6661
law 7484
subst 7482 8 13 7483 7485
+ 17 319
= 7487 7356
spec 7347 51 7348
spec 7488 1 7489
subst 7480 6661 7446 7486 7490
refl 7476
law 7492
subst 7479 6660 7446 7491 7493
+ 4333 1
+ 4332 25
= 7495 7496
+ 2219 5
+ 7498 1
= 7499 7460
all 7500
spec 23 64 3152
spec 7501 5 7502
spec 7497 319 7503
subst 7445 7476 7447 7494 7504
subst 7445 7447 7319 7475 7505
+ 5512 208
+ 4333 6
= 7508 7495
refl 7507
law 7510
subst 7509 208 319 5463 7511
+ 1 6
= 7316 7513
+ 5510 208
refl 7515
law 7516
subst 7514 5510 5512 5532 7517
subst 7317 7507 7443 7512 7518
subst 7317 7443 7319 7506 7519
subst 7317 7319 7320 7442 7520
subst 7312 208 127 7315 7521
* 1248 810
+ 7523 1068
= 184 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 4567
all 7529
all 7530
+ 2308 650
s 7532
* 7533 5
s 7534
= 649 7535
imp 7536 89
all 7537
imp 7538 89
* 1 7535
+ 7540 142
= 17 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7539 7546
imp 7547 89
imp 7548 89
imp 7531 7549
imp 7550 89
imp 7551 89
imp 939 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7528 4522
all 7561
all 7562
= 2364 7535
imp 7564 89
all 7565
imp 7566 89
+ 7540 2362
= 17 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7567 7573
imp 7574 89
imp 7575 89
imp 7563 7576
imp 7577 89
imp 7578 89
imp 939 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7292 7587
imp 7560 7588
all 7589
all 7590
imp 2091 7591
= 184 2626
imp 7593 89
all 7594
imp 7595 89
imp 7596 2481
all 7597
all 7598
s 2635
* 7600 5
s 7601
= 649 7602
imp 7603 89
all 7604
imp 7605 89
* 1 7602
+ 7607 142
= 17 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7606 7613
imp 7614 89
imp 7615 89
imp 7599 7616
imp 7617 89
imp 7618 89
imp 939 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 2525 1480
imp 7628 89
imp 7629 89
imp 939 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7596 2508
all 7639
all 7640
= 2364 7602
imp 7642 89
all 7643
imp 7644 89
+ 7607 2362
= 17 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7645 7651
imp 7652 89
imp 7653 89
imp 7641 7654
imp 7655 89
imp 7656 89
imp 939 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7638 7665
imp 7627 7666
all 7667
all 7668
= 7 599
imp 7670 89
all 7671
imp 7672 89
* 1328 777
+ 7674 1068
= 184 7675
imp 7676 89
all 7677
imp 7678 89
* 1333 1328
= 59 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 948
all 7685
imp 7686 964
imp 7686 89
imp 7688 978
imp 7689 89
imp 7687 7690
imp 7691 89
imp 281 7692
imp 7679 7693
all 7694
all 7695
* 1047 599
+ 7697 650
s 7698
* 7699 5
s 7700
= 649 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 142
= 17 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
imp 7714 89
imp 7696 7715
imp 7716 89
imp 7717 89
imp 939 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 2557 6183
all 7727
all 7728
imp 7729 2677
imp 7730 89
imp 7731 89
imp 939 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7679 6183
all 7741
all 7742
= 2364 7701
imp 7744 89
all 7745
imp 7746 89
+ 7706 2362
= 17 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7747 7753
imp 7754 89
imp 7755 89
imp 7743 7756
imp 7757 89
imp 7758 89
imp 939 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7740 7767
imp 7726 7768
all 7769
all 7770
imp 7673 7771
all 7772
imp 5073 7773
imp 4434 7774
imp 4444 7775
= 1391 17
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
= 7 606
imp 7782 89
all 7783
imp 7784 89
+ 4627 1068
= 184 7786
imp 7787 89
all 7788
imp 7789 89
v n14
* 7791 1047
= 59 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 948
all 7797
imp 7798 964
imp 7798 89
imp 7800 978
imp 7801 89
imp 7799 7802
imp 7803 89
imp 281 7804
imp 7790 7805
all 7806
all 7807
* 1248 599
+ 7809 650
s 7810
* 7811 5
s 7812
= 649 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 142
= 17 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
imp 7826 89
imp 7808 7827
imp 7828 89
imp 7829 89
imp 939 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7790 2508
all 7839
all 7840
= 2364 7813
imp 7842 89
all 7843
imp 7844 89
+ 7818 2362
= 17 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 89
imp 7841 7854
imp 7855 89
imp 7856 89
imp 939 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 2688 7865
imp 7838 7866
all 7867
all 7868
imp 7785 7869
all 7870
imp 5150 7871
imp 7781 7872
imp 4455 7873
all 7874
spec 2726 127 3152
spec 7875 17 7876
spec 7776 5 7877
mp 2890 7878 3152
mp 2891 7879 3152
mp 7669 7880 3152
spec 7592 1 7881
imp 5443 201
spec 125 208 3152
spec 7883 127 7884
mp 2966 7885 7315
mp 2050 7882 7886
subst 7307 7308 7309 7522 7887
mp 7264 3152 7888
intro 7889
gen 7890
mp 7170 7196 7891
intro 7892
dne 7893
intro 7894
gen 7895
mp 7001 7167 7896
intro 7897
intro 7898
gen 7899
gen 7900
mp 2743 6931 7901
intro 7902
= 952 142
imp 7904 89
all 7905
imp 7906 89
+ 2626 3306
= 184 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 2481
all 7913
all 7914
+ 2635 1773
s 7916
* 7917 5
s 7918
= 649 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 142
= 17 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
imp 7932 89
imp 7915 7933
imp 7934 89
imp 7935 89
imp 939 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7912 2508
all 7945
all 7946
= 2364 7919
imp 7948 89
all 7949
imp 7950 89
+ 7924 2362
= 17 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
imp 7959 89
imp 7947 7960
imp 7961 89
imp 7962 89
imp 939 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 2688 7971
imp 7944 7972
all 7973
all 7974
imp 7907 7975
imp 2720 7976
all 7977
+ 2308 51
= 184 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 2326
all 7984
all 7985
+ 2330 51
s 7987
* 7988 5
s 7989
= 649 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 142
= 17 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
imp 8003 89
imp 7986 8004
imp 8005 89
imp 8006 89
imp 939 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 7983 983
all 8016
all 8017
= 2364 7990
imp 8019 89
all 8020
imp 8021 89
+ 7995 2362
= 17 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 8030 89
imp 8018 8031
imp 8032 89
imp 8033 89
imp 939 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 1800 8042
imp 8015 8043
all 8044
all 8045
imp 580 8046
ind 2720
imp 1211 2481
all 8049
all 8050
imp 8051 1748
imp 8052 89
imp 8053 89
imp 939 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 2511 7097
imp 8063 89
imp 8064 89
imp 939 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 2688 8073
imp 8062 8074
all 8075
all 8076
+ 70 51
s 163
= 8079 1
+ 51 5417
+ 163 51
= 1 8082
= 8082 1
+ 5417 51
+ 5420 1
= 8086 5433
spec 15 5417 3152
spec 8087 51 8088
= 8082 5444
= 341 4344
spec 66 17 3152
spec 8091 1 8092
refl 8078
law 8094
subst 8090 70 5417 8093 8095
subst 8084 8085 8081 8089 8096
subst 8083 8078 8081 8097 8095
s 5417
+ 5420 51
= 1 8100
= 8100 1
+ 5417 0
s 8103
+ 5420 0
s 8105
= 8106 208
add0 5417
law 8108
refl 8104
law 8110
subst 8107 8103 5417 8109 8111
addS 5417 0
law 8113
subst 8102 8104 8099 8112 8114
refl 8085
law 8116
subst 8101 8085 8099 8115 8117
= 8079 208
refl 489
law 8120
subst 8119 70 5417 8093 8121
subst 8080 8099 8085 8118 8122
subst 8080 8085 8081 8089 8123
subst 8080 8081 8078 8098 8124
* 1047 606
= 184 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 2481
all 8131
all 8132
* 777 282
s 8134
* 8135 5
s 8136
= 649 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 142
= 17 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
imp 8150 89
imp 8133 8151
imp 8152 89
imp 8153 89
imp 939 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8130 2508
all 8163
all 8164
= 2364 8137
imp 8166 89
all 8167
imp 8168 89
+ 8142 2362
= 17 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
imp 8177 89
imp 8165 8178
imp 8179 89
imp 8180 89
imp 939 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 2522 8189
imp 8162 8190
all 8191
all 8192
s 8126
= 184 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 2481
all 8199
all 8200
s 8135
* 8202 5
s 8203
= 649 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 142
= 17 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
imp 8217 89
imp 8201 8218
imp 8219 89
imp 8220 89
imp 939 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 6108 1789
imp 8230 89
imp 8231 89
imp 939 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8198 2508
all 8241
all 8242
= 2364 8204
imp 8244 89
all 8245
imp 8246 89
+ 8209 2362
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 8243 8256
imp 8257 89
imp 8258 89
imp 939 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8240 8267
imp 8229 8268
all 8269
all 8270
imp 8193 8271
imp 2891 8272
imp 2890 8273
= 1016 17
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
* 1328 810
= 59 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 948
all 8285
imp 8286 964
imp 8286 89
imp 8288 978
imp 8289 89
imp 8287 8290
imp 8291 89
imp 281 8292
imp 5010 8293
all 8294
all 8295
imp 8296 5031
imp 8297 89
imp 8298 89
imp 939 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 5010 983
all 8308
all 8309
imp 8310 5058
imp 8311 89
imp 8312 89
imp 939 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 1719 8321
imp 8307 8322
all 8323
all 8324
s 5006
= 184 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 8293
all 8331
all 8332
s 5015
* 8334 5
s 8335
= 649 8336
imp 8337 89
all 8338
imp 8339 89
* 1 8336
+ 8341 142
= 17 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8340 8347
imp 8348 89
imp 8349 89
imp 8333 8350
imp 8351 89
imp 8352 89
imp 939 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8330 983
all 8362
all 8363
= 2364 8336
imp 8365 89
all 8366
imp 8367 89
+ 8341 2362
= 17 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8368 8374
imp 8375 89
imp 8376 89
imp 8364 8377
imp 8378 89
imp 8379 89
imp 939 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 1800 8388
imp 8361 8389
all 8390
all 8391
imp 8325 8392
imp 8279 8393
imp 4444 8394
all 8395
spec 2464 17 3152
spec 8396 5 8397
spec 8274 1 8398
mp 2306 8399 3152
mp 2307 8400 3152
mp 2392 8401 3152
subst 8077 489 8078 8125 8402
intro 8403
mp 8047 8048 8404
s 7308
s 208
+ 163 8407
+ 161 6
s 8409
= 8410 1
+ 51 5433
+ 51 8412
+ 161 951
= 1 8414
= 8414 1
+ 51 319
+ 5420 8417
+ 51 3635
+ 2214 8419
= 8420 1
+ 5420 319
+ 51 8422
+ 2214 3635
+ 51 8424
= 8425 319
= 8424 1
+ 51 8086
+ 2214 5
+ 51 8429
= 8430 319
+ 2214 1
+ 1 2214
= 8432 8433
spec 15 5420 3152
spec 8434 1 8435
refl 8428
law 8437
subst 8431 8086 5433 8436 8438
+ 2214 319
+ 51 8432
= 8440 8441
+ 884 8
+ 884 1
+ 5 8444
= 8443 8445
all 8446
spec 34 5420 3152
spec 8447 51 8448
spec 8442 1 8449
subst 8427 8428 8412 8439 8450
refl 8423
law 8452
subst 8426 8422 8412 8451 8453
spec 8442 319 8449
subst 8421 8423 8413 8454 8455
+ 5420 8407
+ 2214 951
= 8458 8432
= 951 1
+ 319 51
+ 3635 51
= 8462 1
+ 51 5444
+ 51 4379
= 8465 319
refl 8464
law 8467
subst 8466 5444 319 5446 8468
spec 7360 1 7361
spec 7359 51 8470
subst 8463 8464 8417 8469 8471
s 319
= 1 8462
+ 319 0
s 8475
+ 3635 0
s 8477
= 8478 208
add0 319
law 8480
refl 8476
law 8482
subst 8479 8475 319 8481 8483
addS 319 0
law 8485
subst 8463 8476 8473 8484 8486
refl 8461
law 8488
subst 8474 8461 8473 8487 8489
= 951 208
refl 8407
law 8492
subst 8491 208 319 5463 8493
subst 8460 8473 8461 8490 8494
subst 8460 8461 8417 8472 8495
refl 8457
law 8497
subst 8459 8407 8417 8496 8498
+ 1 951
= 8414 8500
* 1 142
= 1988 8502
spec 66 127 3152
spec 8503 5 8504
refl 8408
law 8506
subst 8501 163 5420 8505 8507
subst 8416 8457 8418 8499 8508
subst 8416 8418 8413 8456 8509
subst 8415 8408 8413 8510 8507
+ 8412 51
+ 5 2214
+ 51 8513
+ 8514 51
= 8515 1
+ 5433 51
+ 51 8517
+ 8513 51
+ 51 8519
= 8520 319
= 8519 1
+ 51 5420
+ 1 8523
spec 6662 5420 6664
+ 1 8100
+ 2214 51
+ 5 8527
= 8528 8
spec 8434 51 8435
refl 8526
law 8531
subst 8529 8100 8523 8530 8532
+ 8513 1
+ 5 8432
= 8534 8535
spec 22 5420 6675
spec 8536 51 8537
subst 8522 8526 8524 8533 8538
subst 8522 8524 8412 8525 8539
refl 8518
law 8541
subst 8521 8517 8412 8540 8542
+ 8514 1
+ 51 8534
= 8544 8545
spec 7360 5433 7361
spec 8546 51 8547
subst 8516 8518 8413 8543 8548
s 8412
= 1 8515
+ 8412 0
s 8552
+ 8514 0
s 8554
= 8555 208
add0 8412
law 8557
refl 8553
law 8559
subst 8556 8552 8412 8558 8560
addS 8412 0
law 8562
subst 8516 8553 8550 8561 8563
refl 8512
law 8565
subst 8551 8512 8550 8564 8566
= 8410 208
= 8409 1
+ 5420 208
+ 2214 6
= 8571 8432
refl 8570
law 8573
subst 8572 208 319 5463 8574
= 8409 7513
refl 7308
law 8577
subst 8576 163 5420 8505 8578
subst 8569 8570 8422 8575 8579
subst 8569 8422 8412 8451 8580
refl 8406
law 8582
subst 8568 7308 8412 8581 8583
subst 8411 8550 8512 8567 8584
subst 8411 8512 8413 8549 8585
subst 8411 8413 8408 8511 8586
+ 4488 183
= 59 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 924
imp 455 8593
all 8594
+ 4710 386
= 59 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 924
imp 1543 8601
all 8602
+ 7523 1350
= 184 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 4567
all 8609
all 8610
+ 2308 876
s 8612
* 8613 5
s 8614
= 649 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 142
= 17 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
imp 8628 89
imp 8611 8629
imp 8630 89
imp 8631 89
imp 939 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8608 4522
all 8641
all 8642
= 2364 8615
imp 8644 89
all 8645
imp 8646 89
+ 8620 2362
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 89
imp 8643 8656
imp 8657 89
imp 8658 89
imp 939 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 4874 8667
imp 8640 8668
all 8669
all 8670
s 8604
= 184 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 4567
all 8677
all 8678
s 8613
* 8680 5
s 8681
= 649 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 142
= 17 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 89
imp 8679 8696
imp 8697 89
imp 8698 89
imp 939 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8676 4522
all 8708
all 8709
= 2364 8682
imp 8711 89
all 8712
imp 8713 89
+ 8687 2362
= 17 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8714 8720
imp 8721 89
imp 8722 89
imp 8710 8723
imp 8724 89
imp 8725 89
imp 939 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 4874 8734
imp 8707 8735
all 8736
all 8737
imp 8671 8738
imp 8603 8739
imp 943 7693
all 8741
all 8742
imp 8743 1002
imp 8744 89
imp 8745 89
imp 939 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 1211 6183
all 8755
all 8756
imp 8757 1230
imp 8758 89
imp 8759 89
imp 939 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 943 6183
all 8769
all 8770
imp 8771 2538
imp 8772 89
imp 8773 89
imp 939 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8768 8782
imp 8754 8783
all 8784
all 8785
imp 2557 7693
all 8787
all 8788
imp 8789 2577
imp 8790 89
imp 8791 89
imp 939 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 7729 2604
imp 8801 89
imp 8802 89
imp 939 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8768 8811
imp 8800 8812
all 8813
all 8814
imp 8786 8815
imp 1668 8816
all 8817
imp 943 7805
all 8819
all 8820
imp 8821 1002
imp 8822 89
imp 8823 89
imp 939 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 2550
all 8833
all 8834
imp 2557 7805
all 8836
all 8837
imp 8838 2577
imp 8839 89
imp 8840 89
imp 939 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 2616
all 8850
all 8851
imp 8835 8852
imp 1570 8853
all 8854
all 8855
spec 2624 127 3152
spec 8856 17 8857
spec 8818 7308 8858
spec 8740 6 8859
= 1016 8588
imp 8861 89
all 8862
imp 8863 89
+ 286 1
= 8865 183
imp 8866 89
all 8867
imp 8868 89
spec 196 6 3152
= 6333 183
imp 8871 89
all 8872
imp 8873 89
= 8865 282
imp 8875 89
all 8876
imp 8877 89
= 1628 599
imp 8879 89
all 8880
imp 8881 89
= 6345 5
imp 8883 89
all 8884
imp 8885 89
= 1628 5
imp 8887 89
all 8888
imp 8889 89
imp 8886 8890
imp 8882 8891
+ 887 1
= 8893 17
imp 8894 89
all 8895
imp 8896 89
= 8893 5
imp 8898 89
all 8899
imp 8900 89
imp 123 8901
imp 8897 8902
all 8903
spec 140 951 3152
spec 8904 142 8905
spec 8892 6 8906
mp 8878 8907 3152
= 6 0
imp 8909 89
= 1016 183
imp 8911 89
all 8912
imp 8913 89
= 1391 5
imp 8915 89
all 8916
imp 8917 89
imp 207 8886
imp 8918 8919
spec 1538 142 3152
spec 8920 6 8921
= 1016 4488
imp 8923 89
all 8924
imp 8925 89
= 1391 4710
imp 8927 89
all 8928
imp 8929 89
+ 4710 5
= 1391 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 8918
imp 8930 8936
= 1169 17
imp 8938 89
all 8939
imp 8940 89
= 1169 18
imp 8942 89
all 8943
imp 8944 89
= 1169 5
imp 8946 89
all 8947
imp 8948 89
imp 8945 8949
imp 8941 8950
all 8951
spec 1936 142 3152
spec 8952 161 8953
spec 8937 6 8954
= 161 161
spec 8924 17 3152
refl 161
law 8958
mp 8956 8957 8959
intro 8960
mp 8926 8955 8961
mp 8864 8962 3152
mp 8914 8922 8963
nz 5
law 8965
mp 8910 8964 8966
mp 8874 8908 8967
mp 8869 8870 8968
intro 8969
mp 4441 3152 3152
intro 8971
intro 8972
mp 4443 3152 8973
intro 8974
dne 8975
spec 4440 1 8976
mp 455 8977 3152
mp 2300 8978 3152
subst 8600 1 142 8979 3152
mp 8864 8970 8980
intro 8981
dne 8982
intro 8983
intro 8984
gen 8985
mp 8595 8860 8986
= 7 951
imp 8988 89
all 8989
imp 8990 89
= 184 286
imp 8992 89
all 8993
imp 8994 89
= 8865 5
imp 8996 89
all 8997
imp 8998 89
imp 8999 201
imp 8995 9000
= 752 17
imp 9002 89
all 9003
imp 9004 89
= 752 5
imp 9006 89
all 9007
imp 9008 89
imp 123 9009
imp 9005 9010
all 9011
spec 140 208 3152
spec 9012 8407 9013
spec 9001 127 9014
spec 190 1 3152
spec 189 208 9016
spec 117 1 3152
mp 117 9017 9018
mp 8991 9015 9019
mp 7907 9020 3152
mp 2050 3152 9021
mp 2719 8987 9022
subst 7307 8406 8408 8587 9023
intro 9024
intro 9025
gen 9026
mp 7978 8405 9027
intro 9028
intro 9029
intro 9030
gen 9031
gen 9032
gen 9033
mp 2727 7903 9034
intro 9035
imp 1046 4567
all 9037
all 9038
imp 9039 4967
imp 9040 89
imp 9041 89
imp 939 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 770 7693
all 9053
all 9054
imp 9055 864
imp 9056 89
imp 9057 89
imp 939 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
* 282 142
spec 1661 9070 3152
spec 9069 127 9071
+ 282 142
s 9073
+ 9074 1
= 9075 3308
imp 9076 89
all 9077
imp 9078 89
+ 3313 9073
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 9087 89
imp 7281 9088
imp 9089 89
imp 9090 89
imp 939 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 1046 4522
all 9100
all 9101
= 4739 1070
imp 9103 89
all 9104
imp 9105 89
+ 1075 4737
= 17 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9114 89
imp 9102 9115
imp 9116 89
imp 9117 89
imp 939 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 1666 6225
all 9127
imp 9128 89
imp 3388 6183
all 9130
all 9131
= 752 3408
imp 9133 89
all 9134
imp 9135 89
+ 3413 127
= 17 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9136 9142
imp 9143 89
imp 9144 89
imp 9132 9145
imp 9146 89
imp 9147 89
imp 939 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
= 4805 42
= 59 2906
imp 9158 89
all 9159
imp 9160 89
imp 9161 6225
all 9162
imp 9163 89
= 17 208
imp 9163 9165
imp 9164 2098
imp 9167 89
imp 9166 9168
imp 3289 4567
all 9170
all 9171
= 1067 3308
imp 9173 89
all 9174
imp 9175 89
+ 3313 282
= 17 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9176 9182
imp 9183 89
imp 9184 89
imp 9172 9185
imp 9186 89
imp 9187 89
imp 939 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 1407 7693
all 9197
all 9198
imp 9199 4538
imp 9200 89
imp 9201 89
imp 939 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 3388 7693
all 9211
all 9212
imp 9213 9145
imp 9214 89
imp 9215 89
imp 939 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 1666 924
imp 2915 9225
all 9226
imp 9227 1801
imp 9227 89
imp 9229 1803
imp 9230 89
imp 9228 9231
imp 9232 89
imp 9224 9233
imp 9210 9234
= 184 1248
imp 9236 89
all 9237
imp 9238 89
* 7791 1333
= 59 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 948
all 9245
imp 9246 964
imp 9246 89
imp 9248 978
imp 9249 89
imp 9247 9250
imp 9251 89
imp 281 9252
imp 9239 9253
all 9254
all 9255
* 3233 5
s 9257
= 649 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 142
= 17 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
imp 9271 89
imp 9256 9272
imp 9273 89
imp 9274 89
imp 939 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
= 184 3389
imp 9284 89
all 9285
imp 9286 89
imp 9287 9253
all 9288
all 9289
s 3233
* 9291 5
s 9292
= 752 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 127
= 17 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 9290 9307
imp 9308 89
imp 9309 89
imp 939 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 2317 1325
all 9319
imp 9320 1801
imp 9320 89
imp 9322 1803
imp 9323 89
imp 9321 9324
imp 9325 89
imp 9318 9326
imp 9283 9327
all 9328
v n15
* 9330 7791
= 59 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 948
all 9336
imp 9337 964
imp 9337 89
imp 9339 978
imp 9340 89
imp 9338 9341
imp 9342 89
imp 281 9343
imp 1211 9344
all 9345
all 9346
imp 9347 1748
imp 9348 89
imp 9349 89
imp 939 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 1769 9344
all 9359
all 9360
imp 9361 1789
imp 9362 89
imp 9363 89
imp 939 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 2472 925
all 9373
imp 9374 1801
imp 9374 89
imp 9376 1803
imp 9377 89
imp 9375 9378
imp 9379 89
imp 9372 9380
imp 9358 9381
all 9382
all 9383
spec 1812 2928 3152
spec 9384 142 9385
spec 9329 1 9386
spec 9235 17 9387
mp 9050 9388 3152
mp 9196 9389 3152
mp 9167 3152 3152
intro 9391
intro 9392
mp 9169 9390 9393
intro 9394
dne 9395
= 1391 4220
imp 9397 89
all 9398
imp 9399 89
= 1169 2906
imp 9401 89
all 9402
imp 9403 89
imp 2915 1823
all 9405
imp 1324 1823
all 9407
imp 9406 9408
imp 9404 9409
= 1034 17
imp 9411 89
all 9412
imp 9413 89
imp 947 1823
all 9415
imp 1825 9416
imp 9414 9417
all 9418
spec 1831 282 3152
spec 9419 2928 9420
spec 9410 142 9421
* 282 599
= 9423 2928
spec 9398 599 3152
= 1 4220
* 1 606
= 1169 9427
spec 66 599 3152
spec 9428 282 9429
refl 2928
law 9431
subst 9426 2928 9423 9430 9432
mp 9424 9425 9433
intro 9434
mp 9400 9422 9435
mp 9163 9436 3152
mp 9128 3152 9437
intro 9438
mp 9164 9396 9439
subst 1868 17 1 9440 3510
refl 13
law 9442
subst 9157 1 17 9441 9443
imp 1407 6183
all 9445
all 9446
= 752 1412
imp 9448 89
all 9449
imp 9450 89
+ 1417 127
= 17 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9451 9457
imp 9458 89
imp 9459 89
imp 9447 9460
imp 9461 89
imp 9462 89
imp 939 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 1324 9225
all 9472
imp 9473 89
imp 9474 9156
imp 9471 9475
imp 770 1346
all 9477
all 9478
imp 9479 864
imp 9480 89
imp 9481 89
imp 939 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 880 1346
all 9491
all 9492
imp 9493 1610
imp 9494 89
imp 9495 89
imp 939 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 966 9504
imp 9490 9505
all 9506
spec 1625 282 3152
spec 9507 142 9508
spec 9476 13 9509
mp 9126 9510 3152
mp 9129 9511 3152
subst 9156 13 18 9444 9512
mp 9099 3152 9513
intro 9514
s 13
s 4805
= 9517 42
mp 9166 3152 3152
intro 9519
intro 9520
mp 9169 9390 9521
intro 9522
dne 9523
imp 6227 9129
imp 9525 89
imp 9163 9526
imp 9526 9163
imp 9528 89
imp 9527 9529
imp 9408 89
imp 9416 9531
imp 9532 89
imp 9406 9533
imp 9533 9406
imp 9535 89
imp 9534 9536
imp 9537 89
* 1047 127
= 59 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 1823
all 9544
imp 2499 1823
all 9546
imp 9547 2285
imp 9548 89
imp 9545 9549
imp 9549 9545
imp 9551 89
imp 9550 9552
imp 9553 89
all 9554
spec 2294 599 3152
spec 9555 282 9556
spec 9538 142 9557
mp 9528 3152 3152
intro 9559
intro 9560
mp 9530 9558 9561
intro 9562
dne 9563
mp 6227 3152 3152
mp 9128 9565 3152
intro 9566
mp 9526 9564 9567
mp 9163 9524 9568
subst 1868 17 208 9569 3510
= 9517 1
+ 208 5
+ 6 17
= 1 9573
= 9573 1
+ 319 5
spec 7359 5 8470
= 9573 42
refl 9572
law 9579
subst 9578 208 319 5463 9580
subst 9575 9576 7446 9577 9581
subst 9574 9572 7446 9582 9580
+ 13 51
+ 4805 51
= 9585 1
+ 1 3635
spec 6662 5 6664
+ 1 4379
+ 5 3580
= 9590 8
refl 9589
law 9592
subst 9591 4379 3635 4382 9593
+ 4805 1
= 9595 31
spec 22 5 6675
spec 9596 51 9597
subst 9586 9589 9587 9594 9598
subst 9586 9587 7446 9588 9599
= 1 9585
+ 13 0
s 9602
+ 4805 0
s 9604
= 9605 208
add0 13
law 9607
refl 9603
law 9609
subst 9606 9602 13 9608 9610
addS 13 0
law 9612
subst 9586 9603 9516 9611 9613
refl 9584
law 9615
subst 9601 9584 9516 9614 9616
subst 9571 9584 7446 9600 9617
subst 9571 7446 9572 9583 9618
subst 9518 208 17 9570 9619
= 1628 3408
imp 9621 89
all 9622
imp 9623 89
+ 3413 386
= 17 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9624 9630
imp 9631 89
imp 9632 89
imp 9132 9633
imp 9634 89
imp 9635 89
imp 939 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9473 9644
imp 9471 9645
imp 9493 1641
imp 9647 89
imp 9648 89
imp 939 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 950 9657
imp 9490 9658
all 9659
spec 1656 282 3152
spec 9660 142 9661
spec 9646 13 9662
mp 9126 9663 3152
mp 9128 9664 3152
subst 9156 9516 18 9620 9665
mp 9099 3152 9666
intro 9667
mp 9129 9515 9668
intro 9669
dne 9670
intro 9671
imp 6186 4967
imp 9673 89
imp 9674 89
imp 939 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
= 2364 1412
imp 9684 89
all 9685
imp 9686 89
+ 1417 2362
= 17 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
imp 9695 89
imp 9447 9696
imp 9697 89
imp 9698 89
imp 939 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9683 9707
imp 9210 9708
imp 1407 1346
all 9710
all 9711
imp 9712 9460
imp 9713 89
imp 9714 89
imp 939 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9239 1346
all 9724
all 9725
= 2364 9258
imp 9727 89
all 9728
imp 9729 89
+ 9263 2362
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 9726 9739
imp 9740 89
imp 9741 89
imp 939 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9723 9750
imp 9283 9751
all 9752
spec 9753 1 3152
spec 9709 5 9754
mp 9050 9755 3152
mp 6146 9756 3152
mp 9126 9672 9757
mp 9099 3152 9758
intro 9759
gen 9760
mp 9052 9072 9761
intro 9762
dne 9763
intro 9764
intro 9765
gen 9766
gen 9767
intro 9768
intro 9769
gen 9770
gen 9771
gen 9772
gen 9773
mp 2625 9036 9774
intro 9775
= 752 7602
imp 9777 89
all 9778
imp 9779 89
+ 7607 127
= 17 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
imp 9788 89
imp 7599 9789
imp 9790 89
imp 9791 89
imp 939 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 770 4567
all 9803
all 9804
imp 9805 864
imp 9806 89
imp 9807 89
imp 939 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
spec 1661 2082 3152
spec 9819 161 9820
s 2626
= 184 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 2508
all 9827
all 9828
s 7600
* 9830 5
s 9831
= 9075 9832
imp 9833 89
all 9834
imp 9835 89
* 1 9832
+ 9837 9073
= 17 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9836 9843
imp 9844 89
imp 9845 89
imp 9829 9846
imp 9847 89
imp 9848 89
imp 939 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9102 4967
imp 9858 89
imp 9859 89
imp 939 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 6526 89
all 9871
imp 9872 89
spec 1661 142 3152
spec 9873 127 9874
s 7523
= 184 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 4522
all 9881
all 9882
+ 599 282
s 9884
+ 9885 1
s 2393
* 9887 5
s 9888
= 9886 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 9884
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
imp 9902 89
imp 9883 9903
imp 9904 89
imp 9905 89
imp 939 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
= 184 7523
imp 9915 89
all 9916
imp 9917 89
imp 9918 4522
all 9919
all 9920
* 2393 5
s 9922
= 2364 9923
imp 9924 89
all 9925
imp 9926 89
* 1 9923
+ 9928 2362
= 17 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9927 9934
imp 9935 89
imp 9936 89
imp 9921 9937
imp 9938 89
imp 9939 89
imp 939 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
* 1328 1047
s 9949
= 184 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 6183
all 9955
all 9956
s 9822
* 9958 5
s 9959
= 752 9960
imp 9961 89
all 9962
imp 9963 89
* 1 9960
+ 9965 127
= 17 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9964 9971
imp 9972 89
imp 9973 89
imp 9957 9974
imp 9975 89
imp 9976 89
imp 939 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
= 18 3581
= 59 2635
imp 9987 89
all 9988
imp 9989 89
imp 9990 924
imp 9161 9991
all 9992
imp 9993 89
= 127 6
imp 9993 9995
imp 9994 2097
imp 9997 89
imp 9996 9998
imp 9880 4567
all 10000
all 10001
= 3250 9889
imp 10003 89
all 10004
imp 10005 89
+ 9894 599
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 10002 10015
imp 10016 89
imp 10017 89
imp 939 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 9918 4567
all 10027
all 10028
= 649 9923
imp 10030 89
all 10031
imp 10032 89
+ 9928 142
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10033 10039
imp 10040 89
imp 10041 89
imp 10029 10042
imp 10043 89
imp 10044 89
imp 939 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
= 184 9949
imp 10054 89
all 10055
imp 10056 89
imp 10057 7693
all 10058
all 10059
* 9822 5
s 10061
= 1067 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 282
= 17 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 89
imp 10060 10076
imp 10077 89
imp 10078 89
imp 939 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 9954 7693
all 10088
all 10089
imp 10090 9974
imp 10091 89
imp 10092 89
imp 939 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 59 2308
imp 10102 89
all 10103
imp 10104 89
imp 10105 924
imp 2915 10106
all 10107
imp 10108 3041
imp 10108 89
imp 10110 1888
imp 10111 89
imp 10109 10112
imp 10113 89
imp 10101 10114
imp 10087 10115
* 1333 1248
= 184 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 9253
all 10122
all 10123
* 9876 5
s 10125
= 649 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 142
= 17 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
imp 10139 89
imp 10124 10140
imp 10141 89
imp 10142 89
imp 939 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
s 10117
= 184 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 9253
all 10157
all 10158
s 9876
* 10160 5
s 10161
= 752 10162
imp 10163 89
all 10164
imp 10165 89
* 1 10162
+ 10167 127
= 17 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10166 10173
imp 10174 89
imp 10175 89
imp 10159 10176
imp 10177 89
imp 10178 89
imp 939 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
= 59 2626
imp 10188 89
all 10189
imp 10190 89
imp 10191 924
imp 2317 10192
all 10193
imp 10194 1801
imp 10194 89
imp 10196 1803
imp 10197 89
imp 10195 10198
imp 10199 89
imp 10187 10200
imp 10151 10201
all 10202
spec 9384 4710 9385
spec 10203 5 10204
spec 10116 127 10205
mp 10053 10206 3152
mp 10026 10207 3152
mp 9997 3152 3152
intro 10209
intro 10210
mp 9999 10208 10211
intro 10212
dne 10213
= 1169 2330
imp 10215 89
all 10216
imp 10217 89
= 599 51
= 51 599
spec 4108 599 4109
mp 4497 3152 3152
intro 10222
intro 10223
mp 4503 3152 10224
intro 10225
dne 10226
mp 4497 10221 10227
refl 599
law 10229
subst 4498 599 51 3152 10230
mp 10220 10228 10231
intro 10232
= 1169 606
imp 10234 89
all 10235
imp 10236 89
imp 1324 9991
= 1169 4220
imp 10239 89
all 10240
imp 10241 89
= 1034 2906
imp 10243 89
all 10244
imp 10245 89
imp 9406 9416
imp 10246 10247
= 1300 17
imp 10249 89
all 10250
imp 10251 89
imp 1825 9547
imp 10252 10253
all 10254
spec 1831 599 3152
spec 10255 2928 10256
spec 10248 4710 10257
= 2928 2928
spec 10240 282 3152
mp 10259 10260 9432
intro 10261
mp 10242 10258 10262
mp 9993 10263 3152
spec 10238 599 10264
spec 92 599 3152
mp 10237 10265 10266
mp 10218 10267 3152
mp 10219 10233 10268
intro 10269
= 4710 4710
spec 10216 142 3152
refl 4710
law 10273
mp 10271 10272 10274
intro 10275
mp 10218 10270 10276
intro 10277
mp 9994 10214 10278
subst 2884 127 5 10279 7314
= 18 25
imp 9128 9165
imp 9129 2098
imp 10283 89
imp 10282 10284
imp 7281 9185
imp 10286 89
imp 10287 89
imp 939 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 9447 4538
imp 10297 89
imp 10298 89
imp 939 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 9473 1801
imp 9474 1803
imp 10309 89
imp 10308 10310
imp 10311 89
imp 9156 10312
imp 10307 10313
imp 9726 9272
imp 10315 89
imp 10316 89
imp 939 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 9287 1346
all 10326
all 10327
imp 10328 9307
imp 10329 89
imp 10330 89
imp 939 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 1327 1801
imp 1327 89
imp 10341 1803
imp 10342 89
imp 10340 10343
imp 10344 89
imp 10339 10345
imp 10325 10346
all 10347
= 59 7791
imp 10349 89
all 10350
imp 10351 89
imp 10352 948
all 10353
imp 10354 964
imp 10354 89
imp 10356 978
imp 10357 89
imp 10355 10358
imp 10359 89
imp 281 10360
imp 1211 10361
all 10362
all 10363
imp 10364 1748
imp 10365 89
imp 10366 89
imp 939 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 1769 10361
all 10376
all 10377
imp 10378 1789
imp 10379 89
imp 10380 89
imp 939 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 2499 925
all 10390
imp 10391 1801
imp 10391 89
imp 10393 1803
imp 10394 89
imp 10392 10395
imp 10396 89
imp 10389 10397
imp 10375 10398
all 10399
all 10400
spec 1812 282 3152
spec 10401 142 10402
spec 10348 1 10403
spec 10314 17 10404
mp 9868 10405 3152
mp 10296 10406 3152
mp 10283 3152 3152
intro 10408
intro 10409
mp 10285 10407 10410
intro 10411
dne 10412
mp 9129 10413 3152
subst 1868 17 1 10414 3510
subst 10281 1 17 10415 7159
subst 9986 5 127 10280 10416
imp 1666 9991
all 10418
imp 10419 89
imp 10057 6183
all 10421
all 10422
= 752 10062
imp 10424 89
all 10425
imp 10426 89
+ 10067 127
= 17 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10427 10433
imp 10434 89
imp 10435 89
imp 10423 10436
imp 10437 89
imp 10438 89
imp 939 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 1324 10106
all 10448
imp 10449 89
imp 10450 9985
imp 10447 10451
spec 9507 4710 9508
spec 10452 8 10453
mp 9948 10454 3152
imp 1543 9225
all 10456
imp 371 9225
all 10458
imp 6561 10459
spec 1836 142 3152
spec 10460 282 10461
imp 9990 9225
all 10463
= 1016 2330
imp 10465 89
all 10466
imp 10467 89
= 1391 2635
imp 10469 89
all 10470
imp 10471 89
imp 10105 1823
all 10473
imp 10474 6561
imp 10472 10475
imp 1825 9408
imp 8941 10477
all 10478
spec 1831 142 3152
spec 10479 4710 10480
spec 10476 282 10481
= 5479 4710
spec 10466 599 3152
= 1 2330
spec 9428 142 9429
subst 10485 4710 5479 10486 10274
mp 10483 10484 10487
intro 10488
mp 10468 10482 10489
imp 371 1325
all 10491
imp 9408 10492
spec 1836 282 3152
spec 10493 4710 10494
mp 10419 10495 3152
mp 10464 10490 10496
mp 10457 10462 10497
mp 9128 3152 10498
intro 10499
mp 10420 10455 10500
subst 9985 8 2749 10417 10501
mp 9914 3152 10502
intro 10503
s 18
= 10505 3581
= 10505 25
mp 10282 3152 3152
intro 10508
intro 10509
mp 10285 10407 10510
intro 10511
dne 10512
mp 9128 10513 3152
subst 1868 17 208 10514 3510
= 10505 1
+ 5 208
+ 17 6
= 1 10518
= 10518 1
= 10518 25
refl 10517
law 10522
subst 10521 208 319 5463 10523
subst 10520 6660 7446 7491 10524
subst 10519 10517 7446 10525 10523
= 10505 208
refl 9
law 10528
subst 10527 8 13 7483 10529
subst 10516 9516 9584 9617 10530
subst 10516 9584 7446 9600 10531
subst 10516 7446 10517 10526 10532
subst 10507 208 17 10515 10533
subst 10506 5 127 10280 10534
= 1628 9960
imp 10536 89
all 10537
imp 10538 89
+ 9965 386
= 17 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10539 10545
imp 10546 89
imp 10547 89
imp 9957 10548
imp 10549 89
imp 10550 89
imp 939 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10449 10559
imp 10447 10560
spec 9660 4710 9661
spec 10561 8 10562
mp 9948 10563 3152
imp 371 10106
all 10565
imp 10474 10566
spec 1836 4710 3152
spec 10567 282 10568
imp 10457 89
imp 9473 10570
imp 10571 89
imp 10464 10572
imp 10572 10464
imp 10574 89
imp 10573 10575
imp 6561 89
imp 9416 10577
imp 10578 89
imp 10474 10579
imp 10579 10474
imp 10581 89
imp 10580 10582
imp 10583 89
spec 9555 142 9556
spec 10584 282 10585
mp 10574 3152 3152
intro 10587
intro 10588
mp 10576 10586 10589
intro 10590
dne 10591
= 1034 606
imp 10593 89
all 10594
imp 10595 89
mp 4613 3152 3152
intro 10597
intro 10598
mp 4615 3152 10599
intro 10600
dne 10601
spec 4612 1 10602
mp 1324 10603 3152
mp 2300 10604 3152
subst 1324 1 606 10605 3152
mp 10596 3152 10606
intro 10607
dne 10608
intro 10609
intro 10610
gen 10611
mp 9473 3152 10612
spec 10493 142 10494
mp 9128 10614 3152
mp 10457 10613 10615
intro 10616
mp 10572 10592 10617
mp 10464 10569 10618
mp 10419 10564 10619
subst 9985 9 2749 10535 10620
mp 9914 3152 10621
intro 10622
mp 9129 10504 10623
intro 10624
dne 10625
intro 10626
= 2802 10062
imp 10628 89
all 10629
imp 10630 89
+ 10067 2800
= 17 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 89
imp 10423 10640
imp 10641 89
imp 10642 89
imp 939 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 9471 10651
imp 10087 10652
= 752 9258
imp 10654 89
all 10655
imp 10656 89
+ 9263 127
= 17 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10657 10663
imp 10664 89
imp 10665 89
imp 9726 10666
imp 10667 89
imp 10668 89
imp 939 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10121 1346
all 10678
all 10679
= 2364 10126
imp 10681 89
all 10682
imp 10683 89
+ 10131 2362
= 17 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10684 10690
imp 10691 89
imp 10692 89
imp 10680 10693
imp 10694 89
imp 10695 89
imp 939 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10677 10704
imp 10151 10705
all 10706
spec 10707 5 3152
spec 10653 1 10708
mp 10053 10709 3152
mp 9868 10710 3152
mp 9948 10627 10711
mp 9914 3152 10712
intro 10713
gen 10714
mp 9870 9875 10715
intro 10716
dne 10717
mp 9857 3152 10718
intro 10719
gen 10720
mp 9802 9821 10721
intro 10722
dne 10723
intro 10724
intro 10725
gen 10726
gen 10727
intro 10728
intro 10729
intro 10730
gen 10731
gen 10732
gen 10733
mp 2465 9776 10734
intro 10735
= 341 436
imp 10737 89
all 10738
imp 10739 89
= 1988 2082
imp 10741 89
all 10742
imp 10743 89
= 59 9070
imp 10745 89
all 10746
imp 10747 89
imp 10748 1823
all 10749
imp 455 1823
all 10751
imp 10750 10752
imp 10744 10753
imp 1543 1823
all 10755
imp 1825 10756
imp 8278 10757
all 10758
spec 1831 17 3152
spec 10759 69 10760
spec 10754 1 10761
= 69 69
spec 10738 5 3152
refl 69
law 10765
mp 10763 10764 10766
intro 10767
mp 10740 10762 10768
mp 2284 10769 3152
mp 1827 3152 10770
= 70 436
imp 10772 89
all 10773
imp 10774 89
= 341 2082
imp 10776 89
all 10777
imp 10778 89
imp 10750 1827
imp 10779 10780
imp 6876 89
imp 1825 10752
imp 10782 10783
all 10784
spec 1831 5 3152
spec 10785 69 10786
spec 10781 1 10787
= 4332 69
spec 10773 17 3152
= 1 436
spec 8091 5 8092
subst 10791 69 4332 10792 10766
mp 10789 10790 10793
intro 10794
mp 10775 10788 10795
mp 2284 10796 3152
mp 1825 10771 10797
intro 10798
intro 10799
mp 2288 3152 10800
imp 2282 503
imp 503 2282
imp 10803 89
imp 10802 10804
imp 371 3283
all 10806
imp 371 6225
all 10808
imp 10748 584
imp 584 10748
imp 10811 89
imp 10810 10812
imp 10813 89
imp 10809 10814
* 599 17
= 59 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 371
imp 371 10820
imp 10822 89
imp 10821 10823
imp 10824 89
imp 10459 10825
all 10826
spec 2277 127 3152
spec 10827 17 10828
spec 10815 1 10829
imp 503 3283
all 10831
= 70 127
imp 10833 89
all 10834
imp 10835 89
imp 1827 1825
imp 10836 10837
spec 1831 1 3152
spec 1830 5 10839
spec 10838 127 10840
mp 371 10841 3152
imp 10756 10809
spec 1836 127 3152
spec 10843 5 10844
mp 2467 10845 3152
mp 10832 10842 10846
mp 10807 10830 10847
mp 10802 3152 3152
intro 10849
intro 10850
mp 10805 10848 10851
intro 10852
dne 10853
mp 2282 10854 3152
mp 503 6850 10855
mp 371 10856 3152
intro 10857
intro 10858
gen 10859
intro 10860
mp 1825 3152 3152
intro 10862
intro 10863
mp 2286 3152 10864
intro 10865
dne 10866
mp 1825 10861 10867
intro 10868
mp 1827 3152 3152
intro 10870
intro 10871
mp 2286 3152 10872
intro 10873
dne 10874
mp 1827 10869 10875
intro 10876
mp 2287 10877 3152
intro 10878
mp 2289 10801 10879
intro 10880
gen 10881
gen 10882
gen 10883
mp 2295 10736 10884
intro 10885
imp 2223 371
imp 371 2223
imp 10888 89
imp 10887 10889
= 59 2846
imp 10891 89
all 10892
imp 10893 89
imp 10894 503
imp 503 10894
imp 10896 89
imp 10895 10897
imp 10898 89
imp 10807 10899
= 59 161
imp 10901 89
all 10902
imp 10903 89
imp 10904 584
imp 584 10904
imp 10906 89
imp 10905 10907
imp 10908 89
imp 1834 10909
all 10910
spec 2266 5 3152
spec 10911 17 10912
spec 10900 1 10913
mp 2269 10914 3152
mp 10887 3152 3152
intro 10916
intro 10917
mp 10890 10915 10918
intro 10919
dne 10920
subst 1535 69 4332 10792 3152
mp 2223 10921 10922
intro 10923
mp 2270 3152 10924
= 70 163
imp 10926 89
all 10927
imp 10928 89
imp 10836 10929
spec 352 1 3152
spec 351 5 10931
spec 10930 17 10932
mp 371 10933 3152
subst 1535 4332 69 10793 10934
intro 10935
mp 2271 10925 10936
intro 10937
intro 10938
gen 10939
gen 10940
gen 10941
mp 2278 10886 10942
intro 10943
= 59 163
imp 10945 89
all 10946
imp 10947 89
imp 503 2242
imp 371 10949
all 10950
imp 10951 89
imp 2238 10952
imp 10953 89
imp 10954 89
imp 97 10955
imp 10956 89
= 55 127
imp 10958 89
all 10959
imp 10960 89
imp 584 2242
imp 503 10962
all 10963
imp 10964 89
imp 10961 10965
imp 10966 89
imp 10967 89
imp 2238 10968
imp 10969 89
* 142 51
= 59 10971
imp 10972 89
all 10973
imp 10974 89
imp 2282 10975
imp 10904 10976
imp 10970 10977
= 55 142
imp 10979 89
all 10980
imp 10981 89
imp 455 2242
imp 584 10983
all 10984
imp 10985 89
imp 10982 10986
imp 10987 89
imp 10988 89
imp 10961 10989
imp 10990 89
= 59 3613
imp 10992 89
all 10993
imp 10994 89
imp 2218 10995
imp 2223 10996
imp 10991 10997
all 10998
imp 1543 584
imp 455 11000
all 11001
imp 11002 89
imp 2195 11003
imp 11004 89
imp 11005 89
imp 2199 11006
imp 11007 89
imp 2213 2223
imp 2218 11009
imp 11008 11010
all 11011
all 11012
spec 2230 1 3152
spec 2229 5 11014
spec 11013 51 11015
spec 10999 17 11016
spec 10978 1 11017
spec 2253 1 3152
spec 2252 5 11019
mp 1834 11020 3152
mp 10957 11018 11021
= 5417 70
spec 10946 17 3152
= 1 163
refl 70
law 11026
subst 11025 70 5417 8093 11027
mp 11023 11024 11028
intro 11029
mp 10948 11022 11030
mp 2258 11031 3152
subst 1535 3613 17 3621 11032
intro 11033
mp 2259 3152 11034
= 70 1986
imp 11036 89
all 11037
imp 11038 89
imp 6832 11039
spec 351 17 10931
spec 11040 5 11041
mp 503 11042 3152
intro 11043
mp 2260 11035 11044
intro 11045
intro 11046
gen 11047
gen 11048
gen 11049
mp 2267 10944 11050
intro 11051
spec 97 5 3152
mp 2238 3152 11053
mp 97 3152 4132
spec 2233 1 3152
spec 2232 51 11056
mp 371 6851 3152
mp 924 11057 11058
intro 11059
intro 11060
gen 11061
mp 2245 11055 11062
intro 11063
mp 2248 11054 11064
intro 11065
intro 11066
gen 11067
gen 11068
mp 2254 11052 11069
intro 11070
spec 92 5 3152
subst 1817 5 1 3152 11072
intro 11073
gen 11074
gen 11075
mp 2234 11071 11076
intro 11077
= 59 5172
imp 11079 89
all 11080
imp 11081 89
= 59 884
imp 11083 89
all 11084
imp 11085 89
* 142 606
= 59 11087
imp 11088 89
all 11089
imp 11090 89
= 59 5479
imp 11092 89
all 11093
imp 11094 89
imp 11095 371
imp 11091 11096
all 11097
imp 11098 89
imp 11086 11099
imp 11100 89
imp 11101 89
imp 11082 11102
imp 11103 89
imp 11104 89
all 11105
= 59 5164
imp 11107 89
all 11108
imp 11109 89
imp 11110 1907
all 11111
imp 11112 89
imp 371 11113
imp 11114 89
imp 11115 89
imp 11091 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
* 5 142
spec 2175 11122 3152
spec 11121 5420 11123
= 70 2846
imp 11125 89
all 11126
imp 11127 89
= 341 884
imp 11129 89
all 11130
imp 11131 89
= 341 5172
imp 11133 89
all 11134
imp 11135 89
mp 11101 3152 3152
intro 11137
intro 11138
mp 11103 3152 11139
intro 11140
dne 11141
mp 11098 3152 3152
intro 11143
intro 11144
mp 11100 11142 11145
intro 11146
dne 11147
spec 11097 17 11148
= 2209 2209
spec 11134 282 3152
refl 2209
law 11152
mp 11150 11151 11153
intro 11154
mp 11136 11149 11155
= 2214 2214
spec 11130 142 3152
refl 2214
law 11159
mp 11157 11158 11160
intro 11161
mp 11132 11156 11162
= 341 4270
imp 11164 89
all 11165
imp 11166 89
= 70 4270
imp 11168 89
all 11169
imp 11170 89
= 1988 5
imp 11172 89
all 11173
imp 11174 89
imp 1817 11175
imp 2013 11176
imp 1535 5077
imp 8278 11178
all 11179
spec 1821 17 3152
spec 11180 5 11181
spec 11177 2846 11182
= 341 5479
imp 11184 89
all 11185
imp 11186 89
= 341 11087
imp 11188 89
all 11189
imp 11190 89
= 59 2838
imp 11192 89
all 11193
imp 11194 89
imp 11195 503
imp 11110 11196
= 70 5479
imp 11198 89
all 11199
imp 11200 89
all 11197
imp 11202 89
imp 11201 11203
= 70 11087
imp 11205 89
all 11206
imp 11207 89
imp 11204 89
imp 11209 89
imp 11208 11210
mp 11209 3152 3152
intro 11212
intro 11213
mp 11211 3152 11214
intro 11215
dne 11216
mp 11202 3152 3152
intro 11218
intro 11219
mp 11204 11217 11220
intro 11221
dne 11222
spec 11197 17 11223
mp 11191 11224 3152
mp 11187 11225 3152
mp 345 11183 11226
= 59 9423
imp 11228 89
all 11229
imp 11230 89
* 6887 1
= 11232 1014
imp 11233 89
all 11234
imp 11235 89
imp 1535 11236
* 10816 1
= 11238 4599
imp 11239 89
all 11240
imp 11241 89
imp 1535 11242
all 11243
spec 2184 127 3152
spec 11244 1 11245
spec 11237 142 11246
imp 1666 1543
imp 1324 11248
= 1016 599
imp 11250 89
all 11251
imp 11252 89
all 11249
imp 11254 89
imp 11253 11255
= 1016 606
imp 11257 89
all 11258
imp 11259 89
imp 11256 89
imp 11261 89
imp 11260 11262
mp 11261 3152 3152
intro 11264
intro 11265
mp 11263 3152 11266
intro 11267
dne 11268
mp 11254 3152 3152
intro 11270
intro 11271
mp 11256 11269 11272
intro 11273
dne 11274
spec 11249 1 11275
* 1986 1
= 11277 11087
imp 11278 89
all 11279
imp 11280 89
imp 2135 89
= 142 0
imp 11283 89
imp 11236 1535
imp 11284 11285
imp 1380 89
imp 11242 1535
imp 11287 11288
all 11289
spec 2190 127 3152
spec 11290 1 11291
spec 11286 599 11292
mp 11282 11293 3152
= 1 1986
refl 341
law 11296
subst 11295 341 5 3152 11297
mp 11208 3152 3152
intro 11299
intro 11300
mp 11211 3152 11301
intro 11302
dne 11303
subst 11110 5 341 11298 11304
mp 11281 11294 11305
mp 1666 11276 11306
= 11277 5479
imp 11308 89
all 11309
imp 11310 89
spec 11286 282 11292
mp 11282 11312 3152
mp 11201 3152 3152
intro 11314
intro 11315
mp 11204 11217 11316
intro 11317
dne 11318
subst 11195 5 341 11298 11319
mp 11311 11313 11320
mp 1543 11307 11321
mp 455 11247 11322
subst 11231 341 5 3152 11323
mp 11171 11227 11324
mp 11167 3152 11325
intro 11326
gen 11327
mp 1816 11163 11328
intro 11329
dne 11330
mp 11128 3152 11331
intro 11332
gen 11333
mp 11106 11124 11334
intro 11335
dne 11336
mp 2223 3152 11337
intro 11338
= 1 2219
= 4344 0
spec 49 17 3152
subst 11341 0 5 4159 11342
refl 4332
law 11344
subst 11340 4332 0 11343 11345
spec 102 1 3152
subst 1535 0 4332 11346 11347
mp 2223 3152 11348
intro 11349
mp 4138 11339 11350
intro 11351
dne 11352
intro 11353
intro 11354
intro 11355
gen 11356
gen 11357
gen 11358
gen 11359
gen 11360
mp 2231 11078 11361
intro 11362
spec 343 1 3152
= 142 208
imp 11365 89
all 11366
spec 213 127 3152
mp 11282 11368 3152
= 163 17
* 163 208
= 11371 235
* 161 208
* 127 208
= 11373 11374
= 161 127
imp 11375 11376
* 4488 208
= 11378 236
= 4488 5
imp 11379 11380
all 11381
spec 244 163 3152
spec 11382 17 11383
spec 11377 1 11384
* 161 1
= 11386 341
* 161 282
= 11388 1
* 2082 5
* 9070 17
= 11391 1
* 1 282
= 1016 11393
spec 66 142 3152
spec 11394 17 11395
subst 11392 161 2214 11396 3152
* 5 2846
= 1 11391
* 2846 5
* 4270 17
= 11401 1
* 127 11122
* 142 2209
= 11404 1
* 5420 142
* 2214 1
* 17 1988
= 11407 11408
* 163 1
* 127 59
= 11410 11411
all 11412
spec 86 5 3152
spec 11413 127 11414
spec 11409 142 11415
* 163 142
= 11388 11393
refl 11417
law 11419
subst 11418 163 5420 8505 11420
= 1 11388
* 142 70
= 11386 11423
* 1014 1
* 282 59
= 11425 11426
all 11427
spec 86 127 3152
spec 11428 5 11429
spec 11424 142 11430
subst 11422 11417 11403 11431 11420
subst 11405 11417 11406 11421 11432
subst 11405 11406 11398 11416 11433
* 127 1986
* 142 6887
= 11436 1988
spec 11394 5 11395
refl 11435
law 11439
subst 11437 1986 11122 11438 11440
* 4270 1
* 142 1016
= 11442 11443
spec 11428 142 11429
spec 11444 5 11445
subst 11402 11435 11403 11441 11446
subst 11402 11403 11398 11434 11447
= 11391 5417
spec 11394 127 11395
refl 11390
law 11451
subst 11449 2082 2846 11450 11452
subst 11392 11400 11398 11448 11453
subst 11399 11390 11398 11454 11452
subst 11389 11406 11398 11416 11421
subst 11389 11398 11390 11455 11456
subst 11389 11390 2214 11397 11457
subst 11387 142 208 3152 11458
mp 11372 11385 11459
mp 11370 3152 11460
intro 11461
gen 11462
mp 11367 11369 11463
intro 11464
dne 11465
mp 1532 11364 11466
intro 11467
mp 345 3152 11468
intro 11469
gen 11470
mp 2180 3152 11471
intro 11472
dne 11473
intro 11474
intro 11475
gen 11476
gen 11477
gen 11478
mp 2191 11363 11479
intro 11480
* 2082 1
= 11482 161
imp 11483 89
all 11484
imp 11485 89
spec 11484 1 3152
= 11390 1
* 127 70
* 142 163
= 11490 1988
refl 11489
law 11492
subst 11491 70 5 3152 11493
* 1 2219
= 1 11490
= 11490 1
* 127 5417
* 142 5420
= 11499 1
* 1 436
* 5 2082
= 11502 59
spec 8503 17 8504
refl 11501
law 11505
subst 11503 436 2219 11504 11506
* 4344 17
* 11122 1
* 5 1988
= 11509 11510
spec 86 1 3152
spec 85 127 11512
spec 11511 17 11513
* 341 17
* 1986 127
= 11516 4344
spec 8503 1 8504
refl 11515
law 11519
subst 11517 341 4344 11518 11520
= 1 11516
* 142 59
= 11277 11523
spec 11428 1 11429
spec 11524 17 11525
subst 11522 11515 11498 11526 11520
subst 11500 11515 11508 11521 11527
subst 11500 11508 11501 11514 11528
subst 11500 11501 11495 11507 11529
subst 11491 70 5417 8093 11493
subst 11497 11498 11495 11530 11531
subst 11496 11489 11495 11532 11493
* 2219 1
= 11400 1
* 17 4344
= 11403 1
* 5417 127
* 5420 1
* 5 341
= 11539 11540
spec 85 17 11512
spec 11541 127 11542
* 70 127
= 11417 8502
refl 11544
law 11546
subst 11545 70 5417 8093 11547
= 1 11417
all 11524
spec 86 17 3152
spec 11550 1 11551
spec 11412 127 11552
subst 11549 11544 11536 11553 11547
subst 11537 11544 11538 11548 11554
subst 11537 11538 11495 11543 11555
* 17 341
= 11435 341
refl 11557
law 11559
subst 11558 341 4344 11518 11560
* 2846 1
* 127 1988
= 11562 11563
spec 11550 127 11551
spec 11564 1 11565
subst 11535 11557 11536 11561 11566
subst 11535 11536 11495 11556 11567
= 11390 64
refl 2177
law 11570
subst 11569 436 2219 11504 11571
subst 11488 11534 11495 11568 11572
subst 11488 11495 11489 11533 11573
subst 11488 11489 163 11494 11574
mp 2178 11487 11575
intro 11576
mp 11486 3152 11577
intro 11578
gen 11579
mp 1534 3152 11580
intro 11581
dne 11582
intro 11583
gen 11584
gen 11585
gen 11586
mp 2185 11481 11587
intro 11588
= 25 17
imp 11590 89
all 11591
imp 11592 89
= 128 127
imp 11594 89
all 11595
imp 11596 89
imp 455 1907
all 11598
imp 11599 89
imp 371 11600
imp 11601 89
imp 11602 89
imp 584 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11597 11608
= 25 142
imp 11610 89
all 11611
imp 11612 89
imp 11613 2170
all 11614
spec 2173 5 3152
spec 11615 5 11616
spec 11609 1 11617
spec 107 5 3152
mp 11593 11618 11619
gen 11620
gen 11621
mp 2176 11589 11622
intro 11623
= 25 386
imp 11625 89
all 11626
imp 11627 89
imp 11628 2170
all 11629
all 11630
imp 2173 11631
all 11632
= 25 0
imp 11634 89
all 11635
imp 11636 89
imp 11637 2170
all 11638
all 11639
ind 2173
imp 503 1843
all 11642
imp 11643 89
imp 92 11644
imp 11645 89
imp 11646 89
imp 371 11647
imp 11648 89
spec 2168 1 3152
= 70 17
imp 11651 89
all 11652
imp 11653 89
imp 503 503
imp 371 11655
all 11656
imp 11657 89
imp 11654 11658
imp 11659 89
imp 11660 89
imp 1535 11661
imp 11662 89
spec 1841 5 3152
mp 11637 11664 3152
subst 1888 5 0 11665 4158
spec 1851 1 3152
subst 11663 0 5 11666 11667
mp 11649 11650 11668
intro 11669
intro 11670
gen 11671
gen 11672
mp 11640 11641 11673
imp 1867 1803
= 1870 17
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 510 11680
imp 11681 89
imp 580 11682
imp 11683 89
imp 11675 11684
imp 11685 89
imp 11686 89
all 11687
spec 1905 1 3152
spec 1904 5 11689
imp 2161 89
all 11691
imp 11692 89
imp 2039 89
all 11694
= 25 282
imp 11696 89
all 11697
imp 11698 89
imp 11699 2170
= 25 599
imp 11701 89
all 11702
imp 11703 89
imp 11704 2170
all 11705
spec 11706 1 3152
spec 11700 17 11707
= 7 648
imp 11709 89
all 11710
imp 11711 89
spec 355 1 3152
spec 354 127 11713
= 128 648
imp 11715 89
all 11716
imp 11717 89
imp 722 201
imp 2141 11719
spec 9012 17 9013
spec 11720 386 11721
mp 11683 3152 3152
intro 11723
intro 11724
mp 11685 3152 11725
intro 11726
dne 11727
imp 3502 89
= 2 127
imp 11730 89
all 11731
imp 11732 89
imp 3504 332
imp 112 11734
spec 225 0 3152
spec 11735 17 11736
spec 112 17 3152
mp 11733 11737 11738
refl 0
law 11740
subst 206 0 17 3152 11741
mp 1867 3152 11742
intro 11743
mp 11729 11739 11744
mp 580 11728 11745
mp 510 3152 3152
intro 11747
intro 11748
mp 11681 11746 11749
intro 11750
dne 11751
mp 510 11722 11752
mp 11718 11753 3152
mp 11712 11714 11754
mp 451 11708 11755
imp 1543 2023
all 11757
imp 11758 89
imp 584 11759
imp 11760 89
imp 11761 89
imp 455 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
spec 11765 1 3152
= 17 127
imp 11283 11769
= 319 282
imp 11771 89
all 11772
imp 11773 89
+ 1016 127
= 11775 142
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 2081 11780
imp 11781 89
imp 11774 11782
imp 11783 89
imp 11770 11784
imp 11785 89
imp 1543 371
imp 584 11787
all 11788
imp 11789 89
imp 455 11790
imp 11791 89
imp 11792 89
imp 503 11793
imp 11794 89
imp 11795 11764
imp 11786 11796
= 5 142
imp 1380 11798
+ 1391 17
= 11800 282
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
imp 770 11805
imp 11806 89
imp 1386 11807
imp 11808 89
imp 11799 11809
imp 11810 89
imp 1666 371
imp 503 11812
all 11813
imp 11814 89
imp 1543 11815
imp 11816 89
imp 11817 89
imp 371 11818
imp 11819 89
imp 1666 11787
all 11821
imp 11822 89
imp 455 11823
imp 11824 89
imp 11825 89
imp 1543 11826
imp 11827 89
imp 11820 11828
imp 11811 11829
all 11830
= 599 0
imp 11832 2136
= 319 606
imp 11834 89
all 11835
imp 11836 89
+ 1169 17
= 11838 127
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 1211 11843
imp 11844 89
imp 11837 11845
imp 11846 89
imp 11833 11847
imp 11848 89
imp 1324 371
imp 503 11850
all 11851
imp 11852 89
imp 1666 11853
imp 11854 89
imp 11855 89
imp 371 11856
imp 11857 89
imp 1324 1916
all 11859
imp 11860 89
imp 503 11861
imp 11862 89
imp 11863 89
imp 1666 11864
imp 11865 89
imp 11858 11866
imp 11849 11867
all 11868
all 11869
spec 2166 127 3152
spec 11870 17 11871
spec 11831 5 11872
spec 11797 1 11873
mp 2153 11874 3152
mp 2039 11875 3152
mp 2161 11768 11876
intro 11877
mp 11767 3152 11878
intro 11879
gen 11880
mp 11695 11756 11881
intro 11882
dne 11883
mp 11693 3152 11884
intro 11885
gen 11886
mp 11688 11690 11887
intro 11888
dne 11889
mp 2170 3152 11890
intro 11891
subst 11663 0 5 4159 11667
mp 11649 11650 11893
intro 11894
mp 2170 3152 11895
intro 11896
mp 4138 11892 11897
intro 11898
dne 11899
intro 11900
gen 11901
gen 11902
intro 11903
gen 11904
mp 11633 11674 11905
mp 2174 11624 11906
intro 11907
imp 455 11787
all 11909
imp 11910 89
imp 455 11911
imp 11912 89
imp 11913 89
imp 584 11914
imp 11915 89
imp 11916 11764
imp 1543 1907
all 11918
imp 11919 89
imp 371 11920
imp 11921 89
imp 11922 89
imp 455 11923
imp 11924 89
imp 503 11787
all 11926
imp 11927 89
imp 455 11928
imp 11929 89
imp 11930 89
imp 371 11931
imp 11932 89
imp 11925 11933
all 11934
spec 1927 17 3152
spec 11935 127 11936
spec 11917 1 11937
+ 142 1016
= 1964 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
+ 142 4599
+ 282 1391
= 11947 11948
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11795 11916
imp 11955 11956
+ 282 1167
+ 127 1169
= 11958 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 455 11812
all 11967
imp 11968 89
imp 1543 11969
imp 11970 89
imp 11971 89
imp 584 11972
imp 11973 89
imp 11974 11820
imp 11966 11975
all 11976
= 1033 1148
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 584 11850
all 11985
imp 11986 89
imp 1666 11987
imp 11988 89
imp 11989 89
imp 503 11990
imp 11991 89
imp 11992 11858
imp 11984 11993
all 11994
all 11995
spec 2044 127 3152
spec 11996 5 11997
spec 11977 17 11998
spec 11957 1 11999
imp 11283 1868
+ 1016 5
= 12002 142
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 2091 12007
imp 12008 89
imp 11774 12009
imp 12010 89
imp 12001 12011
imp 12012 89
+ 17 4599
= 12014 11948
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12013 12021
imp 1887 2884
= 1890 282
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 466 12028
imp 12029 89
imp 328 12030
imp 12031 89
imp 12023 12032
imp 12033 89
+ 599 341
= 1943 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12034 12042
all 12043
spec 2133 17 3152
spec 12044 127 12045
spec 12022 5 12046
mp 2153 12047 3152
mp 11946 12000 12048
mp 2039 12049 3152
mp 2031 11938 12050
intro 12051
intro 12052
gen 12053
gen 12054
gen 12055
gen 12056
mp 2167 11908 12057
intro 12058
imp 1867 206
+ 163 1
= 12061 142
imp 12062 89
imp 2050 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 580 12068
imp 12069 89
imp 12060 12070
imp 12071 89
imp 12072 89
all 12073
= 1853 282
imp 12075 89
imp 510 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 328 12081
imp 12082 89
imp 2068 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
spec 2076 17 3152
spec 12088 5 12089
+ 282 1988
= 1987 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
spec 12096 1 3152
+ 5 70
+ 127 7114
= 12100 12101
spec 2125 0 3152
= 1943 1
+ 163 17
= 12105 1
* 127 0
+ 142 12107
= 1 12108
= 12108 1
add0 127
law 12111
= 12108 143
mul0 17
law 12114
refl 12101
law 12116
subst 12113 7114 0 12115 12117
subst 12110 3590 127 12112 12118
subst 12109 12101 127 12119 12117
= 5 127
imp 1867 12121
+ 341 17
= 12123 142
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 827 12128
imp 12129 89
imp 580 12130
imp 12131 89
imp 12122 12132
imp 12133 89
imp 2135 1887
= 162 282
imp 12136 89
imp 2091 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 447 12142
imp 12143 89
imp 12135 12144
imp 12145 89
imp 2135 2884
+ 1988 5
= 12148 282
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 2050 12153
imp 12154 89
imp 447 12155
imp 12156 89
imp 12147 12157
imp 12158 89
imp 12159 12062
imp 12146 12160
imp 11283 1887
+ 6887 1
= 12163 599
imp 12164 89
imp 7673 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 11774 12170
imp 12171 89
imp 12162 12172
imp 12173 89
imp 11283 4347
= 12002 599
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 2091 12180
imp 12181 89
imp 11774 12182
imp 12183 89
imp 12175 12184
imp 12185 89
imp 12186 2093
imp 12174 12187
all 12188
= 2051 606
imp 12190 89
imp 2050 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 580 12196
imp 12197 89
imp 2046 12198
imp 12199 89
imp 1867 4449
= 1870 606
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 510 12206
imp 12207 89
imp 580 12208
imp 12209 89
imp 12201 12210
imp 12211 89
= 1853 599
imp 12212 12213
imp 12200 12214
all 12215
all 12216
spec 2121 127 3152
spec 12217 17 12218
spec 12189 1 12219
spec 12161 5 12220
mp 12072 12221 3152
mp 12134 12222 3152
subst 12106 127 12101 12120 12223
+ 5417 5
= 1 12105
= 12105 42
refl 1890
law 12228
subst 12227 70 5417 8093 12229
subst 12226 1890 12225 12230 12229
+ 5 5417
spec 4380 5417 4381
= 1943 25
refl 12100
law 12235
subst 12234 70 5417 8093 12236
subst 12104 12232 12225 12233 12237
subst 12104 12225 1890 12231 12238
subst 12104 1890 12101 12224 12239
mp 12102 12103 12240
intro 12241
mp 2127 12099 12242
intro 12243
mp 12098 3152 12244
intro 12245
gen 12246
mp 12074 12090 12247
intro 12248
dne 12249
intro 12250
gen 12251
gen 12252
gen 12253
mp 2134 12059 12254
intro 12255
imp 2135 1867
+ 2082 1
= 12258 282
imp 12259 89
imp 2091 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 447 12265
imp 12266 89
imp 12257 12267
imp 12268 89
imp 12159 2055
imp 12269 12270
imp 447 12271
imp 12186 2096
imp 12174 12273
imp 11774 12274
all 12275
imp 12213 89
imp 510 12277
imp 12278 89
imp 12212 12279
imp 12200 12280
imp 580 12281
all 12282
all 12283
spec 2115 127 3152
spec 12284 17 12285
spec 12276 5 12286
spec 12272 1 12287
mp 580 12288 11745
mp 2062 12289 3152
mp 1881 12290 3152
mp 1854 3152 3152
intro 12292
intro 12293
mp 1856 12291 12294
intro 12295
dne 12296
mp 1854 3152 12297
intro 12298
= 532 1
mp 1869 3152 3152
intro 12301
intro 12302
mp 1880 3152 12303
intro 12304
dne 12305
mp 1867 12306 3152
= 532 13
= 436 1
= 436 5417
subst 12310 17 0 3152 10766
subst 12309 4197 0 5364 12311
refl 1853
law 12313
subst 12308 69 0 12312 12314
subst 12300 2 1 7156 12315
subst 12300 1 127 12307 12316
mp 1854 3152 12317
intro 12318
mp 2186 12299 12319
intro 12320
dne 12321
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
gen 12327
mp 2122 12256 12328
intro 12329
mp 2059 3152 3152
intro 12331
intro 12332
mp 2061 3152 12333
intro 12334
dne 12335
mp 580 12336 3152
= 532 142
imp 12338 89
imp 2141 12339
imp 12340 89
= 2142 282
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 2141 12346
imp 12347 89
imp 2081 12343
imp 12349 89
+ 9070 1
= 12351 599
imp 12352 89
imp 7673 12353
imp 12354 89
= 127 1
imp 2136 89
imp 12356 12357
+ 2082 5
= 12359 282
imp 12360 89
imp 598 12361
imp 12362 89
= 752 599
imp 12364 89
all 12365
imp 12366 89
+ 9070 17
= 12368 599
imp 12369 89
imp 12367 12370
imp 12371 89
+ 1014 1
= 12373 599
imp 12374 89
imp 7673 12375
imp 12376 89
= 142 5
imp 12378 2099
imp 12379 89
imp 12377 12380
imp 12372 12381
= 649 606
imp 12383 89
all 12384
imp 12385 89
+ 2928 127
= 12387 606
imp 12388 89
imp 12386 12389
imp 12390 89
+ 4599 1
= 12392 606
imp 12393 89
imp 7785 12394
imp 12395 89
= 282 5
imp 12356 89
imp 12397 12398
imp 12399 89
imp 12396 12400
imp 12391 12401
all 12402
= 752 777
imp 12404 89
all 12405
imp 12406 89
+ 4220 17
= 12408 777
imp 12409 89
imp 12407 12410
imp 12411 89
= 7 777
imp 12413 89
all 12414
imp 12415 89
+ 1167 1
= 12417 777
imp 12418 89
imp 12416 12419
imp 12420 89
= 599 5
imp 12422 2099
imp 12423 89
imp 12421 12424
imp 12412 12425
all 12426
all 12427
= 752 810
imp 12429 89
all 12430
imp 12431 89
* 777 127
+ 12433 17
= 12434 810
imp 12435 89
imp 12432 12436
imp 12437 89
= 7 810
imp 12439 89
all 12440
imp 12441 89
+ 1032 1
= 12443 810
imp 12444 89
imp 12442 12445
imp 12446 89
imp 12447 2101
imp 12438 12448
all 12449
all 12450
all 12451
= 2083 1047
imp 12453 89
imp 2081 12454
imp 12455 89
= 2092 1047
imp 12457 89
imp 2091 12458
imp 12459 89
imp 12460 2101
imp 12456 12461
all 12462
all 12463
all 12464
all 12465
spec 2108 282 3152
spec 12466 142 12467
spec 12452 127 12468
spec 12428 5 12469
spec 12403 1 12470
spec 12382 17 12471
mp 12363 12472 3152
mp 12350 12473 3152
mp 2136 3152 3152
intro 12475
intro 12476
mp 12358 12474 12477
intro 12478
dne 12479
subst 12355 5 17 12480 3152
intro 12481
mp 2081 3152 3152
mp 12342 12483 3152
intro 12484
mp 12350 12482 12485
mp 2087 3152 12486
intro 12487
gen 12488
mp 12344 3152 12489
intro 12490
dne 12491
intro 12492
mp 12345 3152 3152
intro 12494
intro 12495
mp 12347 3152 12496
intro 12497
dne 12498
mp 12345 12493 12499
intro 12500
mp 2141 3152 3152
intro 12502
intro 12503
mp 12347 3152 12504
intro 12505
dne 12506
mp 2141 12501 12507
intro 12508
imp 2135 11798
imp 447 12348
imp 12511 89
imp 12510 12512
mp 12511 3152 3152
intro 12514
intro 12515
mp 12513 3152 12516
intro 12517
dne 12518
mp 447 12519 3152
mp 12348 12509 12520
intro 12521
mp 2052 3152 3152
intro 12523
intro 12524
mp 2054 3152 12525
intro 12526
dne 12527
mp 2052 12522 12528
intro 12529
mp 2050 3152 3152
intro 12531
intro 12532
mp 2054 3152 12533
intro 12534
dne 12535
mp 2050 12530 12536
intro 12537
mp 2055 12538 3152
mp 12341 3152 12539
intro 12540
gen 12541
mp 2057 12337 12542
intro 12543
dne 12544
intro 12545
intro 12546
intro 12547
gen 12548
gen 12549
gen 12550
gen 12551
mp 2116 12330 12552
intro 12553
= 282 208
imp 12555 89
all 12556
spec 425 142 3152
= 319 386
imp 12559 89
all 12560
imp 12561 89
= 319 648
imp 12563 89
all 12564
imp 12565 89
imp 3479 332
imp 12566 12567
spec 7180 183 7181
spec 12568 142 12569
imp 112 323
spec 190 0 3152
spec 12571 17 12572
mp 11733 12573 11738
mp 12562 12570 12574
intro 12483
intro 12576
mp 2086 3152 12577
intro 12578
dne 12579
mp 2081 12575 12580
mp 11774 12558 12581
= 142 17
imp 2097 89
imp 12583 12584
imp 12585 89
= 649 6
imp 12587 89
all 12588
imp 12589 89
* 208 142
+ 12591 127
= 12592 599
imp 12593 89
imp 12590 12594
imp 12595 89
+ 5419 5
= 12597 599
imp 12598 89
imp 188 12599
imp 12600 89
= 128 282
imp 12602 89
all 12603
imp 12604 89
= 6333 127
imp 12606 89
all 12607
imp 12608 89
= 8 599
imp 12610 89
all 12611
imp 12612 89
= 282 1
imp 12613 12614
imp 8886 12615
spec 229 142 3152
spec 12616 17 12617
= 752 183
imp 12619 89
all 12620
imp 12621 89
+ 5424 17
= 12623 606
+ 58 142
= 12625 606
imp 12626 451
imp 12624 12627
imp 12622 12628
= 649 386
imp 12630 89
all 12631
imp 12632 89
* 183 5
+ 12634 127
= 12635 777
* 183 1
+ 12637 282
= 12638 777
imp 12639 219
imp 12636 12640
imp 12633 12641
all 12642
= 1067 648
imp 12644 89
all 12645
imp 12646 89
+ 3548 142
= 12648 810
= 674 810
imp 12650 219
imp 12649 12651
imp 12647 12652
all 12653
all 12654
= 656 1047
= 659 1047
imp 12657 219
imp 12656 12658
imp 654 12659
all 12660
all 12661
all 12662
= 656 1248
= 659 1248
imp 12665 219
imp 12664 12666
imp 654 12667
all 12668
all 12669
all 12670
all 12671
spec 668 599 3152
spec 12672 1 12673
spec 12663 5 12674
spec 12655 127 12675
spec 12643 17 12676
spec 12629 142 12677
mp 188 12678 3152
mp 12598 12679 3152
mp 12593 12680 3152
mp 12609 12618 12681
= 1067 183
imp 12683 89
all 12684
imp 12685 89
* 6 282
+ 12687 142
= 12688 606
+ 58 17
= 12690 606
imp 12691 12613
imp 12689 12692
imp 12686 12693
= 3250 386
imp 12695 89
all 12696
imp 12697 89
+ 12634 282
= 12699 777
+ 12637 127
= 12701 777
imp 12702 219
imp 12700 12703
imp 12698 12704
all 12705
+ 1068 1
= 12707 648
imp 12708 89
all 12709
imp 12710 89
+ 3548 599
= 12712 810
imp 12713 12651
imp 12711 12714
all 12715
all 12716
spec 12663 127 12674
spec 12717 5 12718
spec 12706 142 12719
spec 12694 17 12720
mp 12590 12721 3152
mp 12593 12722 3152
mp 12598 12723 3152
mp 12605 12682 12724
mp 12583 3152 12725
+ 12591 5
= 12592 12727
= 6631 42
imp 12729 12583
= 6334 13
imp 12731 12397
all 12732
spec 46 127 3152
spec 12733 5 12734
spec 12730 12591 12735
= 12688 1
= 606 1
= 12623 12690
subst 4347 142 17 12725 4352
refl 12597
law 12741
subst 12739 17 142 12740 12742
= 1 12623
subst 12744 12597 599 3152 12742
subst 12738 12597 12727 12743 12745
subst 12737 599 12727 12746 3152
mp 12728 12736 12747
mp 2097 12726 12748
intro 12749
intro 12750
mp 12598 3152 3152
intro 12752
intro 12753
mp 12600 3152 12754
intro 12755
dne 12756
mp 12598 12751 12757
intro 12758
mp 188 3152 3152
intro 12760
intro 12761
mp 12600 3152 12762
intro 12763
dne 12764
mp 188 12759 12765
intro 12766
+ 4344 17
= 12768 606
imp 12769 89
imp 9009 12770
imp 12771 89
subst 12772 282 208 3152 3152
mp 12601 12767 12773
intro 12774
mp 12593 3152 3152
intro 12776
intro 12777
mp 12595 3152 12778
intro 12779
dne 12780
mp 12593 12775 12781
intro 12782
mp 12590 3152 3152
intro 12784
intro 12785
mp 12595 3152 12786
intro 12787
dne 12788
mp 12590 12783 12789
intro 12790
+ 11393 142
= 12792 606
imp 12793 89
imp 3475 12794
imp 12795 89
subst 12796 282 208 3152 3152
mp 12596 12791 12797
mp 12586 3152 12798
intro 12799
gen 12800
mp 12557 12582 12801
intro 12802
dne 12803
intro 12804
intro 12805
gen 12806
gen 12807
gen 12808
gen 12809
gen 12810
gen 12811
mp 2109 12554 12812
intro 12813
= 1853 142
imp 12815 89
imp 510 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 332 12824
spec 1865 5 3152
spec 12825 1 12826
spec 11735 1 11736
spec 112 1 3152
mp 112 12828 12829
subst 206 0 1 3152 11741
mp 206 3152 12831
intro 12832
mp 3504 12830 12833
mp 332 12827 12834
imp 12074 89
imp 2135 206
imp 2096 89
all 12838
imp 12839 89
imp 447 12840
imp 12841 89
imp 12837 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
spec 12845 5 3152
imp 2055 12269
imp 2096 12174
all 12850
imp 12279 12200
all 12852
all 12853
spec 2066 127 3152
spec 12854 17 12855
spec 12851 5 12856
spec 12849 1 12857
mp 1857 12858 3152
mp 2062 12848 12859
intro 12860
mp 12847 3152 12861
intro 12862
gen 12863
mp 1859 3152 12864
intro 12865
dne 12866
mp 12836 3152 12867
intro 12868
gen 12869
mp 1862 12835 12870
intro 12871
dne 12872
mp 2075 3152 12873
intro 12874
= 0 0
imp 206 12876
+ 7113 1
= 12878 17
imp 12879 89
imp 466 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 332 12885
imp 12886 89
imp 12877 12887
imp 12888 89
spec 2073 0 3152
intro 11741
mp 12877 3152 12891
spec 3505 1 3506
mp 332 12893 3152
mp 3503 12894 4178
intro 12895
dne 12896
intro 12897
mp 12886 12892 12898
intro 12899
mp 12889 12890 12900
intro 12901
mp 2075 3152 12902
intro 12903
mp 207 12875 12904
intro 12905
dne 12906
gen 12907
gen 12908
mp 2077 12814 12909
intro 12910
= 319 183
imp 12912 89
all 12913
imp 12914 89
imp 201 332
imp 12915 12916
spec 7180 208 7181
spec 12917 17 12918
spec 12571 1 12572
mp 112 12920 12829
mp 323 12919 12921
mp 1856 3152 11749
intro 12923
dne 12924
mp 510 12922 12925
mp 580 3507 12926
mp 3502 12927 3511
intro 12928
dne 12929
intro 12930
mp 2046 3152 12931
spec 2056 1 3152
mp 1857 12933 3152
intro 12934
intro 12935
mp 2059 12932 12936
intro 12937
intro 12938
gen 12939
gen 12940
gen 12941
gen 12942
mp 2067 12911 12943
intro 12944
+ 127 69
+ 0 70
= 12946 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
spec 1953 1 3152
spec 1952 5 12955
+ 142 69
= 12957 12947
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
+ 142 70
= 12946 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
+ 142 163
+ 282 341
= 12973 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
+ 282 163
+ 17 341
= 12982 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
= 12973 12983
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12990 12997
imp 12981 12998
+ 282 1986
= 13000 1998
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
= 13000 1989
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 1996 13014
imp 13007 13015
all 13016
spec 1984 1 3152
spec 1983 5 13018
spec 13017 17 13019
spec 12999 0 13020
+ 127 70
= 12957 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
= 1943 12974
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 12990 13036
spec 2008 1 3152
spec 2007 17 13038
spec 13037 5 13039
= 70 282
imp 13041 89
all 13042
imp 13043 89
+ 282 4599
+ 17 1391
= 13045 13046
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 12990
imp 13044 13054
= 341 599
imp 13056 89
all 13057
imp 13058 89
+ 17 1169
= 1168 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 1996
imp 13059 13068
all 13069
spec 2018 1 3152
spec 2017 127 13071
spec 13070 17 13072
spec 13055 5 13073
mp 2028 3152 3152
intro 13075
intro 13076
mp 2030 3152 13077
intro 13078
dne 13079
mp 584 3152 3152
intro 13081
intro 13082
mp 2027 13080 13083
intro 13084
dne 13085
mp 584 13074 13086
mp 1963 13087 3152
mp 13029 13040 13088
mp 12972 13021 13089
spec 2021 1 3152
spec 2020 17 13091
mp 503 3152 3152
intro 13093
intro 13094
mp 2030 3152 13095
intro 13096
dne 13097
mp 503 13092 13098
mp 12964 13090 13099
mp 12954 12956 13100
mp 371 3152 13101
mp 584 3152 13086
imp 1543 503
imp 455 13104
all 13105
imp 13106 89
imp 13044 13107
imp 13108 89
imp 13109 89
imp 6832 13110
mp 13109 3152 3152
intro 13112
intro 13113
mp 13111 3152 13114
intro 13115
dne 13116
mp 13106 3152 3152
intro 13118
intro 13119
mp 13108 13117 13120
intro 13121
dne 13122
spec 13105 1 13123
+ 282 69
= 13125 12947
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
spec 1952 127 12955
= 13125 12965
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
+ 599 163
= 13141 12974
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
= 13141 12983
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 12990 13155
imp 13148 13156
+ 606 1986
= 13158 1998
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
= 13158 1989
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 1996 13172
imp 13165 13173
all 13174
spec 1983 127 13018
spec 13175 17 13176
spec 13157 0 13177
+ 282 70
= 12957 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
spec 13037 127 13039
= 70 599
imp 13188 89
all 13189
imp 13190 89
= 11958 13060
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 12990
imp 13191 13199
= 341 606
imp 13201 89
all 13202
imp 13203 89
+ 127 1032
+ 17 1034
= 13205 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 1996
imp 13204 13214
all 13215
spec 2017 142 13071
spec 13216 17 13217
spec 13200 127 13218
mp 455 13219 3152
+ 142 1391
= 13045 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
+ 599 1167
= 13229 13060
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
+ 17 1167
+ 599 1169
= 13237 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13236 13245
imp 13213 1155
all 13247
spec 2008 142 3152
spec 13248 127 13249
spec 13246 17 13250
mp 13228 13251 3152
mp 11955 13220 13252
mp 13186 13187 13253
mp 13140 13178 13254
mp 503 13092 3152
mp 12964 13255 13256
mp 13132 13133 13257
mp 584 13124 13258
mp 455 13259 3152
intro 13260
intro 13261
gen 13262
mp 2033 13103 13263
intro 13264
mp 2036 13102 13265
intro 13266
intro 13267
intro 13268
gen 13269
gen 13270
gen 13271
gen 13272
mp 2045 12945 13273
intro 13274
+ 0 1988
= 1987 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
+ 17 12107
= 13284 1944
imp 13285 89
all 13286
imp 13287 89
spec 13281 0 3152
+ 5 7114
= 13290 12947
spec 13286 1 3152
= 13284 1
= 163 1
+ 0 163
= 1 13295
= 13295 1
+ 0 5417
spec 3 5417 3152
= 13295 2
refl 12947
law 13301
subst 13300 70 5417 8093 13302
subst 13297 13298 5417 13299 13303
subst 13296 12947 5417 13304 13302
subst 13294 5417 12947 13305 8093
subst 11025 70 5 3152 11027
subst 2098 70 12947 13306 13307
= 13284 25
refl 13290
law 13310
subst 13309 7114 0 12115 13311
subst 13293 4385 5 4389 13312
subst 13293 5 12947 13308 13313
mp 13291 13292 13314
intro 13315
mp 13288 13289 13316
intro 13317
mp 13283 3152 13318
intro 13319
gen 13320
mp 1534 3152 13321
intro 13322
dne 13323
intro 13324
gen 13325
gen 13326
mp 2022 13275 13327
intro 13328
+ 127 1391
= 11947 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
+ 142 1169
= 11958 13338
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
+ 599 1032
+ 282 1034
= 13346 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
* 606 436
+ 282 13355
= 13356 13338
imp 13357 89
all 13358
imp 13359 89
spec 13352 69 3152
* 599 69
+ 142 13362
* 599 70
+ 127 13364
= 13363 13365
spec 13358 70 3152
= 13356 1
* 10816 5
+ 142 13369
* 606 127
* 13371 17
+ 282 13372
= 13373 1
+ 282 10816
= 13375 1
= 11947 1
+ 127 11238
* 13371 5
+ 142 13379
= 13380 1
* 17 599
* 1 13382
+ 13383 127
* 606 163
+ 142 13385
= 1 13386
= 13386 1
+ 127 13383
spec 6632 13383 6633
= 13386 143
= 13385 1
* 599 5417
* 606 5420
= 13394 1
* 1 10816
* 5 13371
= 13397 59
spec 9428 17 9429
refl 13396
law 13400
subst 13398 10816 13382 13399 13401
* 1 599
* 13403 17
* 845 1
* 5 1169
= 13405 13406
spec 85 599 11512
spec 13407 17 13408
* 1391 17
* 1167 127
= 13411 4344
spec 9428 1 9429
refl 13410
law 13414
subst 13412 1391 13403 13413 13415
= 1 13411
* 1167 1
* 606 59
= 13418 13419
* 1032 1
* 777 59
= 13421 13422
all 13423
spec 86 599 3152
spec 13424 1 13425
spec 13420 17 13426
subst 13417 13410 13393 13427 13415
subst 13395 13410 13404 13416 13428
subst 13395 13404 13396 13409 13429
subst 13395 13396 13383 13402 13430
= 13385 1169
refl 13364
law 13433
subst 13432 70 5417 8093 13434
subst 13392 13393 13383 13431 13435
refl 13365
law 13437
subst 13391 13364 13383 13436 13438
subst 13388 13389 13384 13390 13439
subst 13387 13365 13384 13440 13438
= 13380 143
= 13379 1
* 13382 1
* 5209 5
= 13445 1
* 17 13403
* 127 845
= 13448 1
* 5417 599
spec 11541 599 11542
* 70 599
* 163 606
= 13453 9427
refl 13452
law 13455
subst 13454 70 5417 8093 13456
= 1 13453
spec 11412 599 11552
subst 13458 13452 13447 13459 13456
subst 13449 13452 13450 13457 13460
subst 13449 13450 13383 13451 13461
* 17 1391
* 127 1167
= 13464 341
refl 13463
law 13466
subst 13465 1391 13403 13413 13467
* 5209 1
* 127 1169
= 13469 13470
spec 11550 599 11551
spec 13471 1 13472
subst 13446 13463 13447 13468 13473
subst 13446 13447 13383 13462 13474
= 13379 64
refl 11238
law 13477
subst 13476 10816 13382 13399 13478
subst 13443 13444 13383 13475 13479
refl 13378
law 13481
subst 13442 11238 13383 13480 13482
subst 13381 13389 13384 13390 13483
subst 13381 13384 13365 13441 13484
+ 142 64
= 11947 13486
= 1 13371
refl 10816
law 13489
subst 13488 10816 282 3152 13490
refl 1956
law 13492
subst 13487 282 10816 13491 13493
subst 13377 13378 13365 13485 13494
subst 13376 1956 13365 13495 3152
+ 282 5417
= 13373 13497
refl 13370
law 13499
subst 13498 10816 282 3152 13500
subst 13374 1955 13365 13496 13501
* 5 13382
+ 13503 142
= 1 13373
+ 142 13503
spec 6335 13503 6336
= 13373 6333
= 13372 1
* 13382 5
* 5209 17
= 13511 1
* 17 3052
* 17 606
* 127 13514
= 13515 1
* 4332 599
= 11534 11557
spec 11413 17 11414
spec 13518 599 13519
* 69 599
* 436 606
= 13522 9427
refl 13521
law 13524
subst 13523 69 4332 10792 13525
= 1 13522
= 2177 11489
spec 11550 5 11551
spec 13528 599 13529
subst 13527 13521 13513 13530 13525
subst 13516 13521 13517 13526 13531
subst 13516 13517 13503 13520 13532
* 17 4599
* 606 17
* 127 13535
= 13536 341
spec 9428 5 9429
refl 13534
law 13539
subst 13537 4599 3052 13538 13540
spec 13471 5 13472
subst 13512 13534 13513 13541 13542
subst 13512 13513 13503 13533 13543
= 13372 5417
refl 13369
law 13546
subst 13545 10816 13382 13399 13547
subst 13509 13510 13503 13544 13548
subst 13508 13369 13503 13549 13500
subst 13374 13506 13504 13507 13550
subst 13505 13370 13504 13551 13500
= 13356 6333
= 13355 1
* 599 4332
* 606 2219
= 13556 1
* 5 10816
* 17 13371
= 13559 70
refl 13558
law 13561
subst 13560 10816 13382 13399 13562
* 3052 17
* 13514 1
* 17 1169
= 13565 13566
spec 11413 599 11414
spec 13567 17 13568
* 4599 17
* 13535 127
= 13571 4344
refl 13570
law 13573
subst 13572 4599 3052 13538 13574
= 1 13571
* 13535 1
* 606 70
= 13577 13578
spec 13424 5 13425
spec 13579 17 13580
subst 13576 13570 13555 13581 13574
subst 13557 13570 13564 13575 13582
subst 13557 13564 13558 13569 13583
subst 13557 13558 13503 13563 13584
= 13355 1169
refl 13362
law 13587
subst 13586 69 4332 10792 13588
subst 13554 13555 13503 13585 13589
refl 13363
law 13591
subst 13553 13362 13503 13590 13592
subst 13368 13506 13504 13507 13593
subst 13368 13504 13370 13552 13594
subst 13368 13370 13365 13502 13595
mp 13366 13367 13596
intro 13597
mp 13360 13361 13598
intro 13599
mp 13354 3152 13600
intro 13601
gen 13602
mp 1959 3152 13603
intro 13604
dne 13605
mp 13345 3152 13606
intro 13607
gen 13608
mp 1962 3152 13609
intro 13610
dne 13611
mp 13337 3152 13612
intro 13613
gen 13614
mp 2012 3152 13615
intro 13616
dne 13617
intro 13618
intro 13619
gen 13620
gen 13621
gen 13622
gen 13623
mp 2019 13329 13624
intro 13625
spec 11953 1 3152
= 1989 1987
spec 11941 5 3152
+ 142 6887
= 1 13630
refl 1987
law 13632
subst 13631 1987 1989 3152 13633
mp 13628 13629 13634
intro 13635
mp 11943 13627 13636
intro 13637
mp 11955 3152 13638
intro 13639
gen 13640
mp 1992 3152 13641
intro 13642
dne 13643
mp 11946 3152 13644
intro 13645
gen 13646
mp 1995 3152 13647
intro 13648
dne 13649
intro 13650
gen 13651
gen 13652
gen 13653
mp 2009 13626 13654
intro 13655
= 13045 13330
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
= 13229 13338
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
+ 606 1032
= 13671 13347
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
+ 777 1298
+ 599 1300
= 13679 13680
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
* 777 148
+ 606 13688
= 13689 13347
imp 13690 89
all 13691
imp 13692 89
spec 13685 150 3152
* 606 150
+ 599 13695
* 606 25
+ 142 13697
= 13696 13698
spec 13691 25 3152
= 13689 1
+ 599 13371
+ 13702 1167
* 777 142
+ 606 13704
* 777 17
+ 13705 13706
= 13707 1
+ 282 13535
+ 13709 1167
+ 599 12433
+ 13711 13706
= 13712 1
+ 11958 13535
+ 599 13706
+ 13715 12433
= 13716 1
+ 13338 13535
+ 282 1032
+ 13719 12433
= 13720 1
+ 13514 142
+ 9427 13722
* 777 150
+ 282 13724
= 1 13725
= 13725 1
+ 9427 13514
+ 142 13728
* 127 777
+ 3334 13730
+ 282 13731
= 13732 1
+ 142 13514
+ 9427 13734
+ 282 13730
+ 3334 13736
+ 3334 1
= 13737 13738
spec 6335 13514 6336
refl 13735
law 13741
subst 13739 13734 13722 13740 13742
+ 282 13738
+ 3334 6333
= 13744 13745
spec 6348 9427 6349
spec 13746 13514 13747
subst 13733 13735 13723 13743 13748
= 13725 6333
= 13724 1
* 606 42
* 777 4342
= 13753 1
+ 1169 13535
+ 1032 12433
= 13756 1
+ 9427 13535
+ 3334 12433
= 13759 13738
* 1 777
= 1034 13761
spec 66 606 3152
spec 13762 17 13763
refl 13758
law 13765
subst 13760 13535 13514 13764 13766
+ 1 12433
= 13756 13768
spec 13762 1 13763
refl 13755
law 13771
subst 13769 1169 9427 13770 13772
subst 13757 13758 13728 13767 13773
* 777 8
+ 1032 1034
= 13775 13776
* 810 8
+ 1298 1300
= 13778 13779
all 13780
spec 74 606 3152
spec 13781 1 13782
spec 13777 17 13783
subst 13754 13755 13728 13774 13784
= 13724 1034
spec 3582 1 3583
refl 13697
law 13788
subst 13786 25 42 13787 13789
subst 13751 13752 13728 13785 13790
refl 13698
law 13792
subst 13750 13697 13728 13791 13793
subst 13727 13729 13723 13749 13794
subst 13726 13698 13723 13795 13793
+ 9427 142
+ 13797 13514
+ 3334 282
+ 13799 13730
= 13800 1
+ 13799 1
= 13802 13745
* 17 810
+ 13804 5
+ 13805 1
+ 13804 8
= 13806 13807
all 13808
spec 23 9427 3152
spec 13809 142 13810
spec 13803 13514 13811
subst 13801 13735 13723 13743 13812
+ 13797 13535
+ 13799 12433
= 13815 13802
refl 13814
law 13817
subst 13816 13535 13514 13764 13818
= 13720 13768
= 13719 1
+ 142 9427
spec 6335 9427 6336
= 13719 6333
refl 13338
law 13825
subst 13824 1169 9427 13770 13826
subst 13821 13822 13797 13823 13827
refl 13718
law 13829
subst 13820 13338 13797 13828 13830
subst 13721 13814 13798 13819 13831
subst 13721 13798 13723 13813 13832
subst 13721 13723 13698 13796 13833
= 13716 13768
refl 13714
law 13836
subst 13835 11958 13338 3152 13837
subst 13717 13718 13698 13834 13838
+ 13514 282
+ 845 13840
= 1 13716
+ 845 282
+ 13843 13514
* 17 777
+ 13845 599
+ 13846 13730
= 13847 1
+ 282 13514
+ 845 13849
+ 599 13730
+ 13845 13851
+ 13845 1
= 13852 13853
+ 1 599
= 6345 13855
spec 15 282 3152
spec 13856 13514 13857
refl 13850
law 13859
subst 13854 13849 13840 13858 13860
+ 13846 1
+ 13845 6345
= 13862 13863
* 127 810
+ 13865 5
+ 13866 1
+ 13865 8
= 13867 13868
all 13869
spec 23 845 3152
spec 13870 282 13871
spec 13864 13514 13872
subst 13848 13850 13841 13861 13873
+ 13843 13535
+ 13846 12433
= 13876 13862
refl 13875
law 13878
subst 13877 13535 13514 13764 13879
= 13715 1
+ 282 845
spec 13856 845 13857
= 13715 6345
spec 13762 5 13763
refl 11958
law 13886
subst 13884 1167 845 13885 13887
subst 13881 13882 13843 13883 13888
subst 13835 11958 13843 13889 13837
subst 13717 13875 13844 13880 13890
subst 13717 13844 13841 13874 13891
subst 13842 13714 13841 13892 13837
+ 13840 845
+ 13730 599
+ 13895 13845
= 13896 1
+ 13514 13843
+ 13730 13853
+ 13730 1
+ 13845 13900
= 13899 13901
* 142 810
+ 13903 8
+ 13903 1
+ 5 13905
= 13904 13906
all 13907
spec 34 13514 3152
spec 13908 845 13909
spec 13902 282 13910
+ 13514 13882
+ 599 13845
+ 13730 13913
= 13914 13900
refl 13912
law 13916
subst 13915 13882 13843 13883 13917
+ 13895 1
+ 13730 6345
= 13919 13920
+ 13903 5
+ 13922 1
= 13923 13904
all 13924
spec 23 13514 3152
spec 13925 282 13926
spec 13921 845 13927
subst 13897 13912 13898 13918 13928
subst 13897 13898 13841 13911 13929
+ 13840 1167
+ 13895 13706
= 13932 13919
refl 13931
law 13934
subst 13933 1167 845 13885 13935
+ 1 13706
= 13712 13937
= 13711 1
= 13711 6345
refl 13709
law 13941
subst 13940 13535 13514 13764 13942
subst 13939 13849 13840 13858 13943
refl 13710
law 13945
subst 13938 13709 13840 13944 13946
subst 13713 13931 13894 13936 13947
subst 13713 13894 13841 13930 13948
subst 13713 13841 13714 13893 13949
subst 13713 13714 13698 13839 13950
= 13707 13937
refl 13703
law 13953
subst 13952 13702 13709 3152 13954
subst 13708 13710 13698 13951 13955
+ 5209 599
+ 845 13957
= 1 13707
+ 13957 845
+ 1268 606
+ 13961 13845
= 13962 1
+ 845 599
+ 5209 13964
+ 1268 13853
+ 1268 1
+ 13845 13967
= 13966 13968
+ 5201 8
+ 5201 1
+ 5 13971
= 13970 13972
all 13973
spec 34 5209 3152
spec 13974 845 13975
spec 13969 599 13976
+ 599 845
+ 5209 13978
+ 606 13845
+ 1268 13980
= 13981 13967
+ 606 1
+ 1 606
= 13983 13984
spec 15 599 3152
spec 13985 845 13986
refl 13979
law 13988
subst 13982 13978 13964 13987 13989
+ 13961 1
+ 1268 13983
= 13991 13992
+ 5201 5
+ 13994 1
= 13995 13970
all 13996
spec 23 5209 3152
spec 13997 599 13998
spec 13993 845 13999
subst 13963 13979 13965 13990 14000
subst 13963 13965 13958 13977 14001
+ 13957 1167
+ 13961 13706
= 14004 13991
refl 14003
law 14006
subst 14005 1167 845 13885 14007
= 13705 1
+ 599 5209
spec 13985 5209 13986
= 13705 13983
spec 13762 127 13763
refl 13702
law 14014
subst 14012 13371 5209 14013 14015
subst 14009 14010 13957 14011 14016
subst 13952 13702 13957 14017 13954
subst 13708 14003 13960 14008 14018
subst 13708 13960 13958 14002 14019
subst 13959 13703 13958 14020 13954
+ 845 5209
+ 599 14022
+ 13845 1268
+ 606 14024
= 14025 1
+ 845 14010
+ 13845 1269
= 14028 13853
refl 14027
law 14030
subst 14029 14010 13957 14011 14031
+ 606 13853
+ 13845 13983
= 14033 14034
+ 777 8
+ 777 1
+ 5 14037
= 14036 14038
all 14039
spec 34 599 3152
spec 14040 845 14041
spec 14035 5209 14042
subst 14026 14027 13958 14032 14043
= 13689 13983
= 13688 1
* 606 4342
* 777 6322
= 14048 1
+ 1167 13371
+ 13706 13704
= 14051 1
+ 845 13371
+ 13845 13704
= 14054 13853
refl 14053
law 14056
subst 14055 13371 5209 14013 14057
+ 1 13704
= 14051 14059
refl 14050
law 14061
subst 14060 1167 845 13885 14062
subst 14052 14053 14022 14058 14063
* 777 25
+ 13706 1034
= 14065 14066
spec 13781 5 13782
spec 14067 127 14068
subst 14049 14050 14022 14064 14069
= 13688 1034
spec 6632 5 6633
refl 13695
law 14073
subst 14071 150 4342 14072 14074
subst 14046 14047 14022 14070 14075
refl 13696
law 14077
subst 14045 13695 14022 14076 14078
subst 13701 14023 13958 14044 14079
subst 13701 13958 13703 14021 14080
subst 13701 13703 13698 13956 14081
mp 13699 13700 14082
intro 14083
mp 13693 13694 14084
intro 14085
mp 13687 3152 14086
intro 14087
gen 14088
mp 13341 3152 14089
intro 14090
dne 14091
mp 13678 3152 14092
intro 14093
gen 14094
mp 13344 3152 14095
intro 14096
dne 14097
mp 13670 3152 14098
intro 14099
gen 14100
mp 1959 3152 14101
intro 14102
dne 14103
mp 13663 3152 14104
intro 14105
gen 14106
mp 1962 3152 14107
intro 14108
dne 14109
intro 14110
intro 14111
gen 14112
gen 14113
gen 14114
gen 14115
mp 1985 13656 14116
intro 14117
+ 127 161
= 1988 14119
imp 14120 89
all 14121
imp 14122 89
= 1988 161
imp 14124 89
all 14125
imp 14126 89
= 1016 6387
imp 14128 89
all 14129
imp 14130 89
imp 14131 4433
imp 5077 14132
= 1391 18
imp 14134 89
all 14135
imp 14136 89
imp 14137 7780
imp 8918 14138
all 14139
spec 1941 127 3152
spec 14140 17 14141
spec 14133 163 14142
= 163 163
spec 14125 5 3152
refl 163
law 14146
mp 14144 14145 14147
intro 14148
mp 14127 14143 14149
= 341 1943
spec 14121 1 3152
= 1986 1
= 1 14119
refl 1943
law 14155
subst 14154 1943 1944 3152 14156
+ 0 1986
= 1 14158
= 14158 1
+ 0 4344
spec 3 4344 3152
= 14158 2
refl 1944
law 14164
subst 14163 341 4344 11518 14165
subst 14160 14161 4344 14162 14166
subst 14159 1944 4344 14167 14165
subst 14153 4344 1944 14168 11518
subst 14153 1944 1943 14157 14169
mp 14151 14152 14170
intro 14171
mp 14123 14150 14172
mp 2013 3152 14173
intro 14174
gen 14175
mp 1947 3152 14176
intro 14177
dne 14178
mp 345 3152 14179
intro 14180
gen 14181
mp 1950 3152 14182
intro 14183
dne 14184
intro 14185
gen 14186
gen 14187
mp 1954 14118 14188
intro 14189
= 341 4805
imp 14191 89
all 14192
imp 14193 89
= 1988 18
imp 14195 89
all 14196
imp 14197 89
imp 14198 11175
imp 10782 14199
= 1016 18
imp 14201 89
all 14202
imp 14203 89
imp 14204 5077
imp 8278 14205
all 14206
spec 1936 17 3152
spec 14207 1 14208
spec 14200 5 14209
mp 1817 14210 3152
subst 11175 8 13 7483 3152
mp 14194 14211 14212
intro 14213
intro 14214
gen 14215
gen 14216
gen 14217
mp 1942 14190 14218
intro 14219
= 1016 127
imp 14221 89
all 14222
imp 14223 89
+ 2362 1
= 14225 142
imp 14226 89
all 14227
imp 14228 89
spec 102 142 3152
subst 8918 0 17 3511 14230
intro 14231
= 128 0
imp 14233 89
all 14234
imp 14235 89
spec 1841 17 3152
+ 4737 1
+ 0 142
= 14238 14239
imp 14240 89
all 14241
imp 14242 89
+ 0 5
= 6388 14244
imp 14245 89
all 14246
imp 14247 89
= 143 0
imp 14249 89
all 14250
imp 14251 89
imp 14248 14252
+ 562 1
= 14254 18
imp 14255 89
all 14256
imp 14257 89
= 6333 17
imp 14259 89
all 14260
imp 14261 89
imp 14258 14262
all 14263
spec 181 17 3152
spec 14264 0 14265
spec 14253 127 14266
= 14225 14239
imp 14268 89
all 14269
imp 14270 89
= 14238 2362
imp 14272 89
all 14273
imp 14274 89
+ 4767 1
= 14276 9073
imp 14277 89
all 14278
imp 14279 89
+ 9073 1
= 14281 5
imp 14282 89
all 14283
imp 14284 89
= 14276 5
imp 14286 89
all 14287
imp 14288 89
imp 14285 14289
imp 14280 14290
+ 0 127
+ 282 599
+ 14293 1
= 14294 17
imp 14295 89
all 14296
imp 14297 89
= 14294 5
imp 14299 89
all 14300
imp 14301 89
imp 123 14302
imp 14298 14303
all 14304
+ 17 127
spec 140 14306 3152
spec 14305 2749 14307
spec 14291 14292 14308
= 14306 2749
= 4737 1
imp 14311 14289
spec 125 14306 3152
spec 14312 2749 14313
= 1 2362
spec 6632 17 6633
refl 2749
law 14317
subst 14315 2749 14306 14316 14318
mp 14310 14314 14319
mp 14275 14309 14320
= 143 14239
imp 14322 89
all 14323
imp 14324 89
= 14281 282
imp 14326 89
all 14327
imp 14328 89
= 6333 5
imp 14330 89
all 14331
imp 14332 89
imp 14333 14285
imp 14329 14334
+ 9884 1
= 14336 17
imp 14337 89
all 14338
imp 14339 89
= 14336 5
imp 14341 89
all 14342
imp 14343 89
imp 123 14344
imp 14340 14345
all 14346
spec 140 2749 3152
spec 14347 127 14348
spec 14335 14292 14349
mp 14229 14350 3152
= 127 14292
= 142 1
imp 14353 14333
spec 125 127 3152
spec 14354 14292 14355
= 1 14239
spec 3 127 3152
refl 14292
law 14359
subst 14357 14292 127 14358 14360
mp 14352 14356 14361
mp 14325 14351 14362
mp 14271 14321 14363
mp 14243 14267 14364
mp 14236 14237 14365
mp 1867 14232 14366
intro 14367
= 12373 142
imp 14369 89
all 14370
imp 14371 89
= 14225 1014
imp 14373 89
all 14374
imp 14375 89
= 14281 10816
imp 14377 89
all 14378
imp 14379 89
+ 10816 1
= 14381 5
imp 14382 89
all 14383
imp 14384 89
imp 14385 14285
imp 14380 14386
spec 14347 1988 14348
spec 14387 127 14388
= 2749 1988
= 2362 1
imp 14391 14285
spec 125 2749 3152
spec 14392 1988 14393
= 1 1014
refl 1988
law 14396
subst 14395 1988 2749 3152 14397
mp 14390 14394 14398
mp 14376 14389 14399
= 12163 142
imp 14401 89
all 14402
imp 14403 89
= 12373 6887
imp 14405 89
all 14406
imp 14407 89
* 599 127
= 14381 14409
imp 14410 89
all 14411
imp 14412 89
+ 14409 1
= 14414 5
imp 14415 89
all 14416
imp 14417 89
imp 14418 14385
imp 14413 14419
+ 13371 1
= 14421 17
imp 14422 89
all 14423
imp 14424 89
= 14421 5
imp 14426 89
all 14427
imp 14428 89
imp 123 14429
imp 14425 14430
all 14431
spec 140 1988 3152
spec 14432 1986 14433
spec 14420 127 14434
= 6333 282
imp 14436 89
all 14437
imp 14438 89
= 6345 599
imp 14440 89
all 14441
imp 14442 89
= 14381 4599
imp 14444 89
all 14445
imp 14446 89
imp 123 14447
imp 14443 14448
= 13983 606
imp 14450 89
all 14451
imp 14452 89
+ 13535 1
= 14454 1167
imp 14455 89
all 14456
imp 14457 89
imp 123 14458
imp 14453 14459
all 14460
= 14037 127
imp 14462 89
all 14463
imp 14464 89
+ 13706 1
= 14466 163
imp 14467 89
all 14468
imp 14469 89
imp 123 14470
imp 14465 14471
all 14472
all 14473
spec 172 142 3152
spec 14474 142 14475
spec 14461 1 14476
spec 14449 5 14477
spec 107 142 3152
mp 14439 14478 14479
imp 375 367
spec 221 5 3152
spec 14481 1 14482
mp 215 14483 3152
mp 219 14480 14484
mp 14408 14435 14485
= 1986 127
= 6887 1
imp 14488 14418
spec 125 1986 3152
spec 14489 127 14490
mp 14487 14491 3152
mp 14404 14486 14492
mp 14372 14400 14493
mp 14229 14368 14494
mp 14224 3152 14495
intro 14496
= 1391 142
imp 14498 89
all 14499
imp 14500 89
spec 14499 1 3152
= 11939 2362
+ 1 4599
= 14504 6631
= 4599 142
imp 14505 14506
+ 1 13535
= 14508 13
= 13535 5
imp 14509 14510
all 14511
spec 46 1016 3152
spec 14512 127 14513
spec 14507 142 14514
= 13045 1
+ 14409 4599
= 14517 1
* 599 150
= 14519 1
= 14519 1391
refl 6900
law 14522
subst 14521 25 5 3152 14523
subst 14520 1014 2362 3152 14524
= 1 14519
* 599 128
+ 14409 1391
= 14527 14528
* 606 8
+ 1167 1169
= 14530 14531
all 14532
spec 74 282 3152
spec 14533 17 14534
spec 14529 1 14535
subst 14526 6900 6901 14536 14523
subst 14518 6900 2362 14525 14537
= 13045 14504
= 1 14409
refl 6887
law 14541
subst 14540 6887 142 3152 14542
refl 11939
law 14544
subst 14539 142 6887 14543 14545
subst 14516 6901 2362 14538 14546
mp 14503 14515 14547
mp 14221 14502 14548
intro 14549
mp 14501 3152 14550
intro 14551
gen 14552
mp 122 3152 14553
intro 14554
dne 14555
mp 14224 3152 14556
intro 14557
mp 215 14497 14558
intro 14559
dne 14560
mp 14224 3152 14561
intro 14562
gen 14563
mp 6872 3152 14564
intro 14565
dne 14566
mp 10782 3152 14567
intro 14568
gen 14569
mp 344 3152 14570
intro 14571
dne 14572
intro 14573
intro 14574
gen 14575
gen 14576
gen 14577
mp 1937 14220 14578
intro 14579
mp 1912 3152 3152
intro 14581
intro 14582
mp 1914 3152 14583
intro 14584
dne 14585
mp 371 3152 3152
intro 14587
intro 14588
mp 1911 14586 14589
intro 14590
dne 14591
mp 371 3152 14592
mp 1914 3152 13095
intro 14594
dne 14595
mp 503 3152 14596
imp 584 503
imp 455 14598
all 14599
imp 14600 89
imp 10836 14601
imp 14602 89
imp 14603 89
imp 6832 14604
mp 14603 3152 3152
intro 14606
intro 14607
mp 14605 3152 14608
intro 14609
dne 14610
mp 14600 3152 3152
intro 14612
intro 14613
mp 14602 14611 14614
intro 14615
dne 14616
spec 14599 1 14617
mp 584 14618 3152
mp 503 14619 3152
intro 14620
intro 14621
gen 14622
mp 1918 14597 14623
intro 14624
mp 1921 14593 14625
intro 14626
intro 14627
gen 14628
gen 14629
gen 14630
mp 1928 14580 14631
intro 14632
imp 1881 89
all 14634
imp 14635 89
imp 12159 89
all 14637
imp 14638 89
spec 14637 1 3152
imp 2055 12159
imp 2096 12186
all 14642
imp 12279 12212
all 14644
all 14645
spec 1885 127 3152
spec 14646 17 14647
spec 14643 5 14648
spec 14641 1 14649
mp 1857 14650 3152
mp 1881 14640 14651
intro 14652
mp 14639 3152 14653
intro 14654
gen 14655
mp 1859 3152 14656
intro 14657
dne 14658
mp 14636 3152 14659
intro 14660
gen 14661
mp 1862 12835 14662
intro 14663
dne 14664
mp 1904 3152 14665
intro 14666
= 5 5
imp 206 14668
+ 59 17
= 14670 17
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 201 14675
imp 14676 89
imp 332 14677
imp 14678 89
imp 14669 14679
imp 14680 89
spec 1902 5 3152
intro 4158
mp 14669 3152 14683
mp 14678 14684 12898
intro 14685
mp 14681 14682 14686
intro 14687
mp 1904 3152 14688
intro 14689
mp 207 14667 14690
intro 14691
dne 14692
gen 14693
gen 14694
mp 1906 14633 14695
intro 14696
mp 1869 3152 12931
mp 510 3152 12925
spec 1872 5 3152
mp 1856 3152 12294
intro 14701
dne 14702
mp 1854 14700 14703
intro 14704
mp 1874 14699 14705
intro 14706
intro 14707
mp 1878 14698 14708
intro 14709
intro 14710
gen 14711
gen 14712
gen 14713
gen 14714
mp 1886 14697 14715
intro 14716
spec 425 1 3152
mp 332 14718 3152
imp 12068 89
all 14720
imp 14721 89
imp 12081 89
all 14723
imp 14724 89
subst 1888 5 208 3152 4158
+ 12637 5
= 14727 142
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 3051 14732
imp 14733 89
imp 14734 89
all 14735
spec 403 1 3152
spec 402 17 14737
+ 3548 1
= 14739 282
imp 14740 89
imp 11712 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
= 7 650
imp 14750 89
all 14751
imp 14752 89
+ 655 1
= 14754 599
imp 14755 89
imp 14753 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
spec 14762 1 3152
imp 673 14729
imp 14766 89
spec 14744 5 3152
mp 673 3152 3152
mp 14728 14769 3152
intro 14770
mp 14767 14768 14771
intro 14772
mp 14746 14765 14773
intro 14774
mp 14764 3152 14775
intro 14776
gen 14777
mp 14730 3152 14778
intro 14779
dne 14780
intro 14781
mp 14731 3152 3152
intro 14783
intro 14784
mp 14733 3152 14785
intro 14786
dne 14787
mp 14731 14782 14788
intro 14789
mp 3051 3152 3152
intro 14791
intro 14792
mp 14733 3152 14793
intro 14794
dne 14795
mp 3051 14790 14796
intro 14797
mp 14734 14798 3152
mp 14749 3152 14799
intro 14800
gen 14801
mp 14736 14738 14802
intro 14803
dne 14804
subst 14725 208 5 14726 14805
mp 14722 3152 14806
intro 14807
gen 14808
mp 211 14719 14809
intro 14810
dne 14811
intro 14812
gen 14813
gen 14814
mp 1866 14717 14815
intro 14816
mp 102 3152 11347
spec 92 1 3152
mp 92 3152 14819
gen 4093
mp 1845 14820 14821
intro 14822
mp 1848 14818 14823
intro 14824
gen 14825
mp 1852 14817 14826
intro 14827
spec 229 1 3152
spec 228 0 14829
mp 1840 14830 3152
mp 112 14831 12829
intro 14832
gen 14833
mp 1842 14828 14834
intro 14835
intro 11058
intro 14837
gen 14838
intro 14839
gen 14840
gen 14841
mp 1837 14836 14842
intro 14843
imp 5077 1535
imp 13044 14845
spec 1821 1 3152
spec 1820 127 14847
spec 14846 17 14848
mp 584 14849 3152
mp 2013 14850 3152
mp 503 6850 14851
mp 371 14852 3152
intro 14853
intro 14854
gen 14855
intro 14856
intro 14857
gen 14858
gen 14859
gen 14860
mp 1832 14844 14861
intro 14862
= 11523 17
spec 14222 59 3152
* 282 69
= 14866 1
* 6887 5
= 14868 1
= 14868 64
refl 11277
law 14871
subst 14870 1986 127 3152 14872
subst 14869 341 17 3152 14873
= 1 14868
* 282 70
= 11232 14876
* 4599 1
* 599 59
= 14878 14879
all 14880
spec 86 142 3152
spec 14881 5 14882
spec 14877 1 14883
subst 14875 11277 11523 14884 14872
subst 14867 11277 17 14874 14885
mp 14864 14865 14886
intro 14887
mp 14224 3152 14888
intro 14889
gen 14890
mp 344 3152 14891
intro 14892
dne 14893
mp 10782 3152 14894
intro 14895
gen 14896
mp 344 3152 14897
intro 14898
dne 14899
intro 14900
intro 14901
gen 14902
gen 14903
gen 14904
mp 1822 14863 14905
intro 14906
= 8893 1775
imp 14908 89
all 14909
imp 14910 89
+ 1780 648
= 17 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14911 14917
imp 14918 89
imp 14919 89
imp 1772 14920
imp 14921 89
imp 14922 89
imp 939 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 2591 2577
imp 14932 89
imp 14933 89
imp 939 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 2688 119
imp 14942 14943
imp 7281 3322
imp 14945 89
imp 14946 89
imp 939 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 7292 119
imp 14955 14956
all 14957
imp 8757 1748
imp 14959 89
imp 14960 89
imp 939 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 8768 119
imp 14969 14970
all 14971
all 14972
spec 1764 127 3152
spec 14973 183 14974
spec 14958 1 14975
spec 14944 6 14976
mp 1800 14977 3152
imp 1543 3283
all 14979
= 1628 2563
imp 14981 89
all 14982
imp 14983 89
+ 2568 386
= 17 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14984 14990
imp 14991 89
imp 14992 89
imp 2591 14993
imp 14994 89
imp 14995 89
imp 939 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 14980 15004
imp 7638 15005
imp 880 4522
all 15007
all 15008
imp 15009 1641
imp 15010 89
imp 15011 89
imp 939 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 1668 15020
imp 5664 15021
all 15022
spec 1656 127 3152
spec 15023 17 15024
spec 15006 5 15025
mp 1759 15026 3152
mp 927 15027 3152
mp 14931 14978 15028
intro 15029
mp 1802 3152 15030
imp 1772 6121
imp 15032 89
imp 15033 89
imp 939 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
spec 14944 5 14976
mp 1800 15043 3152
imp 14980 89
imp 15045 2688
imp 7638 15046
imp 15009 1610
imp 15048 89
imp 15049 89
imp 939 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 1670 15058
imp 5664 15059
all 15060
spec 1625 127 3152
spec 15061 17 15062
spec 15047 5 15063
mp 1759 15064 3152
mp 1721 15065 3152
mp 15042 15044 15066
intro 15067
mp 1804 15031 15068
intro 15069
intro 15070
intro 15071
gen 15072
gen 15073
gen 15074
gen 15075
mp 1813 14907 15076
intro 15077
imp 1800 119
imp 15042 15079
all 15080
all 15081
imp 1763 15082
all 15083
imp 5370 5907
imp 15085 89
imp 15086 89
imp 939 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 5381 119
imp 15095 15096
all 15097
all 15098
ind 1763
imp 5889 206
spec 1704 17 3152
spec 15101 1 15102
mp 5381 15103 3152
subst 1803 1 0 15104 4119
spec 15101 5 15102
mp 15095 15106 3152
subst 2098 0 1 15105 15107
intro 15108
intro 15109
gen 15110
gen 15111
mp 15099 15100 15112
imp 14980 9165
imp 15045 2098
imp 15115 89
imp 15114 15116
imp 15117 89
imp 15118 89
imp 7638 15119
imp 15120 89
imp 15121 89
all 15122
imp 9128 209
imp 9129 119
imp 15125 89
imp 15124 15126
imp 15127 89
imp 15128 89
imp 9868 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 2688 15134
imp 1324 925
all 15136
imp 15137 209
imp 15137 89
imp 15139 119
imp 15140 89
imp 15138 15141
imp 15142 89
imp 15143 89
imp 8768 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15058 15149
all 15150
spec 1734 127 3152
spec 15151 17 15152
spec 15135 5 15153
mp 15042 15154 3152
imp 10285 89
imp 15156 89
imp 9868 15157
imp 15158 89
imp 15159 89
all 15160
imp 9473 209
imp 9474 119
imp 15163 89
imp 15162 15164
imp 15165 89
imp 15166 89
imp 9471 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 7292 15172
imp 6239 1230
imp 15174 89
imp 15175 89
imp 939 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 6266 209
imp 6268 119
imp 15186 89
imp 15185 15187
imp 15188 89
imp 15189 89
imp 15184 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 6540 15195
all 15196
spec 1734 142 3152
spec 15197 127 15198
spec 15173 5 15199
mp 14942 15200 3152
= 127 17
mp 10285 3152 10410
intro 15203
dne 15204
mp 9129 15205 3152
subst 1868 17 1 15206 3510
imp 9102 1453
imp 15208 89
imp 15209 89
imp 939 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 9447 1426
imp 15219 89
imp 15220 89
imp 939 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 9471 2098
imp 15229 15230
imp 10677 119
imp 10325 15232
all 15233
spec 15234 5 3152
spec 15231 1 15235
mp 15218 15236 3152
mp 9868 15237 3152
subst 2098 1 17 15207 15238
imp 9128 9995
imp 9129 2097
imp 15241 89
imp 15240 15242
mp 15241 3152 3152
intro 15244
intro 15245
mp 15243 3152 15246
intro 15247
dne 15248
mp 9129 15249 3152
subst 14353 5 17 15239 15250
mp 15202 3152 15251
intro 15252
mp 10285 3152 10510
intro 15254
dne 15255
mp 9128 15256 3152
subst 1868 17 208 15257 3510
= 183 208
subst 15259 5 1 15238 4349
subst 4378 208 17 15258 15260
mp 15240 3152 3152
intro 15262
intro 15263
mp 15243 3152 15264
intro 15265
dne 15266
mp 9128 15267 3152
subst 14353 6 17 15261 15268
mp 15202 3152 15269
intro 15270
mp 9129 15253 15271
intro 15272
dne 15273
intro 15274
mp 15156 3152 3152
intro 15276
intro 15277
mp 15158 3152 15278
intro 15279
dne 15280
mp 15156 15275 15281
intro 15282
mp 9868 3152 3152
intro 15284
intro 15285
mp 15158 3152 15286
intro 15287
dne 15288
mp 9868 15283 15289
intro 15290
mp 15159 15291 3152
mp 15202 3152 15292
intro 15293
gen 15294
mp 15161 15201 15295
intro 15296
dne 15297
intro 15298
mp 15118 3152 3152
intro 15300
intro 15301
mp 15120 3152 15302
intro 15303
dne 15304
mp 15118 15299 15305
intro 15306
mp 7638 3152 3152
intro 15308
intro 15309
mp 15120 3152 15310
intro 15311
dne 15312
mp 7638 15307 15313
intro 15314
mp 15121 15315 3152
mp 37 3152 15316
intro 15317
gen 15318
mp 15123 15155 15319
intro 15320
dne 15321
intro 15322
intro 15323
gen 15324
gen 15325
intro 15326
gen 15327
mp 15084 15113 15328
gen 15329
mp 1765 15078 15330
intro 15331
imp 15123 89
imp 9128 7168
imp 9129 12356
imp 15335 89
imp 15334 15336
imp 15337 89
imp 15338 89
imp 9868 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
* 650 17
s 15345
= 7 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 5
= 127 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
imp 15359 89
all 15360
= 282 274
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 272 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
all 15371
spec 423 5 3152
spec 15372 1 15373
spec 421 127 15374
imp 9473 11365
imp 9474 14353
imp 15377 89
imp 15376 15378
imp 15379 89
imp 15380 89
imp 9471 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
spec 15384 1 3152
= 142 932
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 931 15392
imp 15393 89
= 599 274
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 272 15399
imp 15400 89
= 599 957
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 956 15406
imp 15407 89
imp 2501 15408
= 599 971
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 970 15414
imp 15415 89
imp 2503 15416
imp 15417 89
imp 15409 15418
imp 15419 89
imp 15401 15420
imp 943 15421
all 15422
all 15423
= 184 988
imp 15425 89
all 15426
imp 15427 89
+ 993 17
= 142 15429
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15428 15434
imp 15435 89
imp 15436 89
imp 15424 15437
imp 15438 89
imp 15439 89
imp 15394 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
spec 9866 17 3152
s 4360
= 319 15447
imp 15448 89
all 15449
imp 15450 89
* 1 15447
+ 15452 0
= 127 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
* 286 142
s 15461
= 952 15462
imp 15463 89
all 15464
imp 15465 89
* 1 15462
+ 15467 6
= 282 15468
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 15466 15473
imp 15474 89
imp 950 15475
= 7 15462
imp 15477 89
all 15478
imp 15479 89
+ 15467 5
= 282 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 966 15488
imp 15489 89
imp 15476 15490
imp 15491 89
imp 834 15492
imp 1211 15493
all 15494
all 15495
imp 15496 15360
imp 15497 89
imp 15498 89
imp 15460 15499
imp 15500 89
spec 15443 5 3152
mp 15460 3152 3152
= 752 1350
imp 15504 89
all 15505
imp 15506 89
= 7 471
imp 15508 89
all 15509
imp 15510 89
* 1 471
+ 15512 5
= 599 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
* 1627 282
s 15521
= 952 15522
imp 15523 89
all 15524
imp 15525 89
* 1 15522
+ 15527 6
= 599 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15526 15533
imp 15534 89
imp 10391 15535
= 7 15522
imp 15537 89
all 15538
imp 15539 89
+ 15527 5
= 599 15541
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 15540 15546
imp 15547 89
imp 10393 15548
imp 15549 89
imp 15536 15550
imp 15551 89
imp 15520 15552
imp 15507 15553
* 286 599
s 15555
= 952 15556
imp 15557 89
all 15558
imp 15559 89
* 1 15556
+ 15561 6
= 606 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15560 15567
imp 15568 89
imp 4515 15569
= 7 15556
imp 15571 89
all 15572
imp 15573 89
+ 15561 5
= 606 15575
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 15574 15580
imp 15581 89
imp 4517 15582
imp 15583 89
imp 15570 15584
imp 15585 89
imp 615 15586
imp 3289 15587
all 15588
spec 15589 5 3152
spec 15554 1 15590
= 13983 1068
imp 15592 89
all 15593
imp 15594 89
= 14037 5
imp 15596 89
all 15597
imp 15598 89
imp 15599 9009
imp 12407 15600
= 649 17
imp 15602 89
all 15603
imp 15604 89
imp 123 3479
imp 15605 15606
all 15607
spec 140 6 3152
spec 15608 599 15609
spec 15601 876 15610
mp 1211 15611 3152
spec 117 599 3152
mp 15595 15612 15613
mp 1769 15591 15614
mp 834 15615 3152
intro 15616
intro 15617
gen 15618
gen 15619
mp 15496 3152 15620
mp 15359 15621 3152
intro 15622
mp 15498 15503 15623
intro 15624
mp 15501 15502 15625
intro 15626
mp 15445 15446 15627
intro 15628
mp 9868 3152 15629
* 1773 17
s 15631
= 952 15632
imp 15633 89
all 15634
imp 15635 89
* 1 15632
+ 15637 6
= 127 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15636 15643
imp 15644 89
= 649 15632
imp 15646 89
all 15647
imp 15648 89
+ 15637 142
= 127 15650
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 15649 15655
imp 15656 89
* 2561 127
s 15658
= 1067 15659
imp 15660 89
all 15661
imp 15662 89
* 1 15659
+ 15664 282
= 142 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15663 15670
imp 15671 89
= 7 15659
imp 15673 89
all 15674
imp 15675 89
+ 15664 5
= 142 15677
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 15676 15682
imp 15683 89
imp 15684 14353
imp 15672 15685
* 3306 142
s 15687
= 184 15688
imp 15689 89
all 15690
imp 15691 89
* 1 15688
+ 15693 17
= 282 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15692 15699
imp 15700 89
= 7 15688
imp 15702 89
all 15703
imp 15704 89
+ 15693 5
= 282 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15705 15711
imp 15712 89
imp 15713 119
imp 15701 15714
all 15715
= 184 471
imp 15717 89
all 15718
imp 15719 89
+ 15512 17
= 599 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15720 15726
imp 15727 89
imp 15520 119
imp 15728 15729
all 15730
all 15731
= 606 549
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 547 15737
imp 15738 89
= 606 704
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 703 15744
imp 15745 89
imp 15746 119
imp 15739 15747
all 15748
all 15749
all 15750
spec 717 17 3152
spec 15751 5 15752
spec 15732 648 15753
spec 15716 127 15754
spec 15686 208 15755
mp 15657 15756 3152
imp 9128 15645
= 7 15632
imp 15759 89
all 15760
imp 15761 89
+ 15637 5
= 127 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15762 15768
imp 15769 89
imp 9129 15770
imp 15771 89
imp 15758 15772
= 1067 650
imp 15774 89
all 15775
imp 15776 89
= 3250 876
imp 15778 89
all 15779
imp 15780 89
* 876 127
s 15782
= 7 15783
imp 15784 89
all 15785
imp 15786 89
* 1 15783
+ 15788 5
= 142 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15787 15794
imp 15795 89
= 952 15659
imp 15797 89
all 15798
imp 15799 89
+ 15664 6
= 142 15801
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15800 15806
imp 15807 89
imp 9473 15808
imp 9474 15684
imp 15810 89
imp 15809 15811
imp 15812 89
imp 15796 15813
imp 15781 15814
imp 1769 15493
all 15816
spec 15817 142 3152
spec 15815 1 15818
spec 107 648 3152
mp 15777 15819 15820
mp 15359 15821 3152
mp 15758 3152 3152
intro 15823
intro 15824
mp 15773 15822 15825
intro 15826
dne 15827
mp 9128 15828 3152
mp 15645 15757 15829
intro 15830
mp 15334 3152 15831
spec 15686 1 15755
mp 15657 15833 3152
mp 15771 3152 3152
intro 15835
intro 15836
mp 15773 15822 15837
intro 15838
dne 15839
mp 9129 15840 3152
mp 15770 15834 15841
intro 15842
mp 15335 15832 15843
intro 15844
mp 15338 15630 15845
intro 15846
mp 15341 15387 15847
intro 15848
mp 15386 3152 15849
intro 15850
gen 15851
mp 15361 15375 15852
intro 15853
dne 15854
intro 15855
mp 1609 3152 3152
intro 15857
intro 15858
mp 1611 3152 15859
intro 15860
dne 15861
mp 1609 15856 15862
intro 15863
mp 1597 3152 3152
intro 15865
intro 15866
mp 1611 3152 15867
intro 15868
dne 15869
mp 1597 15864 15870
intro 15871
mp 1612 3152 3152
intro 15873
intro 15874
mp 1614 3152 15875
intro 15876
dne 15877
mp 1612 15872 15878
intro 15879
mp 939 3152 3152
intro 15881
intro 15882
mp 1614 3152 15883
intro 15884
dne 15885
mp 939 15880 15886
intro 15887
mp 1615 15888 3152
mp 15344 3152 15889
intro 15890
gen 15891
mp 1617 3152 15892
intro 15893
dne 15894
mp 15333 3152 15895
intro 15896
gen 15897
mp 1620 3152 15898
intro 15899
dne 15900
intro 15901
gen 15902
gen 15903
gen 15904
mp 1735 15332 15905
intro 15906
= 649 15447
imp 15908 89
all 15909
imp 15910 89
+ 15452 142
= 127 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15911 15917
imp 15918 89
= 7 15447
imp 15920 89
all 15921
imp 15922 89
+ 15452 5
= 127 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15923 15929
imp 15930 89
imp 15931 12356
imp 15919 15932
s 4362
= 184 15934
imp 15935 89
all 15936
imp 15937 89
* 1 15934
+ 15939 17
= 142 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15938 15945
imp 15946 89
= 7 15934
imp 15948 89
all 15949
imp 15950 89
+ 15939 5
= 142 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 15951 15957
imp 15958 89
imp 15959 119
imp 15947 15960
all 15961
= 599 549
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 547 15967
imp 15968 89
= 599 704
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 703 15974
imp 15975 89
imp 15976 119
imp 15969 15977
all 15978
all 15979
all 15980
spec 717 5 3152
spec 15981 1 15982
spec 715 0 15983
spec 15962 17 15984
spec 15933 0 15985
mp 1690 15986 3152
mp 939 15987 3152
intro 15988
mp 1690 3152 3152
intro 15990
intro 15991
mp 1692 3152 15992
intro 15993
dne 15994
mp 1690 15989 15995
intro 15996
mp 1678 3152 3152
intro 15998
intro 15999
mp 1692 3152 16000
intro 16001
dne 16002
mp 1678 15997 16003
intro 16004
mp 1693 3152 3152
intro 16006
intro 16007
mp 1695 3152 16008
intro 16009
dne 16010
mp 1693 16005 16011
intro 16012
mp 1695 3152 15883
intro 16014
dne 16015
mp 939 16013 16016
intro 16017
mp 1696 16018 3152
mp 1867 3152 16019
intro 16020
gen 16021
mp 1698 3152 16022
intro 16023
dne 16024
mp 1887 3152 16025
intro 16026
gen 16027
mp 1701 3152 16028
intro 16029
dne 16030
intro 16031
gen 16032
gen 16033
mp 1705 15907 16034
intro 16035
imp 1621 89
all 16037
imp 16038 89
imp 1660 16039
all 16040
imp 1702 89
all 16042
imp 16043 89
ind 1660
spec 16042 0 3152
spec 1567 1 3152
mp 1567 16046 16047
intro 16048
mp 16044 16045 16049
imp 1800 89
all 16051
imp 16052 89
spec 16051 1 3152
imp 1721 1800
imp 1719 16055
imp 880 2508
all 16057
all 16058
imp 16059 1610
imp 16060 89
imp 16061 89
imp 939 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 1547 16070
imp 5608 16071
all 16072
spec 1625 17 3152
spec 16073 5 16074
spec 16056 1 16075
mp 1591 16076 3152
mp 1594 16077 3152
mp 1621 16054 16078
intro 16079
mp 16053 3152 16080
intro 16081
spec 16051 208 3152
= 1628 1775
imp 16084 89
all 16085
imp 16086 89
+ 1780 386
= 17 16088
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 16087 16093
imp 16094 89
imp 16095 89
imp 1772 16096
imp 16097 89
imp 16098 89
imp 939 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 927 16107
imp 1719 16108
imp 16059 1641
imp 16110 89
imp 16111 89
imp 939 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 1545 16120
imp 5608 16121
all 16122
spec 1656 17 3152
spec 16123 5 16124
spec 16109 1 16125
mp 1591 16126 3152
mp 1593 16127 3152
mp 1652 16083 16128
intro 16129
mp 16053 3152 16130
intro 16131
mp 1594 16082 16132
intro 16133
dne 16134
mp 16053 3152 16135
intro 16136
gen 16137
mp 1659 3152 16138
intro 16139
dne 16140
intro 16141
gen 16142
mp 16041 16050 16143
gen 16144
mp 1662 16036 16145
intro 16146
+ 1773 1
= 16148 2563
imp 16149 89
all 16150
imp 16151 89
+ 2568 650
= 17 16153
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 16152 16158
imp 16159 89
imp 16160 89
imp 2591 16161
imp 16162 89
imp 16163 89
imp 939 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
= 7 468
imp 16173 89
all 16174
imp 16175 89
* 1 468
+ 16177 5
= 599 16178
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 16176 16183
imp 16184 89
imp 16185 281
imp 2557 16186
all 16187
all 16188
imp 16189 89
imp 16160 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 615 281
imp 3289 16198
all 16199
all 16200
imp 16201 89
imp 6212 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
= 810 779
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 776 16215
imp 16216 89
imp 16217 281
imp 770 16218
all 16219
all 16220
imp 16221 89
imp 766 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
all 16230
all 16231
spec 802 5 3152
spec 16232 1 16233
spec 800 386 16234
spec 16210 183 16235
+ 2561 1
= 16237 3308
imp 16238 89
all 16239
imp 16240 89
+ 3313 876
= 17 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16241 16247
imp 16248 89
imp 16249 89
imp 7281 16250
imp 16251 89
imp 16252 89
imp 939 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
+ 3306 1
= 16262 3408
imp 16263 89
all 16264
imp 16265 89
+ 3413 1068
= 17 16267
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 16266 16272
imp 16273 89
imp 16274 89
imp 9132 16275
imp 16276 89
imp 16277 89
imp 939 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 9473 16160
= 1067 2563
imp 16288 89
all 16289
imp 16290 89
+ 2568 282
= 17 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16291 16297
imp 16298 89
imp 9474 16299
imp 16300 89
imp 16287 16301
imp 16302 89
= 127 932
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 931 16308
imp 16309 89
= 282 957
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 956 16315
imp 16316 89
imp 4515 16317
= 282 971
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 970 16323
imp 16324 89
imp 4517 16325
imp 16326 89
imp 16318 16327
imp 16328 89
imp 15368 16329
imp 3289 16330
all 16331
all 16332
= 127 16242
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16241 16338
imp 16339 89
imp 16340 89
imp 16333 16341
imp 16342 89
imp 16343 89
imp 16310 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
spec 16284 5 3152
spec 16347 1 3152
= 319 15934
imp 16352 89
all 16353
imp 16354 89
+ 15939 0
= 142 16356
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 16355 16361
imp 16362 89
= 319 876
imp 16364 89
all 16365
imp 16366 89
= 319 1068
imp 16368 89
all 16369
imp 16370 89
* 51 142
s 16372
= 7 16373
imp 16374 89
all 16375
imp 16376 89
* 1 16373
+ 16378 5
= 282 16379
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 16377 16384
imp 16385 89
imp 16386 15931
imp 16371 16387
spec 16188 0 3152
spec 16388 0 16389
spec 323 282 3152
mp 16367 16390 16391
mp 16363 16392 3152
mp 939 3152 16393
= 5 606
imp 16395 89
* 286 282
s 16397
= 952 16398
imp 16399 89
all 16400
imp 16401 89
* 1 16398
+ 16403 6
= 599 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16402 16409
imp 16410 89
= 8865 1350
imp 16412 89
all 16413
imp 16414 89
= 1628 3233
imp 16416 89
all 16417
imp 16418 89
* 1627 599
s 16420
= 7 16421
imp 16422 89
all 16423
imp 16424 89
* 1 16421
+ 16426 5
= 606 16427
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 16425 16432
imp 16433 89
* 1627 142
s 16435
= 7 16436
imp 16437 89
all 16438
imp 16439 89
* 1 16436
+ 16441 5
= 282 16442
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 16440 16447
imp 16448 89
imp 16434 16449
imp 16419 16450
imp 786 16185
imp 3388 16452
all 16453
spec 16454 6 3152
spec 16451 208 16455
= 1628 6
imp 16457 89
all 16458
imp 16459 89
imp 9009 16460
spec 190 6 3152
spec 16461 606 16462
mp 943 16463 3152
mp 16415 16456 16464
imp 2501 16411
= 7 16398
imp 16467 89
all 16468
imp 16469 89
+ 16403 5
= 599 16471
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 16470 16476
imp 16477 89
imp 2503 16478
imp 16479 89
imp 16466 16480
* 386 599
s 16482
= 7 16483
imp 16484 89
all 16485
imp 16486 89
* 1 16483
+ 16488 5
= 606 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16487 16494
imp 16495 89
imp 4513 925
all 16497
= 952 16421
imp 16499 89
all 16500
imp 16501 89
+ 16426 6
= 606 16503
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 16502 16508
imp 16509 89
imp 16498 16510
imp 16498 89
imp 16512 16434
imp 16513 89
imp 16511 16514
imp 16515 89
imp 16496 16516
imp 12432 16517
* 286 606
s 16519
= 952 16520
imp 16521 89
all 16522
imp 16523 89
* 1 16520
+ 16525 6
= 777 16526
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 16524 16531
imp 16532 89
imp 6176 16533
= 7 16520
imp 16535 89
all 16536
imp 16537 89
+ 16525 5
= 777 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16538 16544
imp 16545 89
imp 6178 16546
imp 16547 89
imp 16534 16548
imp 16549 89
imp 786 16550
imp 1407 16551
all 16552
spec 16553 5 3152
spec 16518 1 16554
mp 943 16555 3152
all 16454
imp 9287 820
all 16558
all 16559
= 752 3233
imp 16561 89
all 16562
imp 16563 89
imp 711 16496
imp 16564 16565
imp 16560 16566
s 1328
= 184 16568
imp 16569 89
all 16570
imp 16571 89
* 183 810
s 16573
= 7 16574
imp 16575 89
all 16576
imp 16577 89
* 1 16574
+ 16579 5
= 1047 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 16578 16585
imp 16586 89
imp 16587 786
imp 16572 16588
all 16589
all 16590
imp 16185 786
imp 3388 16592
imp 16591 16593
all 16594
* 183 1047
s 16596
= 7 16597
imp 16598 89
all 16599
imp 16600 89
* 1 16597
+ 16602 5
= 1248 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16601 16608
imp 16609 89
imp 16610 819
imp 598 16611
all 16612
all 16613
imp 615 819
imp 827 16615
imp 16614 16616
all 16617
all 16618
* 183 1248
s 16620
= 7 16621
imp 16622 89
all 16623
imp 16624 89
* 1 16621
+ 16626 5
= 1328 16627
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 16625 16632
imp 16633 89
= 1047 608
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 605 16639
imp 16640 89
imp 16634 16641
imp 598 16642
all 16643
all 16644
= 777 730
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 728 16650
imp 16651 89
imp 16652 16587
imp 827 16653
imp 16645 16654
all 16655
all 16656
all 16657
* 183 1328
s 16659
= 7 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 5
= 1333 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
imp 16673 615
imp 598 16674
all 16675
all 16676
imp 834 16610
imp 827 16678
imp 16677 16679
all 16680
all 16681
all 16682
all 16683
= 7791 812
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 809 16689
imp 16690 89
imp 16691 615
imp 598 16692
all 16693
all 16694
= 1328 608
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 605 16700
imp 16701 89
imp 834 16702
imp 827 16703
imp 16695 16704
all 16705
all 16706
all 16707
all 16708
all 16709
spec 843 282 3152
spec 16710 142 16711
spec 16684 127 16712
spec 16658 17 16713
spec 16619 1068 16714
spec 16595 5 16715
spec 16567 1 16716
mp 16557 16717 3152
mp 2557 16718 3152
mp 281 16719 3152
mp 16185 16556 16720
mp 16466 3152 3152
intro 16722
intro 16723
mp 16481 16721 16724
intro 16725
dne 16726
mp 2501 16727 3152
mp 16411 16465 16728
intro 16729
mp 2502 3152 16730
spec 16451 1 16455
mp 16415 16732 16464
mp 16479 3152 3152
intro 16734
intro 16735
mp 16481 16721 16736
intro 16737
dne 16738
mp 2503 16739 3152
mp 16478 16733 16740
intro 16741
mp 2504 16731 16742
intro 16743
intro 16744
= 25 777
imp 16746 89
all 16747
imp 16748 89
imp 2099 9009
imp 136 16750
spec 225 5 3152
spec 16751 606 16752
= 752 6
imp 16754 89
all 16755
imp 16756 89
imp 16757 136
spec 355 5 3152
spec 16758 606 16759
mp 2557 16760 3152
mp 16749 16753 16761
mp 16396 16762 3152
mp 943 16745 16763
mp 2507 3152 16764
intro 16765
imp 4513 1823
all 16767
* 951 142
s 16769
= 8865 16770
imp 16771 89
all 16772
imp 16773 89
* 1 16770
+ 16775 183
= 282 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16774 16781
imp 16782 89
imp 16768 16783
imp 16768 89
= 184 16770
imp 16786 89
all 16787
imp 16788 89
+ 16775 17
= 282 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16789 16795
imp 16796 89
imp 16785 16797
imp 16798 89
imp 16784 16799
imp 16800 89
subst 1888 5 606 3152 4158
imp 2499 924
imp 4513 16803
all 16804
* 9291 142
s 16806
= 952 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 6
= 282 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16805 16820
imp 16805 89
= 7 16807
imp 16823 89
all 16824
imp 16825 89
+ 16812 5
= 282 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
imp 16822 16834
imp 16835 89
imp 16821 16836
imp 16837 89
* 1350 127
s 16839
= 7 16840
imp 16841 89
all 16842
imp 16843 89
* 1 16840
+ 16845 5
= 142 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16844 16851
imp 16852 89
= 12707 16840
imp 16854 89
all 16855
imp 16856 89
+ 16845 606
= 142 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16857 16863
imp 16864 89
* 3233 142
s 16866
= 1351 16867
imp 16868 89
all 16869
imp 16870 89
* 1 16867
+ 16872 777
= 282 16873
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 16871 16878
imp 16879 89
= 7 16867
imp 16881 89
all 16882
imp 16883 89
+ 16872 5
= 282 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 16884 16890
imp 16891 89
imp 16892 12738
imp 16880 16893
* 1352 282
s 16895
= 184 16896
imp 16897 89
all 16898
imp 16899 89
* 1 16896
+ 16901 17
= 599 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16900 16907
imp 16908 89
= 7 16896
imp 16910 89
all 16911
imp 16912 89
+ 16901 5
= 599 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16913 16919
imp 16920 89
imp 16921 119
imp 16909 16922
all 16923
= 184 16483
imp 16925 89
all 16926
imp 16927 89
+ 16488 17
= 606 16929
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
imp 16928 16934
imp 16935 89
imp 16496 119
imp 16936 16937
all 16938
all 16939
= 777 549
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
imp 547 16945
imp 16946 89
= 777 704
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 703 16952
imp 16953 89
imp 16954 119
imp 16947 16955
all 16956
all 16957
all 16958
spec 717 127 3152
spec 16959 17 16960
spec 16940 606 16961
spec 16924 599 16962
spec 16894 1 16963
= 12707 3923
imp 16965 89
all 16966
imp 16967 89
* 1 3923
+ 16969 606
= 599 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16968 16975
imp 16976 89
= 1351 1350
imp 16978 89
all 16979
imp 16980 89
+ 3233 1
= 16982 3233
imp 16983 89
all 16984
imp 16985 89
* 3233 599
s 16987
= 7 16988
imp 16989 89
all 16990
imp 16991 89
* 1 16988
+ 16993 5
= 606 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16992 16999
imp 17000 89
imp 17001 16892
imp 16986 17002
spec 16454 606 3152
spec 17003 599 17004
spec 107 1068 3152
mp 16981 17005 17006
mp 16977 17007 3152
mp 16865 16964 17008
= 184 512
imp 17010 89
all 17011
imp 17012 89
* 1 512
+ 17014 17
= 282 17015
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
imp 17013 17020
imp 17021 89
subst 17022 5 606 3152 3152
mp 16853 17009 17023
subst 16838 599 1 17024 3152
subst 16801 606 5 16802 17025
mp 2507 3152 17026
intro 17027
mp 16396 16766 17028
intro 17029
dne 17030
intro 17031
intro 17032
gen 17033
gen 17034
mp 2591 3152 17035
mp 16160 17036 3152
intro 17037
mp 16163 16394 17038
intro 17039
mp 16166 16351 17040
intro 17041
mp 16349 16350 17042
intro 17043
intro 17044
mp 16287 3152 4066
mp 9473 3152 3152
intro 17047
dne 17048
intro 17049
mp 16300 17046 17050
intro 17051
mp 16303 17045 17052
intro 17053
mp 16189 3152 3152
intro 17055
intro 17056
mp 16191 3152 17057
intro 17058
dne 17059
mp 16189 17054 17060
intro 17061
mp 16160 3152 3152
intro 17063
intro 17064
mp 16191 3152 17065
intro 17066
dne 17067
mp 16160 17062 17068
intro 17069
mp 16192 17070 3152
mp 16286 3152 17071
intro 17072
gen 17073
mp 16194 3152 17074
intro 17075
dne 17076
mp 16261 3152 17077
intro 17078
gen 17079
mp 16197 16236 17080
intro 17081
dne 17082
intro 17083
mp 766 3152 3152
intro 17085
intro 17086
mp 1581 3152 17087
intro 17088
dne 17089
mp 766 17084 17090
intro 17091
mp 1580 3152 3152
intro 17093
intro 17094
mp 1581 3152 17095
intro 17096
dne 17097
mp 1580 17092 17098
intro 17099
mp 1582 3152 3152
intro 17101
intro 17102
mp 1584 3152 17103
intro 17104
dne 17105
mp 1582 17100 17106
intro 17107
mp 1584 3152 15883
intro 17109
dne 17110
mp 939 17108 17111
intro 17112
mp 1585 17113 3152
mp 16172 3152 17114
intro 17115
gen 17116
mp 1587 3152 17117
intro 17118
dne 17119
mp 14931 3152 17120
intro 17121
gen 17122
mp 1590 3152 17123
intro 17124
dne 17125
intro 17126
intro 17127
gen 17128
gen 17129
gen 17130
mp 1657 16147 17131
intro 17132
imp 16299 89
imp 2591 17134
imp 17135 89
imp 17136 89
imp 939 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 16299 16190
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
spec 16210 17 16235
= 3250 3308
imp 17154 89
all 17155
imp 17156 89
+ 3313 599
= 17 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17157 17163
imp 17164 89
imp 17165 89
imp 7281 17166
imp 17167 89
imp 17168 89
imp 939 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
= 12707 3408
imp 17178 89
all 17179
imp 17180 89
+ 3413 606
= 17 17182
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 17181 17187
imp 17188 89
imp 17189 89
imp 9132 17190
imp 17191 89
imp 17192 89
imp 939 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
= 127 17158
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17157 17206
imp 17207 89
imp 17208 89
imp 16333 17209
imp 17210 89
imp 17211 89
imp 16310 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
spec 17199 5 3152
spec 17215 1 3152
mp 16299 17036 3152
intro 17220
mp 17136 16394 17221
intro 17222
mp 17139 17219 17223
intro 17224
mp 17217 17218 17225
intro 17226
intro 17227
mp 16287 3152 17050
mp 16300 17229 4066
intro 17230
mp 16303 17228 17231
intro 17232
mp 17146 3152 17057
intro 17234
dne 17235
mp 16189 17233 17236
intro 17237
mp 16299 3152 3152
intro 17239
intro 17240
mp 17146 3152 17241
intro 17242
dne 17243
mp 16299 17238 17244
intro 17245
mp 17147 17246 3152
mp 17201 3152 17247
intro 17248
gen 17249
mp 17149 3152 17250
intro 17251
dne 17252
mp 17177 3152 17253
intro 17254
gen 17255
mp 17152 17153 17256
intro 17257
dne 17258
intro 17259
mp 766 17260 17090
intro 17261
mp 1580 17262 17098
intro 17263
mp 1582 17264 17106
intro 17265
mp 939 17266 17111
intro 17267
mp 1585 17268 3152
mp 17145 3152 17269
intro 17270
gen 17271
mp 1587 3152 17272
intro 17273
dne 17274
mp 15042 3152 17275
intro 17276
gen 17277
mp 1590 3152 17278
intro 17279
dne 17280
intro 17281
intro 17282
gen 17283
gen 17284
gen 17285
mp 1626 17133 17286
intro 17287
= 0 932
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 931 17293
imp 17294 89
= 0 274
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
imp 272 17300
imp 17301 89
= 0 957
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 956 17307
imp 17308 89
imp 2467 17309
imp 2467 89
= 0 971
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 970 17316
imp 17317 89
imp 17311 17318
imp 17319 89
imp 17310 17320
imp 17321 89
imp 17302 17322
imp 266 17323
all 17324
all 17325
imp 17295 89
imp 17326 17327
imp 17328 89
imp 17329 89
imp 17295 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
spec 1565 0 3152
* 51 0
s 17337
= 319 17338
imp 17339 89
all 17340
imp 17341 89
* 1 17338
+ 17343 0
= 0 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
imp 17342 17349
imp 17350 89
* 183 0
s 17352
= 7 17353
imp 17354 89
all 17355
imp 17356 89
* 1 17353
+ 17358 5
= 0 17359
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 17357 17364
imp 17365 89
* 286 0
s 17367
= 952 17368
imp 17369 89
all 17370
imp 17371 89
* 1 17368
+ 17373 6
= 0 17374
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 17372 17379
imp 17380 89
imp 1593 17381
= 7 17368
imp 17383 89
all 17384
imp 17385 89
+ 17373 5
= 0 17387
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 17386 17392
imp 17393 89
imp 1594 17394
imp 17395 89
imp 17382 17396
imp 17397 89
imp 17366 17398
imp 266 17399
all 17400
all 17401
imp 17351 89
imp 17402 17403
imp 17404 89
imp 17405 89
imp 17351 17406
imp 17407 89
spec 17333 0 3152
+ 51 0
= 17410 17338
spec 17340 0 3152
= 17410 1
= 1 17338
= 17338 208
mul0 51
law 17416
refl 17338
law 17418
subst 17415 17337 0 17417 17419
subst 17414 17338 51 17420 17419
add0 51
law 17422
subst 17413 51 17338 17421 17423
mp 17411 17412 17424
intro 17425
mp 17342 3152 17426
* 0 17338
+ 17428 0
= 0 17429
spec 17346 0 3152
= 1 17429
= 17429 1
+ 0 0
add0 0
law 17435
= 17429 5449
= 17428 1
* 0 51
spec 49 51 3152
= 17428 48
refl 17428
law 17442
subst 17441 17338 51 17420 17443
subst 17438 17439 0 17440 17444
refl 17429
law 17446
subst 17437 17428 0 17445 17447
subst 17433 17434 0 17436 17448
subst 17432 17429 0 17449 17447
mp 17430 17431 17450
intro 17451
mp 17348 17427 17452
intro 17453
mp 17351 3152 17454
= 184 17
imp 17456 89
all 17457
imp 17458 89
spec 196 5 3152
= 2 17
imp 17461 89
all 17462
imp 17463 89
= 752 0
imp 17465 89
all 17466
imp 17467 89
imp 112 9009
imp 17468 17469
spec 15608 0 15609
spec 17470 5 17471
mp 266 17472 3152
spec 112 5 3152
mp 17464 17473 17474
mp 17459 17460 17475
intro 17476
dne 17477
intro 17478
intro 17479
gen 17480
gen 17481
mp 17402 3152 17482
mp 17351 17483 17454
intro 17484
mp 17405 17455 17485
intro 17486
mp 17408 17409 17487
intro 17488
mp 17335 17336 17489
intro 17490
gen 17491
mp 1568 17288 17492
intro 17493
= 12061 17
imp 17495 89
all 17496
imp 17497 89
= 128 163
imp 17499 89
all 17500
imp 17501 89
= 143 161
imp 17503 89
all 17504
imp 17505 89
= 162 5
imp 17507 89
all 17508
imp 17509 89
imp 17510 722
imp 17506 17511
imp 123 14333
imp 14262 17513
all 17514
spec 140 17 3152
spec 17515 70 17516
spec 17512 5 17517
= 143 1986
imp 17519 89
all 17520
imp 17521 89
imp 332 17522
spec 362 17 3152
spec 17523 1 17524
mp 332 17525 12834
mp 17502 17518 17526
imp 13294 17510
spec 125 70 3152
spec 17528 5 17529
mp 1532 17530 3152
mp 17498 17527 17531
intro 17532
= 163 341
subst 17534 1 0 3152 11027
subst 13294 7114 0 12115 17535
subst 2098 70 0 17536 13307
mp 1887 3152 17537
intro 17538
mp 207 17533 17539
mp 132 3152 17540
intro 17541
gen 17542
mp 1534 3152 17543
intro 17544
dne 17545
intro 17546
intro 17547
gen 17548
gen 17549
mp 1539 17494 17550
intro 17551
imp 4463 1084
imp 17553 89
imp 17554 89
imp 939 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 1211 3349
all 17564
all 17565
imp 17566 1230
imp 17567 89
imp 17568 89
imp 262 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
+ 51 1391
= 12014 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17577 17585
imp 17563 17586
imp 14980 17587
imp 770 1193
all 17589
all 17590
imp 17591 864
imp 17592 89
imp 17593 89
imp 262 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
= 13237 1170
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17602 17609
imp 4549 17610
imp 9128 17611
all 17612
imp 9239 6183
all 17614
all 17615
imp 17616 9272
imp 17617 89
imp 17618 89
imp 939 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
= 1147 1035
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 875 17634
imp 17627 17635
imp 15137 17636
all 17637
all 17638
mp 1523 3152 3152
intro 17640
intro 17641
mp 1525 3152 17642
intro 17643
dne 17644
mp 1031 3152 3152
intro 17646
intro 17647
mp 1522 17645 17648
intro 17649
dne 17650
spec 1030 127 17651
spec 17639 17 17652
spec 17613 5 17653
spec 17588 1 17654
intro 17655
gen 17656
gen 17657
gen 17658
gen 17659
mp 1531 17552 17660
intro 17661
imp 883 1610
imp 17663 89
imp 17664 89
imp 262 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 921 17676
all 17677
imp 266 3067
all 17679
all 17680
imp 17681 1691
imp 17682 89
imp 17683 89
imp 262 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
ind 921
spec 17693 51 3152
spec 317 1 3152
mp 317 17697 17698
intro 17699
mp 17695 17696 17700
imp 1769 3349
all 17702
all 17703
imp 17704 1789
imp 17705 89
imp 17706 89
imp 262 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
spec 17716 5417 3152
+ 5173 1
= 17720 1775
imp 17721 89
all 17722
imp 17723 89
+ 1780 5172
= 17 17725
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
imp 17724 17730
imp 17731 89
imp 17732 89
imp 17704 17733
imp 17734 89
imp 17735 89
imp 262 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17577 17744
imp 880 1193
all 17746
all 17747
+ 5210 1
= 17749 889
imp 17750 89
all 17751
imp 17752 89
+ 894 5209
= 17 17754
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 17753 17759
imp 17760 89
imp 17761 89
imp 17748 17762
imp 17763 89
imp 17764 89
imp 262 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17602 17773
all 17774
spec 917 17 3152
spec 17775 5 17776
spec 17745 1 17777
mp 875 17778 3152
mp 914 17719 17779
intro 17780
mp 17718 3152 17781
intro 17782
gen 17783
mp 920 3152 17784
intro 17785
dne 17786
intro 17787
gen 17788
mp 17678 17701 17789
gen 17790
mp 923 17662 17791
intro 17792
+ 5542 1
= 17794 1775
imp 17795 89
all 17796
imp 17797 89
+ 1780 5479
= 17 17799
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 17798 17804
imp 17805 89
imp 17806 89
imp 17704 17807
imp 17808 89
imp 17809 89
imp 262 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 2557 1193
all 17819
all 17820
s 2838
+ 17822 1
= 17823 2563
imp 17824 89
all 17825
imp 17826 89
+ 2568 2838
= 17 17828
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
imp 17827 17833
imp 17834 89
imp 17835 89
imp 17821 17836
imp 17837 89
imp 17838 89
imp 262 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17835 16190
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
spec 16210 2214 16235
imp 3289 1063
all 17856
all 17857
s 5470
+ 17859 1
= 17860 3308
imp 17861 89
all 17862
imp 17863 89
+ 3313 5470
= 17 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17864 17870
imp 17871 89
imp 17872 89
imp 17858 17873
imp 17874 89
imp 17875 89
imp 262 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 3388 1264
all 17885
all 17886
* 606 810
s 17888
+ 17889 1
= 17890 3408
imp 17891 89
all 17892
imp 17893 89
+ 3413 17888
= 17 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 17894 17900
imp 17901 89
imp 17902 89
imp 17887 17903
imp 17904 89
imp 17905 89
imp 262 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
= 127 255
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 253 17919
imp 17920 89
= 282 1055
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 1054 17926
imp 17927 89
imp 15368 17928
imp 3289 17929
all 17930
all 17931
= 127 17865
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 17864 17937
imp 17938 89
imp 17939 89
imp 17932 17940
imp 17941 89
imp 17942 89
imp 17921 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
spec 17912 5 3152
spec 17946 1 3152
= 247 15934
imp 17951 89
all 17952
imp 17953 89
+ 15939 51
= 142 17955
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 17954 17960
imp 17961 89
spec 16388 51 16389
mp 16367 17963 16391
mp 17962 17964 3152
mp 262 3152 17965
= 1180 16398
imp 17967 89
all 17968
imp 17969 89
+ 16403 1178
= 599 17971
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 17970 17976
imp 17977 89
spec 16451 13761 16455
mp 16415 17979 16464
= 1050 16421
imp 17981 89
all 17982
imp 17983 89
+ 16426 1048
= 606 17985
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
imp 17984 17990
imp 17991 89
imp 16496 17992
imp 12432 17993
= 1251 16520
imp 17995 89
all 17996
imp 17997 89
+ 16525 1249
= 777 17999
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 17998 18004
imp 18005 89
imp 786 18006
imp 1407 18007
all 18008
spec 18009 5 3152
spec 17994 1 18010
mp 943 18011 3152
mp 16185 18012 16720
mp 17978 17980 18013
intro 18014
mp 943 18015 16763
mp 1192 3152 18016
intro 18017
* 17 1047
s 18019
+ 18020 1
= 18021 16770
imp 18022 89
all 18023
imp 18024 89
+ 16775 18019
= 282 18026
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 18025 18031
imp 18032 89
= 1050 16807
imp 18034 89
all 18035
imp 18036 89
+ 16812 1048
= 282 18038
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 18037 18043
imp 18044 89
subst 18045 599 1 17024 3152
subst 18033 606 5 16802 18046
mp 1192 3152 18047
intro 18048
mp 16396 18018 18049
intro 18050
dne 18051
intro 18052
intro 18053
gen 18054
gen 18055
mp 17821 3152 18056
mp 17835 18057 3152
intro 18058
mp 17838 17966 18059
intro 18060
mp 17841 17950 18061
intro 18062
mp 17948 17949 18063
intro 18064
intro 18065
mp 17848 3152 17057
intro 18067
dne 18068
mp 16189 18066 18069
intro 18070
mp 17835 3152 3152
intro 18072
intro 18073
mp 17848 3152 18074
intro 18075
dne 18076
mp 17835 18071 18077
intro 18078
mp 17849 18079 3152
mp 17914 3152 18080
intro 18081
gen 18082
mp 17851 3152 18083
intro 18084
dne 18085
mp 17884 3152 18086
intro 18087
gen 18088
mp 17854 17855 18089
intro 18090
dne 18091
intro 18092
mp 865 3152 17087
intro 18094
dne 18095
mp 766 18093 18096
intro 18097
mp 863 3152 3152
intro 18099
intro 18100
mp 865 3152 18101
intro 18102
dne 18103
mp 863 18098 18104
intro 18105
mp 866 3152 3152
intro 18107
intro 18108
mp 868 3152 18109
intro 18110
dne 18111
mp 866 18106 18112
intro 18113
mp 262 3152 3152
intro 18115
intro 18116
mp 868 3152 18117
intro 18118
dne 18119
mp 262 18114 18120
intro 18121
mp 869 18122 3152
mp 17847 3152 18123
intro 18124
gen 18125
mp 871 3152 18126
intro 18127
dne 18128
mp 17818 3152 18129
intro 18130
gen 18131
mp 874 3152 18132
intro 18133
dne 18134
intro 18135
gen 18136
gen 18137
gen 18138
mp 918 17793 18139
intro 18140
* 386 606
s 18142
= 7 18143
imp 18144 89
all 18145
imp 18146 89
* 1 18143
+ 18148 5
= 777 18149
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 18147 18154
imp 18155 89
imp 18156 89
all 18157
imp 819 89
all 18159
imp 18160 89
= 1047 274
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 272 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
all 18171
spec 423 599 3152
spec 18172 282 18173
spec 18161 5 18174
= 184 18143
imp 18176 89
all 18177
imp 18178 89
+ 18148 17
= 777 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18179 18185
imp 18186 89
* 648 777
s 18188
= 7 18189
imp 18190 89
all 18191
imp 18192 89
* 1 18189
+ 18194 5
= 810 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18193 18200
imp 18201 89
* 648 599
s 18203
= 184 18204
imp 18205 89
all 18206
imp 18207 89
* 1 18204
+ 18209 17
= 606 18210
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
imp 18208 18215
imp 18216 89
= 7 18204
imp 18218 89
all 18219
imp 18220 89
+ 18209 5
= 606 18222
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
imp 18221 18227
imp 18228 89
imp 18229 119
imp 18217 18230
s 5255
= 184 18232
imp 18233 89
all 18234
imp 18235 89
* 1 18232
+ 18237 17
= 777 18238
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
imp 18236 18243
imp 18244 89
= 7 18232
imp 18246 89
all 18247
imp 18248 89
+ 18237 5
= 777 18250
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 18249 18255
imp 18256 89
imp 18257 119
imp 18245 18258
all 18259
* 386 777
s 18261
= 184 18262
imp 18263 89
all 18264
imp 18265 89
* 1 18262
+ 18267 17
= 810 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18266 18273
imp 18274 89
= 7 18262
imp 18276 89
all 18277
imp 18278 89
+ 18267 5
= 810 18280
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
imp 18279 18285
imp 18286 89
imp 18287 119
imp 18275 18288
all 18289
all 18290
= 1047 549
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 547 18296
imp 18297 89
= 1047 704
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 703 18303
imp 18304 89
imp 18305 119
imp 18298 18306
all 18307
all 18308
all 18309
spec 717 282 3152
spec 18310 142 18311
spec 18291 17 18312
spec 18260 1 18313
spec 18231 5 18314
= 752 142
imp 18316 89
all 18317
imp 18318 89
= 649 282
imp 18320 89
all 18321
imp 18322 89
imp 18202 18229
imp 18323 18324
imp 770 16588
all 18326
spec 18327 17 3152
spec 18325 1 18328
mp 18319 18329 3152
mp 18156 18330 3152
mp 15520 18315 18331
mp 15728 18332 3152
subst 18202 1 5 18333 3152
mp 18187 3152 18334
intro 18335
gen 18336
mp 18158 18175 18337
intro 18338
dne 18339
intro 18340
intro 18341
intro 18342
gen 18343
gen 18344
gen 18345
gen 18346
gen 18347
gen 18348
gen 18349
mp 844 18141 18350
intro 18351
imp 451 371
imp 332 18353
all 18354
+ 282 17
+ 18356 1
= 18357 5
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 18355 18362
imp 18363 89
imp 18364 89
imp 332 18365
imp 18366 89
imp 18367 89
all 18368
+ 5617 1
= 18370 5
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 374 18375
imp 18376 89
imp 18377 89
imp 332 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
spec 384 128 3152
spec 18383 5 18384
imp 819 281
imp 1211 18386
all 18387
all 18388
imp 18389 89
imp 1747 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 786 737
imp 770 18399
all 18400
all 18401
imp 18402 89
all 18403
= 8 282
imp 18405 89
all 18406
imp 18407 89
imp 18408 371
imp 332 18409
all 18410
imp 819 737
imp 1211 18412
all 18413
all 18414
imp 18415 89
all 18416
imp 18417 89
imp 8886 18418
imp 18411 18419
imp 332 18420
= 13983 5
imp 18422 89
all 18423
imp 18424 89
imp 16587 737
imp 598 18426
all 18427
all 18428
imp 18429 89
all 18430
imp 18431 89
imp 18425 18432
imp 374 18433
imp 332 18434
all 18435
= 1248 608
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 605 18441
imp 18442 89
imp 18443 737
imp 598 18444
all 18445
all 18446
imp 18447 89
all 18448
imp 18449 89
imp 15599 18450
imp 374 18451
imp 332 18452
all 18453
all 18454
spec 750 142 3152
spec 18455 127 18456
spec 18436 17 18457
spec 18421 1 18458
mp 332 18459 3152
mp 18355 18460 3152
= 6333 18356
imp 18462 89
all 18463
imp 18464 89
= 6345 5617
imp 18466 89
all 18467
imp 18468 89
imp 18374 8886
imp 18469 18470
= 13983 17
imp 18472 89
all 18473
imp 18474 89
imp 123 18425
imp 18475 18476
all 18477
spec 140 142 3152
spec 18478 6387 18479
spec 18471 1 18480
= 6387 6387
spec 18463 5 3152
refl 6387
law 18484
mp 18482 18483 18485
intro 18486
mp 18465 18481 18487
mp 18361 18488 3152
mp 14333 18461 18489
imp 16587 281
imp 943 18491
all 18492
all 18493
imp 18494 89
imp 4417 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
* 650 127
s 18504
= 649 18505
imp 18506 89
all 18507
imp 18508 89
* 1 18505
+ 18510 142
= 5 18511
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 18509 18516
imp 18517 89
= 142 16178
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 16176 18523
imp 18524 89
= 127 16178
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 16176 18530
imp 18531 89
imp 18525 18532
imp 1211 18533
all 18534
all 18535
imp 18536 89
imp 18518 18537
imp 18538 89
imp 18539 89
all 18540
imp 18408 503
imp 332 18542
all 18543
imp 12613 584
imp 332 18545
all 18546
* 876 142
s 18548
= 184 18549
imp 18550 89
all 18551
imp 18552 89
* 1 18549
+ 18554 17
= 5 18555
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18553 18560
imp 18561 89
= 282 608
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 605 18567
imp 18568 89
imp 18569 622
imp 943 18570
all 18571
all 18572
imp 18573 89
imp 18562 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 367 18579
imp 18547 18580
imp 580 18581
imp 367 455
imp 332 18583
all 18584
= 5 15721
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 15720 18590
imp 18591 89
= 599 779
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 776 18597
imp 18598 89
= 127 779
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
imp 776 18604
imp 18605 89
imp 18599 18606
imp 598 18607
all 18608
all 18609
imp 18610 89
imp 18592 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 451 18616
imp 18585 18617
imp 447 18618
all 18619
spec 638 1 3152
spec 637 5 18621
spec 18620 127 18622
spec 18582 17 18623
mp 328 18624 3152
mp 18544 18625 3152
= 18370 17
imp 18627 89
all 18628
imp 18629 89
= 128 5617
imp 18631 89
all 18632
imp 18633 89
= 143 5620
imp 18635 89
all 18636
imp 18637 89
+ 5620 1
= 18639 5
imp 18640 89
all 18641
imp 18642 89
imp 18643 722
imp 18638 18644
spec 17515 18356 17516
spec 18645 5 18646
+ 17 282
= 18648 18356
spec 18632 282 3152
spec 3582 282 3583
mp 18649 18650 18651
intro 18652
mp 18634 18647 18653
mp 18630 18654 3152
mp 132 18626 18655
imp 16610 281
imp 1046 18657
all 18658
all 18659
imp 18660 89
imp 4475 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
spec 18667 1 3152
imp 819 18532
imp 1211 18671
all 18672
all 18673
imp 18674 89
imp 18518 18675
imp 18676 89
spec 18498 17 3152
mp 18518 3152 3152
= 282 16489
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 16487 18684
imp 18685 89
= 142 16489
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 16487 18691
imp 18692 89
imp 18686 18693
imp 12407 18694
= 282 779
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 776 18700
imp 18701 89
imp 18599 18702
imp 1046 18703
all 18704
spec 18705 5 3152
spec 18695 1 18706
mp 1211 18707 3152
* 386 810
s 18709
= 7 18710
imp 18711 89
all 18712
imp 18713 89
* 1 18710
+ 18715 5
= 1047 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 18714 18721
imp 18722 89
imp 18723 18686
imp 12407 18724
imp 16610 18599
imp 1046 18726
all 18727
spec 18728 5 3152
spec 18725 1 18729
mp 1211 18730 3152
mp 819 18731 3152
mp 18525 18708 18732
intro 18733
intro 18734
gen 18735
gen 18736
mp 18674 18679 18737
intro 18738
mp 18677 18678 18739
intro 18740
mp 18500 18670 18741
intro 18742
intro 18743
mp 18536 3152 3152
intro 18745
intro 18746
mp 18538 3152 18747
intro 18748
dne 18749
mp 18536 18744 18750
intro 18751
intro 18679
intro 18753
mp 18538 3152 18754
intro 18755
dne 18756
mp 18518 18752 18757
intro 18758
mp 18539 18759 3152
mp 18669 3152 18760
intro 18761
gen 18762
mp 18541 18656 18763
intro 18764
dne 18765
mp 18503 3152 18766
intro 18767
gen 18768
mp 18404 18490 18769
intro 18770
dne 18771
intro 18772
mp 18361 3152 3152
intro 18774
intro 18775
mp 18363 3152 18776
intro 18777
dne 18778
mp 18361 18773 18779
intro 18780
mp 18355 3152 3152
intro 18782
intro 18783
mp 18363 3152 18784
intro 18785
dne 18786
mp 18355 18781 18787
intro 18788
mp 18364 3152 3152
intro 18790
intro 18791
mp 18366 3152 18792
intro 18793
dne 18794
mp 18364 18789 18795
intro 18796
mp 332 3152 3152
intro 18798
intro 18799
mp 18366 3152 18800
intro 18801
dne 18802
mp 332 18797 18803
intro 18804
mp 18367 18805 3152
mp 18398 3152 18806
intro 18807
gen 18808
mp 18369 18385 18809
intro 18810
dne 18811
gen 18812
gen 18813
gen 18814
gen 18815
mp 803 18352 18816
intro 18817
imp 786 18532
imp 2141 18819
all 18820
all 18821
imp 18822 89
all 18823
imp 18824 89
imp 367 18825
all 18826
spec 18826 5 3152
mp 11593 18828 11619
intro 18829
= 184 648
imp 18831 89
all 18832
imp 18833 89
imp 18834 18819
all 18835
all 18836
imp 18837 89
all 18838
imp 18839 89
imp 510 18840
imp 18826 18841
all 18842
imp 266 738
all 18844
all 18845
imp 18846 89
all 18847
imp 18848 89
imp 17464 18849
ind 18826
imp 16185 17302
imp 266 18852
all 18853
all 18854
spec 18847 0 3152
mp 18855 18856 17482
intro 18857
intro 18858
mp 18850 18851 18859
mp 367 3152 3152
= 184 650
imp 18862 89
all 18863
imp 18864 89
imp 819 622
imp 18865 18866
all 18867
all 18868
imp 18869 89
all 18870
imp 18871 89
imp 16496 89
all 18873
imp 786 89
all 18875
imp 18876 89
= 810 274
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 272 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
all 18887
spec 423 282 3152
spec 18888 142 18889
spec 18877 5 18890
imp 16587 18606
imp 880 18892
all 18893
all 18894
imp 18895 89
all 18896
imp 18897 89
= 184 5391
imp 18899 89
all 18900
imp 18901 89
* 1 5391
+ 18903 17
= 5 18904
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
imp 18902 18909
imp 18910 89
imp 18702 18606
imp 770 18912
all 18913
all 18914
imp 18915 89
imp 18911 18916
imp 18917 89
imp 18918 89
all 18919
imp 18408 1543
imp 332 18921
all 18922
* 650 599
s 18924
= 184 18925
imp 18926 89
all 18927
imp 18928 89
* 1 18925
+ 18930 17
= 5 18931
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 18929 18936
imp 18937 89
= 599 812
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 809 18943
imp 18944 89
= 127 812
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
imp 809 18950
imp 18951 89
imp 18945 18952
imp 1211 18953
all 18954
all 18955
imp 18956 89
imp 18938 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18408 18962
imp 18923 18963
imp 11774 18964
imp 367 1666
imp 332 18966
all 18967
= 5 18180
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18179 18973
imp 18974 89
= 606 16580
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
imp 16578 18980
imp 18981 89
= 127 16580
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 16578 18987
imp 18988 89
imp 18982 18989
imp 598 18990
all 18991
all 18992
imp 18993 89
imp 18975 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 12613 18999
imp 18968 19000
imp 1386 19001
all 19002
= 777 608
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
imp 605 19008
imp 19009 89
imp 19010 622
imp 598 19011
all 19012
all 19013
imp 19014 89
imp 594 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 367 19020
imp 587 19021
imp 580 19022
all 19023
all 19024
spec 638 5 3152
spec 19025 127 19026
spec 19003 17 19027
spec 18965 1 19028
mp 447 19029 3152
= 8 606
imp 19031 89
all 19032
imp 19033 89
imp 19034 1543
imp 332 19035
spec 19036 1 3152
mp 332 19037 3152
= 143 599
imp 19039 89
all 19040
imp 19041 89
imp 14333 123
imp 11699 19043
spec 140 1 3152
spec 139 127 19045
spec 19044 282 19046
mp 451 19047 3152
mp 19042 19048 3152
mp 12613 19038 19049
intro 19050
intro 19051
gen 19052
mp 458 19030 19053
= 13983 142
imp 19055 89
all 19056
imp 19057 89
imp 15599 123
imp 16749 19059
spec 139 599 19045
spec 19060 127 19061
* 648 606
s 19063
= 7 19064
imp 19065 89
all 19066
imp 19067 89
* 1 19064
+ 19069 5
= 777 19070
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 19068 19075
imp 19076 89
= 8 777
imp 19078 89
all 19079
imp 19080 89
imp 19077 19081
= 8 810
imp 19083 89
all 19084
imp 19085 89
imp 819 19086
all 19087
= 8 1047
imp 19089 89
all 19090
imp 19091 89
imp 18168 19092
all 19093
all 19094
spec 643 599 3152
spec 19095 282 19096
spec 19088 17 19097
spec 19082 1 19098
mp 16496 19099 3152
mp 19034 19062 19100
mp 19058 19101 3152
mp 451 19054 19102
imp 16610 18952
imp 1769 19104
all 19105
all 19106
imp 19107 89
all 19108
imp 19109 89
spec 19108 1 3152
= 5 282
imp 19112 89
= 752 606
imp 19114 89
all 19115
imp 19116 89
= 599 18280
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 18279 19122
imp 19123 89
= 142 18280
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 18279 19129
imp 19130 89
imp 19124 19131
imp 19117 19132
= 282 16580
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 16578 19138
imp 19139 89
imp 18982 19140
imp 943 19141
all 19142
spec 19143 5 3152
spec 19133 1 19144
mp 770 19145 3152
* 386 1047
s 19147
= 7 19148
imp 19149 89
all 19150
imp 19151 89
* 1 19148
+ 19153 5
= 1248 19154
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
imp 19152 19159
imp 19160 89
imp 19161 19124
imp 19117 19162
imp 16634 18982
imp 943 19164
all 19165
spec 19166 5 3152
spec 19163 1 19167
mp 770 19168 3152
mp 16587 19169 3152
mp 18702 19146 19170
intro 19171
spec 16751 282 16752
spec 16758 282 16759
mp 880 19174 3152
mp 11704 19173 19175
mp 19113 19176 3152
mp 770 19172 19177
mp 18606 3152 19178
intro 19179
* 6 777
s 19181
= 184 19182
imp 19183 89
all 19184
imp 19185 89
* 1 19182
+ 19187 17
= 142 19188
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
imp 19186 19193
imp 19194 89
subst 1888 5 282 3152 4158
* 876 810
s 19197
= 7 19198
imp 19199 89
all 19200
imp 19201 89
* 1 19198
+ 19203 5
= 1047 19204
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 19202 19209
imp 19210 89
* 1068 777
s 19212
= 7 19213
imp 19214 89
all 19215
imp 19216 89
* 1 19213
+ 19218 5
= 142 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 19217 19224
imp 19225 89
= 649 19198
imp 19227 89
all 19228
imp 19229 89
+ 19203 142
= 1047 19231
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 19230 19236
imp 19237 89
* 1068 1047
s 19239
= 1067 19240
imp 19241 89
all 19242
imp 19243 89
* 1 19240
+ 19245 282
= 1248 19246
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 19244 19251
imp 19252 89
= 7 19240
imp 19254 89
all 19255
imp 19256 89
+ 19245 5
= 1248 19258
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 19257 19263
imp 19264 89
imp 19265 14353
imp 19253 19266
* 1350 1248
s 19268
= 184 19269
imp 19270 89
all 19271
imp 19272 89
* 1 19269
+ 19274 17
= 1328 19275
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 19273 19280
imp 19281 89
= 7 19269
imp 19283 89
all 19284
imp 19285 89
+ 19274 5
= 1328 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19286 19292
imp 19293 89
imp 19294 119
imp 19282 19295
all 19296
* 386 1328
s 19298
= 184 19299
imp 19300 89
all 19301
imp 19302 89
* 1 19299
+ 19304 17
= 1333 19305
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
imp 19303 19310
imp 19311 89
= 7 19299
imp 19313 89
all 19314
imp 19315 89
+ 19304 5
= 1333 19317
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19316 19322
imp 19323 89
imp 19324 119
imp 19312 19325
all 19326
all 19327
= 7791 549
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 547 19333
imp 19334 89
= 7791 704
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 703 19340
imp 19341 89
imp 19342 119
imp 19335 19343
all 19344
all 19345
all 19346
spec 717 810 3152
spec 19347 777 19348
spec 19328 282 19349
spec 19297 127 19350
spec 19267 1 19351
mp 19238 19352 3152
mp 19211 19353 3152
subst 19226 127 1 19354 3152
intro 19355
* 6 1047
s 19357
= 184 19358
imp 19359 89
all 19360
imp 19361 89
* 1 19358
+ 19363 17
= 1248 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19362 19369
imp 19370 89
refl 282
law 19372
subst 4449 282 5 19196 19373
subst 19371 5 282 19374 3152
mp 19211 19356 19375
subst 19195 282 5 19196 19376
mp 18606 3152 19377
intro 19378
mp 19113 19180 19379
intro 19380
dne 19381
intro 19382
intro 19383
gen 19384
gen 19385
mp 18895 19111 19386
intro 19387
intro 19388
mp 18915 3152 3152
intro 19390
intro 19391
mp 18917 3152 19392
intro 19393
dne 19394
mp 18915 19389 19395
intro 19396
mp 18911 3152 3152
intro 19398
intro 19399
mp 18917 3152 19400
intro 19401
dne 19402
mp 18911 19397 19403
intro 19404
mp 18918 19405 3152
mp 19110 3152 19406
intro 19407
gen 19408
mp 18920 19103 19409
intro 19410
dne 19411
mp 18898 3152 19412
intro 19413
gen 19414
mp 18874 18891 19415
intro 19416
dne 19417
mp 18872 3152 19418
intro 19419
gen 19420
mp 18824 18861 19421
intro 19422
dne 19423
intro 19424
= 25 183
imp 19426 89
all 19427
imp 19428 89
imp 201 123
imp 19429 19430
spec 139 208 19045
spec 19431 17 19432
mp 117 19433 9018
mp 510 19434 3152
mp 367 19425 19435
intro 19436
intro 19437
gen 19438
mp 18843 18860 19439
mp 18827 18830 19440
intro 19441
intro 19442
intro 19443
gen 19444
gen 19445
gen 19446
gen 19447
mp 751 18818 19448
intro 19449
+ 557 5
= 19451 282
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 703 19456
imp 19457 89
+ 557 17
= 19459 282
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
imp 547 19464
imp 19465 89
= 752 5391
imp 19467 89
all 19468
imp 19469 89
* 5391 1
+ 19471 127
= 19472 599
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19470 19477
imp 19478 89
= 7 5391
imp 19480 89
all 19481
imp 19482 89
+ 19471 5
= 19484 599
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
imp 19483 19489
imp 19490 89
imp 19491 2098
imp 19479 19492
* 18925 1
+ 19494 17
= 19495 606
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 18929 19500
imp 19501 89
= 7 18925
imp 19503 89
all 19504
imp 19505 89
+ 19494 5
= 19507 606
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
imp 19506 19512
imp 19513 89
imp 19514 119
imp 19502 19515
all 19516
= 674 777
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 673 19522
imp 19523 89
= 392 777
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 390 19529
imp 19530 89
imp 19531 119
imp 19524 19532
all 19533
all 19534
spec 693 142 3152
spec 19535 267 19536
spec 19517 5 19537
spec 19493 1 19538
+ 18903 5
= 599 19540
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 19483 19545
imp 19546 89
imp 19547 19491
* 601 1
+ 19549 5
= 19550 606
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 605 19555
imp 19556 89
imp 615 19557
all 19558
= 777 274
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 272 19564
imp 19565 89
= 406 777
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 272 19571
imp 19572 89
imp 19566 19573
all 19574
all 19575
spec 698 142 3152
spec 19576 127 19577
spec 19559 17 19578
spec 19548 5 19579
mp 556 19580 3152
mp 19466 19539 19581
spec 19548 1 19579
mp 711 19583 3152
mp 19458 19582 19584
intro 19585
intro 19586
gen 19587
gen 19588
gen 19589
gen 19590
gen 19591
mp 718 19450 19592
intro 19593
mp 272 3152 3152
intro 19595
intro 19596
mp 280 3152 19597
intro 19598
dne 19599
mp 272 3152 19600
mp 278 3152 3152
intro 19602
intro 19603
mp 280 3152 19604
intro 19605
dne 19606
spec 19461 1 3152
* 515 5
+ 19609 17
= 19610 1
subst 4347 142 274 3152 4352
= 19610 42
= 557 548
spec 66 268 3152
spec 19614 1 19615
refl 406
law 19617
subst 19613 405 273 19616 19618
subst 19611 274 142 19612 19619
mp 407 19608 19620
intro 19621
mp 19463 3152 19622
intro 19623
gen 19624
mp 277 19607 19625
intro 19626
dne 19627
mp 410 19601 19628
intro 19629
intro 19630
gen 19631
gen 19632
gen 19633
gen 19634
mp 699 19594 19635
intro 19636
imp 660 89
all 19638
+ 655 17
= 656 19640
= 6631 3581
= 142 127
imp 19642 19643
spec 12733 17 12734
spec 19644 655 19645
+ 15345 142
= 19647 1
= 599 1
+ 3133 127
+ 15345 127
= 19650 19651
= 752 650
imp 19653 89
all 19654
imp 19655 89
= 649 876
imp 19657 89
all 19658
imp 19659 89
+ 1215 127
= 19661 599
+ 3133 142
= 19663 599
imp 19664 219
imp 19662 19665
imp 19660 19666
= 1067 1068
imp 19668 89
all 19669
imp 19670 89
+ 987 142
= 19672 606
+ 3365 282
= 19674 606
imp 19675 219
imp 19673 19676
imp 19671 19677
all 19678
= 3250 1350
imp 19680 89
all 19681
imp 19682 89
+ 1069 282
= 19684 777
+ 3435 17
= 19686 777
imp 19687 219
imp 19685 19688
imp 19683 19689
all 19690
all 19691
= 649 3233
imp 19693 89
all 19694
imp 19695 89
+ 1411 127
= 19697 810
* 1350 1
+ 19699 17
= 19700 810
imp 19701 219
imp 19698 19702
imp 19696 19703
all 19704
all 19705
all 19706
all 12663
spec 668 282 3152
spec 19708 142 19709
spec 19707 17 19710
spec 19692 127 19711
spec 19679 1 19712
spec 19667 5 19713
mp 19656 19714 3152
mp 660 19715 3152
mp 657 19716 3152
mp 123 4142 19717
= 1067 876
imp 19719 89
all 19720
imp 19721 89
= 19647 599
= 19650 599
imp 19724 367
imp 19723 19725
imp 19722 19726
= 3250 1068
imp 19728 89
all 19729
imp 19730 89
+ 987 282
= 19732 606
+ 3365 142
= 19734 606
imp 19735 219
imp 19733 19736
imp 19731 19737
all 19738
= 12707 1350
imp 19740 89
all 19741
imp 19742 89
+ 1069 599
= 19744 777
imp 19745 19688
imp 19743 19746
all 19747
all 19748
spec 19707 127 19710
spec 19749 17 19750
spec 19739 5 19751
spec 19727 1 19752
mp 654 19753 3152
mp 657 19754 3152
mp 660 19755 3152
mp 219 19718 19756
subst 1888 5 1 19757 4158
subst 1803 1 5 19758 4119
refl 19640
law 19760
subst 19652 5 1 19759 19761
= 1 19661
refl 659
law 19764
subst 19763 659 282 3152 19765
subst 19649 659 19640 19762 19766
subst 19648 282 19640 19767 3152
mp 19641 19646 19768
mp 15202 3152 19769
intro 19770
gen 19771
mp 19639 3152 19772
intro 19773
dne 19774
mp 37 3152 19775
intro 19776
gen 19777
mp 677 3152 19778
intro 19779
dne 19780
intro 19781
mp 685 3152 3152
intro 19783
intro 19784
mp 687 3152 19785
intro 19786
dne 19787
mp 685 19782 19788
intro 19789
mp 390 3152 3152
intro 19791
intro 19792
mp 687 3152 19793
intro 19794
dne 19795
mp 390 19790 19796
intro 19797
mp 688 19798 3152
intro 19799
mp 678 3152 3152
intro 19801
intro 19802
mp 680 3152 19803
intro 19804
dne 19805
mp 678 19800 19806
intro 19807
intro 14769
intro 19809
mp 680 3152 19810
intro 19811
dne 19812
mp 673 19808 19813
intro 19814
mp 681 19815 3152
intro 19816
intro 19817
gen 19818
gen 19819
gen 19820
gen 19821
mp 694 19637 19822
intro 19823
s 19647
+ 19825 1
= 19826 19647
imp 19827 89
all 19828
imp 19829 89
spec 196 656 3152
+ 19661 1
= 19832 19647
imp 19833 89
all 19834
imp 19835 89
= 19826 19661
imp 19837 89
all 19838
imp 19839 89
+ 15782 282
s 19841
+ 19842 1
* 876 17
+ 19844 142
= 19843 19845
imp 19846 89
all 19847
imp 19848 89
+ 19845 1
= 19850 5
imp 19851 89
all 19852
imp 19853 89
= 19843 5
imp 19855 89
all 19856
imp 19857 89
imp 19854 19858
imp 19849 19859
* 1068 142
+ 19861 599
s 19862
+ 19863 1
= 19864 17
imp 19865 89
all 19866
imp 19867 89
= 19864 5
imp 19869 89
all 19870
imp 19871 89
imp 123 19872
imp 19868 19873
all 19874
s 656
spec 140 19876 3152
spec 19875 659 19877
spec 19860 656 19878
+ 15345 650
+ 19880 1
= 19881 19661
imp 19882 89
all 19883
imp 19884 89
= 19826 19880
imp 19886 89
all 19887
imp 19888 89
+ 15782 876
= 19843 19890
imp 19891 89
all 19892
imp 19893 89
+ 19890 1
= 19895 5
imp 19896 89
all 19897
imp 19898 89
imp 19899 19858
imp 19894 19900
+ 655 648
spec 19875 19902 19877
spec 19901 659 19903
+ 15345 648
+ 19905 1
= 19906 19880
imp 19907 89
all 19908
imp 19909 89
= 19826 19905
imp 19911 89
all 19912
imp 19913 89
+ 15782 650
= 19843 19915
imp 19916 89
all 19917
imp 19918 89
+ 19915 1
= 19920 5
imp 19921 89
all 19922
imp 19923 89
imp 19924 19858
imp 19919 19925
+ 655 386
spec 19875 19927 19877
spec 19926 19902 19928
= 19876 19927
= 19825 1
imp 19931 19858
spec 125 19876 3152
spec 19932 19927 19933
= 1 19905
addS 655 127
law 19936
refl 19927
law 19938
subst 19935 19927 19876 19937 19939
mp 19930 19934 19940
mp 19914 19929 19941
+ 15345 1
= 19943 15345
imp 19944 89
all 19945
imp 19946 89
+ 15782 1
= 19948 15782
imp 19949 89
all 19950
imp 19951 89
+ 15782 5
= 19920 19953
imp 19954 89
all 19955
imp 19956 89
imp 3475 19957
imp 19952 19958
+ 19861 1
= 19960 19861
imp 19961 89
all 19962
imp 19963 89
+ 19861 17
+ 19965 1
+ 19861 5
= 19966 19967
imp 19968 89
all 19969
imp 19970 89
imp 123 19971
imp 19964 19972
all 19973
+ 3922 1
= 19975 127
imp 19976 89
all 19977
imp 19978 89
+ 3922 17
+ 19980 1
= 19981 150
imp 19982 89
all 19983
imp 19984 89
imp 123 19985
imp 19979 19986
all 19987
all 19988
spec 159 655 3152
spec 19989 655 19990
spec 19974 386 19991
spec 19959 648 19992
spec 107 655 3152
mp 19947 19993 19994
mp 654 19995 3152
mp 19910 19942 19996
mp 19889 19904 19997
+ 1215 1
= 19999 19661
imp 20000 89
all 20001
imp 20002 89
= 19881 1215
imp 20004 89
all 20005
imp 20006 89
= 19895 19844
imp 20008 89
all 20009
imp 20010 89
+ 19844 1
= 20012 5
imp 20013 89
all 20014
imp 20015 89
imp 20016 19899
imp 20011 20017
+ 19861 1068
+ 20019 1
= 20020 17
imp 20021 89
all 20022
imp 20023 89
= 20020 5
imp 20025 89
all 20026
imp 20027 89
imp 123 20028
imp 20024 20029
all 20030
spec 140 19902 3152
spec 20031 658 20032
spec 20018 659 20033
* 650 183
+ 20035 1
= 20036 1215
imp 20037 89
all 20038
imp 20039 89
= 19881 20035
imp 20041 89
all 20042
imp 20043 89
* 876 386
= 19895 20045
imp 20046 89
all 20047
imp 20048 89
+ 20045 1
= 20050 5
imp 20051 89
all 20052
imp 20053 89
imp 20054 19899
imp 20049 20055
* 648 6
spec 20031 20057 20032
spec 20056 658 20058
= 19902 20057
= 19880 1
imp 20061 19899
spec 125 19902 3152
spec 20062 20057 20063
= 1 20035
mulS 648 5
law 20066
refl 20057
law 20068
subst 20065 20057 19902 20067 20069
mp 20060 20064 20070
mp 20044 20059 20071
= 20050 987
imp 20073 89
all 20074
imp 20075 89
imp 9009 20076
imp 15781 20077
= 12707 1068
imp 20079 89
all 20080
imp 20081 89
* 1068 17
+ 20083 1
= 20084 1069
imp 20085 89
all 20086
imp 20087 89
imp 123 20088
imp 20082 20089
all 20090
= 1351 127
imp 20092 89
all 20093
imp 20094 89
* 1350 17
+ 20096 1
= 20097 163
imp 20098 89
all 20099
imp 20100 89
imp 123 20101
imp 20095 20102
all 20103
all 20104
spec 172 648 3152
spec 20105 648 20106
spec 20091 6 20107
spec 20078 1 20108
mp 15777 20109 15820
mp 201 20110 3152
mp 20040 20072 20111
mp 20007 20034 20112
= 659 659
spec 20001 17 3152
mp 20114 20115 19765
intro 20116
mp 20003 20113 20117
mp 19885 19998 20118
mp 19840 19879 20119
= 659 656
= 19661 1
imp 20122 19854
spec 125 659 3152
spec 20123 656 20124
= 1 19647
refl 656
law 20127
subst 20126 656 282 3152 20128
subst 20122 282 656 20129 3152
mp 20121 20125 20130
mp 19836 20120 20131
mp 19830 19831 20132
intro 20133
imp 219 89
spec 646 1 3152
spec 645 5 20136
mp 20135 20137 3152
mp 201 20134 20138
intro 20139
dne 20140
intro 20141
intro 20142
intro 20143
gen 20144
gen 20145
gen 20146
gen 20147
gen 20148
gen 20149
mp 669 19824 20150
intro 20151
imp 1803 89
spec 225 1 3152
spec 224 5 20154
mp 219 20155 14484
imp 2098 136
spec 125 5 3152
spec 20157 1 20158
subst 1803 1 5 3152 4119
mp 119 20159 20160
mp 123 3152 20161
intro 20162
mp 20153 20156 20163
intro 20164
gen 20165
gen 20166
mp 647 20152 20167
intro 20168
+ 5 273
= 20170 142
spec 11697 273 3152
* 5 515
+ 17 20173
= 20174 1
spec 4380 273 4381
subst 20175 274 142 19612 20176
mp 20171 20172 20177
intro 20178
mp 11699 3152 20179
intro 20180
gen 20181
mp 277 19607 20182
intro 20183
dne 20184
intro 20185
gen 20186
gen 20187
gen 20188
gen 20189
mp 644 20169 20190
intro 20191
s 12687
* 20193 1
* 5391 17
s 20195
= 20194 20196
imp 20197 89
all 20198
imp 20199 89
imp 2050 20200
all 20201
imp 20202 89
all 20203
imp 219 455
imp 332 20205
all 20206
* 6 599
s 20208
* 20209 1
* 16483 17
s 20211
= 20210 20212
imp 20213 89
all 20214
imp 20215 89
imp 510 20216
all 20217
imp 20218 89
all 20219
imp 20220 89
imp 20207 20221
imp 447 20222
spec 529 17 3152
spec 20223 5 20224
mp 580 20225 3152
mp 587 20226 3152
+ 18903 127
= 5 20228
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
imp 19470 20233
imp 20234 89
imp 786 18606
imp 770 20236
all 20237
all 20238
imp 20239 89
imp 20235 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
s 19609
* 514 282
+ 20247 17
* 20246 20248
+ 282 20249
= 20250 549
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
imp 547 20255
imp 20256 89
* 18925 127
s 20258
* 18924 606
+ 20260 142
* 20259 20261
+ 606 20262
= 20263 608
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 605 20268
imp 20269 89
imp 615 20270
imp 598 20271
all 20272
all 20273
imp 20274 89
imp 20257 20275
imp 20276 89
s 405
* 267 142
+ 20279 5
* 20278 20280
+ 142 20281
spec 20243 20282 3152
= 25 514
imp 20284 89
all 20285
imp 20286 89
imp 136 16757
spec 190 5 3152
spec 20288 267 20289
= 143 514
imp 20291 89
all 20292
imp 20293 89
imp 14333 136
imp 12605 20295
= 143 17
imp 20297 89
all 20298
imp 20299 89
imp 123 722
imp 20300 20301
all 20302
spec 140 5 3152
spec 20303 127 20304
spec 20296 267 20305
mp 11613 20306 3152
+ 16372 1
= 20308 514
imp 20309 89
all 20310
imp 20311 89
= 143 16372
imp 20313 89
all 20314
imp 20315 89
* 51 282
= 6333 20317
imp 20318 89
all 20319
imp 20320 89
+ 20317 1
= 20322 5
imp 20323 89
all 20324
imp 20325 89
imp 20326 14333
imp 20321 20327
= 6345 17
imp 20329 89
all 20330
imp 20331 89
imp 123 8886
imp 20332 20333
all 20334
spec 140 127 3152
spec 20335 4362 20336
spec 20328 267 20337
= 127 4362
spec 14354 4362 14355
= 1 16372
spec 56 127 3152
refl 4362
law 20343
subst 20341 4362 127 20342 20344
mp 20339 20340 20345
mp 20316 20338 20346
= 143 142
imp 20348 89
all 20349
imp 20350 89
= 20322 655
imp 20352 89
all 20353
imp 20354 89
imp 14333 20355
imp 12566 20356
= 319 650
imp 20358 89
all 20359
imp 20360 89
+ 4360 1
= 20362 1215
imp 20363 89
all 20364
imp 20365 89
imp 123 20366
imp 20361 20367
all 20368
= 20362 163
imp 20370 89
all 20371
imp 20372 89
imp 123 20373
imp 580 20374
all 20375
all 20376
spec 172 51 3152
spec 20377 183 20378
spec 20369 127 20379
spec 20357 127 20380
spec 323 17 3152
mp 12562 20381 20382
spec 107 127 3152
mp 20351 20383 20384
mp 20312 20347 20385
mp 20294 20307 20386
mp 20287 20290 20387
mp 547 3152 20388
* 1 20280
+ 20390 142
* 20391 268
+ 20392 5
= 20282 20393
spec 20252 20391 3152
s 557
* 20396 20248
+ 282 20397
* 1 20248
+ 20399 282
* 20400 515
+ 20401 17
= 20398 20402
s 19471
* 5390 599
+ 20405 5
* 20404 20406
+ 599 20407
* 1 20406
+ 20409 599
* 20410 5391
+ 20411 5
= 20408 20412
all 20413
s 19494
* 18924 17
+ 20416 5
* 20415 20417
+ 17 20418
* 1 20417
+ 20420 17
* 20421 18925
+ 20422 5
= 20419 20423
all 20424
all 20425
spec 542 267 3152
spec 20426 142 20427
spec 20414 5 20428
spec 20403 1 20429
mp 20394 20395 20430
intro 20431
mp 20254 20389 20432
intro 20433
mp 20257 3152 20434
= 19549 20262
imp 20436 89
all 20437
imp 20438 89
* 18143 1
= 20440 5
imp 20441 89
all 20442
imp 20443 89
+ 777 5
= 20445 18180
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 18179 20450
imp 20451 89
imp 20444 20452
imp 18187 20453
+ 20405 127
* 20196 20455
= 184 18189
imp 20457 89
all 20458
imp 20459 89
+ 18194 17
= 810 20461
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 20460 20466
imp 20467 89
* 18189 1
= 20469 5
imp 20470 89
all 20471
imp 20472 89
+ 810 5
= 20474 20461
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
imp 20460 20479
imp 20480 89
imp 20473 20481
imp 20468 20482
all 20483
= 184 18710
imp 20485 89
all 20486
imp 20487 89
+ 18715 17
= 1047 20489
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 20488 20494
imp 20495 89
* 18710 1
= 20497 5
imp 20498 89
all 20499
imp 20500 89
+ 1047 5
= 20502 20489
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20488 20507
imp 20508 89
imp 20501 20509
imp 20496 20510
all 20511
all 20512
= 1248 549
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
imp 547 20518
imp 20519 89
+ 1248 5
= 20521 549
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 547 20526
imp 20527 89
imp 561 20528
imp 20520 20529
all 20530
all 20531
all 20532
spec 575 599 3152
spec 20533 282 20534
spec 20513 5 20535
spec 20484 1 20536
spec 20454 20456 20537
mp 615 20538 3152
= 19549 20259
imp 20540 89
all 20541
imp 20542 89
* 876 606
s 20544
* 20545 142
s 20546
= 20440 20547
imp 20548 89
all 20549
imp 20550 89
* 20547 5
= 20440 20552
imp 20553 89
all 20554
imp 20555 89
imp 20551 20556
= 20469 17
imp 20558 89
all 20559
imp 20560 89
= 20469 69
imp 20562 89
all 20563
imp 20564 89
imp 20561 20565
all 20566
spec 352 20193 3152
spec 20567 20196 20568
spec 20557 20455 20569
* 6 606
s 20571
* 20572 1
= 20573 20547
imp 20574 89
all 20575
imp 20576 89
imp 7673 20577
spec 20578 5 3152
mp 598 20579 3152
mp 20543 20570 20580
mp 20439 20539 20581
intro 20582
intro 20583
gen 20584
gen 20585
mp 20274 20435 20586
intro 20587
mp 20277 20283 20588
intro 20589
mp 20245 3152 20590
intro 20591
gen 20592
mp 20204 20227 20593
intro 20594
dne 20595
intro 20596
intro 20597
intro 20598
gen 20599
gen 20600
gen 20601
gen 20602
mp 639 20192 20603
intro 20604
mp 547 3152 3152
intro 20606
intro 20607
mp 555 3152 20608
intro 20609
dne 20610
mp 547 3152 20611
mp 553 3152 3152
intro 20613
intro 20614
mp 555 3152 20615
intro 20616
dne 20617
+ 599 17
= 20619 20228
imp 20620 89
all 20621
imp 20622 89
= 19471 17
imp 20624 89
all 20625
+ 18930 142
= 6071 20627
imp 20628 89
all 20629
imp 20630 89
* 8 5391
+ 20632 127
= 20619 20633
spec 20629 8 3152
* 18 18925
+ 20636 142
= 3581 20637
* 5 5391
+ 20639 127
subst 4498 599 20640 3152 10230
* 17 18925
+ 20642 142
+ 20643 1
= 20644 20637
* 18925 5
= 1 20646
refl 19471
law 20648
subst 20647 19471 17 3152 20649
subst 1868 17 19471 20650 3510
+ 20643 20646
= 20652 1
* 1 4270
* 5 4270
+ 283 127
+ 20655 20656
+ 5 20657
+ 11393 20658
+ 20654 20659
+ 1 20660
= 1 20637
= 20637 1
+ 20655 283
+ 5 20664
+ 11393 20665
+ 20654 20666
+ 1 20667
+ 20668 127
* 5 9423
* 17 9423
+ 20671 13382
+ 17 20672
+ 3052 20673
+ 20670 20674
+ 5 20675
+ 20676 142
= 20677 1
+ 20667 127
+ 1 20679
+ 20675 142
+ 5 20681
= 20682 8
= 20681 1
+ 20666 127
+ 20654 20685
+ 20674 142
+ 20670 20687
+ 20670 1
= 20688 20689
= 20687 1
+ 20665 127
+ 11393 20692
+ 20673 142
+ 3052 20694
+ 3052 1
= 20695 20696
= 20694 1
+ 20664 127
+ 5 20699
+ 20672 142
+ 17 20701
= 20702 25
+ 20672 1
+ 13382 1
+ 20671 20705
= 20704 20706
* 599 606
* 127 20708
+ 20709 5
+ 20710 1
+ 20709 8
= 20711 20712
all 20713
spec 23 20655 3152
spec 20714 283 20715
spec 20707 127 20716
refl 20700
law 20718
subst 20703 20699 20657 20717 20719
+ 20673 1
+ 17 20704
= 20721 20722
= 174 7344
all 20724
spec 23 5 3152
spec 20725 20664 20726
spec 20723 127 20727
subst 20698 20700 20658 20720 20728
refl 20693
law 20730
subst 20697 20692 20658 20729 20731
+ 20674 1
+ 3052 20721
= 20733 20734
+ 13514 5
+ 20736 1
+ 13514 8
= 20737 20738
all 20739
spec 23 11393 3152
spec 20740 20665 20741
spec 20735 127 20742
subst 20691 20693 20659 20732 20743
refl 20686
law 20745
subst 20690 20685 20659 20744 20746
+ 20675 1
+ 20670 20733
= 20748 20749
* 17 20708
+ 20751 5
+ 20752 1
+ 20751 8
= 20753 20754
all 20755
spec 23 20654 3152
spec 20756 20666 20757
spec 20750 127 20758
subst 20684 20686 20660 20747 20759
refl 20680
law 20761
subst 20683 20679 20660 20760 20762
+ 20676 1
+ 5 20748
= 20764 20765
spec 22 20667 6675
spec 20766 127 20767
subst 20678 20680 20661 20763 20768
= 20637 6631
= 20636 1
+ 4270 282
+ 51 20772
* 13 20773
+ 9423 599
+ 51 20775
* 4805 20776
= 20777 1
+ 20654 11393
+ 1 20779
+ 20780 20665
+ 20670 3052
+ 5 20782
+ 20783 20673
= 20784 1
+ 20779 20665
+ 1 20786
+ 20782 20673
+ 5 20788
= 20789 8
+ 20782 1
+ 20670 20696
= 20791 20792
spec 20756 11393 20757
spec 20793 20665 20794
refl 20787
law 20796
subst 20790 20786 20667 20795 20797
+ 20783 1
+ 5 20791
= 20799 20800
spec 22 20779 6675
spec 20801 20665 20802
subst 20785 20787 20668 20798 20803
* 1 20773
* 5 20773
+ 20805 20806
* 5 20776
* 17 20776
+ 20808 20809
= 20810 1
+ 20780 20806
+ 20783 20809
= 20813 20799
= 20809 1
* 5 20772
+ 7377 20816
* 17 20775
+ 3613 20818
= 20819 1
+ 5 20816
+ 17 20818
= 20822 25
+ 9423 1
* 17 20824
+ 20671 70
= 20825 20826
* 127 8
+ 163 341
= 20828 20829
all 20830
spec 74 5 3152
spec 20831 4270 20832
spec 20827 282 20833
refl 20821
law 20835
subst 20823 20816 20664 20834 20836
+ 1 20818
= 20819 20838
spec 53 5 3152
refl 20817
law 20841
subst 20839 7377 5 20840 20842
subst 20820 20821 20665 20837 20843
* 17 319
+ 3613 70
= 20845 20846
spec 20831 51 20832
spec 20847 20772 20848
subst 20815 20817 20665 20844 20849
refl 20812
law 20851
subst 20814 20806 20665 20850 20852
+ 1 20809
= 20810 20854
= 20808 1
* 1 20772
+ 52 20857
* 5 20775
+ 7377 20859
= 20860 1
+ 1 20857
+ 5 20859
= 20863 8
* 5 20824
+ 20670 59
= 20865 20866
spec 73 4270 7387
spec 20867 282 20868
refl 20862
law 20870
subst 20864 20857 20779 20869 20871
+ 1 20859
= 20860 20873
refl 20858
law 20875
subst 20874 52 1 7380 20876
subst 20861 20862 20780 20872 20877
spec 7386 20772 7388
subst 20856 20858 20780 20878 20879
refl 20807
law 20881
subst 20855 20805 20780 20880 20882
subst 20811 20812 20781 20853 20883
* 4805 1
+ 59 70
= 20885 20886
spec 80 1 3152
spec 79 5 20888
spec 20887 20773 20889
subst 20778 20807 20781 20884 20890
subst 20778 20781 20668 20804 20891
* 13 5391
* 4805 18925
= 20894 20885
= 18925 1
+ 20772 51
+ 20775 51
= 20898 1
+ 51 282
+ 4270 20900
+ 9423 319
+ 51 20824
= 20902 20903
+ 20708 8
+ 20708 1
+ 5 20906
= 20905 20907
all 20908
spec 34 4270 3152
spec 20909 51 20910
spec 20904 282 20911
+ 4270 6377
+ 599 51
+ 9423 20914
= 20915 20824
spec 13856 51 13857
refl 20913
law 20918
subst 20916 6377 20900 20917 20919
+ 20775 1
+ 9423 6345
= 20921 20922
+ 20708 5
+ 20924 1
= 20925 20905
all 20926
spec 23 4270 3152
spec 20927 282 20928
spec 20923 51 20929
subst 20899 20913 20901 20920 20930
subst 20899 20901 20773 20912 20931
s 20772
= 1 20898
+ 20772 0
s 20935
+ 20775 0
s 20937
= 20938 208
add0 20772
law 20940
refl 20936
law 20942
subst 20939 20935 20772 20941 20943
addS 20772 0
law 20945
subst 20899 20936 20933 20944 20946
refl 20897
law 20948
subst 20934 20897 20933 20947 20949
= 18925 208
= 18924 1
* 6363 282
* 20900 599
= 20954 1
+ 282 4270
spec 13856 4270 13857
+ 20317 4270
* 51 599
+ 20959 9423
+ 1 9423
= 20960 20961
spec 56 282 3152
refl 20958
law 20964
subst 20962 20317 282 20963 20965
* 20900 1
+ 55 1016
= 20967 20968
spec 3639 142 3640
spec 20969 282 20970
subst 20955 20958 20956 20966 20971
subst 20955 20956 20772 20957 20972
= 18924 13403
= 650 1
= 1 6377
= 6377 1
+ 142 0
s 20978
= 5786 208
add0 142
law 20981
refl 20979
law 20983
subst 20980 20978 142 20982 20984
addS 142 0
law 20986
subst 20977 20979 648 20985 20987
refl 6375
law 20989
subst 20976 6375 648 20988 20990
subst 20975 6375 6363 6380 20991
refl 5390
law 20993
subst 20974 648 6363 20992 20994
subst 20952 20953 20772 20973 20995
refl 5391
law 20997
subst 20951 5390 20772 20996 20998
subst 20896 20933 20897 20950 20999
subst 20896 20897 20773 20932 21000
refl 20893
law 21002
subst 20895 5391 20773 21001 21003
= 20636 18930
refl 20632
law 21006
subst 21005 8 13 7483 21007
subst 20771 20893 20774 21004 21008
subst 20771 20774 20668 20892 21009
refl 20633
law 21011
subst 20770 20632 20668 21010 21012
subst 20663 20669 20661 20769 21013
subst 20662 20633 20661 21014 21012
+ 20658 20780
+ 13382 142
+ 20671 21017
+ 17 21018
+ 21019 20783
= 21020 1
+ 11393 20657
+ 20654 21022
+ 1 21023
+ 5 21024
+ 3052 21018
+ 20670 21026
+ 5 21027
+ 17 21028
= 21029 1
+ 5 21023
+ 1 21031
+ 17 21027
+ 5 21033
= 21034 8
= 21033 1
+ 5 21022
+ 20654 21037
+ 17 21026
+ 20670 21039
= 21040 20689
+ 17 20696
+ 3052 25
= 21042 21043
spec 7347 11393 7348
spec 21044 20657 21045
refl 21038
law 21047
subst 21041 21037 20659 21046 21048
+ 17 20689
+ 20670 25
= 21050 21051
spec 7347 20654 7348
spec 21052 21022 21053
subst 21036 21038 20660 21049 21054
refl 21032
law 21056
subst 21035 21031 20660 21055 21057
spec 32 21023 7349
subst 21030 21032 20661 21058 21059
+ 20657 20780
+ 5 21061
+ 21018 20783
+ 17 21063
= 21064 25
= 21063 1
+ 11393 20656
+ 20654 21067
+ 1 21068
+ 20655 21069
+ 3052 21017
+ 20670 21071
+ 5 21072
+ 20671 21073
= 21074 1
+ 20655 21068
+ 1 21076
+ 20671 21072
+ 5 21078
= 21079 8
= 21078 1
+ 20655 21067
+ 20654 21082
+ 20671 21071
+ 20670 21084
= 21085 20689
+ 20671 20696
+ 20671 1
+ 3052 21088
= 21087 21089
+ 20709 1
+ 5 21091
= 20712 21092
all 21093
spec 34 20655 3152
spec 21094 11393 21095
spec 21090 20656 21096
refl 21083
law 21098
subst 21086 21082 21022 21097 21099
+ 20671 20689
+ 20670 21088
= 21101 21102
spec 21094 20654 21095
spec 21103 21067 21104
subst 21081 21083 21023 21100 21105
refl 21077
law 21107
subst 21080 21076 21023 21106 21108
+ 20671 8
+ 5 21088
= 21110 21111
spec 21094 1 21095
spec 21112 21068 21113
subst 21075 21077 21024 21109 21114
+ 20656 20780
+ 20655 21116
+ 21017 20783
+ 20671 21118
= 21119 21088
= 21118 1
+ 11393 127
+ 20654 21122
+ 1 21123
+ 283 21124
+ 3052 142
+ 20670 21126
+ 5 21127
+ 13382 21128
= 21129 1
+ 283 21123
+ 1 21131
+ 13382 21127
+ 5 21133
= 21134 8
= 21133 1
+ 283 21122
+ 20654 21137
+ 13382 21126
+ 20670 21139
= 21140 20689
+ 13382 20696
+ 3052 20705
= 21142 21143
+ 5209 8
+ 5209 1
+ 5 21146
= 21145 21147
all 21148
spec 34 283 3152
spec 21149 11393 21150
spec 21144 127 21151
refl 21138
law 21153
subst 21141 21137 21067 21152 21154
+ 13382 20689
+ 20670 20705
= 21156 21157
spec 21149 20654 21150
spec 21158 21122 21159
subst 21136 21138 21068 21155 21160
refl 21132
law 21162
subst 21135 21131 21068 21161 21163
+ 13382 8
+ 5 20705
= 21165 21166
spec 21149 1 21150
spec 21167 21123 21168
subst 21130 21132 21069 21164 21169
+ 127 20780
+ 283 21171
+ 142 20783
+ 13382 21173
= 21174 20705
= 21173 1
+ 127 20779
+ 1 21177
+ 142 20782
+ 5 21179
= 21180 8
= 21179 1
+ 127 11393
+ 20654 21183
+ 142 3052
+ 20670 21185
= 21186 20689
spec 6632 11393 6633
refl 21184
law 21189
subst 21187 21183 21122 21188 21190
+ 142 20689
+ 20670 143
= 21192 21193
spec 6644 20654 6645
spec 21194 11393 21195
subst 21182 21184 21123 21191 21196
refl 21178
law 21198
subst 21181 21177 21123 21197 21199
spec 6644 1 6645
spec 6370 20779 21201
subst 21176 21178 21124 21200 21202
refl 21172
law 21204
subst 21175 21171 21124 21203 21205
+ 21017 1
+ 13382 143
= 21207 21208
+ 5209 5
+ 21210 1
= 21211 21145
all 21212
spec 23 283 3152
spec 21213 127 21214
spec 21209 20780 21215
subst 21121 21172 21125 21206 21216
subst 21121 21125 21069 21170 21217
refl 21117
law 21219
subst 21120 21116 21069 21218 21220
+ 21018 1
+ 20671 21207
= 21222 21223
spec 20714 20656 20715
spec 21224 20780 21225
subst 21066 21117 21070 21221 21226
subst 21066 21070 21024 21115 21227
refl 21062
law 21229
subst 21065 21061 21024 21228 21230
+ 21019 1
+ 17 21222
= 21232 21233
spec 20725 20657 20726
spec 21234 20780 21235
subst 21021 21062 21025 21231 21236
subst 21021 21025 20661 21060 21237
+ 20658 19471
+ 21019 20646
= 21240 21232
= 20646 1
* 20773 1
* 20776 5
= 21244 1
* 20772 1
+ 55 21246
* 20775 5
+ 248 21248
= 21249 1
+ 1 21246
+ 5 21248
= 21252 8
= 21248 1
+ 11442 1016
* 9423 5
+ 21256 4599
= 21257 1
+ 20654 1016
+ 20670 4599
= 21260 20689
= 1391 13403
spec 66 282 3152
spec 21262 1 21263
refl 21259
law 21265
subst 21261 1016 11393 21264 21266
= 21257 14504
= 21256 1
* 142 11393
* 282 3052
= 21271 1
* 8502 282
* 283 1
* 5 1016
= 21274 21275
spec 85 142 11512
spec 21276 282 21277
* 1988 282
* 1014 599
= 21280 13403
spec 11394 1 11395
refl 21279
law 21283
subst 21281 1988 8502 21282 21284
= 1 21280
spec 14881 1 14882
spec 11427 282 21287
subst 21286 21279 21270 21288 21284
subst 21272 21279 21273 21285 21289
subst 21272 21273 20654 21278 21290
* 282 4599
= 21292 1016
refl 11443
law 21294
subst 21293 1016 11393 21264 21295
* 9423 1
* 282 1391
= 21297 21298
spec 14881 282 14882
spec 21299 1 21300
subst 21269 11443 21270 21296 21301
subst 21269 21270 20654 21291 21302
refl 21255
law 21304
subst 21268 11442 20654 21303 21305
subst 21258 21259 20779 21267 21306
* 20775 1
+ 21297 1391
= 21308 21309
* 20924 1
* 20708 1
+ 21312 59
= 21311 21313
all 21314
spec 80 4270 3152
spec 21315 282 21316
spec 21310 1 21317
subst 21254 21255 20779 21307 21318
refl 21251
law 21320
subst 21253 21246 20779 21319 21321
+ 1 21248
= 21249 21323
spec 56 1 3152
refl 21247
law 21326
subst 21324 55 1 21325 21327
subst 21250 21251 20780 21322 21328
* 20776 1
+ 55 21308
= 21330 21331
spec 3639 20772 3640
spec 21332 1 21333
subst 21245 21247 20780 21329 21334
= 20646 64
subst 21336 5391 20773 21001 20649
subst 21242 21243 20780 21335 21337
refl 21239
law 21339
subst 21241 19471 20780 21338 21340
+ 1 20646
= 20652 21342
= 20643 1
= 20643 6631
= 20642 1
= 20642 70
refl 20639
law 21348
subst 21347 5391 20773 21001 21349
subst 21346 20806 20665 20850 21350
refl 20640
law 21352
subst 21345 20639 20665 21351 21353
subst 21344 20692 20658 20729 21354
+ 20640 19471
refl 21356
law 21357
subst 21343 20640 20658 21355 21358
subst 20653 21239 21016 21341 21359
subst 20653 21016 20661 21238 21360
subst 20653 20661 20633 21015 21361
subst 20645 19471 17 20651 21362
subst 20638 20640 599 20641 21363
mp 20634 20635 21364
intro 21365
mp 20631 3152 21366
intro 21367
gen 21368
mp 20626 3152 21369
intro 21370
dne 21371
mp 20623 3152 21372
intro 21373
gen 21374
mp 552 20618 21375
intro 21376
dne 21377
mp 566 20612 21378
intro 21379
intro 21380
intro 21381
gen 21382
gen 21383
gen 21384
gen 21385
gen 21386
mp 576 20605 21387
intro 21388
* 753 2083
+ 127 21390
= 21391 1
* 1 5420
* 127 127
* 17 21394
* 1 21395
+ 17 2219
+ 5 21397
+ 21396 21398
+ 11495 21399
+ 21393 21400
+ 64 21401
* 5 2083
+ 21403 127
* 21404 648
+ 21405 17
= 1 21406
= 21406 1
+ 21396 21397
+ 11495 21409
+ 21393 21410
+ 64 21411
+ 21412 5
* 5 2214
* 142 142
* 127 21415
* 5 21416
+ 127 2846
+ 21417 21418
+ 11398 21419
+ 21414 21420
+ 4332 21421
+ 21422 17
= 21423 1
+ 21411 5
+ 64 21425
+ 21421 17
+ 4332 21427
= 21428 7457
= 21427 1
+ 21410 5
+ 21393 21431
+ 21420 17
+ 21414 21433
+ 21414 1
= 21434 21435
= 21433 1
+ 21409 5
+ 11495 21438
+ 21419 17
+ 11398 21440
+ 11398 1
= 21441 21442
= 21440 1
+ 21397 5
+ 21396 21445
+ 21418 17
+ 21417 21447
+ 21417 1
= 21448 21449
= 21447 1
+ 5 2219
+ 17 21452
+ 127 25
+ 17 128
= 21454 21455
spec 6371 5 6372
spec 21456 2219 21457
+ 17 7498
+ 2846 17
+ 127 21460
= 21461 128
+ 2846 1
+ 1 2846
= 21463 21464
spec 15 2219 3152
spec 21465 5 21466
refl 21459
law 21468
subst 21462 7498 21452 21467 21469
+ 21418 1
+ 127 21463
= 21471 21472
spec 6390 2219 6391
spec 21473 5 21474
subst 21451 21459 21453 21470 21475
subst 21451 21453 21398 21458 21476
refl 21446
law 21478
subst 21450 21445 21398 21477 21479
+ 21419 1
+ 21417 21471
= 21481 21482
* 282 282
* 142 21484
* 17 21485
+ 21486 5
+ 21487 1
+ 21486 8
= 21488 21489
all 21490
spec 23 21396 3152
spec 21491 21397 21492
spec 21483 5 21493
subst 21444 21446 21399 21480 21494
refl 21439
law 21496
subst 21443 21438 21399 21495 21497
+ 21420 1
+ 11398 21481
= 21499 21500
* 17 4270
+ 21502 5
+ 21503 1
+ 21502 8
= 21504 21505
all 21506
spec 23 11495 3152
spec 21507 21409 21508
spec 21501 5 21509
subst 21437 21439 21400 21498 21510
refl 21432
law 21512
subst 21436 21431 21400 21511 21513
+ 21421 1
+ 21414 21499
= 21515 21516
* 17 884
+ 21518 5
+ 21519 1
+ 21518 8
= 21520 21521
all 21522
spec 23 21393 3152
spec 21523 21410 21524
spec 21517 5 21525
subst 21430 21432 21401 21514 21526
refl 21426
law 21528
subst 21429 21425 21401 21527 21529
+ 21422 1
+ 4332 21515
= 21531 21532
spec 7501 21411 7502
spec 21533 5 21534
subst 21424 21426 21402 21530 21535
= 21406 42
= 21405 1
+ 11495 17
+ 64 21539
* 21540 3609
+ 11398 127
+ 4332 21542
* 21543 6363
= 21544 1
+ 64 21393
+ 21546 21410
+ 4332 21414
+ 21548 1
+ 4332 21435
= 21549 21550
spec 7501 21393 7502
spec 21551 21410 21552
* 64 3609
* 21539 3609
+ 21554 21555
* 4332 6363
* 21542 6363
+ 21557 21558
= 21559 1
+ 21546 21555
+ 21548 21558
= 21562 21549
= 21558 1
+ 11495 21396
+ 21565 21397
+ 11398 21417
+ 21567 1
+ 11398 21449
= 21568 21569
spec 21507 21396 21508
spec 21570 21397 21571
* 11495 3609
* 17 3609
+ 21573 21574
* 11398 6363
* 127 6363
+ 21576 21577
= 21578 1
+ 21565 21574
+ 21567 21577
= 21581 21568
= 21577 1
+ 3613 2219
+ 3615 2846
= 21585 21464
refl 21584
law 21587
subst 21586 3613 17 3621 21588
* 127 319
+ 3615 341
= 21590 21591
= 6881 6886
all 21593
spec 74 17 3152
spec 21594 51 21595
spec 21592 127 21596
subst 21583 21584 21397 21589 21597
refl 21580
law 21599
subst 21582 21574 21397 21598 21600
+ 1 21577
= 21578 21602
= 21576 1
* 11495 51
* 11495 127
+ 21605 21606
* 11398 51
* 11398 142
+ 21608 21609
= 21610 1
+ 11495 21606
+ 11398 21609
= 21613 21442
= 21609 1
* 2219 127
* 1 21616
* 2846 142
* 5 21618
= 21619 59
spec 11564 127 11565
refl 21617
law 21622
subst 21620 21616 21395 21621 21623
* 11398 1
* 5 11562
= 21625 21626
spec 85 2219 11512
spec 21627 127 21628
subst 21615 21617 21396 21624 21629
refl 21612
law 21631
subst 21614 21606 21396 21630 21632
+ 1 21609
= 21610 21634
spec 53 11495 3152
refl 21607
law 21637
subst 21635 21605 11495 21636 21638
subst 21611 21612 21565 21633 21639
* 11398 319
+ 21608 21625
= 21641 21642
* 21502 8
* 21502 5
* 21502 1
+ 21645 21646
= 21644 21647
all 21648
spec 74 11495 3152
spec 21649 51 21650
spec 21643 127 21651
subst 21604 21607 21565 21640 21652
refl 21575
law 21654
subst 21603 21573 21565 21653 21655
subst 21579 21580 21566 21601 21656
* 21542 1
+ 21625 341
= 21658 21659
* 21503 1
+ 21646 59
= 21661 21662
all 21663
spec 80 11495 3152
spec 21664 17 21665
spec 21660 3609 21666
subst 21564 21575 21566 21657 21667
subst 21564 21566 21410 21572 21668
refl 21561
law 21670
subst 21563 21555 21410 21669 21671
+ 1 21558
= 21559 21673
= 21557 1
* 64 51
* 64 127
+ 21676 21677
* 4332 51
* 4332 142
+ 21679 21680
= 21681 1
+ 64 21677
+ 4332 21680
= 21684 7457
* 4332 1
* 5 70
= 21686 21687
spec 85 5 11512
spec 21688 127 21689
refl 21683
law 21691
subst 21685 21677 21393 21690 21692
+ 1 21680
= 21681 21694
spec 53 64 3152
refl 21678
law 21697
subst 21695 21676 64 21696 21698
subst 21682 21683 21546 21693 21699
* 4332 319
+ 21679 21686
= 21701 21702
* 2219 8
* 2219 5
+ 21705 11534
= 21704 21706
all 21707
spec 74 64 3152
spec 21708 51 21709
spec 21703 127 21710
subst 21675 21678 21546 21700 21711
refl 21556
law 21713
subst 21674 21554 21546 21712 21714
subst 21560 21561 21547 21672 21715
* 21543 1
+ 21686 21658
= 21717 21718
* 7498 1
+ 11534 59
= 21720 21721
all 21722
spec 80 64 3152
spec 21723 21539 21724
spec 21719 3609 21725
subst 21545 21556 21547 21716 21726
subst 21545 21547 21412 21553 21727
* 21540 386
* 21543 648
= 21730 21717
= 648 1
= 1 6375
= 6375 1
= 20979 208
refl 3591
law 21736
subst 21735 3590 127 12112 21737
addS 127 0
law 21739
subst 21734 3591 386 21738 21740
refl 3585
law 21742
subst 21733 3585 386 21741 21743
subst 21732 3585 3609 6669 21744
refl 21729
law 21746
subst 21731 386 3609 21745 21747
* 1 648
= 21405 21749
= 21404 1
+ 64 11495
+ 21752 17
+ 4332 11398
+ 21754 1
+ 4332 21442
= 21755 21756
spec 7501 11495 7502
spec 21757 17 21758
= 21404 3581
= 21403 1
* 1 21452
* 5 25
+ 4332 59
= 21763 21764
spec 73 5 7387
spec 21765 2219 21766
= 21403 59
= 2083 1
= 2083 42
refl 532
law 21771
subst 21770 436 2219 11504 21772
subst 21769 7498 21452 21467 21773
refl 535
law 21775
subst 21768 532 21452 21774 21776
subst 21761 21762 21752 21767 21777
refl 536
law 21779
subst 21760 535 21752 21778 21780
subst 21751 21753 21540 21759 21781
refl 537
law 21783
subst 21750 536 21540 21782 21784
subst 21538 21729 21541 21748 21785
subst 21538 21541 21412 21728 21786
refl 538
law 21788
subst 21537 537 21412 21787 21789
subst 21408 21413 21402 21536 21790
subst 21407 538 21402 21791 21789
+ 21396 21452
+ 11495 21793
+ 21393 21794
+ 64 21795
+ 17 21796
+ 17 2846
+ 21417 21798
+ 11398 21799
+ 21414 21800
+ 4332 21801
+ 127 21802
= 21803 1
+ 17 21795
+ 64 21805
+ 127 21801
+ 4332 21807
= 21808 7457
= 21807 1
+ 17 21794
+ 21393 21811
+ 127 21800
+ 21414 21813
= 21814 21435
= 21813 1
+ 17 21793
+ 11495 21817
+ 127 21799
+ 11398 21819
= 21820 21442
= 21819 1
+ 21396 21453
+ 127 21798
+ 21417 21824
= 21825 21449
refl 21823
law 21827
subst 21826 21453 21398 21458 21828
+ 127 21449
+ 21417 128
= 21830 21831
spec 6371 21396 6372
spec 21832 21452 21833
subst 21822 21823 21399 21829 21834
refl 21818
law 21836
subst 21821 21817 21399 21835 21837
+ 127 21442
+ 11398 128
= 21839 21840
spec 6371 11495 6372
spec 21841 21793 21842
subst 21816 21818 21400 21838 21843
refl 21812
law 21845
subst 21815 21811 21400 21844 21846
+ 127 21435
+ 21414 128
= 21848 21849
spec 6371 21393 6372
spec 21850 21794 21851
subst 21810 21812 21401 21847 21852
refl 21806
law 21854
subst 21809 21805 21401 21853 21855
+ 127 7457
+ 4332 128
= 21857 21858
spec 6371 64 6372
spec 21859 21795 21860
subst 21804 21806 21402 21856 21861
= 21391 128
= 21390 1
+ 1 4344
+ 51 21865
* 21866 21452
+ 5 11122
+ 51 21868
* 21869 21798
= 21870 1
+ 21393 21565
+ 64 21872
+ 21452 21873
+ 21414 21567
+ 4332 21875
+ 21798 21876
= 21877 1
+ 21396 2219
+ 11495 21879
+ 21393 21880
+ 64 21881
+ 5 21882
+ 21417 2846
+ 11398 21884
+ 21414 21885
+ 4332 21886
+ 17 21887
= 21888 1
+ 5 21881
+ 64 21890
+ 17 21886
+ 4332 21892
= 21893 7457
= 21892 1
+ 5 21880
+ 21393 21896
+ 17 21885
+ 21414 21898
= 21899 21435
= 21898 1
+ 5 21879
+ 11495 21902
+ 17 21884
+ 11398 21904
= 21905 21442
+ 17 21449
+ 21417 25
= 21907 21908
spec 7347 21396 7348
spec 21909 2219 21910
refl 21903
law 21912
subst 21906 21902 21793 21911 21913
+ 17 21442
+ 11398 25
= 21915 21916
spec 7347 11495 7348
spec 21917 21879 21918
subst 21901 21903 21794 21914 21919
refl 21897
law 21921
subst 21900 21896 21794 21920 21922
+ 17 21435
+ 21414 25
= 21924 21925
spec 7347 21393 7348
spec 21926 21880 21927
subst 21895 21897 21795 21923 21928
refl 21891
law 21930
subst 21894 21890 21795 21929 21931
+ 17 7457
= 21933 7496
spec 7347 64 7348
spec 21934 21881 21935
subst 21889 21891 21796 21932 21936
+ 2219 21873
+ 5 21938
+ 2846 21876
+ 17 21940
= 21941 25
= 21940 1
+ 2219 21872
+ 64 21944
+ 2846 21875
+ 4332 21946
= 21947 7457
= 21946 1
+ 2219 21565
+ 21393 21950
+ 2846 21567
+ 21414 21952
= 21953 21435
= 21952 1
+ 2219 21396
+ 11495 21956
+ 2846 21417
+ 11398 21958
= 21959 21442
spec 21465 21396 21466
refl 21957
law 21962
subst 21960 21956 21879 21961 21963
+ 2846 21442
+ 11398 21463
= 21965 21966
+ 4270 8
+ 4270 1
+ 5 21969
= 21968 21970
all 21971
spec 34 2219 3152
spec 21972 11495 21973
spec 21967 21396 21974
subst 21955 21957 21880 21964 21975
refl 21951
law 21977
subst 21954 21950 21880 21976 21978
+ 2846 21435
+ 21414 21463
= 21980 21981
spec 21972 21393 21973
spec 21982 21565 21983
subst 21949 21951 21881 21979 21984
refl 21945
law 21986
subst 21948 21944 21881 21985 21987
+ 2846 7457
+ 4332 21463
= 21989 21990
spec 21972 64 21973
spec 21991 21872 21992
subst 21943 21945 21882 21988 21993
refl 21939
law 21995
subst 21942 21938 21882 21994 21996
+ 21798 1
+ 17 21463
= 21998 21999
spec 20725 2219 20726
spec 22000 21873 22001
subst 21878 21939 21883 21997 22002
subst 21878 21883 21796 21937 22003
* 51 21452
* 21865 21452
+ 22005 22006
* 51 21798
* 21868 21798
+ 22008 22009
= 22010 1
+ 21452 22006
+ 21798 22009
= 22013 21998
= 22009 1
+ 21393 21396
+ 21752 22016
+ 21414 21417
+ 21754 22018
= 22019 1
+ 11495 22016
+ 64 22021
+ 11398 22018
+ 4332 22023
= 22024 7457
+ 11398 21435
+ 21414 21442
= 22026 22027
+ 21502 1
+ 5 22029
= 21505 22030
all 22031
spec 34 11495 3152
spec 22032 21393 22033
spec 22028 21396 22034
refl 22022
law 22036
subst 22025 22021 21872 22035 22037
spec 21757 22016 21758
subst 22020 22022 21873 22038 22039
* 4344 21452
+ 21762 22041
* 5 21798
* 11122 21798
+ 22043 22044
= 22045 1
+ 21752 22041
+ 21754 22044
= 22048 21755
= 22044 1
* 4344 5
* 4344 2219
+ 22051 22052
* 11122 17
* 11122 2846
+ 22054 22055
= 22056 1
+ 21393 22052
+ 21414 22055
= 22059 21435
= 22055 1
* 127 2219
* 1 22062
* 142 2846
* 5 22064
= 22065 59
= 22064 1
* 436 127
* 2082 142
= 22069 8502
refl 22068
law 22071
subst 22070 436 2219 11504 22072
= 1 22069
* 142 341
= 11482 22075
spec 11428 17 11429
spec 22076 127 22077
subst 22074 22068 22062 22078 22072
subst 22067 22068 21616 22073 22079
subst 22067 21616 21395 21621 22080
refl 22063
law 22082
subst 22066 22062 21395 22081 22083
spec 11511 2219 11513
subst 22061 22063 21396 22084 22085
refl 22058
law 22087
subst 22060 22052 21396 22086 22088
+ 1 22055
= 22056 22090
= 22054 1
* 1 163
* 5 161
= 22094 59
refl 22093
law 22096
subst 22095 163 5420 8505 22097
spec 11511 5 11513
subst 22092 22093 21393 22098 22099
refl 22053
law 22101
subst 22091 22051 21393 22100 22102
subst 22057 22058 22016 22089 22103
* 11122 25
+ 22054 11509
= 22105 22106
* 2209 8
* 2209 5
* 2209 1
+ 22109 22110
= 22108 22111
all 22112
spec 74 4344 3152
spec 22113 5 22114
spec 22107 2219 22115
subst 22050 22053 22016 22104 22116
refl 22047
law 22118
subst 22049 22041 22016 22117 22119
+ 1 22044
= 22045 22121
refl 22042
law 22123
subst 22122 21762 21752 21767 22124
subst 22046 22047 22017 22120 22125
* 21868 1
+ 59 11509
= 22127 22128
spec 79 4344 20888
spec 22129 21452 22130
subst 22015 22042 22017 22126 22131
subst 22015 22017 21873 22040 22132
refl 22012
law 22134
subst 22014 22006 21873 22133 22135
+ 1 22009
= 22010 22137
= 22008 1
* 51 2219
+ 248 22140
* 51 2846
+ 4360 22142
= 22143 1
+ 5 22140
+ 17 22142
= 22146 25
spec 56 2219 3152
refl 22145
law 22149
subst 22147 22140 2219 22148 22150
+ 1 22142
= 22143 22152
refl 22141
law 22154
subst 22153 248 5 5521 22155
subst 22144 22145 21452 22151 22156
* 51 25
+ 4360 55
= 22158 22159
spec 7418 5 7419
spec 22160 2219 22161
subst 22139 22141 21452 22157 22162
refl 22007
law 22164
subst 22138 22005 21452 22163 22165
subst 22011 22012 21874 22136 22166
* 21869 1
+ 55 22127
= 22168 22169
spec 3639 21865 3640
spec 22170 21452 22171
subst 21871 22007 21874 22167 22172
subst 21871 21874 21796 22004 22173
* 21866 532
* 21869 2083
= 22176 22168
refl 22175
law 22178
subst 22177 532 21452 21774 22179
* 1 2083
= 21390 22181
= 753 1
+ 21865 51
+ 21868 51
= 22185 1
+ 51 4344
+ 1 22187
spec 6662 4344 6664
+ 4344 51
+ 1 22190
+ 11122 51
+ 5 22192
= 22193 8
+ 11122 1
+ 1 11122
= 22195 22196
spec 15 4344 3152
spec 22197 51 22198
refl 22191
law 22200
subst 22194 22190 22187 22199 22201
+ 21868 1
+ 5 22195
= 22203 22204
spec 22 4344 6675
spec 22205 51 22206
subst 22186 22191 22188 22202 22207
subst 22186 22188 21866 22189 22208
s 21865
= 1 22185
+ 21865 0
s 22212
+ 21868 0
s 22214
= 22215 208
add0 21865
law 22217
refl 22213
law 22219
subst 22216 22212 21865 22218 22220
addS 21865 0
law 22222
subst 22186 22213 22210 22221 22223
refl 22184
law 22225
subst 22211 22184 22210 22224 22226
= 753 208
= 655 1
* 6363 5
= 22230 1
+ 248 1986
= 22232 1
+ 1 341
+ 5 1986
= 22235 8
refl 22234
law 22237
subst 22236 341 4344 11518 22238
+ 1 1986
= 22232 22240
refl 3633
law 22242
subst 22241 55 1 21325 22243
subst 22233 22234 21865 22239 22244
* 6363 1
+ 55 1988
= 22246 22247
spec 3639 127 3640
spec 22248 1 22249
subst 22231 3633 21865 22245 22250
= 655 64
refl 391
law 22253
subst 22252 386 3609 21745 22254
subst 22229 3632 21865 22251 22255
refl 531
law 22257
subst 22228 391 21865 22256 22258
subst 22183 22210 22184 22227 22259
subst 22183 22184 21866 22209 22260
refl 533
law 22262
subst 22182 531 21866 22261 22263
subst 21864 22175 21867 22180 22264
subst 21864 21867 21796 22174 22265
refl 534
law 22267
subst 21863 533 21796 22266 22268
subst 21392 21797 21402 21862 22269
subst 21392 21402 538 21792 22270
gen 22271
gen 22272
gen 22273
gen 22274
mp 543 21389 22275
intro 22276
imp 510 20200
all 22278
imp 22279 89
all 22280
imp 22281 89
imp 219 22282
all 22283
spec 22283 1 3152
spec 107 1 3152
mp 107 22285 22286
intro 22287
imp 390 20200
all 22289
imp 22290 89
all 22291
imp 22292 89
imp 466 22293
imp 22283 22294
all 22295
= 7 0
imp 22297 89
all 22298
imp 22299 89
imp 22300 521
all 22301
imp 22302 89
all 22303
imp 22304 89
imp 112 22305
ind 22283
s 5424
* 22308 1
* 268 0
s 22310
= 22309 22311
imp 22312 89
all 22313
imp 22314 89
imp 22300 22315
all 22316
spec 22303 0 3152
spec 196 1 3152
imp 112 201
imp 266 22320
spec 9012 0 9013
spec 22321 1 22322
mp 22300 22323 3152
mp 112 22324 12829
mp 195 22319 22325
intro 22326
dne 22327
intro 22328
gen 22329
mp 22317 22318 22330
intro 22331
intro 22332
mp 22306 22307 22333
spec 19431 5 19432
mp 117 22335 9018
mp 466 22336 3152
mp 219 3152 22337
* 18925 17
s 22339
= 20210 22340
imp 22341 89
all 22342
imp 22343 89
imp 11712 22344
all 22345
imp 22346 89
all 22347
imp 22348 89
= 5264 20404
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
all 22354
* 601 5
= 22356 20415
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 2050 22363
imp 20351 22364
imp 18923 22365
imp 11774 22366
imp 12613 1666
imp 332 22368
all 22369
* 772 5
s 20440
= 22371 22372
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
all 22377
imp 22378 89
imp 466 22379
imp 11699 22380
imp 22370 22381
imp 1386 22382
all 22383
imp 451 1324
imp 332 22385
all 22386
* 805 5
* 18262 1
s 22389
= 22388 22390
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 466 22397
imp 462 22398
imp 22387 22399
imp 11837 22400
all 22401
all 22402
spec 487 127 3152
spec 22403 17 22404
spec 22384 17 22405
spec 22367 5 22406
mp 447 22407 3152
mp 458 22408 3152
spec 107 17 3152
mp 11597 22409 22410
mp 827 22411 3152
* 20545 17
s 22413
= 20573 22414
imp 22415 89
all 22416
imp 22417 89
imp 14753 22418
all 22419
imp 22420 89
all 22421
imp 22422 89
= 7 876
imp 22424 89
all 22425
imp 22426 89
* 19182 1
* 19213 17
s 22429
= 22428 22430
imp 22431 89
all 22432
imp 22433 89
imp 22427 22434
all 22435
imp 22436 89
all 22437
imp 22438 89
* 142 22414
+ 22440 17
* 20545 22441
s 22442
= 20573 22443
imp 22444 89
all 22445
imp 22446 89
imp 14753 22447
all 22448
* 17 20404
+ 22450 1
spec 22437 22451 3152
* 805 1
= 22453 5
imp 22454 89
all 22455
imp 22456 89
s 20646
* 20259 22458
* 127 22458
+ 22460 5
* 18925 22461
s 22462
= 1 22443
* 20545 1
s 22465
* 142 22466
+ 22467 1
* 20545 22468
s 22469
* 20547 22466
= 22470 22471
* 19213 1
s 22473
* 5 22474
+ 22475 1
* 19213 22476
s 22477
* 19213 5
s 22479
* 22480 22474
= 22478 22481
all 22482
spec 498 18925 3152
spec 22483 127 22484
spec 22472 5 22485
refl 22463
law 22487
subst 22464 22463 22459 22486 22488
imp 2884 89
* 20547 22414
= 20573 22491
imp 22492 89
all 22493
imp 22494 89
* 19213 282
s 22496
= 22453 22497
imp 22498 89
all 22499
imp 22500 89
* 22497 5
= 22453 22502
imp 22503 89
all 22504
imp 22505 89
imp 22501 22506
= 20497 17
imp 22508 89
all 22509
imp 22510 89
= 20497 69
imp 22512 89
all 22513
imp 22514 89
imp 22511 22515
all 22516
* 208 599
s 22518
spec 352 22519 3152
spec 22517 20259 22520
spec 22507 22458 22521
= 22428 22497
imp 22523 89
all 22524
imp 22525 89
imp 7673 22526
spec 22527 1 3152
spec 224 142 20154
spec 354 142 11713
mp 14753 22530 3152
mp 18408 22529 22531
mp 22490 22532 3152
mp 2091 22528 22533
mp 20577 22522 22534
mp 22495 3152 22535
intro 22536
* 19213 127
s 22538
* 22497 22539
= 22428 22540
imp 22541 89
all 22542
imp 22543 89
subst 1803 1 142 3152 4119
* 876 777
s 22546
* 22547 1
= 22548 5
imp 22549 89
all 22550
imp 22551 89
* 22458 20259
= 1 22491
* 20547 1
* 1 20547
= 22555 22556
spec 66 20259 3152
spec 22557 22458 22558
refl 22459
law 22560
subst 22554 22459 22553 22559 22561
* 18232 1
= 22563 22414
imp 22564 89
all 22565
imp 22566 89
= 22548 22539
imp 22568 89
all 22569
imp 22570 89
* 22539 5
= 22548 22572
imp 22573 89
all 22574
imp 22575 89
imp 22571 22576
* 1068 810
s 22578
* 22579 1
= 22580 17
imp 22581 89
all 22582
imp 22583 89
= 22580 69
imp 22585 89
all 22586
imp 22587 89
imp 22584 22588
all 22589
spec 352 18204 3152
spec 22590 22458 22591
spec 22577 20259 22592
* 18204 17
= 22594 22458
spec 22565 17 3152
mp 22595 22596 3152
intro 22597
mp 22567 22593 22598
subst 22552 22553 22459 22562 22599
subst 22544 142 1 22545 22600
mp 22495 3152 22601
intro 22602
mp 22490 22537 22603
intro 22604
dne 22605
subst 22457 22459 22463 22489 22606
intro 22607
gen 22608
mp 22449 22452 22609
intro 22610
mp 22439 3152 22611
intro 22612
gen 22613
mp 22352 3152 22614
intro 22615
dne 22616
mp 22423 3152 22617
intro 22618
gen 22619
mp 22355 22412 22620
intro 22621
dne 22622
mp 22349 3152 22623
intro 22624
gen 22625
mp 22281 22338 22626
intro 22627
dne 22628
intro 22629
intro 22630
gen 22631
mp 22296 22334 22632
mp 22284 22288 22633
intro 22634
intro 22635
gen 22636
gen 22637
mp 530 22277 22638
intro 22639
* 17 8079
+ 22641 5
* 127 22642
s 22643
= 22644 1
* 17 17
* 5 22646
* 1 22647
+ 5417 4332
+ 22648 22649
+ 51 22650
s 436
* 22652 8079
= 1 22653
= 22653 1
+ 51 4332
* 22656 8081
+ 51 2219
* 22658 8523
= 22659 1
+ 22648 4332
+ 8081 22661
* 5 21395
+ 22663 2219
+ 8523 22664
= 22665 1
+ 5417 22661
+ 51 22667
+ 5420 22664
+ 51 22669
= 22670 319
+ 22663 1
+ 5420 22672
+ 22663 8086
= 22673 22674
+ 2214 8
= 22676 8535
all 22677
spec 34 5417 3152
spec 22678 22648 22679
spec 22675 4332 22680
refl 22668
law 22682
subst 22671 22667 22650 22681 22683
+ 8523 1
= 22685 8428
spec 7360 5417 7361
spec 22686 22661 22687
subst 22666 22668 22651 22684 22688
* 51 8081
* 4332 8081
+ 22690 22691
* 51 8523
* 2219 8523
+ 22693 22694
= 22695 1
+ 8081 22691
+ 8523 22694
= 22698 22685
= 22694 1
+ 4332 22648
= 4335 4364
spec 15 4332 3152
spec 22702 22648 22703
* 4332 5417
+ 21679 22705
* 2219 51
* 2219 5420
+ 22707 22708
= 22709 1
+ 4332 22705
+ 2219 22708
= 22712 4335
= 22708 1
* 1 22646
* 5 22715
* 5 21394
* 17 22717
= 22718 1
* 64 22646
spec 21688 22646 21689
* 59 22646
* 69 21394
* 1 21394
= 22723 22724
= 70 5417
spec 66 5 3152
spec 22726 1 22727
refl 22722
law 22729
subst 22725 59 64 22728 22730
= 1 22723
spec 11413 1 11414
spec 84 22646 22733
subst 22732 22722 22716 22734 22730
subst 22719 22722 22720 22731 22735
subst 22719 22720 22648 22721 22736
* 17 5417
* 5 22738
* 127 5420
* 17 22740
= 22741 70
= 22740 1
* 5417 17
spec 11541 17 11542
* 70 17
* 163 127
= 22747 4344
refl 22746
law 22749
subst 22748 70 5417 8093 22750
= 1 22747
spec 11412 17 11552
subst 22752 22746 22738 22753 22750
subst 22743 22746 22744 22751 22754
subst 22743 22744 22715 22745 22755
refl 22739
law 22757
subst 22742 22738 22715 22756 22758
spec 13518 5417 13519
subst 22714 22739 22716 22759 22760
subst 22714 22716 22648 22737 22761
refl 22711
law 22763
subst 22713 22705 22648 22762 22764
+ 1 22708
= 22709 22766
spec 53 4332 3152
refl 22706
law 22769
subst 22767 21679 4332 22768 22770
subst 22710 22711 22701 22765 22771
* 2219 319
+ 22707 11534
= 22773 22774
* 2846 8
+ 11400 11562
= 22776 22777
all 22778
spec 74 4332 3152
spec 22779 51 22780
spec 22775 5417 22781
subst 22700 22706 22701 22772 22782
subst 22700 22701 22661 22704 22783
refl 22697
law 22785
subst 22699 22691 22661 22784 22786
+ 1 22694
= 22695 22788
= 22693 1
* 51 5417
+ 3612 22791
* 51 5420
+ 3612 22793
= 22794 1
+ 51 22791
+ 51 22793
= 22797 319
spec 56 5417 3152
refl 22796
law 22800
subst 22798 22791 5417 22799 22801
+ 1 22793
= 22794 22803
refl 22792
law 22805
subst 22804 3612 51 3627 22806
subst 22795 22796 8081 22802 22807
spec 7414 5417 7420
subst 22790 22792 8081 22808 22809
refl 22692
law 22811
subst 22789 22690 8081 22810 22812
subst 22696 22697 22662 22787 22813
* 22658 1
+ 55 11534
= 22815 22816
spec 3639 4332 3640
spec 22817 8081 22818
subst 22660 22692 22662 22814 22819
subst 22660 22662 22651 22689 22820
* 22656 489
* 22658 8079
= 22823 22815
refl 22822
law 22825
subst 22824 489 8081 8124 22826
* 1 8079
= 22653 22828
= 22652 1
+ 4332 51
spec 22702 51 22703
s 4332
+ 2219 51
= 1 22834
= 22834 1
+ 4332 0
s 22837
+ 2219 0
s 22839
= 22840 208
add0 4332
law 22842
refl 22838
law 22844
subst 22841 22837 4332 22843 22845
addS 4332 0
law 22847
subst 22836 22838 22833 22846 22848
refl 22831
law 22850
subst 22835 22831 22833 22849 22851
= 22652 208
refl 494
law 22854
subst 22853 69 4332 10792 22855
subst 22830 22833 22831 22852 22856
subst 22830 22831 22656 22832 22857
refl 495
law 22859
subst 22829 494 22656 22858 22860
subst 22655 22822 22657 22827 22861
subst 22655 22657 22651 22821 22862
subst 22654 495 22651 22863 22860
+ 22650 51
+ 5420 2219
+ 22663 22866
+ 22867 51
= 22868 1
+ 51 22649
+ 22648 22870
+ 22663 319
+ 51 22672
= 22872 22873
* 17 21416
+ 22875 8
+ 22875 1
+ 5 22877
= 22876 22878
all 22879
spec 34 22648 3152
spec 22880 51 22881
spec 22874 22649 22882
+ 22649 51
+ 22648 22884
+ 22866 51
+ 22663 22886
= 22887 22672
= 22886 1
+ 5417 22656
= 8422 8428
spec 22678 51 22679
spec 22891 4332 22892
+ 5417 22831
+ 5420 22834
= 22895 8086
refl 22894
law 22897
subst 22896 22831 22656 22832 22898
+ 22866 1
+ 5420 4335
= 22900 22901
+ 8429 1
= 22903 22676
all 22904
spec 23 5417 3152
spec 22905 4332 22906
spec 22902 51 22907
subst 22889 22894 22890 22899 22908
subst 22889 22890 22870 22893 22909
refl 22885
law 22911
subst 22888 22884 22870 22910 22912
+ 22867 1
+ 22663 22900
= 22914 22915
+ 22875 5
+ 22917 1
= 22918 22876
all 22919
spec 23 22648 3152
spec 22920 22649 22921
spec 22916 51 22922
subst 22869 22885 22871 22913 22923
subst 22869 22871 22651 22883 22924
s 22650
= 1 22868
+ 22650 0
s 22928
+ 22867 0
s 22930
= 22931 208
add0 22650
law 22933
refl 22929
law 22935
subst 22932 22928 22650 22934 22936
addS 22650 0
law 22938
subst 22869 22929 22926 22937 22939
refl 22865
law 22941
subst 22927 22865 22926 22940 22942
= 22644 208
= 22643 1
* 1 4332
+ 22946 5
+ 1 22947
* 17 22948
* 5 2219
+ 22950 17
+ 5 22951
* 127 22952
= 22953 1
* 17 22947
+ 70 22955
* 127 22951
+ 163 22957
= 22958 1
+ 5417 22955
+ 5420 22957
= 22961 8086
= 22957 1
* 17 22946
+ 22964 69
* 127 22950
+ 22966 436
= 22967 1
+ 22648 69
+ 22663 436
= 22970 22672
refl 22969
law 22972
subst 22971 69 4332 10792 22973
+ 1 436
= 22967 22975
= 22966 1
* 17 4332
* 1 22978
* 5 22062
= 22980 59
= 22062 1
* 4332 17
spec 13518 17 13519
* 69 17
= 22068 4344
refl 22985
law 22987
subst 22986 69 4332 10792 22988
= 1 22068
spec 13528 17 13529
subst 22990 22985 22978 22991 22988
subst 22982 22985 22983 22989 22992
subst 22982 22983 22647 22984 22993
refl 22979
law 22995
subst 22981 22978 22647 22994 22996
* 5417 4332
spec 11541 4332 11542
* 70 4332
* 163 2219
= 23001 11495
refl 23000
law 23003
subst 23002 70 5417 8093 23004
= 1 23001
spec 11412 4332 11552
subst 23006 23000 22964 23007 23004
subst 22977 23000 22998 23005 23008
subst 22977 22998 22979 22999 23009
subst 22977 22979 22648 22997 23010
refl 22965
law 23012
subst 22976 22964 22648 23011 23013
subst 22968 22969 22661 22974 23014
+ 22950 1
* 127 23016
+ 22966 341
= 23017 23018
spec 21594 22946 21595
spec 23019 5 23020
subst 22963 22965 22661 23015 23021
refl 22960
law 23023
subst 22962 22955 22661 23022 23024
+ 1 22957
= 22958 23026
refl 22956
law 23028
subst 23027 70 5417 8093 23029
subst 22959 22960 22667 23025 23030
spec 21594 1 21595
spec 20830 22947 23032
subst 22954 22956 22667 23031 23033
subst 22954 22667 22650 22681 23034
= 22643 341
= 22642 1
+ 22947 1
+ 22951 5
= 23039 1
+ 22946 13
+ 22950 8
+ 5 23016
= 23042 23043
* 17 2846
+ 23045 8
+ 23045 1
+ 5 23047
= 23046 23048
all 23049
spec 34 22946 3152
spec 23050 1 23051
spec 23044 5 23052
+ 22946 8
+ 22950 18
= 23055 23016
refl 23054
law 23057
subst 23056 8 13 7483 23058
+ 22951 1
+ 22950 25
= 23060 23061
+ 23045 5
+ 23063 1
= 23064 23046
all 23065
spec 23 22946 3152
spec 23066 5 23067
spec 23062 1 23068
subst 23040 23054 23041 23059 23069
subst 23040 23041 22948 23053 23070
= 22642 13
= 22641 1
* 5 8081
* 17 8523
= 23075 1
+ 5 22946
spec 4380 22946 4381
* 5 5417
+ 7377 23079
* 17 5420
+ 3613 23081
= 23082 1
+ 5 23079
+ 17 23081
= 23085 25
= 23081 1
* 64 17
spec 21688 17 21689
* 59 17
* 69 127
= 23091 4344
refl 23090
law 23093
subst 23092 59 64 22728 23094
= 1 23091
spec 84 17 22733
subst 23096 23090 23079 23097 23094
subst 23087 23090 23088 23095 23098
subst 23087 23088 22946 23089 23099
refl 23084
law 23101
subst 23086 23079 22946 23100 23102
+ 1 23081
= 23082 23104
refl 23080
law 23106
subst 23105 7377 5 20840 23107
subst 23083 23084 23077 23103 23108
spec 20847 5417 20848
subst 23076 23080 23077 23109 23110
subst 23076 23077 22947 23078 23111
= 22641 70
refl 490
law 23114
subst 23113 489 8081 8124 23115
subst 23073 23074 22947 23112 23116
refl 491
law 23118
subst 23072 490 22947 23117 23119
subst 23037 23038 22948 23071 23120
refl 492
law 23122
subst 23036 491 22948 23121 23123
subst 22945 22949 22650 23035 23124
refl 493
law 23126
subst 22944 492 22650 23125 23127
subst 22645 22926 22865 22943 23128
subst 22645 22865 22651 22925 23129
subst 22645 22651 495 22864 23130
gen 23131
gen 23132
gen 23133
mp 499 22640 23134
intro 23135
* 16483 5
* 18204 1
s 23138
= 23137 23139
imp 23140 89
all 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
= 58 282
imp 23147 89
all 23148
spec 18922 208 3152
spec 323 1 3152
mp 323 23150 23151
= 128 142
imp 23153 89
all 23154
imp 23155 89
spec 11720 127 11721
= 9572 17
spec 508 5 3152
+ 183 5
= 1 23160
= 23160 1
+ 3578 5
= 23163 1
spec 7357 1 7362
subst 23164 6661 7446 7486 23165
= 23160 13
refl 7
law 23168
subst 23167 6 3635 4399 23169
subst 23162 7358 7446 23166 23170
subst 23161 7 7446 23171 23169
subst 9575 7446 7 23172 9582
subst 9575 7 17 3152 23173
mp 23158 23159 23174
intro 23175
mp 510 23157 23176
mp 23156 23177 3152
mp 2050 23152 23178
* 19064 5
s 22563
= 23180 23181
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
* 16483 1
* 16482 16482
* 16482 23190
s 23191
= 23189 23192
imp 23193 89
all 23194
= 319 16482
imp 23196 89
all 23197
imp 23198 89
spec 434 467 3152
= 319 655
imp 23201 89
all 23202
imp 23203 89
imp 332 23204
imp 12566 23205
spec 339 183 3152
spec 23206 282 23207
mp 12562 23208 20382
mp 1386 23209 3152
mp 23199 23200 23210
* 650 777
s 23212
* 23213 5
s 22548
= 23214 23215
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
* 648 17
* 648 19063
* 23223 23224
+ 23225 5
* 19064 23226
= 23227 23181
imp 23228 89
all 23229
imp 23230 89
* 386 16482
* 3548 23232
+ 23233 1
spec 23220 23234 3152
* 16483 23234
* 18204 23233
s 23237
= 23236 23238
spec 23229 23233 3152
= 23227 1
* 16483 23233
+ 23242 23189
* 19064 23225
+ 23244 23180
= 23245 1
+ 23242 23192
* 19063 19063
* 19063 23248
s 23249
+ 23244 23250
= 23251 1
* 600 23233
s 23253
+ 23242 23254
* 18142 23225
s 23256
+ 23244 23257
= 23258 1
+ 16483 600
* 23260 23233
s 23261
+ 19064 18142
* 23263 23225
s 23264
* 1 23225
s 23266
= 23265 23267
= 1 18232
= 18232 1
+ 386 183
* 23271 599
s 23272
+ 648 386
* 23274 606
s 23275
= 23276 1
+ 16482 600
s 23278
= 1 23263
+ 19064 1
+ 19063 1
s 23282
= 23281 23283
spec 11 16482 3152
spec 23284 600 23285
refl 23260
law 23287
subst 23280 23260 23279 23286 23288
= 23276 208
* 23274 1
+ 658 391
= 23291 23292
+ 650 5
* 23294 1
+ 3133 59
= 23295 23296
all 23297
spec 80 386 3152
spec 23298 183 23299
spec 23293 599 23300
refl 23273
law 23302
subst 23290 23272 23278 23301 23303
subst 23277 23279 23260 23289 23304
s 9427
= 18232 23306
+ 386 17
s 23308
= 1 23274
addS 386 17
law 23311
refl 23271
law 23313
subst 23310 23271 23309 23312 23314
= 650 208
+ 648 127
= 1 23317
refl 23308
law 23319
subst 23318 23308 142 3152 23320
refl 648
law 23322
subst 23316 142 23308 23321 23323
subst 20975 23309 23271 23315 23324
refl 18204
law 23326
subst 23307 648 23271 23325 23327
subst 23270 23273 23260 23305 23328
subst 23269 18204 23260 23329 23327
refl 23262
law 23331
subst 23268 23260 18204 23330 23332
+ 23242 23253
s 23334
+ 23244 23256
s 23336
= 23337 208
= 1 23264
* 23263 1
* 19064 1
* 18142 1
+ 23341 23342
= 23340 23343
+ 23213 5
* 23345 1
* 23213 1
+ 23347 59
= 23346 23348
all 23349
spec 80 16483 3152
spec 23350 600 23351
spec 23344 23233 23352
refl 23261
law 23354
subst 23339 23261 23334 23353 23355
refl 23335
law 23357
subst 23338 23334 23261 23356 23358
addS 23242 23253
law 23360
subst 23259 23335 23262 23359 23361
subst 23259 23262 23238 23333 23362
+ 23244 208
= 23251 23364
= 1 23256
= 23256 1
* 183 3548
* 599 23232
* 23368 23369
* 606 23224
* 1 23371
= 23372 23249
* 386 23223
= 1 23374
= 23374 1
* 386 12634
* 386 17
* 648 23378
= 23379 658
refl 23377
law 23381
subst 23380 12634 599 3152 23382
+ 22950 5420
+ 4332 23384
+ 5 23385
= 1 23379
= 23379 1
* 3609 7329
* 6363 21397
= 23390 1
+ 7329 23384
+ 21397 1
+ 17 4335
= 23393 23394
spec 20725 4332 20726
spec 23395 23384 23396
* 51 7329
* 127 7329
+ 23398 23399
* 51 21397
* 142 21397
+ 23401 23402
= 23403 1
+ 7329 23399
+ 21397 23402
= 23406 23393
= 23402 1
+ 5420 22950
spec 8434 22950 8435
* 127 4332
+ 163 23411
* 142 2219
+ 161 23413
= 23414 1
+ 5420 23411
+ 2214 23413
= 23417 8432
= 23413 1
* 5 436
* 17 2082
= 23421 70
refl 23420
law 23423
subst 23422 436 2219 11504 23424
* 5420 17
spec 11409 17 11415
* 163 17
* 161 127
= 23429 4344
refl 23428
law 23431
subst 23430 163 5420 8505 23432
= 1 23429
spec 11424 17 11430
subst 23434 23428 23411 23435 23432
subst 23419 23428 23426 23433 23436
subst 23419 23426 23420 23427 23437
subst 23419 23420 22950 23425 23438
refl 23416
law 23440
subst 23418 23411 22950 23439 23441
+ 1 23413
= 23414 23443
refl 23412
law 23445
subst 23444 163 5420 8505 23446
subst 23415 23416 23409 23442 23447
* 142 25
+ 161 1988
= 23449 23450
* 282 8
+ 1014 1016
= 23452 23453
all 23454
spec 74 127 3152
spec 23455 5 23456
spec 23451 4332 23457
subst 23408 23412 23409 23448 23458
subst 23408 23409 23384 23410 23459
refl 23405
law 23461
subst 23407 23399 23384 23460 23462
+ 1 23402
= 23403 23464
= 23401 1
* 51 4332
+ 248 23467
+ 4360 22140
= 23469 1
+ 5 23467
+ 17 22140
= 23472 25
spec 56 4332 3152
refl 23471
law 23475
subst 23473 23467 4332 23474 23476
+ 1 22140
= 23469 23478
refl 23468
law 23480
subst 23479 248 5 5521 23481
subst 23470 23471 7329 23477 23482
spec 22160 4332 22161
subst 23466 23468 7329 23483 23484
refl 23400
law 23486
subst 23465 23398 7329 23485 23487
subst 23404 23405 23392 23463 23488
spec 22248 7329 22249
subst 23391 23400 23392 23489 23490
subst 23391 23392 23386 23397 23491
* 3609 12634
* 6363 23378
= 23494 22246
= 23378 1
* 3578 5
* 3609 17
= 23498 1
+ 248 69
+ 4360 436
= 23501 1
+ 5 69
+ 17 436
= 23504 25
refl 23503
law 23506
subst 23505 69 4332 10792 23507
= 23501 22975
refl 23500
law 23510
subst 23509 248 5 5521 23511
subst 23502 23503 7329 23508 23512
spec 3634 5 3641
subst 23499 23500 7329 23513 23514
= 23378 5417
refl 12634
law 23517
subst 23516 183 3578 3604 23518
subst 23496 23497 7329 23515 23519
refl 23493
law 23521
subst 23495 12634 7329 23520 23522
* 1 23378
= 23379 23524
subst 23525 386 3609 21745 23382
subst 23388 23493 23389 23523 23526
subst 23388 23389 23386 23492 23527
subst 23387 23377 23386 23528 23382
+ 5 5420
* 3578 23530
+ 17 2214
* 3609 23532
= 23533 1
+ 4332 22950
+ 23530 23535
+ 2219 23045
+ 23532 23537
= 23538 1
+ 5420 23535
+ 5 23540
+ 2214 23537
+ 17 23542
= 23543 25
= 23542 1
+ 4332 23409
+ 2214 23045
+ 2219 23547
= 23548 4335
refl 23546
law 23550
subst 23549 23409 23384 23410 23551
+ 2214 4335
+ 2219 8432
= 23553 23554
spec 8447 4332 8448
spec 23555 22950 23556
subst 23545 23546 23385 23552 23557
refl 23541
law 23559
subst 23544 23540 23385 23558 23560
+ 23532 1
+ 17 8432
= 23562 23563
spec 20725 5420 20726
spec 23564 23535 23565
subst 23539 23541 23386 23561 23566
* 51 23530
* 17 23530
+ 23568 23569
* 51 23532
* 127 23532
+ 23571 23572
= 23573 1
+ 23530 23569
+ 23532 23572
= 23576 23562
= 23572 1
+ 69 23081
* 127 2214
+ 436 23580
= 23581 1
+ 4332 23081
+ 2219 23580
= 23584 4335
= 23580 1
* 4332 127
spec 13518 127 13519
* 436 142
= 23589 8502
refl 23091
law 23591
subst 23590 69 4332 10792 23592
= 1 23589
spec 13528 127 13529
subst 23594 23091 23081 23595 23592
subst 23586 23091 23587 23593 23596
subst 23586 23587 22950 23588 23597
refl 23583
law 23599
subst 23585 23081 22950 23598 23600
+ 1 23580
= 23581 23602
refl 23579
law 23604
subst 23603 69 4332 10792 23605
subst 23582 23583 23535 23601 23606
* 127 25
+ 436 341
= 23608 23609
spec 21594 5 21595
spec 23610 5420 23611
subst 23578 23579 23535 23607 23612
refl 23575
law 23614
subst 23577 23569 23535 23613 23615
+ 1 23572
= 23573 23617
= 23571 1
+ 248 22793
* 51 2214
+ 4360 23621
= 23622 1
+ 5 22793
+ 17 23621
= 23625 25
spec 56 5420 3152
refl 23624
law 23628
subst 23626 22793 5420 23627 23629
+ 1 23621
= 23622 23631
refl 23620
law 23633
subst 23632 248 5 5521 23634
subst 23623 23624 23530 23630 23635
spec 22160 5420 22161
subst 23619 23620 23530 23636 23637
refl 23570
law 23639
subst 23618 23568 23530 23638 23640
subst 23574 23575 23536 23616 23641
spec 3634 23530 3641
subst 23534 23570 23536 23642 23643
subst 23534 23536 23386 23567 23644
* 3578 3548
* 3609 23223
= 23647 3632
= 23223 1
* 3609 5
* 6363 17
= 23651 1
+ 248 163
+ 4360 161
= 23654 1
+ 5 163
+ 17 161
= 23657 25
refl 23656
law 23659
subst 23658 163 5420 8505 23660
+ 1 161
= 23654 23662
refl 23653
law 23664
subst 23663 248 5 5521 23665
subst 23655 23656 23530 23661 23666
spec 22248 5 22249
subst 23652 23653 23530 23667 23668
= 23223 5417
refl 3548
law 23671
subst 23670 386 3609 21745 23672
subst 23649 23650 23530 23669 23673
refl 23646
law 23675
subst 23648 3548 23530 23674 23676
* 1 23223
= 23374 23678
refl 23368
law 23680
subst 23679 183 3578 3604 23681
subst 23376 23646 23531 23677 23682
subst 23376 23531 23386 23645 23683
subst 23376 23386 23377 23529 23684
subst 23376 23377 16482 23383 23685
subst 23375 23368 16482 23686 23681
* 19063 1
= 23688 23249
= 1 23371
= 23371 1
* 599 386
* 23692 16482
* 606 648
* 23694 19063
* 1 19063
= 23695 23696
spec 9428 386 9429
refl 23693
law 23699
subst 23697 23692 16482 23698 23700
= 1 23695
* 23694 1
* 606 658
= 23703 23704
spec 13424 386 13425
spec 23705 16482 23706
subst 23702 23693 23369 23707 23700
subst 23691 23693 23190 23701 23708
refl 23369
law 23710
subst 23690 23369 23190 23709 23711
refl 23191
law 23713
subst 23689 23190 23369 23712 23714
subst 23373 16482 23368 23687 23715
* 23223 1
* 18142 23717
* 23374 1169
= 23718 23719
* 18188 59
* 655 1034
= 23721 23722
all 23723
* 15345 59
* 1215 70
= 23725 23726
all 23727
all 23728
spec 442 183 3152
spec 23729 599 23730
spec 23724 3548 23731
spec 23720 23232 23732
subst 23367 23370 23191 23716 23733
refl 23253
law 23735
subst 23366 23253 23191 23734 23736
refl 23247
law 23738
subst 23365 23191 23253 23737 23739
subst 23252 23255 23238 23363 23740
+ 23244 1
= 23245 23742
refl 23243
law 23744
subst 23743 23189 23192 3152 23745
subst 23246 23247 23238 23741 23746
+ 23225 1
* 19064 23748
+ 23244 23341
= 23749 23750
* 23213 8
+ 23214 23347
= 23752 23753
all 23754
spec 74 16483 3152
spec 23755 23233 23756
spec 23751 1 23757
subst 23241 23243 23238 23747 23758
mp 23239 23240 23759
intro 23760
mp 23231 23235 23761
intro 23762
mp 23222 3152 23763
intro 23764
gen 23765
mp 23195 23211 23766
intro 23767
dne 23768
mp 23188 3152 23769
intro 23770
gen 23771
mp 23149 23179 23772
intro 23773
dne 23774
mp 23146 3152 23775
intro 23776
gen 23777
mp 465 3152 23778
intro 23779
dne 23780
intro 23781
intro 23782
intro 23783
intro 23784
gen 23785
gen 23786
gen 23787
gen 23788
mp 488 23136 23789
intro 23790
* 2082 69
= 23792 1
* 127 83
* 127 69
* 142 23795
= 23796 1
* 127 21687
* 161 163
= 1 23799
spec 11424 70 11430
refl 438
law 23802
subst 23800 438 23798 23801 23803
= 23796 1988
= 23795 1
* 17 163
= 1 23807
= 23807 1
= 23807 70
refl 21687
law 23811
subst 23810 70 5417 8093 23812
subst 23809 23079 22946 23100 23813
subst 23808 21687 22946 23814 23812
* 17 64
= 23411 1
* 1 69
= 23420 59
refl 23818
law 23820
subst 23819 69 4332 10792 23821
* 5417 5
spec 11541 5 11542
* 70 5
= 23428 5417
refl 23825
law 23827
subst 23826 70 5417 8093 23828
= 1 23428
spec 11412 5 11552
subst 23830 23825 23816 23831 23828
subst 23817 23825 23823 23829 23832
subst 23817 23823 23818 23824 23833
subst 23817 23818 22946 23822 23834
= 23795 341
refl 83
law 23837
subst 23836 59 64 22728 23838
subst 23806 23816 22946 23835 23839
subst 23806 22946 21687 23815 23840
refl 23794
law 23842
subst 23805 83 21687 23841 23843
subst 23797 23798 438 23804 23844
spec 22076 59 22077
subst 23793 23794 438 23845 23846
gen 23847
gen 23848
gen 23849
gen 23850
mp 443 23791 23851
intro 23852
* 17 22646
s 23854
= 12637 23855
imp 23856 89
all 23857
imp 23858 89
s 59
* 6 23860
= 23861 429
spec 23857 23860 3152
s 64
* 208 23864
* 1 1
* 1 23866
s 23867
= 23865 23868
* 6 5
s 23870
* 951 23871
= 23872 1
+ 23866 23867
+ 23866 23874
+ 23866 23875
+ 1 23876
+ 1 23877
+ 1 23878
+ 51 23879
+ 51 23880
* 208 208
* 208 23882
s 23883
* 6 6
* 6 23885
s 23886
= 1 23887
= 23887 1
+ 23880 51
+ 427 428
+ 427 23891
+ 427 23892
+ 5 23893
+ 5 23894
+ 5 23895
+ 51 23896
+ 23897 51
= 23898 1
+ 23879 51
+ 51 23900
+ 23896 51
+ 51 23902
= 23903 319
= 23902 1
+ 51 23878
+ 1 23906
spec 6662 23878 6664
+ 23878 51
+ 1 23909
+ 23895 51
+ 5 23911
= 23912 8
= 23911 1
+ 51 23877
+ 1 23915
spec 6662 23877 6664
+ 23877 51
+ 1 23918
+ 23894 51
+ 5 23920
= 23921 8
= 23920 1
+ 51 23876
+ 1 23924
spec 6662 23876 6664
+ 23876 51
+ 1 23927
+ 23893 51
+ 5 23929
= 23930 8
= 23929 1
+ 51 23875
+ 23866 23933
+ 427 319
+ 427 1
+ 51 23936
= 23935 23937
+ 22646 8
+ 22646 1
+ 5 23940
= 23939 23941
all 23942
spec 34 23866 3152
spec 23943 51 23944
spec 23938 23875 23945
+ 23875 51
+ 23866 23947
+ 23892 51
+ 427 23949
= 23950 23936
= 23949 1
+ 51 23874
+ 23866 23953
spec 23938 23874 23945
+ 23874 51
+ 23866 23956
+ 23891 51
+ 427 23958
= 23959 23936
= 23958 1
+ 51 23867
+ 23866 23962
spec 23938 23867 23945
+ 23867 51
+ 23866 23965
+ 428 51
+ 427 23967
= 23968 23936
+ 428 1
+ 1 428
= 23970 23971
spec 15 23867 3152
spec 23972 51 23973
refl 23966
law 23975
subst 23969 23965 23962 23974 23976
+ 23891 1
+ 427 23970
= 23978 23979
+ 22646 5
+ 23981 1
= 23982 23939
all 23983
spec 23 23866 3152
spec 23984 23867 23985
spec 23980 51 23986
subst 23961 23966 23963 23977 23987
subst 23961 23963 23953 23964 23988
refl 23957
law 23990
subst 23960 23956 23953 23989 23991
+ 23892 1
+ 427 23978
= 23993 23994
spec 23984 23874 23985
spec 23995 51 23996
subst 23952 23957 23954 23992 23997
subst 23952 23954 23933 23955 23998
refl 23948
law 24000
subst 23951 23947 23933 23999 24001
+ 23893 1
+ 427 23993
= 24003 24004
spec 23984 23875 23985
spec 24005 51 24006
subst 23932 23948 23934 24002 24007
subst 23932 23934 23924 23946 24008
refl 23928
law 24010
subst 23931 23927 23924 24009 24011
+ 23894 1
+ 5 24003
= 24013 24014
spec 22 23876 6675
spec 24015 51 24016
subst 23923 23928 23925 24012 24017
subst 23923 23925 23915 23926 24018
refl 23919
law 24020
subst 23922 23918 23915 24019 24021
+ 23895 1
+ 5 24013
= 24023 24024
spec 22 23877 6675
spec 24025 51 24026
subst 23914 23919 23916 24022 24027
subst 23914 23916 23906 23917 24028
refl 23910
law 24030
subst 23913 23909 23906 24029 24031
+ 23896 1
+ 5 24023
= 24033 24034
spec 22 23878 6675
spec 24035 51 24036
subst 23905 23910 23907 24032 24037
subst 23905 23907 23880 23908 24038
refl 23901
law 24040
subst 23904 23900 23880 24039 24041
+ 23897 1
+ 51 24033
= 24043 24044
spec 7360 23879 7361
spec 24045 51 24046
subst 23899 23901 23881 24042 24047
s 23880
= 1 23898
+ 23880 0
s 24051
+ 23897 0
s 24053
= 24054 208
add0 23880
law 24056
refl 24052
law 24058
subst 24055 24051 23880 24057 24059
addS 23880 0
law 24061
subst 23899 24052 24049 24060 24062
refl 23890
law 24064
subst 24050 23890 24049 24063 24065
= 23887 208
= 23886 1
+ 1 23866
+ 1 24069
+ 51 24070
* 319 24071
+ 5 427
+ 5 24073
+ 51 24074
* 3635 24075
= 24076 1
+ 1 23875
+ 24071 24078
+ 5 23892
+ 24075 24080
= 24081 1
+ 24070 24078
+ 51 24083
+ 24074 24080
+ 51 24085
= 24086 319
= 24085 1
+ 24069 24078
+ 1 24089
+ 24073 24080
+ 5 24091
= 24092 8
= 24091 1
+ 23866 24078
+ 1 24095
+ 427 24080
+ 5 24097
= 24098 8
+ 427 8
+ 5 23936
= 24100 24101
spec 23943 1 23944
spec 24102 23875 24103
refl 24096
law 24105
subst 24099 24095 23877 24104 24106
+ 24073 1
= 24108 24101
spec 22 23866 6675
spec 24109 24078 24110
subst 24094 24096 23878 24107 24111
refl 24090
law 24113
subst 24093 24089 23878 24112 24114
+ 24074 1
+ 5 24108
= 24116 24117
spec 22 24069 6675
spec 24118 24078 24119
subst 24088 24090 23879 24115 24120
refl 24084
law 24122
subst 24087 24083 23879 24121 24123
+ 24075 1
+ 51 24116
= 24125 24126
spec 7360 24070 7361
spec 24127 24078 24128
subst 24082 24084 23880 24124 24129
* 51 24071
* 1 24071
+ 24131 24132
* 51 24075
* 5 24075
+ 24134 24135
= 24136 1
+ 24071 24132
+ 24075 24135
= 24139 24125
= 24135 1
* 1 24070
+ 52 24142
* 5 24074
+ 7377 24144
= 24145 1
+ 1 24142
+ 5 24144
= 24148 8
= 24144 1
* 1 24069
+ 23866 24151
* 5 24073
+ 427 24153
= 24154 23936
* 5 8
+ 427 59
= 24156 24157
spec 73 1 7387
spec 24158 23866 24159
refl 24152
law 24161
subst 24155 24151 23874 24160 24162
spec 24158 24069 24159
subst 24150 24152 23875 24163 24164
refl 24147
law 24166
subst 24149 24142 23875 24165 24167
+ 1 24144
= 24145 24169
refl 24143
law 24171
subst 24170 52 1 7380 24172
subst 24146 24147 24078 24168 24173
spec 7386 24070 7388
subst 24141 24143 24078 24174 24175
refl 24138
law 24177
subst 24140 24132 24078 24176 24178
+ 1 24135
= 24136 24180
= 24134 1
* 51 24070
+ 3612 24183
* 51 24074
+ 3612 24185
= 24186 1
+ 51 24183
+ 51 24185
= 24189 319
= 24185 1
* 51 24069
+ 55 24192
* 51 24073
+ 248 24194
= 24195 1
+ 1 24192
+ 5 24194
= 24198 8
= 24194 1
* 51 23866
+ 55 24201
* 51 427
+ 248 24203
= 24204 1
+ 1 24201
+ 5 24203
= 24207 8
spec 56 23866 3152
refl 24206
law 24210
subst 24208 24201 23866 24209 24211
+ 1 24203
= 24204 24213
refl 24202
law 24215
subst 24214 55 1 21325 24216
subst 24205 24206 24069 24212 24217
spec 7418 1 7419
spec 7417 23866 24219
subst 24200 24202 24069 24218 24220
refl 24197
law 24222
subst 24199 24192 24069 24221 24223
+ 1 24194
= 24195 24225
refl 24193
law 24227
subst 24226 55 1 21325 24228
subst 24196 24197 24070 24224 24229
spec 7417 24069 24219
subst 24191 24193 24070 24230 24231
refl 24188
law 24233
subst 24190 24183 24070 24232 24234
+ 1 24185
= 24186 24236
refl 24184
law 24238
subst 24237 3612 51 3627 24239
subst 24187 24188 24071 24235 24240
spec 7414 24070 7420
subst 24182 24184 24071 24241 24242
refl 24133
law 24244
subst 24181 24131 24071 24243 24245
subst 24137 24138 24079 24179 24246
spec 3638 24071 5438
subst 24077 24133 24079 24247 24248
subst 24077 24079 23880 24130 24249
* 319 23882
* 3635 23885
= 24252 3636
= 23885 1
* 319 319
* 3635 3635
= 24256 1
+ 319 24069
spec 7359 24069 8470
* 1 319
+ 7412 24260
* 5 3635
+ 7365 24262
= 24263 1
+ 319 24260
+ 3635 24262
= 24266 7358
= 24262 1
+ 52 23866
+ 7377 427
+ 1 427
= 24270 24271
refl 24269
law 24273
subst 24272 52 1 7380 24274
spec 7386 1 7388
subst 24268 24269 24069 24275 24276
refl 24265
law 24278
subst 24267 24260 24069 24277 24279
+ 1 24262
= 24263 24281
= 7365 1
= 7397 1
+ 51 55
= 7400 319
refl 24285
law 24287
subst 24286 55 1 21325 24288
+ 1 248
= 7397 24290
refl 7413
law 24292
subst 24291 3612 51 3627 24293
subst 24284 24285 319 24289 24294
spec 7414 1 7420
subst 24283 7413 319 24295 24296
refl 24261
law 24298
subst 24282 7412 319 24297 24299
subst 24264 24265 24258 24280 24300
spec 3638 319 5438
subst 24257 24261 24258 24301 24302
subst 24257 24258 24071 24259 24303
* 319 208
* 3635 6
= 24306 3636
refl 24305
law 24308
subst 24307 208 319 5463 24309
* 1 6
= 23885 24311
refl 23882
law 24313
subst 24312 208 319 5463 24314
subst 24254 24305 24255 24310 24315
subst 24254 24255 24071 24304 24316
refl 24251
law 24318
subst 24253 23882 24071 24317 24319
* 1 23885
= 23886 24321
refl 23883
law 24323
subst 24322 208 319 5463 24324
subst 24068 24251 24072 24320 24325
subst 24068 24072 23880 24250 24326
refl 23884
law 24328
subst 24067 23883 23880 24327 24329
subst 23889 24049 23890 24066 24330
subst 23889 23890 23881 24048 24331
subst 23888 23884 23881 24332 24329
+ 51 24069
* 8417 24334
+ 51 24073
* 8419 24336
= 24337 1
+ 1 24078
+ 51 24339
+ 24334 24340
+ 5 24080
+ 51 24342
+ 24336 24343
= 24344 1
+ 24069 24340
+ 51 24346
+ 24073 24343
+ 51 24348
= 24349 319
= 24348 1
+ 23866 24340
+ 1 24352
+ 427 24343
+ 5 24354
= 24355 8
= 24354 1
+ 23866 24339
+ 51 24358
+ 427 24342
+ 51 24360
= 24361 319
= 24360 1
spec 24102 24078 24103
subst 24363 24096 23878 24107 24364
refl 24359
law 24366
subst 24362 24358 23878 24365 24367
spec 23938 24339 23945
subst 24357 24359 23906 24368 24369
refl 24353
law 24371
subst 24356 24352 23906 24370 24372
spec 24109 24340 24110
subst 24351 24353 23907 24373 24374
subst 24351 23907 23880 23908 24375
refl 24347
law 24377
subst 24350 24346 23880 24376 24378
+ 24336 1
+ 51 24108
= 24380 24381
spec 7360 24069 7361
spec 24382 24340 24383
subst 24345 24347 23881 24379 24384
* 51 24334
* 319 24334
+ 24386 24387
* 51 24336
* 3635 24336
+ 24389 24390
= 24391 1
+ 24334 24387
+ 24336 24390
= 24394 24380
= 24390 1
+ 1 23874
+ 24334 24397
+ 5 23891
+ 24336 24399
= 24400 1
+ 24069 24397
+ 51 24402
+ 24073 24399
+ 51 24404
= 24405 319
= 24404 1
+ 23866 24397
+ 1 24408
+ 427 24399
+ 5 24410
= 24411 8
spec 24102 23874 24103
refl 24409
law 24414
subst 24412 24408 24078 24413 24415
spec 24109 24397 24110
subst 24407 24409 24339 24416 24417
refl 24403
law 24419
subst 24406 24402 24339 24418 24420
spec 24382 24397 24383
subst 24401 24403 24340 24421 24422
* 1 24334
+ 24386 24424
* 5 24336
+ 24389 24426
= 24427 1
+ 24334 24424
+ 24336 24426
= 24430 24380
= 24426 1
+ 52 24151
+ 7377 24153
= 24434 1
+ 1 24151
+ 5 24153
= 24437 8
refl 24436
law 24439
subst 24438 24151 23874 24160 24440
+ 1 24153
= 24434 24442
refl 24433
law 24444
subst 24443 52 1 7380 24445
subst 24435 24436 24397 24441 24446
spec 7386 24069 7388
subst 24432 24433 24397 24447 24448
refl 24429
law 24450
subst 24431 24424 24397 24449 24451
+ 1 24426
= 24427 24453
= 24389 1
+ 3612 24192
+ 3612 24194
= 24457 1
+ 51 24192
+ 51 24194
= 24460 319
refl 24459
law 24462
subst 24461 24192 24069 24221 24463
= 24457 24225
refl 24456
law 24466
subst 24465 3612 51 3627 24467
subst 24458 24459 24334 24464 24468
spec 7414 24069 7420
subst 24455 24456 24334 24469 24470
refl 24425
law 24472
subst 24454 24386 24334 24471 24473
subst 24428 24429 24398 24452 24474
spec 3638 24334 5438
subst 24396 24425 24398 24475 24476
subst 24396 24398 24340 24423 24477
refl 24393
law 24479
subst 24395 24387 24340 24478 24480
+ 1 24390
= 24391 24482
refl 24388
law 24484
subst 24483 24386 24334 24471 24485
subst 24392 24393 24341 24481 24486
* 8419 1
+ 55 3636
= 24488 24489
spec 3639 319 3640
spec 24490 24334 24491
subst 24338 24388 24341 24487 24492
subst 24338 24341 23881 24385 24493
* 208 1
s 24495
* 8417 24496
* 8419 23871
= 24498 24488
= 23871 1
+ 24069 51
+ 24073 51
= 24502 1
+ 51 23866
+ 1 24504
spec 6662 23866 6664
+ 23866 51
+ 1 24507
+ 427 51
+ 5 24509
= 24510 8
= 23936 24271
spec 15 23866 3152
spec 24512 51 24513
refl 24508
law 24515
subst 24511 24507 24504 24514 24516
spec 24109 51 24110
subst 24503 24508 24505 24517 24518
subst 24503 24505 24334 24506 24519
s 24069
= 1 24502
+ 24069 0
s 24523
+ 24073 0
s 24525
= 24526 208
add0 24069
law 24528
refl 24524
law 24530
subst 24527 24523 24069 24529 24531
addS 24069 0
law 24533
subst 24503 24524 24521 24532 24534
refl 24501
law 24536
subst 24522 24501 24521 24535 24537
= 23871 208
= 23870 1
* 319 1
* 3635 5
= 24542 1
+ 55 23866
+ 248 427
= 24545 24271
refl 24544
law 24547
subst 24546 55 1 21325 24548
spec 3638 1 5438
subst 24543 24544 24069 24549 24550
= 23870 64
refl 24495
law 24553
subst 24552 208 319 5463 24554
subst 24540 24541 24069 24551 24555
refl 24496
law 24557
subst 24539 24495 24069 24556 24558
subst 24500 24521 24501 24538 24559
subst 24500 24501 24334 24520 24560
refl 24497
law 24562
subst 24499 24496 24334 24561 24563
* 1 23871
= 23872 24565
* 8407 24496
refl 24567
law 24568
subst 24566 8407 8417 8496 24569
subst 23873 24497 24335 24564 24570
subst 23873 24335 23881 24494 24571
subst 23873 23881 23884 24333 24572
subst 23869 208 5 14726 24573
mp 23862 23863 24574
intro 24575
mp 23859 3152 24576
intro 24577
gen 24578
mp 211 14719 24579
intro 24580
dne 24581
intro 24582
gen 24583
mp 435 23853 24584
intro 24585
spec 213 1 3152
mp 207 24587 12896
intro 24588
gen 24589
mp 426 24586 24590
intro 24591
imp 413 89
all 24593
= 19451 17
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
imp 703 24599
imp 24600 89
imp 24601 89
all 24602
imp 24603 89
spec 403 5510 3152
spec 24604 17 24605
imp 711 89
all 24607
imp 24608 89
spec 24607 1 3152
imp 19458 711
* 468 1
+ 24612 5
= 24613 599
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 16176 24618
imp 24619 89
imp 24620 16185
all 24621
= 406 606
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
imp 272 24627
imp 24628 89
= 606 274
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
imp 272 24634
imp 24635 89
imp 24629 24636
all 24637
all 24638
spec 417 127 3152
spec 24639 17 24640
spec 24622 5 24641
spec 24611 1 24642
mp 413 24643 3152
mp 281 24610 24644
intro 24645
mp 24609 3152 24646
intro 24647
gen 24648
mp 24594 24606 24649
intro 24650
dne 24651
gen 24652
gen 24653
gen 24654
mp 424 24592 24655
intro 24656
mp 412 3152 19597
intro 24658
dne 24659
mp 272 3152 24660
mp 410 3152 3152
intro 24662
intro 24663
mp 412 3152 24664
intro 24665
dne 24666
spec 551 1 3152
= 1 19610
subst 24669 406 142 3152 19618
subst 12614 406 274 19619 24670
mp 275 24668 24671
intro 24672
mp 553 3152 24673
intro 24674
gen 24675
mp 409 24667 24676
intro 24677
dne 24678
mp 278 24661 24679
intro 24680
intro 24681
gen 24682
gen 24683
gen 24684
gen 24685
mp 418 24657 24686
intro 24687
= 392 183
imp 24689 89
all 24690
imp 24691 89
imp 24692 89
imp 390 24693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 402 24698
all 24699
= 14727 0
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
imp 3051 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
ind 402
+ 58 0
= 24712 0
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
imp 323 24717
imp 24718 89
spec 24708 0 3152
mp 323 3152 23151
* 208 0
+ 24722 0
= 24723 0
spec 24714 0 3152
* 6 0
+ 24726 0
= 24727 1
mul0 208
law 24729
add0 24722
law 24731
subst 24728 24722 0 24730 24732
mp 24724 24725 24733
intro 24734
mp 24716 24721 24735
intro 24736
mp 24719 24720 24737
intro 24738
mp 24710 24711 24739
+ 658 5
= 24741 386
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
imp 11712 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
mp 396 3152 3152
intro 24752
intro 24753
mp 398 3152 24754
intro 24755
dne 24756
+ 3133 5
= 24758 648
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
imp 14753 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
= 6 386
imp 24769 89
= 8865 648
imp 24771 89
all 24772
imp 24773 89
+ 658 183
= 24775 386
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 24774 24780
imp 24781 89
spec 24766 6 3152
imp 4378 89
imp 24784 8890
imp 9009 24785
spec 225 6 3152
spec 24786 386 24787
mp 18834 24788 3152
mp 24770 24789 3152
mp 24774 3152 24790
+ 391 6
= 24792 183
spec 24777 1 3152
+ 655 183
= 24795 1
s 392
s 19640
= 24798 208
refl 24797
law 24800
subst 24799 392 17 3152 24801
addS 391 5
law 24803
subst 24796 24797 183 24802 24804
mp 24793 24794 24805
intro 24806
mp 24779 24791 24807
intro 24808
mp 24782 24783 24809
intro 24810
mp 24768 3152 24811
intro 24812
+ 658 0
= 24814 386
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
imp 12566 24819
imp 24820 89
spec 24766 0 3152
spec 323 127 3152
mp 12566 3152 24823
* 386 208
+ 24825 0
= 24826 183
spec 24816 208 3152
+ 20057 0
= 24829 1
+ 391 386
= 19902 1
+ 64 1
+ 64 183
= 24833 24834
subst 3041 6 386 3152 4349
refl 386
law 24837
subst 3518 386 6 24836 24838
+ 58 6
refl 24840
law 24841
subst 24835 6 386 24839 24842
subst 24832 24792 183 24805 24843
mulS 386 1
law 24845
add0 24825
law 24847
subst 24830 24825 24831 24846 24848
subst 24830 24831 183 24844 24849
mp 24827 24828 24850
intro 24851
mp 24818 24824 24852
intro 24853
mp 24821 24822 24854
intro 24855
mp 24768 3152 24856
intro 24857
mp 24770 24813 24858
intro 24859
dne 24860
mp 24768 3152 24861
intro 24862
gen 24863
mp 395 24757 24864
intro 24865
dne 24866
intro 24867
mp 398 3152 19793
intro 24869
dne 24870
mp 390 24868 24871
mp 24751 3152 24872
intro 24873
gen 24874
mp 401 3152 24875
intro 24876
dne 24877
intro 24878
gen 24879
mp 24700 24740 24880
gen 24881
mp 404 24688 24882
intro 24883
= 8 386
imp 24885 89
all 24886
imp 24887 89
imp 24888 371
imp 332 24889
all 24890
imp 24891 375
imp 24892 89
imp 24893 89
imp 332 24894
imp 24895 89
imp 24896 89
all 24897
imp 24898 89
imp 383 24899
all 24900
imp 1840 371
imp 332 24902
all 24903
imp 24904 215
imp 24905 89
imp 24906 89
imp 332 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
ind 383
= 59 183
imp 24914 89
all 24915
imp 24916 89
imp 1840 24917
imp 332 24918
all 24919
imp 117 89
imp 24920 24921
imp 24922 89
imp 24923 89
imp 323 24924
imp 24925 89
spec 24910 208 3152
= 319 0
imp 24928 89
all 24929
imp 24930 89
spec 196 0 3152
spec 7180 1 7181
spec 7179 0 24933
mp 332 24934 3152
mp 1840 24935 3152
mp 24931 24932 24936
intro 24937
dne 24938
intro 24939
intro 24940
gen 24941
mp 24920 3152 24942
mp 117 24943 9018
intro 24944
mp 24923 24721 24945
intro 24946
mp 24926 24927 24947
intro 24948
mp 24912 24913 24949
= 8 648
imp 24951 89
all 24952
imp 24953 89
imp 24954 371
imp 332 24955
all 24956
imp 722 89
imp 24957 24958
imp 24959 89
imp 24960 89
imp 332 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
* 5 183
= 319 24967
imp 24968 89
all 24969
imp 24970 89
* 17 386
= 59 24972
imp 24973 89
all 24974
imp 24975 89
imp 24888 24976
imp 332 24977
all 24978
= 128 24967
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
imp 24979 24984
imp 24985 89
imp 24986 89
imp 24971 24987
imp 24988 89
spec 24964 24311 3152
spec 339 1 3152
spec 338 6 24991
mp 332 24992 3152
spec 323 5 3152
mp 12915 24993 24994
mp 24971 3152 24995
imp 3041 89
spec 10930 183 10932
imp 451 503
imp 332 24999
spec 25000 1 3152
mp 332 25001 3152
spec 354 17 11713
spec 224 183 20154
mp 24888 25004 3152
mp 24997 25005 3152
mp 390 25003 25006
mp 367 25002 25007
mp 371 24998 25008
mp 24976 3152 25009
intro 25010
= 64 24967
spec 24974 5 3152
= 5417 24972
subst 1803 1 183 3152 4119
* 1 386
= 391 25016
spec 66 183 3152
spec 25017 5 25018
subst 25014 183 1 25015 25019
mp 25012 25013 25020
intro 25021
mp 24976 3152 25022
intro 25023
mp 24997 25011 25024
intro 25025
dne 25026
intro 25027
intro 25028
gen 25029
mp 24979 3152 25030
= 8 24967
imp 25032 89
all 25033
imp 25034 89
spec 17515 1 17516
spec 20302 24311 25036
mp 136 25037 3152
spec 362 1 3152
spec 361 6 25039
mp 12915 25040 24994
mp 25035 25038 25041
mp 24983 25031 25042
intro 25043
mp 24986 24996 25044
intro 25045
mp 24989 24990 25046
intro 25047
intro 25048
mp 136 3152 3152
intro 25050
intro 25051
mp 376 3152 25052
intro 25053
dne 25054
mp 136 25049 25055
intro 25056
mp 374 3152 3152
intro 25058
intro 25059
mp 376 3152 25060
intro 25061
dne 25062
mp 374 25057 25063
intro 25064
mp 377 3152 3152
intro 25066
intro 25067
mp 379 3152 25068
intro 25069
dne 25070
mp 377 25065 25071
intro 25072
mp 379 3152 18800
intro 25074
dne 25075
mp 332 25073 25076
intro 25077
mp 380 25078 3152
mp 24966 3152 25079
intro 25080
gen 25081
mp 382 3152 25082
intro 25083
dne 25084
intro 25085
gen 25086
mp 24901 24950 25087
gen 25088
mp 385 24884 25089
intro 25090
+ 3613 1
= 25092 69
imp 25093 89
all 25094
imp 25095 89
= 25 3613
imp 25097 89
all 25098
imp 25099 89
= 128 3615
imp 25101 89
all 25102
imp 25103 89
+ 3615 1
= 25105 5
imp 25106 89
all 25107
imp 25108 89
imp 25109 136
imp 25104 25110
spec 20303 7377 20304
spec 25111 59 25112
= 5 7377
spec 20157 7377 20158
= 1 3613
refl 7377
law 25117
subst 25116 7377 5 20840 25118
mp 25114 25115 25119
mp 25100 25113 25120
= 25105 163
imp 25122 89
all 25123
imp 25124 89
imp 332 25125
imp 11597 25126
= 162 1986
imp 25128 89
all 25129
imp 25130 89
imp 123 25131
imp 20351 25132
all 25133
= 12163 163
imp 25135 89
all 25136
imp 25137 89
imp 123 25138
imp 12609 25139
all 25140
all 25141
spec 172 5 3152
spec 25142 5 25143
spec 25134 51 25144
spec 25127 1 25145
mp 11593 25146 11619
mp 332 25147 3152
mp 25096 25121 25148
intro 25149
gen 25150
gen 25151
mp 363 25091 25152
intro 25153
+ 3580 1
= 25155 4379
imp 25156 89
all 25157
imp 25158 89
= 6388 18
imp 25160 89
all 25161
imp 25162 89
imp 25163 20300
all 25164
spec 181 5 3152
spec 25165 1 25166
spec 179 51 25167
= 184 4379
imp 25169 89
all 25170
imp 25171 89
= 25155 183
imp 25173 89
all 25174
imp 25175 89
+ 3585 1
= 25177 386
imp 25178 89
all 25179
imp 25180 89
= 25177 5
imp 25182 89
all 25183
imp 25184 89
imp 9009 25185
imp 25181 25186
+ 6375 1
= 25188 17
imp 25189 89
all 25190
imp 25191 89
= 25188 5
imp 25193 89
all 25194
imp 25195 89
imp 123 25196
imp 25192 25197
all 25198
spec 140 4379 3152
spec 25199 6 25200
spec 25187 5444 25201
= 4379 6
imp 4384 25185
spec 125 4379 3152
spec 25204 6 25205
subst 3041 6 3635 4399 4349
subst 4384 3635 6 25207 4382
mp 25203 25206 25208
mp 25176 25202 25209
= 7 4379
imp 25211 89
all 25212
imp 25213 89
imp 201 9009
imp 12622 25215
spec 15608 208 15609
spec 25216 5444 25217
mp 188 25218 3152
= 208 5444
spec 7883 5444 7884
subst 5447 5444 319 5446 5461
subst 5443 319 5444 25222 5463
mp 25220 25221 25223
mp 25214 25219 25224
mp 25172 25210 25225
mp 25159 25168 25226
intro 25227
gen 25228
gen 25229
mp 356 25154 25230
intro 25231
= 1988 436
imp 25233 89
all 25234
imp 25235 89
* 127 64
= 25237 69
spec 25234 64 3152
* 142 4332
= 25240 1
* 341 5
* 1986 17
= 25243 5417
refl 25242
law 25245
subst 25244 341 17 3152 25246
= 1 25243
spec 11524 5 11525
subst 25248 25242 25237 25249 25246
subst 25241 25242 69 25247 25250
mp 25238 25239 25251
intro 25252
mp 25236 3152 25253
intro 25254
gen 25255
mp 344 3152 25256
intro 25257
dne 25258
intro 25259
gen 25260
gen 25261
gen 25262
mp 353 25232 25263
intro 25264
+ 3612 1
= 25266 69
imp 25267 89
all 25268
imp 25269 89
= 319 3612
imp 25271 89
all 25272
imp 25273 89
= 25266 5
imp 25275 89
all 25276
imp 25277 89
imp 25278 332
imp 25274 25279
spec 7180 3612 7181
spec 25280 59 25281
= 51 3612
imp 4106 332
spec 125 51 3152
spec 25284 3612 25285
= 1 3612
refl 3612
law 25288
subst 25287 3612 51 3627 25289
mp 25283 25286 25290
mp 25274 25282 25291
= 25266 163
imp 25293 89
all 25294
imp 25295 89
imp 332 25296
imp 580 25297
= 20362 1986
imp 25299 89
all 25300
imp 25301 89
imp 123 25302
imp 447 25303
all 25304
spec 20377 5 20378
spec 25305 51 25306
spec 25298 1 25307
mp 328 25308 3152
mp 332 25309 3152
mp 25270 25292 25310
intro 25311
intro 25312
gen 25313
gen 25314
mp 340 25265 25315
intro 25316
gen 12921
mp 324 25317 25318
intro 25319
= 51 255
imp 25321 89
all 25322
imp 25323 89
imp 25324 89
imp 253 25325
imp 25326 89
= 51 274
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 272 25332
imp 25333 89
s 11122
+ 25335 1
= 25336 288
imp 25337 89
all 25338
imp 25339 89
+ 293 11122
= 51 25341
imp 25342 89
all 25343
imp 25344 89
imp 25345 89
imp 25340 25346
imp 25347 89
imp 25334 25348
imp 266 25349
all 25350
all 25351
imp 25327 89
imp 25352 25353
imp 25354 89
imp 25355 89
imp 25327 25356
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
spec 315 51 3152
s 3612
= 247 25363
imp 25364 89
all 25365
imp 25366 89
* 1 25363
+ 25368 51
= 51 25369
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
imp 25367 25374
imp 25375 89
s 3575
= 7 25377
imp 25378 89
all 25379
imp 25380 89
* 1 25377
+ 25382 5
= 51 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25381 25388
imp 25389 89
s 5420
+ 25391 1
* 286 51
s 25393
= 25392 25394
imp 25395 89
all 25396
imp 25397 89
* 1 25394
+ 25399 5420
= 51 25400
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
imp 25398 25405
imp 25406 89
imp 25390 25407
imp 266 25408
all 25409
all 25410
imp 25376 89
imp 25411 25412
imp 25413 89
imp 25414 89
imp 25376 25415
imp 25416 89
spec 25359 51 3152
+ 246 0
= 25419 25363
spec 25365 0 3152
= 25419 1
+ 51 51
= 1 25363
= 25363 1
= 1 25423
= 25423 1
s 17410
= 25428 208
refl 25428
law 25430
subst 25429 17410 51 17423 25431
addS 51 0
law 25433
subst 25427 25428 246 25432 25434
refl 25423
law 25436
subst 25426 25423 246 25435 25437
= 25363 208
refl 25363
law 25440
subst 25439 3612 51 3627 25441
subst 25425 246 25423 25438 25442
subst 25424 25363 25423 25443 25441
+ 25423 0
add0 25423
law 25446
= 25419 5449
refl 25419
law 25449
subst 25448 246 25423 25438 25450
subst 25422 25445 25423 25447 25451
subst 25422 25423 25363 25444 25452
mp 25420 25421 25453
intro 25454
mp 25367 3152 25455
* 0 25363
+ 25457 51
= 51 25458
spec 25371 0 3152
= 1 25458
= 25458 1
+ 0 51
spec 3 51 3152
= 25458 5444
= 25457 1
* 0 25423
spec 49 25423 3152
= 25457 48
refl 25457
law 25470
subst 25469 25363 25423 25443 25471
subst 25466 25467 0 25468 25472
refl 25458
law 25474
subst 25465 25457 0 25473 25475
subst 25462 25463 51 25464 25476
subst 25461 25458 51 25477 25475
mp 25459 25460 25478
intro 25479
mp 25373 25456 25480
intro 25481
mp 25376 3152 25482
mp 25411 3152 17482
mp 25376 25484 25482
intro 25485
mp 25414 25483 25486
intro 25487
mp 25417 25418 25488
intro 25489
mp 25361 25362 25490
intro 25491
gen 25492
mp 318 25320 25493
intro 25494
imp 132 89
= 236 235
= 235 11374
imp 25498 11769
imp 23156 25499
= 11374 236
imp 25501 2097
imp 20300 25502
all 25503
spec 241 5 3152
spec 25504 17 25505
spec 25500 1 25506
imp 24958 451
spec 221 17 3152
spec 25508 5 25509
mp 25496 25510 3152
mp 462 25507 25511
= 1 7309
refl 235
law 25514
subst 25513 235 236 3152 25515
mp 25497 25512 25516
subst 1888 5 17 25517 4158
mp 37 3152 25518
intro 25519
= 11374 235
imp 25521 15202
imp 147 25522
* 142 208
= 25524 236
imp 25525 12378
imp 14262 25526
all 25527
spec 241 17 3152
spec 25528 5 25529
spec 25523 1 25530
mp 132 25531 3152
mp 237 25532 3152
mp 37 3152 25533
intro 25534
mp 25496 25520 25535
intro 25536
dne 25537
intro 25538
gen 25539
gen 25540
gen 25541
mp 245 25495 25542
intro 25543
= 24311 0
= 142 143
= 1 20978
refl 3590
law 25548
subst 25547 3590 127 12112 25549
subst 25546 0 1 4178 25550
subst 14353 128 17 3152 25551
intro 25552
= 24833 0
= 7457 0
imp 25555 206
spec 233 64 3152
spec 25556 1 25557
+ 4332 5
= 25559 1
= 1 24967
mulS 1 5
law 25562
refl 24311
law 25564
subst 25561 24311 24833 25563 25565
subst 25560 24311 0 3152 25566
mp 25554 25558 25567
mp 206 25553 25568
intro 25569
+ 7309 24311
+ 7309 0
= 25571 25572
+ 1 24967
= 25574 5449
= 24967 0
imp 25575 25576
+ 1 24972
= 25578 13
= 24972 5
imp 25579 25580
all 25581
spec 46 24311 3152
spec 25582 0 25583
spec 25577 7309 25584
* 142 183
+ 25586 24967
= 25587 1
* 128 6
* 6387 183
= 25590 1
* 17 6
* 127 183
= 25593 1
+ 25586 0
= 1 25595
add0 7309
law 25597
refl 25572
law 25599
subst 25596 25572 7309 25598 25600
= 1 25586
refl 7309
law 25603
subst 25602 7309 25592 3152 25604
subst 25594 7309 25572 25601 25605
= 25590 7311
refl 25589
law 25608
subst 25607 128 17 3152 25609
subst 25591 25592 25572 25606 25610
+ 5420 127
+ 64 25612
+ 1 25613
= 1 25590
* 3581 3635
* 6656 3578
= 25617 1
+ 7327 25612
+ 7329 1
= 25620 7458
spec 22 64 6675
spec 25621 25612 25622
* 127 3635
+ 7366 25624
* 142 3578
+ 7369 25626
= 25627 1
+ 7327 25624
+ 7329 25626
= 25630 25620
= 25626 1
spec 6632 5420 6633
+ 3615 163
+ 10971 161
= 25635 1
+ 127 163
+ 142 161
= 25638 143
refl 25637
law 25640
subst 25639 163 5420 8505 25641
= 25635 23662
spec 53 127 3152
refl 25634
law 25645
subst 25643 3615 127 25644 25646
subst 25636 25637 5421 25642 25647
* 142 319
+ 10971 1988
= 25649 25650
spec 23455 51 23456
spec 25651 5 25652
subst 25632 25634 5421 25648 25653
subst 25632 5421 25612 25633 25654
refl 25629
law 25656
subst 25631 25624 25612 25655 25657
+ 1 25626
= 25627 25659
refl 25625
law 25661
subst 25660 7366 7327 7390 25662
subst 25628 25629 25619 25658 25663
* 6656 1
+ 59 1988
= 25665 25666
spec 79 127 20888
spec 25667 3635 25668
subst 25618 25625 25619 25664 25669
subst 25618 25619 25614 25623 25670
* 3581 6
* 6656 183
= 25673 25665
refl 25672
law 25675
subst 25674 6 3635 4399 25676
subst 25607 128 3581 6634 25609
subst 25591 25672 25616 25677 25678
subst 25591 25616 25614 25671 25679
subst 25615 25589 25614 25680 25609
+ 25612 7327
+ 2214 142
+ 25683 7329
= 25684 1
+ 64 127
+ 1 25686
+ 5420 25687
+ 4332 142
+ 5 25689
+ 2214 25690
= 25691 1
+ 5420 25686
+ 1 25693
+ 2214 25689
+ 5 25695
= 25696 8
+ 2214 7457
+ 4332 8432
= 25698 25699
spec 8447 64 8448
spec 25700 127 25701
refl 25694
law 25703
subst 25697 25693 25613 25702 25704
spec 8447 1 8448
spec 22677 25686 25706
subst 25692 25694 25614 25705 25707
+ 127 7327
+ 5420 25709
+ 142 7329
+ 2214 25711
= 25712 8432
= 25711 1
+ 127 64
+ 1 25715
+ 142 4332
+ 5 25717
= 25718 8
spec 6632 64 6633
refl 25716
law 25721
subst 25719 25715 25686 25720 25722
spec 6370 64 21201
subst 25714 25716 25687 25723 25724
refl 25710
law 25726
subst 25713 25709 25687 25725 25727
+ 25683 1
+ 2214 143
= 25729 25730
+ 884 5
+ 25732 1
= 25733 8443
all 25734
spec 23 5420 3152
spec 25735 127 25736
spec 25731 7327 25737
subst 25685 25710 25688 25728 25738
subst 25685 25688 25614 25708 25739
+ 25612 24311
+ 25683 24967
= 25742 25729
= 24967 1
= 24967 59
subst 25745 6 3635 4399 25565
subst 25744 7366 7327 7390 25746
refl 25741
law 25748
subst 25743 24311 7327 25747 25749
= 25587 25574
= 25586 1
= 25586 1988
subst 25753 6 3635 4399 25604
subst 25752 25624 25612 25655 25754
refl 25571
law 25756
subst 25751 7309 25612 25755 25757
subst 25588 25741 25682 25750 25758
subst 25588 25682 25614 25740 25759
subst 25588 25614 25589 25681 25760
subst 25588 25589 25572 25611 25761
mp 25573 25585 25762
mp 25545 25570 25763
mp 15202 3152 25764
intro 25765
gen 25766
mp 131 3152 25767
intro 25768
dne 25769
intro 25770
intro 25771
gen 25772
gen 25773
gen 25774
mp 242 25544 25775
intro 25776
= 10517 0
= 208 0
imp 25778 25779
imp 232 25780
all 25781
= 5449 0
imp 25783 12876
ind 232
mp 25784 25785 12891
= 9 0
nz 8
law 25788
addS 5 1
law 25790
subst 10519 10517 9 25791 10523
subst 10516 10517 0 3152 25792
mp 25787 25789 25793
intro 25794
dne 25795
intro 25796
intro 25797
gen 25798
mp 25782 25786 25799
gen 25800
mp 234 25777 25801
intro 25802
spec 15608 1 15609
spec 9011 5 25804
spec 16751 1 16752
mp 123 25806 3152
mp 202 25807 3152
mp 201 25805 25808
mp 219 25809 3152
mp 17459 17460 25810
intro 25811
dne 25812
intro 25813
intro 25814
gen 25815
gen 25816
mp 230 25803 25817
intro 25818
mp 207 24587 3152
spec 3465 1 3152
+ 648 5
= 25822 1
= 1 148
refl 150
law 25825
subst 25824 150 17 3152 25826
subst 1868 17 150 25827 3510
= 25822 143
+ 3609 1
+ 6363 5
= 25831 1
+ 6363 1
= 25833 6639
spec 7360 127 7361
spec 25834 1 25835
subst 25832 6366 6623 6637 25836
= 25822 13
refl 752
law 25839
subst 25838 386 3609 21745 25840
subst 25823 25830 6623 25837 25841
subst 25823 6623 6620 6654 25842
subst 25829 208 5 14726 25843
subst 25823 150 17 25828 25844
mp 9002 25821 25845
intro 25846
mp 3467 3152 25847
intro 25848
gen 25849
mp 211 25820 25850
intro 25851
dne 25852
mp 9005 3152 25853
intro 25854
= 127 128
subst 25856 0 1 4178 5967
subst 12356 25 5 3152 25857
mp 37 3152 25858
intro 25859
dne 25860
mp 9005 3152 25861
intro 25862
mp 207 25855 25863
intro 25864
dne 25865
mp 9005 3152 25866
intro 25867
gen 25868
mp 122 3152 25869
intro 25870
dne 25871
intro 25872
intro 25873
gen 25874
gen 25875
mp 226 25819 25876
intro 25877
imp 201 89
= 8 183
imp 25880 89
all 25881
imp 25882 89
imp 25879 25883
all 25884
imp 221 25885
all 25886
imp 112 89
imp 25888 1840
all 25889
ind 221
mp 112 3152 12829
intro 25892
dne 25893
intro 25894
gen 25895
mp 25890 25891 25896
spec 189 17 9016
spec 25508 1 3152
imp 722 12590
spec 190 17 3152
spec 25900 1 25901
mp 136 25902 3152
subst 3479 208 5 14726 25903
mp 9005 3152 25904
intro 25905
mp 375 25899 25906
mp 367 25898 25907
subst 24954 208 5 14726 25908
mp 11628 3152 25909
intro 25910
gen 25911
mp 211 25820 25912
intro 25913
dne 25914
mp 25883 3152 25915
intro 25916
spec 112 6 3152
subst 24888 0 1 4178 25918
mp 25883 3152 25919
intro 25920
mp 207 25917 25921
intro 25922
dne 25923
intro 25924
gen 25925
intro 25926
gen 25927
mp 25887 25897 25928
mp 222 25878 25929
intro 25930
imp 25779 89
= 6 208
imp 25933 89
all 25934
imp 25935 89
imp 25932 25936
imp 213 25937
all 25938
imp 12876 89
= 0 208
imp 25941 89
all 25942
imp 25943 89
imp 25940 25944
ind 213
mp 12876 3152 11741
intro 25947
dne 25948
intro 25949
mp 25945 25946 25950
= 208 208
spec 25934 1 3152
refl 208
law 25954
mp 25952 25953 25955
intro 25956
intro 25957
intro 25958
gen 25959
mp 25939 25951 25960
mp 214 25931 25961
intro 25962
mp 201 25805 3152
spec 125 1 3152
spec 124 5 25965
subst 1888 5 1 3152 4158
mp 1803 25966 25967
mp 219 25964 25968
mp 17459 17460 25969
intro 25970
intro 25971
gen 25972
gen 25973
mp 205 25963 25974
intro 25975
nz 1
law 25977
= 10517 4385
= 7513 5449
imp 25980 8909
+ 1 183
= 25982 13
= 183 5
imp 25983 25984
all 25985
spec 46 208 3152
spec 25986 0 25987
spec 25981 5 25988
subst 23162 5 4385 5971 3152
subst 10520 7446 7 23172 10525
subst 10520 7 4385 25990 25991
mp 25979 25989 25992
mp 25779 25978 25993
mp 89 3152 25994
intro 25995
gen 25996
mp 194 3152 25997
intro 25998
dne 25999
intro 26000
gen 26001
mp 197 25976 26002
intro 26003
spec 12620 1 3152
+ 386 5
= 26006 208
= 1 150
refl 25
law 26009
subst 26008 25 5 3152 26010
subst 1888 5 25 26011 4158
= 26006 1
+ 51 42
s 25
s 150
= 1 26016
= 26016 1
+ 42 51
+ 4342 51
= 26020 1
+ 1 3578
spec 6662 17 6664
+ 1 3580
+ 5 3585
= 26025 8
refl 26024
law 26027
subst 26026 3580 3578 3584 26028
+ 4342 1
= 26030 7345
spec 22 17 6675
spec 26031 51 26032
subst 26021 26024 26022 26029 26033
subst 26021 26022 26014 26023 26034
s 42
= 1 26020
+ 42 0
s 26038
+ 4342 0
s 26040
= 26041 208
add0 42
law 26043
refl 26039
law 26045
subst 26042 26038 42 26044 26046
addS 42 0
law 26048
subst 26021 26039 26036 26047 26049
refl 26019
law 26051
subst 26037 26019 26036 26050 26052
= 26016 208
refl 26015
law 26055
subst 26054 25 42 13787 26056
subst 26018 26036 26019 26053 26057
subst 26018 26019 26014 26035 26058
subst 26017 26015 26014 26059 26056
+ 3609 5
= 26061 1
+ 51 150
= 26063 319
refl 7356
law 26065
subst 26064 25 42 13787 26066
= 25830 6366
spec 7360 17 7361
spec 26068 1 26069
subst 26062 7356 26014 26067 26070
= 26006 13
refl 184
law 26073
subst 26072 183 3578 3604 26074
subst 26013 7355 26014 26071 26075
subst 26013 26014 26015 26060 26076
subst 26007 25 5 26012 26077
mp 185 26005 26078
intro 26079
mp 12622 3152 26080
intro 26081
gen 26082
mp 122 3152 26083
intro 26084
dne 26085
intro 26086
gen 26087
gen 26088
mp 191 26004 26089
intro 26090
spec 145 1 3152
+ 128 5
= 26093 18
= 6388 128
= 6387 127
imp 26095 26096
= 18357 8
= 18356 5
imp 26098 26099
all 26100
spec 40 128 3152
spec 26101 17 26102
spec 26097 5 26103
+ 6387 17
= 26105 1
+ 1 4342
+ 148 5
= 1 26108
= 26108 1
+ 6322 5
= 26111 1
+ 5 3581
spec 32 127 7349
+ 17 6387
= 26115 25
refl 7345
law 26117
subst 26116 128 3581 6634 26118
+ 6322 1
+ 17 143
= 26120 26121
spec 20725 127 20726
spec 26122 1 26123
subst 26112 7345 26113 26119 26124
subst 26112 26113 26107 26114 26125
= 26108 13
refl 174
law 26128
subst 26127 150 4342 14072 26129
subst 26110 26030 26107 26126 26130
subst 26109 174 26107 26131 26129
+ 3581 5
+ 6656 17
= 26134 1
+ 1 150
+ 5 148
= 26137 8
refl 26136
law 26139
subst 26138 150 4342 14072 26140
spec 6674 5 6676
subst 26135 26136 26107 26141 26142
= 26105 42
refl 26093
law 26145
subst 26144 128 3581 6634 26146
subst 26106 26133 26107 26143 26147
subst 26106 26107 174 26132 26148
subst 26106 174 18 3152 26149
mp 26094 26104 26150
mp 129 26092 26151
intro 26152
mp 147 3152 26153
intro 26154
gen 26155
mp 177 3152 26156
intro 26157
dne 26158
intro 26159
gen 26160
gen 26161
gen 26162
mp 182 26091 26163
intro 26164
+ 4488 1
= 26166 161
imp 26167 89
all 26168
imp 26169 89
+ 4710 1
= 26171 4488
imp 26172 89
all 26173
imp 26174 89
+ 5420 1988
+ 4488 26176
= 26177 161
spec 26173 26176 3152
+ 2214 64
+ 4710 26180
= 26181 4344
= 1 20619
refl 562
law 26184
subst 26183 562 142 3152 26185
subst 4347 142 562 26186 4352
* 20619 5
+ 2214 26188
+ 4710 26189
* 20619 1
= 26190 26191
= 1 6387
subst 26193 128 17 3152 6460
subst 1868 17 128 26194 3510
= 26190 1
+ 5420 884
+ 11393 26197
+ 64 26198
* 562 128
* 20619 6387
= 1 26201
= 26201 1
+ 5 282
* 26204 3581
+ 17 599
* 26206 6656
= 26207 1
+ 64 5420
+ 11393 884
+ 26209 26210
+ 4332 2214
+ 3052 5479
+ 26212 26213
= 26214 1
+ 5420 26210
+ 64 26216
+ 2214 26213
+ 4332 26218
= 26219 7457
+ 2214 20696
+ 3052 8432
= 26221 26222
spec 8447 11393 8448
spec 26223 884 26224
refl 26217
law 26226
subst 26220 26216 26198 26225 26227
+ 26212 1
= 26229 25699
spec 7501 5420 7502
spec 26230 26210 26231
subst 26215 26217 26199 26228 26232
* 5 3581
* 282 3581
+ 26234 26235
* 17 6656
* 599 6656
+ 26237 26238
= 26239 1
+ 26209 26235
+ 26212 26238
= 26242 26229
= 26238 1
+ 1016 4488
+ 4599 4710
= 26246 1
+ 11393 4488
+ 3052 4710
= 26249 20696
spec 21262 127 21263
refl 26248
law 26252
subst 26250 4488 884 26251 26253
+ 1 4710
= 26246 26255
refl 26245
law 26257
subst 26256 1016 11393 21264 26258
subst 26247 26248 26210 26254 26259
spec 14533 1 14534
spec 6905 127 26261
subst 26244 26245 26210 26260 26262
refl 26241
law 26264
subst 26243 26235 26210 26263 26265
+ 1 26238
= 26239 26267
= 26237 1
+ 59 5420
+ 69 2214
= 26271 8433
refl 26270
law 26273
subst 26272 59 64 22728 26274
spec 20831 1 20832
spec 72 127 26276
subst 26269 26270 26209 26275 26277
refl 26236
law 26279
subst 26268 26234 26209 26278 26280
subst 26240 26241 26211 26266 26281
* 26206 1
+ 70 1391
= 26283 26284
* 150 1
+ 341 59
= 26286 26287
all 26288
spec 80 5 3152
spec 26289 282 26290
spec 26285 3581 26291
subst 26208 26236 26211 26282 26292
subst 26208 26211 26199 26233 26293
* 26204 128
* 26206 6387
= 26296 26283
refl 26295
law 26298
subst 26297 128 3581 6634 26299
* 1 6387
= 26201 26301
spec 13856 5 13857
refl 26200
law 26304
subst 26302 562 26204 26303 26305
subst 26203 26295 26205 26300 26306
subst 26203 26205 26199 26294 26307
subst 26202 26200 26199 26308 26305
+ 11393 5420
+ 64 26310
+ 884 26311
+ 3052 2214
+ 4332 26313
+ 5479 26314
= 26315 1
+ 884 26310
+ 64 26317
+ 5479 26313
+ 4332 26319
= 26320 7457
= 26319 1
+ 884 5420
+ 11393 26323
+ 5479 2214
+ 3052 26325
= 26326 20696
+ 5479 1
+ 1 5479
= 26328 26329
spec 15 884 3152
spec 26330 5420 26331
refl 26324
law 26333
subst 26327 26323 26197 26332 26334
+ 5479 20696
+ 3052 26328
= 26336 26337
+ 2838 8
+ 2838 1
+ 5 26340
= 26339 26341
all 26342
spec 34 884 3152
spec 26343 11393 26344
spec 26338 5420 26345
subst 26322 26324 26198 26335 26346
refl 26318
law 26348
subst 26321 26317 26198 26347 26349
+ 5479 7457
+ 4332 26328
= 26351 26352
spec 26343 64 26344
spec 26353 26310 26354
subst 26316 26318 26199 26350 26355
* 562 1
+ 5420 26357
+ 884 26358
+ 5479 26189
= 26360 26328
= 26189 1
+ 64 11393
+ 5420 26363
+ 4332 3052
+ 2214 26365
= 26366 1
+ 5420 11393
+ 64 26368
+ 2214 3052
+ 4332 26370
= 26371 7457
spec 8434 11393 8435
refl 26369
law 26374
subst 26372 26368 26310 26373 26375
spec 25700 11393 25701
subst 26367 26369 26311 26376 26377
= 26189 8432
= 26188 1
* 26204 1
* 26206 5
= 26382 1
+ 59 1016
+ 69 4599
= 26385 1
+ 64 1016
+ 4332 4599
= 26388 7457
refl 26387
law 26390
subst 26389 1016 11393 21264 26391
= 26385 14504
refl 26384
law 26394
subst 26393 59 64 22728 26395
subst 26386 26387 26363 26392 26396
spec 26285 1 26291
subst 26383 26384 26363 26397 26398
= 26188 64
refl 26357
law 26401
subst 26400 562 26204 26303 26402
subst 26380 26381 26363 26399 26403
refl 26358
law 26405
subst 26379 26357 26363 26404 26406
subst 26362 26364 26311 26378 26407
refl 26359
law 26409
subst 26361 26358 26311 26408 26410
+ 1 26189
= 26190 26412
+ 4488 26358
refl 26414
law 26415
subst 26413 4488 884 26251 26416
subst 26196 26359 26312 26411 26417
subst 26196 26312 26199 26356 26418
subst 26196 26199 26200 26309 26419
subst 26192 128 17 26195 26420
subst 26182 562 142 26187 26421
mp 26178 26179 26422
intro 26423
mp 26175 3152 26424
intro 26425
gen 26426
mp 131 3152 26427
intro 26428
dne 26429
mp 26170 3152 26430
intro 26431
gen 26432
mp 146 3152 26433
intro 26434
dne 26435
intro 26436
intro 26437
gen 26438
gen 26439
gen 26440
gen 26441
mp 173 26165 26442
intro 26443
+ 2800 1
= 26445 148
imp 26446 89
all 26447
imp 26448 89
+ 2803 1
= 26450 2800
imp 26451 89
all 26452
imp 26453 89
+ 2800 8
= 26455 148
spec 26452 8 3152
+ 2803 18
= 26458 3581
+ 20619 1
= 26458 26460
= 26458 1
+ 5 6360
+ 1 26463
+ 562 128
+ 20619 6387
= 1 26466
= 26466 1
+ 26204 3581
+ 26206 6656
= 26470 1
+ 1 6360
+ 5 26472
spec 32 6360 7349
+ 282 3581
+ 5 26475
+ 599 6656
+ 17 26477
= 26478 25
= 26477 1
+ 1 2800
+ 5 2803
= 26482 8
spec 13856 127 13857
refl 26481
law 26485
subst 26483 2800 6360 26484 26486
+ 606 8
+ 5 13983
= 26488 26489
all 26490
spec 34 282 3152
spec 26491 1 26492
spec 6347 127 26493
subst 26480 26481 26472 26487 26494
refl 26476
law 26496
subst 26479 26475 26472 26495 26497
+ 26206 1
+ 17 6345
= 26499 26500
spec 20725 282 20726
spec 26501 3581 26502
subst 26471 26476 26473 26498 26503
subst 26471 26473 26464 26474 26504
+ 26204 128
+ 26206 6387
= 26507 26499
refl 26506
law 26509
subst 26508 128 3581 6634 26510
+ 1 6387
= 26466 26512
refl 26465
law 26514
subst 26513 562 26204 26303 26515
subst 26468 26506 26469 26511 26516
subst 26468 26469 26464 26505 26517
subst 26467 26465 26464 26518 26515
+ 6360 13
+ 142 599
+ 26521 4805
= 26522 1
+ 1 26204
+ 127 26524
+ 5 26206
+ 142 26526
= 26527 1
+ 127 26204
+ 1 26529
+ 142 26206
+ 5 26531
= 26532 8
+ 142 25
= 26534 26121
spec 6644 5 6645
spec 26535 282 26536
refl 26530
law 26538
subst 26533 26529 26463 26537 26539
spec 6370 26204 21201
subst 26528 26530 26464 26540 26541
+ 282 13
+ 127 26543
+ 599 4805
+ 142 26545
= 26546 143
= 26545 1
+ 1 562
+ 5 20619
= 26550 8
refl 26549
law 26552
subst 26551 562 26204 26303 26553
spec 6347 5 26493
subst 26548 26549 26524 26554 26555
refl 26544
law 26557
subst 26547 26543 26524 26556 26558
+ 26521 1
+ 142 6345
= 26560 26561
= 14254 6641
all 26563
spec 23 127 3152
spec 26564 282 26565
spec 26562 13 26566
subst 26523 26544 26525 26559 26567
subst 26523 26525 26464 26542 26568
+ 6360 8
+ 26521 18
= 26571 26560
refl 26570
law 26573
subst 26572 8 13 7483 26574
+ 1 18
= 26458 26576
refl 26455
law 26578
subst 26577 2800 6360 26484 26579
subst 26462 26570 26520 26575 26580
subst 26462 26520 26464 26569 26581
subst 26462 26464 26465 26519 26582
subst 26461 128 17 26195 26583
subst 26459 562 142 26187 26584
mp 26456 26457 26585
intro 26586
mp 26454 3152 26587
intro 26588
gen 26589
mp 131 3152 26590
intro 26591
dne 26592
mp 26449 3152 26593
intro 26594
gen 26595
mp 146 3152 26596
intro 26597
dne 26598
intro 26599
intro 26600
gen 26601
gen 26602
gen 26603
gen 26604
mp 160 26444 26605
intro 26606
= 6368 17
spec 12607 8 3152
+ 282 18
= 26610 1
= 26610 13
= 1 18356
subst 26613 6387 127 3152 18485
subst 2884 127 6387 26614 7314
+ 1 6656
+ 18356 5
= 1 26617
= 26617 1
+ 18648 5
= 26620 1
+ 5 6631
spec 32 142 7349
+ 17 562
= 26624 25
spec 6335 1 6336
refl 6369
law 26627
subst 26625 143 6631 26626 26628
+ 18648 1
+ 17 6333
= 26630 26631
spec 20725 142 20726
spec 26632 1 26633
subst 26621 6369 26622 26629 26634
subst 26621 26622 26616 26623 26635
= 26617 13
spec 6335 5 6336
refl 6388
law 26639
subst 26637 6387 6656 26638 26640
subst 26619 6673 26616 26636 26641
subst 26618 6388 26616 26642 26640
+ 142 13
+ 282 4805
= 26645 1
+ 5 18356
= 26647 8
refl 26512
law 26649
subst 26648 6387 6656 26638 26650
spec 6348 1 6349
spec 6643 5 26652
subst 26646 26512 26616 26651 26653
= 26610 6333
refl 6368
law 26656
subst 26655 8 13 7483 26657
subst 26611 26644 26616 26654 26658
subst 26611 26616 6388 26643 26659
subst 26612 6387 127 26615 26660
subst 26611 128 17 26195 26661
mp 26608 26609 26662
intro 26663
mp 12609 3152 26664
intro 26665
gen 26666
mp 131 3152 26667
intro 26668
dne 26669
mp 20300 3152 26670
intro 26671
gen 26672
mp 131 3152 26673
intro 26674
dne 26675
intro 26676
intro 26677
gen 26678
gen 26679
gen 26680
mp 141 26607 26681
intro 26682
= 4385 1
spec 121 0 3152
= 3588 1
subst 26686 5 1 3152 4389
mp 26684 26685 26687
intro 26688
intro 26689
gen 26690
gen 26691
mp 126 26683 26692
intro 26693
= 5444 208
spec 115 51 3152
subst 1801 208 319 5463 25955
subst 5448 319 208 26697 5446
mp 26695 26696 26698
intro 26699
gen 26700
mp 118 26694 26701
intro 26702
spec 110 1 3152
mp 3 26704 7156
intro 26705
gen 26706
mp 113 26703 26707
intro 26708
= 5449 1
spec 105 0 3152
mp 26710 26711 5453
intro 26712
gen 26713
mp 108 26709 26714
intro 26715
* 1 0
= 26717 0
spec 100 0 3152
mul0 1
law 26720
mp 26718 26719 26721
intro 26722
gen 26723
mp 103 26716 26724
intro 26725
spec 95 1 3152
mp 56 26727 21325
intro 26728
gen 26729
mp 98 26726 26730
intro 26731
spec 90 51 3152
mp 53 26733 7380
intro 26734
gen 26735
mp 93 26732 26736
intro 26737
* 69 208
* 17 236
= 26739 26740
imp 84 26741
all 26742
* 59 0
* 5 26717
= 26744 26745
ind 84
* 69 0
= 26748 1
= 7114 70
= 1 7113
refl 26717
law 26752
subst 26751 26717 0 26721 26753
subst 26750 0 26717 26754 7119
subst 3503 7113 26745 26755 7120
mul0 59
law 26757
subst 26749 0 26745 26756 26758
mp 26746 26747 26759
* 436 6
= 26761 1
+ 82 69
* 436 5
+ 26764 436
= 26765 1
+ 83 69
+ 23795 436
= 26768 1
+ 59 5
* 17 26770
+ 69 17
* 127 26772
= 26773 341
= 1 25592
mulS 5 1
law 26776
refl 236
law 26778
subst 26775 236 26770 26777 26779
refl 26771
law 26781
subst 26774 26770 236 26780 26782
= 1 26773
* 127 1853
+ 23795 341
= 26785 26786
spec 21594 59 21595
spec 26787 5 26788
subst 26784 26771 26767 26789 26782
subst 26769 26771 26740 26783 26790
= 26765 22975
refl 26763
law 26793
subst 26792 82 83 3152 26794
subst 26766 26767 26740 26791 26795
mulS 69 1
law 26797
subst 26762 26763 26740 26796 26798
intro 26799
gen 26800
mp 26743 26760 26801
gen 26802
gen 26803
mp 87 26738 26804
intro 26805
* 2749 5
= 26807 1
* 1 18
* 5 2749
= 26810 1
+ 5417 64
+ 5420 4332
= 26813 1
+ 70 64
+ 163 4332
= 26816 12061
spec 66 1 3152
spec 65 5 26818
refl 26815
law 26820
subst 26817 64 59 26819 26821
= 26813 5519
spec 65 17 26818
refl 26812
law 26825
subst 26823 5417 70 26824 26826
subst 26814 26815 77 26822 26827
* 5 128
+ 5420 59
= 26829 26830
spec 73 17 7387
spec 26831 5 26832
subst 26811 26812 77 26828 26833
* 2749 1
* 1 2749
= 26835 26836
spec 66 18 3152
spec 26837 1 26838
subst 26808 26809 77 26834 26839
gen 26840
gen 26841
gen 26842
mp 81 26806 26843
intro 26844
* 17 10517
+ 69 235
= 26846 26847
imp 72 26848
all 26849
* 5 5449
+ 59 7113
= 26851 26852
ind 72
* 17 4385
= 26855 1
= 69 1
+ 59 0
+ 69 0
= 26859 1853
refl 26858
law 26861
subst 26860 0 7113 7120 26862
= 1 26859
add0 59
law 26865
subst 26864 26858 59 26866 26862
subst 26857 26858 26852 26863 26867
= 26855 70
refl 26851
law 26870
subst 26869 5449 1 5453 26871
subst 26856 59 26852 26868 26872
mp 26853 26854 26873
* 127 10518
= 26875 1
* 17 9
* 127 10505
= 26878 1
+ 68 17
* 127 18
+ 26881 127
= 26882 1
+ 71 17
+ 436 163
+ 26885 127
= 26886 1
+ 70 17
+ 69 26888
+ 163 127
+ 436 26890
= 26891 2051
mulS 17 1
law 26893
subst 25513 235 26888 26894 25515
refl 26889
law 26896
subst 26892 26888 235 26895 26897
+ 26885 1
+ 436 12061
= 26899 26900
+ 12359 1
+ 2082 8
= 26902 26903
all 26904
spec 23 69 3152
spec 26905 70 26906
spec 26901 17 26907
subst 26887 26889 26847 26898 26908
= 26882 3581
refl 26880
law 26911
subst 26910 68 71 3152 26912
subst 26883 26884 26847 26909 26913
mulS 17 8
law 26915
subst 26879 26880 26847 26914 26916
= 26875 341
refl 26846
law 26919
subst 26918 10517 9 25791 26920
subst 26876 26877 26847 26917 26921
intro 26922
gen 26923
mp 26850 26874 26924
gen 26925
gen 26926
mp 75 26845 26927
intro 26928
= 236 5510
imp 65 26930
all 26931
= 26717 48
ind 65
= 7113 1
subst 26935 0 48 5382 26721
mp 26933 26934 26936
= 25592 1
= 26772 1
spec 62 1 3152
spec 61 5 26940
subst 5513 5510 5512 26941 5530
= 26772 42
refl 26770
law 26944
subst 26943 59 64 3152 26945
subst 26939 5512 5510 26942 26946
subst 26938 26770 5510 26947 26777
intro 26948
gen 26949
mp 26932 26937 26950
gen 26951
mp 67 26929 26952
intro 26953
* 6 208
+ 236 208
= 26955 26956
imp 61 26957
all 26958
+ 26717 0
= 24722 26960
ind 61
= 24726 1
+ 7113 0
= 1 26964
add0 26717
law 26966
refl 26960
law 26968
subst 26965 26960 26717 26967 26969
subst 3503 26717 26960 26970 26754
subst 26963 0 26960 26971 24730
mp 26961 26962 26972
* 183 6
= 26974 1
+ 12634 183
= 26976 1
+ 60 6
+ 69 5
+ 26979 183
= 26980 1
+ 60 5
s 26982
+ 26979 17
s 26984
= 26985 1
+ 26770 1
s 26987
+ 26772 5
s 26989
= 26990 1
+ 26770 208
+ 26772 6
= 26993 7513
refl 26992
law 26995
subst 26994 26770 236 26780 26996
= 1 26993
addS 26770 1
law 26999
subst 26998 26992 26988 27000 26996
subst 26991 26992 26956 26997 27001
= 26985 208
+ 26979 1
+ 1853 5
= 27004 27005
+ 532 1
+ 2051 5
= 27007 27008
all 27009
spec 29 59 3152
spec 27010 1 27011
spec 27006 5 27012
refl 26983
law 27014
subst 27003 26982 26987 27013 27015
subst 26986 26988 26956 27002 27016
addS 60 5
law 27018
subst 26981 26983 26956 27017 27019
= 26976 25982
subst 27021 58 60 3152 24842
subst 26977 26978 26956 27020 27022
mulS 6 1
law 27024
subst 26975 24840 26956 27023 27025
intro 27026
gen 27027
mp 26959 26973 27028
gen 27029
mp 63 26954 27030
intro 27031
* 51 208
= 27033 208
imp 56 27034
all 27035
= 17337 0
ind 56
mp 27037 27038 17417
* 51 6
= 27040 1
+ 55 51
+ 248 51
= 27043 1
+ 55 0
s 27045
+ 248 0
s 27047
= 27048 1
s 55
= 249 208
refl 27050
law 27052
subst 27051 55 1 3152 27053
= 27048 208
add0 55
law 27056
refl 27046
law 27058
subst 27055 27045 55 27057 27059
subst 27049 27050 208 27054 27060
addS 55 0
law 27062
subst 27044 27046 208 27061 27063
mulS 51 1
law 27065
subst 27041 27042 208 27064 27066
intro 27067
gen 27068
mp 27036 27039 27069
mp 57 27032 27070
intro 27071
= 7377 1
+ 26717 1
+ 7113 5
= 27075 1
= 27075 13
refl 27074
law 27078
subst 27077 26717 0 26721 27079
subst 27076 2 1 7156 27080
mulS 1 0
law 27082
subst 27073 27074 1 27081 27083
gen 27084
mp 54 27072 27085
intro 27086
* 0 208
= 27088 0
imp 49 27089
all 27090
* 0 0
= 27092 0
ind 49
mul0 0
law 27095
mp 27093 27094 27096
* 0 6
= 27098 1
+ 48 0
+ 4197 0
= 27101 1
add0 48
law 27103
subst 27102 48 0 3152 27104
mulS 0 1
law 27106
subst 27099 27100 0 27105 27107
intro 27108
gen 27109
mp 27091 27097 27110
mp 50 27087 27111
intro 27112
= 128 25
imp 27114 15202
= 143 8
imp 27116 12378
all 27117
spec 40 17 3152
spec 27118 5 27119
spec 27115 1 27120
= 150 1
spec 14 5 5445
subst 4343 13 8 27123 3152
subst 27122 42 8 27124 13787
mp 36 27121 27125
intro 27126
gen 27127
gen 27128
gen 27129
mp 47 27113 27130
intro 27131
+ 17 208
= 27133 10517
imp 27134 37
imp 38 27135
all 27136
= 4385 5449
imp 27138 119
ind 38
subst 26686 5449 1 5453 3152
subst 2098 4385 1 27141 5971
intro 27142
mp 27139 27140 27143
= 26015 9
inj 25 8
law 27146
+ 127 6
= 27148 1
subst 27149 10517 9 25791 3152
= 1 27148
addS 17 1
law 27152
refl 27133
law 27154
subst 27151 27133 26015 27153 27155
subst 26018 27133 9 27150 27156
mp 27145 27147 27157
mp 36 3152 27158
intro 27159
intro 27160
gen 27161
mp 27137 27144 27162
gen 27163
gen 27164
mp 41 27132 27165
intro 27166
+ 127 18
= 27168 1
+ 2749 5
= 27170 1
+ 14306 1
= 27172 21455
spec 20725 17 20726
spec 27173 1 27174
= 27170 13
spec 3582 5 3583
refl 19
law 27178
subst 27176 18 4805 27177 27179
subst 27171 9595 31 27175 27180
= 1 27170
+ 2749 1
= 27183 21454
spec 6390 5 6391
spec 27184 1 27185
subst 27182 19 20 27186 27179
subst 27169 19 31 27181 27187
gen 27188
gen 27189
gen 27190
mp 35 27167 27191
intro 27192
+ 17 13
+ 150 17
= 1 27195
spec 6390 1 6391
spec 20724 5 27197
refl 26
law 27199
subst 27196 26 27194 27198 27200
= 27168 128
refl 20
law 27203
subst 27202 8 13 7483 27204
subst 27169 27194 26 27201 27205
subst 27171 20 26 27206 27186
gen 27207
gen 27208
gen 27209
mp 30 27193 27210
intro 27211
+ 18 208
+ 17 10517
= 27213 27214
imp 21 27215
all 27216
+ 8 0
+ 5 5449
= 27218 27219
ind 21
+ 18 0
= 27222 1
= 1 4385
refl 5449
law 27225
subst 27224 5449 1 5453 27226
subst 10281 1 5449 27227 7159
add0 8
law 27229
subst 27223 8 27219 27228 27230
mp 27220 27221 27231
+ 2749 6
= 27233 1
s 19
s 27170
= 27236 1
s 20
s 27168
= 27239 1
+ 17 9
+ 127 10505
= 27242 128
refl 27241
law 27244
subst 27243 9 10517 25792 27245
= 1 27242
addS 17 8
law 27248
subst 27247 27241 27238 27249 27245
subst 27240 27241 27214 27246 27250
= 27236 208
refl 27235
law 27253
subst 27252 19 20 3152 27254
subst 27237 27238 27214 27251 27255
addS 18 1
law 27257
subst 27234 27235 27214 27256 27258
intro 27259
gen 27260
mp 27217 27232 27261
gen 27262
gen 27263
mp 24 27212 27264
intro 27265
= 10517 9572
imp 14 27267
all 27268
= 5449 2
ind 14
= 1 14244
refl 2
law 27273
subst 27272 2 1 7156 27274
subst 26684 1 2 27275 5453
mp 27270 27271 27276
spec 11 1 3152
spec 10 5 27278
subst 9574 9572 9516 27279 9580
subst 10527 8 13 3152 10529
subst 10516 9516 9572 27280 27281
subst 10520 9 9572 27282 25791
intro 27283
gen 27284
mp 27269 27277 27285
gen 27286
mp 16 27266 27287
intro 27288
+ 6 208
s 10517
= 27290 27291
imp 10 27292
all 27293
+ 208 0
= 27295 5450
ind 10
+ 6 0
= 27298 1
subst 25933 1 5449 27227 25955
add0 208
law 27301
subst 27299 208 5450 27300 27302
mp 27296 27297 27303
+ 183 6
= 27305 1
s 7
s 23160
= 27308 1
s 9
s 10505
= 27311 208
refl 27310
law 27313
subst 27312 9 10517 25792 27314
= 27308 208
refl 27307
law 27317
subst 27316 7 9 3152 27318
subst 27309 27310 27291 27315 27319
addS 6 1
law 27321
subst 27306 27307 27291 27320 27322
intro 27323
gen 27324
mp 27294 27304 27325
gen 27326
mp 12 27289 27327
intro 27328
+ 0 208
= 27330 208
imp 3 27331
all 27332
= 17434 0
ind 3
mp 27334 27335 17436
+ 0 6
= 27337 1
s 2
s 14244
= 27340 208
refl 27339
law 27342
subst 27341 2 1 3152 27343
addS 0 1
law 27345
subst 27338 27339 208 27344 27346
intro 27347
gen 27348
mp 27333 27336 27349
mp 4 27329 27350"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n3 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n5 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n3 + (n6 * n2))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n0 * n8)) = (n5 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n4 = n3)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (Nat.succ n0)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0))))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n3 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n5 + (n0 * n8)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n3 + (n6 * n2)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n0 * n8)) = (n5 + (n0 * n9))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)))))))) → ((((n2 = 0) → (n4 = n3)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n4) = n3))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (n0 * n8)) = (n7 + (n0 * n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ n0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (Nat.succ n0))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (Nat.succ n0)))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))))))))))))) :=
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
