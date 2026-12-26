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
v n1
s 1
= 0 2
z
s 4
v n0
+ 5 6
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 5
+ 14 6
* 5 1
s 16
= 15 17
imp 18 10
all 19
imp 20 10
* 6 17
+ 22 5
= 8 23
imp 24 10
all 25
imp 26 10
imp 27 10
imp 21 28
imp 29 10
s 8
+ 31 6
v n7
= 32 33
imp 34 10
all 35
imp 36 10
+ 2 6
* 31 0
s 39
= 38 40
imp 41 10
all 42
imp 43 10
v n4
* 6 40
+ 46 1
= 45 47
imp 48 10
all 49
imp 50 10
imp 51 10
imp 44 52
imp 53 10
v n8
* 1 55
s 56
+ 57 6
s 31
* 59 0
s 60
= 58 61
imp 62 10
all 63
imp 64 10
* 6 61
+ 66 56
= 45 67
imp 68 10
all 69
imp 70 10
imp 71 10
imp 65 72
imp 73 10
imp 54 74
imp 37 75
all 76
all 77
s 0
+ 79 6
v n5
s 81
* 82 1
s 83
= 80 84
imp 85 10
all 86
imp 87 10
* 6 84
+ 89 0
= 8 90
imp 91 10
all 92
imp 93 10
imp 94 10
imp 88 95
imp 96 10
imp 97 10
imp 78 98
imp 99 10
imp 100 10
imp 30 101
imp 102 10
imp 103 10
all 104
imp 105 10
imp 106 10
all 107
imp 108 10
v n6
* 110 1
+ 8 111
* 110 6
+ 5 113
= 112 114
imp 115 10
all 116
imp 117 10
imp 118 10
all 119
imp 120 10
imp 121 10
imp 109 122
imp 123 10
imp 124 10
all 125
imp 126 10
= 15 0
imp 128 10
all 129
imp 130 10
* 1 6
= 132 45
imp 133 10
all 134
imp 135 10
= 6 5
imp 137 10
= 6 0
imp 138 139
imp 136 140
all 141
imp 142 10
imp 131 143
imp 144 10
* 0 6
= 146 81
imp 147 10
all 148
imp 149 10
= 8 4
= 1 4
imp 151 152
= 7 0
imp 154 10
all 155
imp 156 10
= 38 45
imp 158 10
all 159
imp 160 10
* 0 8
+ 162 6
= 163 81
imp 164 10
imp 161 165
imp 166 10
imp 167 10
all 168
imp 169 10
imp 157 170
imp 171 10
imp 153 172
imp 173 10
= 32 110
imp 175 10
all 176
imp 177 10
v n10
* 1 179
s 180
+ 181 6
= 182 61
imp 183 10
all 184
imp 185 10
+ 66 180
= 45 187
imp 188 10
all 189
imp 190 10
imp 191 10
imp 186 192
imp 193 10
imp 54 194
imp 178 195
all 196
all 197
s 45
* 199 1
s 200
= 80 201
imp 202 10
all 203
imp 204 10
* 6 201
+ 206 0
= 8 207
imp 208 10
all 209
imp 210 10
imp 211 10
imp 205 212
imp 213 10
imp 214 10
imp 198 215
imp 216 10
imp 217 10
imp 30 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 223 10
all 224
imp 225 10
* 55 1
+ 8 227
* 55 6
+ 5 229
= 228 230
imp 231 10
all 232
imp 233 10
imp 234 10
all 235
imp 236 10
imp 237 10
imp 226 238
imp 174 239
imp 150 240
imp 145 241
all 242
all 243
all 244
= 7 1
imp 246 10
all 247
imp 248 10
= 32 45
imp 250 10
all 251
imp 252 10
v n9
* 1 254
s 255
+ 256 6
= 257 61
imp 258 10
all 259
imp 260 10
+ 66 255
= 45 262
imp 263 10
all 264
imp 265 10
imp 266 10
imp 261 267
imp 268 10
imp 54 269
imp 178 270
all 271
all 272
imp 273 215
imp 274 10
imp 275 10
imp 30 276
imp 277 10
imp 278 10
all 279
imp 280 10
imp 281 10
all 282
imp 283 10
* 33 1
+ 8 285
* 33 6
+ 45 287
= 286 288
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
imp 284 296
imp 297 10
imp 298 10
imp 253 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
imp 161 307
imp 249 308
imp 245 309
imp 127 310
imp 13 311
imp 3 312
all 313
all 314
all 315
all 316"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
s 51
+ 788 1
* 51 5
s 790
= 789 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 51
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 184 549
imp 805 89
all 806
imp 807 89
v n10
* 5 809
s 810
+ 811 1
s 183
* 813 127
s 814
= 812 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 810
= 142 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 355 828
imp 808 829
all 830
all 831
* 593 5
s 833
= 695 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 127
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 847 89
imp 832 848
imp 849 89
imp 850 89
imp 804 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
* 720 5
+ 17 860
* 720 1
+ 313 862
= 861 863
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
= 59 720
imp 871 89
all 872
imp 873 89
= 59 313
imp 875 89
all 876
imp 877 89
= 1 51
imp 878 879
imp 874 880
all 881
imp 882 89
imp 541 883
imp 884 89
imp 885 89
imp 870 886
imp 887 89
imp 888 89
imp 859 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 409 897
all 898
v n12
* 5 900
s 901
+ 902 1
= 903 815
imp 904 89
all 905
imp 906 89
+ 820 901
= 142 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 907 913
imp 914 89
imp 355 915
imp 808 916
all 917
all 918
imp 919 848
imp 920 89
imp 921 89
imp 804 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
* 809 5
+ 17 931
* 809 1
+ 313 933
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 59 809
imp 942 89
all 943
imp 944 89
imp 945 880
all 946
imp 947 89
imp 808 948
imp 949 89
imp 950 89
imp 941 951
imp 952 89
imp 953 89
imp 930 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 355 959
imp 541 960
all 961
all 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 899 969
all 970
all 971
all 972
all 973
= 184 0
imp 975 89
all 976
imp 977 89
* 5 394
s 979
+ 980 1
= 981 815
imp 982 89
all 983
imp 984 89
+ 820 979
= 142 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 355 993
imp 978 994
all 995
all 996
imp 804 89
imp 997 998
imp 999 89
imp 1000 89
imp 804 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
all 1009
* 5 549
s 1011
+ 1012 1
= 1013 815
imp 1014 89
all 1015
imp 1016 89
+ 820 1011
= 142 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 355 1025
imp 713 1026
all 1027
all 1028
imp 709 89
imp 1029 1030
imp 1031 89
imp 1032 89
imp 804 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
s 542
= 184 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 1026
all 1047
all 1048
* 127 394
s 1050
+ 1051 1
s 591
* 1053 5
s 1054
= 1052 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 1050
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1049 1069
imp 1070 89
imp 1071 89
imp 804 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1041 1080
all 1081
all 1082
all 1083
imp 1041 89
all 1085
imp 1086 89
all 1087
all 1088
+ 69 1
= 1090 127
imp 1091 89
imp 453 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 259 1100
all 1101
all 1102
= 17 0
= 1 127
imp 1104 1105
+ 268 5
= 1107 142
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 453 1112
imp 1113 89
imp 523 1114
imp 1115 89
imp 1106 1116
imp 1117 89
imp 1094 1118
all 1119
all 1120
all 1121
all 1122
= 5 0
= 1 17
imp 1124 1125
+ 70 5
= 1127 127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 409 1132
imp 1133 89
imp 255 1134
imp 1135 89
imp 1126 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
all 1141
all 1142
imp 298 879
imp 446 1144
all 1145
imp 446 879
imp 298 1147
all 1148
imp 1146 1149
all 1150
all 1151
imp 231 89
all 1153
imp 1154 89
imp 1155 206
all 1156
= 268 18
imp 1158 89
all 1159
imp 1160 89
= 268 5
imp 1162 89
all 1163
imp 1164 89
imp 1161 1165
imp 272 1166
all 1167
all 1168
all 1169
imp 1161 272
imp 1165 1171
all 1172
all 1173
all 1174
+ 17 163
+ 0 268
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 70 5
imp 1185 89
all 1186
imp 1187 89
imp 1184 1188
all 1189
all 1190
* 394 5
+ 142 1192
* 394 1
+ 127 1194
= 1193 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
+ 127 1192
+ 17 1194
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 1193 1204
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1211 1218
imp 1202 1219
all 1220
all 1221
all 1222
all 1223
* 142 5
+ 127 1225
* 142 1
+ 17 1227
= 1226 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
+ 17 1225
+ 127 1227
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1235 1244
all 1245
all 1246
all 1247
= 1227 127
imp 1249 89
all 1250
imp 1251 89
imp 1235 1211
imp 1252 1253
all 1254
all 1255
all 1256
all 1257
imp 1188 1184
all 1259
all 1260
imp 527 879
imp 446 1262
all 1263
imp 298 1262
all 1265
imp 1264 1266
imp 1235 1267
all 1268
all 1269
all 1270
imp 1104 1124
= 7 142
imp 1273 89
all 1274
imp 1275 89
+ 378 1
= 1277 142
imp 1278 89
imp 1276 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 523 1284
imp 1285 89
imp 1272 1286
imp 1287 89
imp 1094 1288
all 1289
all 1290
all 1291
all 1292
imp 1124 206
imp 255 1097
imp 1295 89
imp 1294 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
all 1301
all 1302
= 695 394
imp 1304 89
all 1305
imp 1306 89
* 142 127
+ 1308 17
= 1309 394
imp 1310 89
imp 1307 1311
imp 1312 89
= 7 394
imp 1314 89
all 1315
imp 1316 89
+ 1225 1
= 1318 394
imp 1319 89
imp 1317 1320
imp 1321 89
= 127 5
= 17 1
imp 1324 89
imp 1323 1325
imp 1326 89
imp 1322 1327
imp 1313 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
imp 1118 1094
imp 1288 1336
imp 523 1337
all 1338
all 1339
all 1340
all 1341
imp 1118 1091
imp 1288 1343
all 1344
all 1345
all 1346
all 1347
+ 142 268
= 1176 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1138 1356
all 1357
all 1358
all 1359
* 5 542
s 1361
+ 1362 1
= 1363 815
imp 1364 89
all 1365
imp 1366 89
+ 820 1361
= 142 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 355 1375
imp 978 1376
all 1377
all 1378
= 695 791
imp 1380 89
all 1381
imp 1382 89
+ 796 127
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1379 1392
imp 1393 89
imp 1394 89
imp 804 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 879
all 1404
all 1405
= 695 1055
imp 1407 89
all 1408
imp 1409 89
+ 1060 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1049 1419
imp 1420 89
imp 1421 89
imp 804 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
* 5 720
s 1431
+ 1432 1
= 1433 815
imp 1434 89
all 1435
imp 1436 89
+ 820 1431
= 142 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 355 1445
imp 808 1446
all 1447
all 1448
imp 1449 848
imp 1450 89
imp 1451 89
imp 804 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
* 1 127
= 5 1461
imp 1462 89
imp 1460 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1430 1468
all 1469
all 1470
all 1471
= 592 834
imp 1473 89
all 1474
imp 1475 89
+ 839 142
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1449 1485
imp 1486 89
imp 1487 89
imp 804 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1460 119
imp 1496 1497
all 1498
all 1499
all 1500
all 1501
* 5 753
s 1503
+ 1504 1
= 1505 815
imp 1506 89
all 1507
imp 1508 89
+ 820 1503
= 142 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1509 1515
imp 1516 89
imp 355 1517
imp 713 1518
all 1519
all 1520
imp 1521 1030
imp 1522 89
imp 1523 89
imp 804 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
+ 720 542
= 184 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 1518
all 1538
all 1539
* 394 127
s 1541
+ 1542 1
+ 542 142
s 1544
* 1545 5
s 1546
= 1543 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 1541
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1540 1561
imp 1562 89
imp 1563 89
imp 804 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1532 1572
all 1573
all 1574
imp 1041 1575
all 1576
all 1577
all 1578
imp 207 123
imp 1188 1580
all 1581
all 1582
= 48 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
all 1588
imp 298 119
imp 1188 1590
all 1591
all 1592
= 59 51
imp 1594 89
all 1595
imp 1596 89
imp 1597 879
all 1598
* 127 142
+ 1600 69
+ 51 70
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1146
all 1610
all 1611
all 1612
= 184 720
imp 1614 89
all 1615
imp 1616 89
imp 1617 1518
all 1618
all 1619
* 1042 5
s 1621
= 695 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 127
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1620 1636
imp 1637 89
imp 1638 89
imp 804 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
* 549 5
+ 17 1648
* 549 1
+ 51 1650
= 1649 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1647 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 713 1446
all 1665
all 1666
imp 1667 1030
imp 1668 89
imp 1669 89
imp 804 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 59 542
imp 1679 89
all 1680
imp 1681 89
imp 1682 1144
all 1683
imp 1678 1684
imp 405 1685
imp 1664 1686
all 1687
all 1688
all 1689
all 1690
all 1691
* 313 549
s 1693
= 7 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 5
= 720 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
= 1 394
= 5 142
imp 1708 1709
imp 1708 89
imp 1711 119
imp 1712 89
imp 1710 1713
imp 1714 89
imp 1715 89
imp 1707 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 409 1724
all 1725
* 313 753
s 1727
= 7 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 5
= 809 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
= 1 549
= 5 542
imp 1742 1743
imp 1742 89
imp 1745 119
imp 1746 89
imp 1744 1747
imp 1748 89
imp 1749 89
imp 1741 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 355 1755
imp 541 1756
all 1757
all 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1726 1765
all 1766
all 1767
all 1768
all 1769
all 1770
= 142 127
imp 1772 1125
imp 1772 89
= 1 5
imp 1774 1775
imp 1776 89
imp 1773 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
all 1782
all 1783
all 1784
all 1785
all 1765
all 1787
all 1788
all 1789
all 1790
= 128 142
imp 1792 89
all 1793
imp 1794 89
= 25 142
imp 1796 89
all 1797
imp 1798 89
= 5 17
imp 1800 89
= 5 127
imp 1802 1125
imp 1802 89
imp 1804 1775
imp 1805 89
imp 1803 1806
imp 1807 89
imp 1808 1276
imp 1801 1809
imp 1799 1810
imp 1795 1811
all 1812
all 1813
all 1814
all 1815
= 17 127
imp 1817 89
= 17 142
imp 1819 1105
imp 1819 89
imp 1821 1125
imp 1822 89
imp 1820 1823
imp 1824 89
imp 1709 1105
imp 1709 89
imp 1827 1775
imp 1828 89
imp 1826 1829
imp 1830 89
imp 1831 37
imp 1825 1832
imp 1804 1833
imp 1818 1834
all 1835
all 1836
all 1837
all 1838
all 1839
= 184 593
imp 1841 89
all 1842
imp 1843 89
= 7 591
imp 1845 89
all 1846
imp 1847 89
imp 762 1848
imp 1844 1849
all 1850
all 1851
= 695 1042
imp 1853 89
all 1854
imp 1855 89
* 183 753
s 1857
= 7 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 5
= 809 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 37
imp 1741 1872
imp 1046 1873
imp 1856 1874
all 1875
all 1876
all 1877
* 313 542
s 1879
= 7 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 5
= 549 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
= 1 142
imp 1894 1802
imp 1894 89
imp 1896 119
imp 1897 89
imp 1895 1898
imp 1899 89
imp 1900 89
imp 1741 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 558 1906
imp 541 1907
all 1908
all 1909
imp 558 1276
imp 541 1911
all 1912
all 1913
= 695 542
imp 1915 89
all 1916
imp 1917 89
imp 729 37
imp 1707 1919
imp 713 1920
imp 1918 1921
all 1922
all 1923
all 1924
imp 1925 89
imp 1914 1926
imp 1927 89
imp 1910 1928
imp 1893 1929
imp 1878 1930
imp 1852 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
all 1938
= 7 753
imp 1940 89
all 1941
imp 1942 89
imp 355 1943
imp 541 1944
all 1945
all 1946
imp 777 37
imp 654 1948
imp 713 1949
imp 1918 1950
all 1951
all 1952
all 1953
= 128 549
imp 1955 89
all 1956
imp 1957 89
imp 1954 1958
imp 1947 1959
all 1960
all 1961
all 1962
= 7 1042
imp 1964 89
all 1965
imp 1966 89
imp 355 1967
imp 1844 1968
all 1969
all 1970
imp 1046 1949
imp 1856 1972
all 1973
all 1974
all 1975
= 695 591
imp 1977 89
all 1978
imp 1979 89
imp 1976 1980
imp 1971 1981
imp 1963 1982
all 1983
all 1984
all 1985
all 1986
= 7 542
imp 1988 89
all 1989
imp 1990 89
imp 355 1991
imp 541 1992
all 1993
all 1994
imp 1954 1795
imp 1995 1996
all 1997
all 1998
all 1999
all 2000
* 6 394
s 2002
= 184 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 17
= 542 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 1276 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
= 695 17
imp 2024 89
all 2025
imp 2026 89
imp 2023 2027
imp 409 2028
imp 1925 2029
imp 1914 2030
all 2031
all 2032
all 2033
all 2034
all 2035
imp 777 453
imp 770 2037
all 2038
all 2039
= 695 142
imp 2041 89
all 2042
imp 2043 89
= 184 142
imp 2045 89
all 2046
imp 2047 89
= 7 414
imp 2049 89
all 2050
imp 2051 89
* 1 414
+ 2053 5
= 542 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
= 7 411
imp 2062 89
all 2063
imp 2064 89
* 1 411
+ 2066 5
= 542 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 37
imp 2061 2075
imp 2048 2076
imp 2044 2077
all 2078
all 2079
all 2080
= 184 455
imp 2082 89
all 2083
imp 2084 89
* 1 455
+ 2086 17
= 394 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 453 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 409 2100
all 2101
imp 2081 2102
imp 2040 2103
all 2104
all 2105
all 2106
imp 201 89
imp 2108 219
all 2109
all 2110
+ 17 1192
+ 51 1194
= 2112 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 1041 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
* 542 5
+ 17 2127
* 542 1
+ 51 2129
= 2128 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 1678 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1532 1659
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 409 2149
imp 259 2150
all 2151
imp 2152 89
imp 2143 2153
imp 2154 89
imp 2155 89
imp 219 2156
imp 2157 89
imp 2158 89
imp 259 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2126 2164
imp 259 2165
all 2166
all 2167
all 2168
+ 161 1192
+ 378 1194
= 2170 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 1202 2178
all 2179
all 2180
all 2181
all 2182
imp 1460 2138
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
+ 549 542
= 184 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 1446
all 2194
all 2195
+ 394 142
s 2197
* 2198 5
s 2199
= 695 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 127
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
imp 2213 89
imp 2196 2214
imp 2215 89
imp 2216 89
imp 804 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 2138
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 2143
imp 2188 2231
all 2232
all 2233
all 2234
all 2235
+ 17 268
= 1176 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
all 2244
all 2245
* 17 142
+ 2247 1192
* 17 127
+ 2249 1194
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 1202 2257
all 2258
all 2259
all 2260
all 2261
+ 394 2127
+ 142 2129
= 2263 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
+ 127 2127
+ 17 2129
= 2272 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
+ 1541 2127
+ 161 2129
= 2281 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2280 2289
imp 2271 2290
all 2291
all 2292
all 2293
all 2294
all 2295
imp 2143 2230
imp 2188 2297
all 2298
all 2299
all 2300
all 2301
* 549 542
= 184 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 1446
all 2308
all 2309
* 394 142
s 2311
* 2312 5
s 2313
= 695 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 127
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 89
imp 2310 2328
imp 2329 89
imp 2330 89
imp 804 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 2138
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
all 2344
imp 2126 2345
all 2346
all 2347
all 2348
imp 453 2149
imp 259 2350
all 2351
imp 2143 1188
imp 2352 2353
imp 2188 2354
imp 255 2355
all 2356
all 2357
all 2358
all 2359
= 789 5
imp 2361 89
all 2362
imp 2363 89
imp 879 89
imp 2365 1775
imp 298 2366
all 2367
imp 2368 89
imp 2364 2369
imp 2370 89
imp 2371 89
imp 1775 89
imp 2373 89
imp 2365 2374
imp 2375 89
imp 2376 89
imp 298 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2372 2382
imp 2364 2383
all 2384
imp 1124 89
imp 207 2386
imp 1188 2387
all 2388
all 2389
imp 409 89
imp 2364 2391
imp 2392 89
imp 2393 89
imp 298 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2372 2399
imp 2364 2400
all 2401
imp 1188 1165
imp 272 2403
all 2404
all 2405
all 2406
* 0 0
+ 2408 1
= 2409 0
imp 2410 89
all 2411
imp 2412 89
* 51 51
= 246 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
s 369
+ 2422 1
* 6 6
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
all 2428
+ 369 1
= 2430 369
imp 2431 89
all 2432
imp 2433 89
imp 2428 89
imp 2434 2435
imp 2436 89
all 2437
= 2430 17
imp 2439 89
all 2440
imp 2441 89
= 184 2424
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2442 2447
imp 2448 89
= 2430 313
imp 2450 89
all 2451
imp 2452 89
s 313
+ 2454 1
= 2455 2424
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2449 2465
all 2466
all 2467
imp 2449 89
all 2469
imp 2470 89
all 2471
= 5 51
imp 2473 89
imp 202 2372
imp 2474 2475
imp 1188 2476
all 2477
all 2478
= 789 17
imp 2480 89
all 2481
imp 2482 89
imp 201 2372
imp 2483 2484
imp 1188 2485
all 2486
all 2487
= 592 127
imp 2489 89
all 2490
imp 2491 89
s 161
+ 2493 1
= 2494 163
imp 2495 89
all 2496
imp 2497 89
imp 123 2498
imp 255 2499
imp 2492 2500
all 2501
all 2502
all 2503
all 2504
= 7 369
imp 2506 89
all 2507
imp 2508 89
imp 2364 2509
all 2510
imp 2449 409
imp 2483 2512
all 2513
all 2514
all 2512
imp 2364 2516
all 2517
* 17 17
+ 2519 1
= 2520 127
imp 2521 89
all 2522
imp 2523 89
= 2430 127
imp 2525 89
all 2526
imp 2527 89
= 695 2424
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2528 2533
imp 2534 89
imp 2535 123
imp 2524 2536
all 2537
all 2538
all 2539
all 2536
imp 298 89
imp 2541 2542
imp 2364 2543
all 2544
imp 2545 89
imp 2364 2546
imp 2547 89
imp 2371 2548
imp 2548 2371
imp 2550 89
imp 2549 2551
imp 2552 89
all 2553
imp 446 89
imp 219 2555
imp 2364 2556
all 2557
imp 2365 1125
imp 446 2559
all 2560
imp 2561 89
imp 2483 2562
imp 2563 89
imp 2558 2564
imp 2446 2565
imp 2483 2566
all 2567
all 2568
= 789 788
imp 2570 89
all 2571
imp 2572 89
= 59 788
imp 2574 89
all 2575
imp 2576 89
= 1 788
imp 2365 2578
imp 2577 2579
all 2580
imp 2581 89
imp 2573 2582
imp 2583 89
imp 2371 2542
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2365 2589
all 2590
imp 2371 259
all 2592
= 789 127
imp 2594 89
all 2595
imp 2596 89
imp 2365 1105
imp 527 2598
all 2599
imp 2600 89
imp 2597 2601
imp 2602 89
= 268 394
imp 2604 89
all 2605
imp 2606 89
= 1277 394
imp 2608 89
imp 1276 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 523 2614
imp 2615 89
imp 1272 2616
imp 2617 89
imp 713 829
all 2619
all 2620
imp 2621 1030
imp 2622 89
imp 2623 89
imp 804 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
+ 51 862
= 861 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2632 2641
imp 2618 2642
imp 2607 2643
imp 2603 2644
all 2645
all 2646
all 2647
imp 2143 89
imp 409 2649
imp 259 2650
imp 2648 2651
imp 2188 2652
all 2653
all 2654
all 2655
all 2656
+ 17 142
+ 2658 1192
+ 17 127
+ 2660 1194
= 2659 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1202
all 2669
all 2670
all 2671
all 2672
imp 1202 2668
all 2674
all 2675
all 2676
all 2677
+ 127 17
+ 2679 1227
= 1226 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1165
imp 1165 2687
imp 2689 89
imp 2688 2690
imp 2691 89
all 2692
all 2693
all 2694
= 1227 5
imp 2696 89
all 2697
imp 2698 89
imp 1202 2699
imp 2699 1202
imp 2701 89
imp 2700 2702
imp 2703 89
imp 120 2704
all 2705
all 2706
all 2707
all 2708
+ 1050 2127
+ 1600 2129
= 2710 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 2129 163
imp 2719 89
all 2720
imp 2721 89
imp 2722 1188
all 2723
+ 394 69
+ 142 70
= 2725 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2724 2733
imp 2718 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 298 298
imp 102 2741
all 2742
imp 2743 89
imp 92 2744
imp 2745 89
imp 2746 89
imp 102 2747
imp 2748 89
all 2749
imp 446 298
imp 527 2751
all 2752
imp 2753 89
imp 298 2754
imp 2755 89
imp 2756 89
imp 446 2757
imp 2758 89
imp 527 298
imp 446 2760
all 2761
imp 2762 89
imp 446 2763
imp 2764 89
imp 2765 89
imp 298 2766
imp 2767 89
imp 2759 2768
all 2769
all 2770
all 2771
imp 398 298
imp 527 2773
all 2774
imp 2775 89
imp 527 2776
imp 2777 89
imp 2778 89
imp 446 2779
imp 2780 89
imp 446 2773
all 2782
imp 2783 89
imp 527 2784
imp 2785 89
imp 2786 89
imp 298 2787
imp 2788 89
imp 2781 2789
imp 1202 2790
all 2791
all 2792
all 2793
all 2794
= 127 0
imp 2796 1800
+ 1227 17
= 2798 127
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2048 2803
imp 2804 89
imp 389 2805
imp 2806 89
imp 2797 2807
imp 2808 89
imp 398 2760
all 2810
imp 2811 89
imp 446 2812
imp 2813 89
imp 2814 89
imp 527 2815
imp 2816 89
imp 2789 2817
imp 2809 2818
all 2819
all 2820
all 2821
all 2822
imp 2759 89
all 2824
imp 2825 89
imp 405 2826
all 2827
all 2828
all 2829
all 2826
all 2831
* 378 1
= 2833 163
imp 2834 89
all 2835
imp 2836 89
imp 1188 2837
all 2838
all 2839
all 2840
imp 1104 89
imp 2837 1188
imp 2842 2843
all 2844
all 2845
all 2846
= 268 142
imp 2848 89
all 2849
imp 2850 89
imp 398 527
imp 1682 2852
all 2853
imp 2854 89
imp 2851 2855
imp 2856 89
imp 2857 89
imp 2607 2858
imp 2859 89
* 17 394
= 59 2861
imp 2862 89
all 2863
imp 2864 89
= 59 2247
imp 2866 89
all 2867
imp 2868 89
= 59 2249
imp 2870 89
all 2871
imp 2872 89
imp 2869 2873
imp 2865 2874
imp 2860 2875
all 2876
all 2877
all 2878
all 2879
all 2880
imp 119 1188
all 2882
all 2883
= 55 17
imp 2885 89
all 2886
imp 2887 89
imp 298 1597
imp 446 2889
all 2890
imp 2891 89
imp 97 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
imp 1146 2897
all 2898
all 2899
= 59 378
imp 2901 89
all 2902
imp 2903 89
imp 2904 446
imp 446 2904
imp 2906 89
imp 2905 2907
imp 2908 89
imp 1149 2909
all 2910
all 2911
all 2912
imp 398 1144
all 2914
imp 2257 1202
imp 2915 2916
all 2917
all 2918
all 2919
all 2920
= 184 809
imp 2922 89
all 2923
imp 2924 89
v n11
* 5 2926
s 2927
+ 2928 1
= 2929 815
imp 2930 89
all 2931
imp 2932 89
+ 820 2927
= 142 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 355 2941
imp 2925 2942
all 2943
all 2944
s 720
* 2946 5
s 2947
= 695 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 127
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 804 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 753 5
+ 17 2974
* 753 1
+ 51 2976
= 2975 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2973 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
= 268 720
imp 2991 89
all 2992
imp 2993 89
= 1277 720
imp 2995 89
imp 1276 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 523 3001
imp 3002 89
imp 1272 3003
imp 3004 89
v n13
* 5 3006
s 3007
+ 3008 1
= 3009 815
imp 3010 89
all 3011
imp 3012 89
+ 820 3007
= 142 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 355 3021
imp 713 3022
all 3023
all 3024
imp 3025 1030
imp 3026 89
imp 3027 89
imp 804 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
* 2926 5
+ 17 3037
* 2926 1
+ 51 3039
= 3038 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3036 3048
imp 3005 3049
imp 2994 3050
imp 2603 3051
all 3052
all 3053
all 3054
= 592 394
imp 3056 89
all 3057
imp 3058 89
imp 1617 829
all 3060
all 3061
= 592 1622
imp 3063 89
all 3064
imp 3065 89
+ 1627 142
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3077 89
imp 804 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
+ 127 860
+ 17 862
= 3087 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 127 17
imp 3095 3096
imp 859 3097
imp 3086 3098
imp 1307 3099
imp 3059 3100
imp 3055 3101
imp 2990 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
= 127 6
+ 142 1650
= 1649 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 1532 3120
imp 3121 89
imp 3122 89
imp 2048 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 1276 3131
imp 259 3132
imp 2648 3133
imp 2188 3134
imp 255 3135
imp 3111 3136
all 3137
all 3138
all 3139
all 3140
hyp
intro 3142
imp 713 960
all 3144
all 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 453 897
all 3152
imp 808 2942
all 3154
all 3155
imp 3156 848
imp 3157 89
imp 3158 89
imp 804 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
+ 313 2976
= 2975 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
= 59 753
imp 3176 89
all 3177
imp 3178 89
imp 3179 880
all 3180
imp 3181 89
imp 713 3182
imp 3183 89
imp 3184 89
imp 3175 3185
imp 3186 89
imp 3187 89
imp 3167 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 409 3196
all 3197
imp 808 3022
all 3199
all 3200
imp 3201 848
imp 3202 89
imp 3203 89
imp 804 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
+ 313 3039
= 3038 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 59 2926
imp 3221 89
all 3222
imp 3223 89
imp 3224 880
all 3225
imp 3226 89
imp 1617 3227
imp 3228 89
imp 3229 89
imp 3220 3230
imp 3231 89
imp 3232 89
imp 3212 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 355 3238
imp 541 3239
all 3240
all 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3198 3248
imp 541 948
imp 3250 89
imp 3251 89
imp 941 3252
imp 3253 89
imp 3254 89
imp 930 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 409 3263
all 3264
v n14
* 5 3266
s 3267
+ 3268 1
= 3269 815
imp 3270 89
all 3271
imp 3272 89
+ 820 3267
= 142 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 355 3281
imp 808 3282
all 3283
all 3284
imp 3285 848
imp 3286 89
imp 3287 89
imp 804 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
* 900 5
+ 17 3297
* 900 1
+ 313 3299
= 3298 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
= 59 900
imp 3308 89
all 3309
imp 3310 89
imp 3311 880
all 3312
imp 3313 89
imp 808 3314
imp 3315 89
imp 3316 89
imp 3307 3317
imp 3318 89
imp 3319 89
imp 3296 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 355 3325
imp 541 3326
all 3327
all 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3265 3335
all 3336
imp 541 3227
imp 3338 89
imp 3339 89
imp 3220 3340
imp 3341 89
imp 3342 89
imp 859 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 409 3351
all 3352
* 3006 5
+ 17 3354
* 3006 1
+ 313 3356
= 3355 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
= 59 3006
imp 3365 89
all 3366
imp 3367 89
imp 3368 880
all 3369
imp 3370 89
imp 808 3371
imp 3372 89
imp 3373 89
imp 3364 3374
imp 3375 89
imp 3376 89
imp 930 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 355 3382
imp 541 3383
all 3384
all 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3353 3392
all 3393
all 3394
spec 973 127 3142
spec 3395 17 3396
spec 3337 5 3397
spec 3249 5 3398
imp 1532 89
all 3400
imp 2632 89
all 3402
imp 3403 89
spec 1088 127 3142
spec 3404 1 3405
imp 1617 2942
all 3407
all 3408
imp 3409 1636
imp 3410 89
imp 3411 89
imp 804 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 3188
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 542 0
imp 3429 1775
= 246 549
imp 3431 89
all 3432
imp 3433 89
= 7 549
imp 3435 89
all 3436
imp 3437 89
+ 1650 5
= 3439 17
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3434 3446
imp 3447 89
imp 3430 3448
imp 3449 89
imp 3450 89
all 3451
spec 1142 1 3142
spec 1141 394 3453
= 184 753
imp 3455 89
all 3456
imp 3457 89
imp 3458 916
all 3459
all 3460
s 549
* 3462 5
s 3463
= 695 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 127
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 3480 89
imp 804 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 954
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 874 1144
all 3498
spec 213 1 3142
mp 207 3500 3142
imp 2925 3022
all 3502
all 3503
imp 3504 2962
imp 3505 89
imp 3506 89
imp 804 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 3233
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
spec 3521 1 3142
+ 593 1
= 3525 1622
imp 3526 89
all 3527
imp 3528 89
+ 1627 394
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 3537 89
imp 3409 3538
imp 3539 89
imp 3540 89
imp 804 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
+ 142 2974
+ 183 2976
= 3550 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
= 59 183
imp 3559 89
all 3560
imp 3561 89
imp 3562 879
imp 3179 3563
all 3564
imp 3565 89
imp 1991 3566
imp 3567 89
imp 3568 89
imp 3558 3569
imp 3570 89
imp 3571 89
imp 3549 3572
imp 3573 89
spec 3492 17 3142
mp 3549 3142 3142
+ 394 931
+ 17 933
= 3577 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
+ 127 2974
+ 142 2976
= 3586 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
+ 142 931
= 3595 3578
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
+ 142 933
= 932 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3602 3610
+ 127 3037
+ 17 3039
= 3612 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
+ 127 3039
= 3038 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3620 3628
all 3629
spec 1247 549 3142
spec 3630 5 3631
spec 3611 17 3632
= 549 0
imp 3634 1800
= 246 720
imp 3636 89
all 3637
imp 3638 89
+ 862 17
= 3640 127
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 1617 3645
imp 3646 89
imp 3639 3647
imp 3648 89
imp 3635 3649
imp 3650 89
= 720 0
imp 3652 1105
= 246 753
imp 3654 89
all 3655
imp 3656 89
+ 2976 5
= 3658 142
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 1943 3663
imp 3664 89
imp 3657 3665
imp 3666 89
imp 3653 3667
imp 3668 89
+ 394 933
= 932 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3669 3677
imp 1124 1894
= 1127 394
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 409 3684
imp 3685 89
imp 255 3686
imp 3687 89
imp 3679 3688
imp 3689 89
+ 542 268
= 1176 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3690 3698
all 3699
spec 1359 17 3142
spec 3700 549 3701
spec 3678 5 3702
mp 3651 3703 3142
mp 3594 3633 3704
subst 3585 5 208 3142 3705
mp 3558 3142 3706
s 6
+ 3708 1
= 3709 1042
imp 3710 89
all 3711
imp 3712 89
+ 813 1
= 3714 6
imp 3715 89
all 3716
imp 3717 89
imp 3718 201
spec 282 208 3142
spec 3719 394 3720
= 3714 5
imp 3722 89
all 3723
imp 3724 89
subst 1943 5 208 3142 3142
subst 3725 549 593 3142 3726
mp 3713 3721 3727
mp 1991 3142 3728
imp 945 1144
all 3730
subst 3731 5 208 3142 3142
mp 3565 3729 3732
intro 3733
mp 3568 3707 3734
intro 3735
mp 3571 3576 3736
intro 3737
mp 3574 3575 3738
intro 3739
mp 3494 3524 3740
intro 3741
mp 3523 3142 3742
intro 3743
gen 3744
mp 211 3501 3745
intro 3746
dne 3747
intro 3748
= 542 51
= 51 542
= 789 549
imp 3752 89
all 3753
imp 3754 89
= 51 1
imp 3756 89
imp 2364 3757
spec 204 51 3142
spec 3758 542 3759
refl 542
law 3761
subst 1742 542 591 3142 3762
= 246 394
imp 3764 89
all 3765
imp 3766 89
= 789 6
imp 3768 89
all 3769
imp 3770 89
imp 259 3771
spec 190 51 3142
spec 3772 142 3773
mp 3767 3774 3142
subst 2364 591 542 3763 3775
mp 3755 3760 3776
subst 1742 542 51 3142 3762
mp 3751 3777 3778
intro 3779
= 1650 5
imp 3781 89
all 3782
imp 3783 89
= 1650 549
imp 3785 89
all 3786
imp 3787 89
spec 3498 542 3142
spec 92 542 3142
mp 3788 3789 3790
= 862 5
imp 3792 89
all 3793
imp 3794 89
refl 1
law 3796
subst 1775 1 0 3142 3797
spec 102 542 3142
subst 3795 0 1 3798 3799
mp 3784 3791 3800
mp 3750 3780 3801
intro 3802
mp 207 3749 3803
intro 3804
mp 3447 3142 3142
intro 3806
intro 3807
mp 3449 3142 3808
intro 3809
dne 3810
spec 250 142 3142
subst 259 591 542 3763 3812
mp 3434 3811 3813
mp 3438 3142 3142
intro 3815
intro 3816
mp 3445 3814 3817
intro 3818
dne 3819
mp 3438 3805 3820
intro 3821
imp 874 879
imp 298 3823
all 3824
spec 1151 1 3142
spec 1150 542 3826
imp 446 3823
all 3828
+ 17 2976
= 3550 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3179 879
imp 527 3838
all 3839
imp 298 3838
all 3841
imp 3840 3842
imp 3837 3843
+ 127 931
= 3845 3578
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 945 879
imp 446 3853
all 3854
imp 298 3853
all 3856
imp 3855 3857
imp 3852 3858
all 3859
spec 1270 542 3142
spec 3860 5 3861
spec 3844 1 3862
+ 127 862
= 861 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 3586 3830
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
+ 127 2976
= 2975 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3878 3886
+ 127 933
= 932 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3852 3895
all 3896
spec 1247 542 3142
spec 3897 1 3898
spec 3887 5 3899
imp 3634 1125
= 7 720
imp 3902 89
all 3903
imp 3904 89
+ 862 5
= 3906 127
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3639 3913
imp 3914 89
imp 3901 3915
imp 3916 89
= 2975 3587
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3917 3924
imp 1124 1105
= 1127 142
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 409 3931
imp 3932 89
imp 255 3933
imp 3934 89
imp 3926 3935
imp 3936 89
+ 394 268
= 1176 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3937 3945
all 3946
spec 1359 5 3142
spec 3947 542 3948
spec 3925 1 3949
mp 3450 3950 3142
mp 3871 3900 3951
mp 3095 3863 3952
imp 874 1147
all 3954
imp 3179 1144
all 3956
imp 3957 3842
spec 1151 542 3142
spec 3958 5 3959
imp 832 1485
imp 3961 89
imp 3962 89
imp 804 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 128 394
imp 3972 89
all 3973
imp 3974 89
= 184 2926
imp 3976 89
all 3977
imp 3978 89
imp 3979 916
all 3980
all 3981
s 753
* 3983 5
s 3984
= 695 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 127
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
imp 3998 89
imp 3982 3999
imp 4000 89
imp 4001 89
imp 804 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
+ 51 933
= 932 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4010 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
= 143 542
imp 4025 89
all 4026
imp 4027 89
imp 3420 3957
imp 4028 4029
imp 4024 4030
= 184 900
imp 4032 89
all 4033
imp 4034 89
imp 4035 3022
all 4036
all 4037
s 809
* 4039 5
s 4040
= 695 4041
imp 4042 89
all 4043
imp 4044 89
* 1 4041
+ 4046 127
= 17 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4045 4052
imp 4053 89
imp 4054 89
imp 4038 4055
imp 4056 89
imp 4057 89
imp 804 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 3048
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 25 549
imp 4072 89
all 4073
imp 4074 89
imp 713 916
all 4076
all 4077
imp 4078 1030
imp 4079 89
imp 4080 89
imp 804 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 3731
imp 4075 4090
imp 4071 4091
all 4092
imp 1617 3282
all 4094
all 4095
imp 4096 1636
imp 4097 89
imp 4098 89
imp 804 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
+ 51 3299
= 3298 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4107 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 3224 1144
all 4122
imp 3036 4123
imp 405 4124
imp 4121 4125
all 4126
all 4127
+ 51 3356
= 3355 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 1647 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 3311 1144
all 4143
imp 1678 4144
imp 405 4145
imp 4142 4146
all 4147
all 4148
all 4149
spec 1691 542 3142
spec 4150 394 4151
spec 4128 142 4152
spec 4093 17 4153
spec 4031 5 4154
mp 2990 4155 3142
= 128 313
imp 4157 89
all 4158
imp 4159 89
= 143 591
imp 4161 89
all 4162
imp 4163 89
= 592 5
imp 4165 89
all 4166
imp 4167 89
imp 4168 665
imp 4164 4169
+ 394 1
= 4171 17
imp 4172 89
all 4173
imp 4174 89
= 4171 5
imp 4176 89
all 4177
imp 4178 89
imp 123 4179
imp 4175 4180
all 4181
spec 140 17 3142
spec 4182 183 4183
spec 4170 142 4184
spec 117 17 3142
mp 4160 4185 4186
mp 1307 4187 3142
mp 3975 4156 4188
mp 3971 4189 3142
mp 3955 3960 4190
mp 3829 3953 4191
mp 3825 3827 4192
mp 3499 3822 4193
mp 3497 3142 4194
intro 4195
gen 4196
mp 3452 3454 4197
intro 4198
dne 4199
mp 3428 3142 4200
intro 4201
gen 4202
mp 3401 3406 4203
intro 4204
dne 4205
intro 4206
gen 4207
mp 3153 3399 4208
+ 394 862
= 861 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 2632 4218
imp 4219 89
imp 4220 89
imp 541 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 713 2942
all 4230
all 4231
imp 4232 1030
imp 4233 89
imp 4234 89
imp 804 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
+ 542 2976
= 2975 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4243 4252
imp 4253 89
imp 4254 89
imp 713 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 127 208
imp 4264 89
all 4265
spec 213 17 3142
= 0 17
= 0 1
imp 4269 89
imp 259 4270
spec 204 0 3142
spec 4271 17 4272
mp 523 4273 3142
refl 17
law 4275
subst 1105 17 0 3142 4276
mp 4268 4274 4277
intro 4278
mp 2842 4267 4279
+ 549 933
= 932 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4089 4289
imp 4290 89
imp 4291 89
imp 808 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
* 6 127
s 4301
= 184 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 17
= 142 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 1991 4316
imp 4317 89
imp 4318 89
all 4319
imp 3438 2095
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 1991 4325
= 695 720
imp 4327 89
all 4328
imp 4329 89
imp 1617 2076
imp 4330 4331
all 4332
all 4333
all 4334
imp 777 3438
imp 808 4336
all 4337
all 4338
imp 2074 453
imp 770 4340
all 4341
all 4342
imp 558 37
imp 1893 4344
imp 2048 4345
imp 2044 4346
all 4347
all 4348
all 4349
imp 453 2017
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 409 4355
all 4356
imp 4350 4357
imp 4343 4358
= 549 673
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 671 4364
imp 4365 89
imp 4366 453
imp 770 4367
all 4368
all 4369
= 720 2054
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 2052 4375
imp 4376 89
= 720 2067
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 2065 4382
imp 4383 89
imp 4384 37
imp 4377 4385
imp 2048 4386
imp 2044 4387
all 4388
all 4389
all 4390
= 549 2087
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 2085 4396
imp 4397 89
imp 4398 89
imp 453 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 409 4404
all 4405
imp 4391 4406
imp 4370 4407
all 4408
spec 2106 17 3142
spec 4409 5 4410
spec 4359 142 4411
imp 3458 3314
imp 4413 89
imp 4414 89
imp 3307 4415
imp 4416 89
imp 4417 89
imp 4107 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 2061 4423
imp 4330 4424
v n15
* 5 4426
s 4427
+ 4428 1
= 4429 815
imp 4430 89
all 4431
imp 4432 89
+ 820 4427
= 142 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 355 4441
imp 808 4442
all 4443
all 4444
imp 4445 848
imp 4446 89
imp 4447 89
imp 804 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2925 3371
imp 4457 89
imp 4458 89
imp 3364 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 558 4467
imp 3458 4468
all 4469
spec 4470 5 3142
spec 4425 1 4471
mp 808 4472 3142
mp 777 4473 3142
mp 3226 3142 3142
intro 4475
intro 4476
mp 3228 3142 4477
intro 4478
dne 4479
mp 3226 3143 4480
intro 4481
mp 1617 3142 3142
intro 4483
intro 4484
mp 3228 3142 4485
intro 4486
dne 4487
mp 1617 4482 4488
intro 4489
mp 3229 3142 3142
intro 4491
intro 4492
mp 3231 3142 4493
intro 4494
dne 4495
mp 3229 4490 4496
intro 4497
mp 3220 3142 3142
intro 4499
intro 4500
mp 3231 3142 4501
intro 4502
dne 4503
mp 3220 4498 4504
intro 4505
mp 3232 3142 3142
intro 4507
intro 4508
mp 3234 3142 4509
intro 4510
dne 4511
mp 3232 4506 4512
intro 4513
mp 3212 3142 3142
intro 4515
intro 4516
mp 3234 3142 4517
intro 4518
dne 4519
mp 3212 4514 4520
intro 4521
mp 3235 4522 3142
mp 1617 3142 4523
intro 4524
gen 4525
mp 3237 4474 4526
intro 4527
dne 4528
intro 4529
intro 4530
gen 4531
gen 4532
mp 4339 4412 4533
= 592 753
imp 4535 89
all 4536
imp 4537 89
* 591 542
s 4539
= 7 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 5
= 549 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 3458 4442
all 4554
all 4555
imp 4556 3478
imp 4557 89
imp 4558 89
imp 804 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 4462
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4553 4572
imp 4538 4573
v n16
* 5 4575
s 4576
+ 4577 1
= 4578 815
imp 4579 89
all 4580
imp 4581 89
+ 820 4576
= 142 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
imp 355 4590
imp 808 4591
all 4592
all 4593
imp 4594 848
imp 4595 89
imp 4596 89
imp 804 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
* 3266 5
+ 17 4606
* 3266 1
+ 313 4608
= 4607 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
= 59 3266
imp 4617 89
all 4618
imp 4619 89
imp 4620 880
all 4621
imp 4622 89
imp 3979 4623
imp 4624 89
imp 4625 89
imp 4616 4626
imp 4627 89
imp 4628 89
imp 4605 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 729 4634
imp 2925 4635
all 4636
spec 4637 17 3142
spec 4574 1 4638
mp 4330 4639 3142
mp 2061 4640 3142
imp 1617 4442
all 4642
all 4643
imp 4644 1636
imp 4645 89
imp 4646 89
imp 804 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
+ 591 3356
= 3355 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
= 695 809
imp 4664 89
all 4665
imp 4666 89
= 59 591
imp 4668 89
all 4669
imp 4670 89
imp 4671 879
imp 3368 4672
all 4673
imp 4674 89
imp 4667 4675
imp 4676 89
imp 4677 89
imp 4663 4678
imp 4679 89
imp 4680 89
imp 4655 4681
imp 4682 89
imp 4683 89
all 4684
= 184 1880
imp 4686 89
all 4687
imp 4688 89
+ 1885 17
= 549 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
= 695 753
imp 4698 89
all 4699
imp 4700 89
= 592 809
imp 4702 89
all 4703
imp 4704 89
* 591 549
s 4706
= 7 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 5
= 720 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
imp 3458 4591
all 4721
all 4722
imp 4723 3478
imp 4724 89
imp 4725 89
imp 804 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 4629
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4720 4739
imp 4705 4740
v n17
* 5 4742
s 4743
+ 4744 1
= 4745 815
imp 4746 89
all 4747
imp 4748 89
+ 820 4743
= 142 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 355 4757
imp 808 4758
all 4759
all 4760
imp 4761 848
imp 4762 89
imp 4763 89
imp 804 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
* 4426 5
+ 17 4773
* 4426 1
+ 313 4775
= 4774 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
= 59 4426
imp 4784 89
all 4785
imp 4786 89
imp 4787 880
all 4788
imp 4789 89
imp 4035 4790
imp 4791 89
imp 4792 89
imp 4783 4793
imp 4794 89
imp 4795 89
imp 4772 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 762 4801
imp 3979 4802
all 4803
spec 4804 17 3142
spec 4741 5 4805
mp 4701 4806 3142
mp 4697 4807 3142
+ 127 3354
+ 17 3356
= 4809 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 592 3464
imp 4818 89
all 4819
imp 4820 89
+ 3469 142
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 4556 4830
imp 4831 89
imp 4832 89
imp 804 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
= 3525 809
imp 4842 89
all 4843
imp 4844 89
= 268 3006
imp 4846 89
all 4847
imp 4848 89
= 1277 3006
imp 4850 89
imp 1276 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 523 4856
imp 4857 89
imp 1272 4858
imp 4859 89
v n18
* 5 4861
s 4862
+ 4863 1
= 4864 815
imp 4865 89
all 4866
imp 4867 89
+ 820 4862
= 142 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
imp 355 4876
imp 713 4877
all 4878
all 4879
imp 4880 1030
imp 4881 89
imp 4882 89
imp 804 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
* 4575 5
+ 17 4892
* 4575 1
+ 51 4894
= 4893 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4891 4903
imp 4860 4904
imp 4849 4905
imp 2603 4906
all 4907
all 4908
all 4909
= 184 4426
imp 4911 89
all 4912
imp 4913 89
imp 4914 4591
all 4915
all 4916
s 3006
* 4918 5
s 4919
= 695 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 127
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 89
imp 4917 4934
imp 4935 89
imp 4936 89
imp 804 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
+ 51 4608
= 4607 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4945 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
= 184 4575
imp 4960 89
all 4961
imp 4962 89
imp 4963 4758
all 4964
all 4965
s 3266
* 4967 5
s 4968
= 695 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 127
= 17 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4982 89
imp 4966 4983
imp 4984 89
imp 4985 89
imp 804 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
+ 51 4775
= 4774 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4994 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 268 3266
imp 5009 89
all 5010
imp 5011 89
= 1277 3266
imp 5013 89
imp 1276 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 523 5019
imp 5020 89
imp 1272 5021
imp 5022 89
v n19
* 5 5024
s 5025
+ 5026 1
= 5027 815
imp 5028 89
all 5029
imp 5030 89
+ 820 5025
= 142 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 355 5039
imp 713 5040
all 5041
all 5042
imp 5043 1030
imp 5044 89
imp 5045 89
imp 804 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
* 4742 5
+ 17 5055
* 4742 1
+ 51 5057
= 5056 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5054 5066
imp 5023 5067
imp 5012 5068
imp 2603 5069
all 5070
all 5071
all 5072
+ 1042 1
= 5074 2926
imp 5075 89
all 5076
imp 5077 89
= 3525 2926
imp 5079 89
all 5080
imp 5081 89
imp 2925 4591
all 5083
all 5084
= 3525 2948
imp 5086 89
all 5087
imp 5088 89
+ 2953 394
= 17 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 5097 89
imp 5085 5098
imp 5099 89
imp 5100 89
imp 804 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
+ 142 4606
+ 17 4608
= 5110 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
= 394 142
imp 5118 5119
imp 4734 5120
imp 5109 5121
imp 5082 5122
imp 5078 5123
imp 5073 5124
imp 5008 5125
= 184 4742
imp 5127 89
all 5128
imp 5129 89
imp 5130 4877
all 5131
all 5132
s 4426
* 5134 5
s 5135
= 695 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 127
= 17 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
imp 5149 89
imp 5133 5150
imp 5151 89
imp 5152 89
imp 804 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 4903
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
= 268 4426
imp 5167 89
all 5168
imp 5169 89
= 1277 4426
imp 5171 89
imp 1276 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 523 5177
imp 5178 89
imp 1272 5179
imp 5180 89
v n20
* 5 5182
s 5183
+ 5184 1
= 5185 815
imp 5186 89
all 5187
imp 5188 89
+ 820 5183
= 142 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 355 5197
imp 713 5198
all 5199
all 5200
imp 5201 1030
imp 5202 89
imp 5203 89
imp 804 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
* 4861 5
+ 17 5213
* 4861 1
+ 51 5215
= 5214 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5212 5224
imp 5181 5225
imp 5170 5226
imp 2603 5227
all 5228
all 5229
all 5230
+ 3462 1
= 5232 900
imp 5233 89
all 5234
imp 5235 89
= 5074 900
imp 5237 89
all 5238
imp 5239 89
imp 3979 4758
all 5241
all 5242
= 592 3985
imp 5244 89
all 5245
imp 5246 89
+ 3990 142
= 17 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
imp 5255 89
imp 5243 5256
imp 5257 89
imp 5258 89
imp 804 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 2925 4758
all 5268
all 5269
imp 5270 2962
imp 5271 89
imp 5272 89
imp 804 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
+ 127 4773
+ 17 4775
= 5282 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
= 542 394
imp 5290 5291
imp 5281 5292
imp 5267 5293
imp 5240 5294
imp 5236 5295
imp 5231 5296
imp 5166 5297
all 5298
= 184 4861
imp 5300 89
all 5301
imp 5302 89
imp 5303 5040
all 5304
all 5305
s 4575
* 5307 5
s 5308
= 695 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 127
= 17 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
imp 5322 89
imp 5306 5323
imp 5324 89
imp 5325 89
imp 804 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 5066
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 268 4575
imp 5340 89
all 5341
imp 5342 89
= 1277 4575
imp 5344 89
imp 1276 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 523 5350
imp 5351 89
imp 1272 5352
imp 5353 89
v n21
* 5 5355
s 5356
+ 5357 1
= 5358 815
imp 5359 89
all 5360
imp 5361 89
+ 820 5356
= 142 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 355 5370
imp 713 5371
all 5372
all 5373
imp 5374 1030
imp 5375 89
imp 5376 89
imp 804 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
* 5024 5
+ 17 5386
* 5024 1
+ 51 5388
= 5387 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5385 5397
imp 5354 5398
imp 5343 5399
imp 2603 5400
all 5401
all 5402
all 5403
+ 2946 1
= 5405 3006
imp 5406 89
all 5407
imp 5408 89
= 695 3006
imp 5410 89
all 5411
imp 5412 89
imp 4035 4877
all 5414
all 5415
= 592 4041
imp 5417 89
all 5418
imp 5419 89
+ 4046 142
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5420 5426
imp 5427 89
imp 5428 89
imp 5416 5429
imp 5430 89
imp 5431 89
imp 804 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 808 4877
all 5441
all 5442
imp 5443 848
imp 5444 89
imp 5445 89
imp 804 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
+ 127 4892
+ 17 4894
= 5455 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 549 17
imp 5463 5464
imp 5454 5465
imp 5440 5466
imp 5413 5467
imp 5409 5468
imp 5404 5469
imp 5339 5470
all 5471
all 5472
= 184 5024
imp 5474 89
all 5475
imp 5476 89
imp 5477 5198
all 5478
all 5479
s 4742
* 5481 5
s 5482
= 695 5483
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
imp 5480 5497
imp 5498 89
imp 5499 89
imp 804 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 5224
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
= 268 4742
imp 5514 89
all 5515
imp 5516 89
= 1277 4742
imp 5518 89
imp 1276 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 523 5524
imp 5525 89
imp 1272 5526
imp 5527 89
v n22
* 5 5529
s 5530
+ 5531 1
= 5532 815
imp 5533 89
all 5534
imp 5535 89
+ 820 5530
= 142 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 355 5544
imp 713 5545
all 5546
all 5547
imp 5548 1030
imp 5549 89
imp 5550 89
imp 804 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
* 5182 5
+ 17 5560
* 5182 1
+ 51 5562
= 5561 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5559 5571
imp 5528 5572
imp 5517 5573
imp 2603 5574
all 5575
all 5576
all 5577
= 592 3266
imp 5579 89
all 5580
imp 5581 89
= 695 3266
imp 5583 89
all 5584
imp 5585 89
imp 1617 5040
all 5587
all 5588
imp 5589 3075
imp 5590 89
imp 5591 89
imp 804 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 808 5040
all 5601
all 5602
imp 5603 848
imp 5604 89
imp 5605 89
imp 804 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
+ 127 5055
+ 17 5057
= 5615 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 3096
imp 5614 5624
imp 5600 5625
imp 5586 5626
imp 5582 5627
imp 5578 5628
imp 5513 5629
all 5630
all 5631
all 5632
imp 2925 5371
all 5634
all 5635
imp 5636 2962
imp 5637 89
imp 5638 89
imp 804 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 5397
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
v n23
* 5 5653
s 5654
+ 5655 1
= 5656 815
imp 5657 89
all 5658
imp 5659 89
+ 820 5654
= 142 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 355 5668
imp 713 5669
all 5670
all 5671
imp 5672 1030
imp 5673 89
imp 5674 89
imp 804 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
* 5355 5
+ 17 5684
* 5355 1
+ 51 5686
= 5685 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5683 5695
imp 3005 5696
imp 2994 5697
imp 2603 5698
all 5699
all 5700
all 5701
imp 1617 5198
all 5703
all 5704
imp 5705 3075
imp 5706 89
imp 5707 89
imp 804 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 808 5198
all 5717
all 5718
imp 5719 848
imp 5720 89
imp 5721 89
imp 804 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
+ 127 5213
+ 17 5215
= 5731 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 3096
imp 5730 5740
imp 5716 5741
imp 1307 5742
imp 3059 5743
imp 5702 5744
imp 5652 5745
all 5746
all 5747
all 5748
all 5749
imp 2973 5571
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
* 5529 5
+ 17 5756
* 5529 1
+ 51 5758
= 5757 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 3036 5767
imp 3005 5768
imp 2994 5769
imp 2603 5770
all 5771
all 5772
all 5773
+ 127 5386
+ 17 5388
= 5775 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 3096
imp 859 5784
imp 3086 5785
imp 1307 5786
imp 3059 5787
imp 5774 5788
imp 5755 5789
all 5790
all 5791
all 5792
all 5793
all 5794
spec 3109 2926 3142
spec 5795 809 5796
spec 5750 753 5797
spec 5633 142 5798
spec 5473 127 5799
spec 5299 5 5800
spec 5126 1 5801
mp 4959 5802 3142
mp 4910 5803 3142
mp 4845 5804 3142
mp 4705 5805 3142
mp 4841 5806 3142
mp 4655 5807 3142
+ 591 3354
= 5809 4810
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
= 4809 4656
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
+ 593 4608
= 5110 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
+ 593 4606
= 5832 5111
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 5118
imp 5831 5840
+ 394 4773
+ 127 4775
= 5842 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
= 5842 5283
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5290 5857
imp 5850 5858
all 5859
+ 142 4892
+ 127 4894
= 5861 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
= 5861 5456
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5463 5876
imp 5869 5877
all 5878
all 5879
spec 1223 2926 3142
spec 5880 5 5881
spec 5860 183 5882
spec 5841 1 5883
mp 5823 5884 3142
+ 127 4606
= 5886 5111
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
+ 127 4608
= 4607 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5893 5901
= 4774 5843
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5290 5909
all 5910
spec 1247 2926 3142
spec 5911 1 5912
spec 5902 183 5913
mp 4663 5914 3142
mp 5816 5885 5915
mp 4817 5808 5916
intro 5917
mp 4674 3142 3142
intro 5919
intro 5920
mp 4676 3142 5921
intro 5922
dne 5923
mp 4674 5918 5924
intro 5925
mp 4667 3142 3142
intro 5927
intro 5928
mp 4676 3142 5929
intro 5930
dne 5931
mp 4667 5926 5932
intro 5933
mp 4677 3142 3142
intro 5935
intro 5936
mp 4679 3142 5937
intro 5938
dne 5939
mp 4677 5934 5940
intro 5941
mp 4663 3142 3142
intro 5943
intro 5944
mp 4679 3142 5945
intro 5946
dne 5947
mp 4663 5942 5948
intro 5949
mp 4680 3142 3142
intro 5951
intro 5952
mp 4682 3142 5953
intro 5954
dne 5955
mp 4680 5950 5956
intro 5957
mp 4655 3142 3142
intro 5959
intro 5960
mp 4682 3142 5961
intro 5962
dne 5963
mp 4655 5958 5964
intro 5965
mp 4683 5966 3142
mp 1772 3142 5967
intro 5968
gen 5969
mp 4685 4808 5970
intro 5971
dne 5972
intro 5973
mp 3313 3142 3142
intro 5975
intro 5976
mp 4413 3142 5977
intro 5978
dne 5979
mp 3313 5974 5980
intro 5981
mp 3458 3142 3142
intro 5983
intro 5984
mp 4413 3142 5985
intro 5986
dne 5987
mp 3458 5982 5988
intro 5989
mp 4414 3142 3142
intro 5991
intro 5992
mp 4416 3142 5993
intro 5994
dne 5995
mp 4414 5990 5996
intro 5997
mp 3307 3142 3142
intro 5999
intro 6000
mp 4416 3142 6001
intro 6002
dne 6003
mp 3307 5998 6004
intro 6005
mp 4417 3142 3142
intro 6007
intro 6008
mp 4419 3142 6009
intro 6010
dne 6011
mp 4417 6006 6012
intro 6013
mp 4107 3142 3142
intro 6015
intro 6016
mp 4419 3142 6017
intro 6018
dne 6019
mp 4107 6014 6020
intro 6021
mp 4420 6022 3142
mp 3096 3142 6023
intro 6024
gen 6025
mp 4422 4641 6026
intro 6027
dne 6028
intro 6029
intro 6030
intro 6031
intro 6032
gen 6033
gen 6034
gen 6035
mp 4335 4534 6036
spec 4326 1 6037
= 3709 593
imp 6039 89
all 6040
imp 6041 89
spec 3719 142 3720
subst 3905 127 208 3142 3142
subst 3725 542 591 3142 6044
mp 6042 6043 6045
mp 1317 6038 6046
+ 720 3039
= 3038 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 3036 6056
imp 6057 89
imp 6058 89
imp 1617 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
+ 591 933
= 932 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
= 695 549
imp 6076 89
all 6077
imp 6078 89
imp 945 4672
all 6080
imp 6081 89
imp 6079 6082
imp 6083 89
imp 6084 89
imp 6075 6085
imp 6086 89
imp 6087 89
imp 4089 6088
imp 6089 89
imp 6090 89
all 6091
imp 777 3238
imp 808 6093
imp 3296 4418
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 2074 6099
imp 1617 6100
all 6101
spec 6102 1 3142
spec 6094 5 6103
mp 1991 6104 3142
mp 4315 6105 3142
imp 713 3282
all 6107
all 6108
imp 6109 1030
imp 6110 89
imp 6111 89
imp 804 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
+ 753 3299
= 3298 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6120 6129
imp 6130 89
imp 6131 89
imp 3458 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 3212 6056
imp 6141 89
imp 6142 89
imp 4330 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
spec 6138 5 3142
spec 6146 1 3142
mp 808 3142 3142
mp 4089 3142 3142
= 1 542
refl 394
law 6154
subst 6153 394 183 3142 6155
subst 3620 183 394 6156 3142
mp 4288 6152 6157
intro 6158
mp 4291 6151 6159
intro 6160
mp 4294 6150 6161
intro 6162
mp 6148 6149 6163
intro 6164
intro 6165
mp 6081 3142 3142
intro 6167
intro 6168
mp 6083 3142 6169
intro 6170
dne 6171
mp 6081 6166 6172
intro 6173
mp 6079 3142 3142
intro 6175
intro 6176
mp 6083 3142 6177
intro 6178
dne 6179
mp 6079 6174 6180
intro 6181
mp 6084 3142 3142
intro 6183
intro 6184
mp 6086 3142 6185
intro 6186
dne 6187
mp 6084 6182 6188
intro 6189
mp 6075 3142 3142
intro 6191
intro 6192
mp 6086 3142 6193
intro 6194
dne 6195
mp 6075 6190 6196
intro 6197
mp 6087 3142 3142
intro 6199
intro 6200
mp 6089 3142 6201
intro 6202
dne 6203
mp 6087 6198 6204
intro 6205
intro 6152
intro 6207
mp 6089 3142 6208
intro 6209
dne 6210
mp 4089 6206 6211
intro 6212
mp 6090 6213 3142
mp 6140 3142 6214
intro 6215
gen 6216
mp 6092 6106 6217
intro 6218
dne 6219
intro 6220
mp 4315 3142 3142
intro 6222
intro 6223
mp 4317 3142 6224
intro 6225
dne 6226
mp 4315 6221 6227
intro 6228
mp 1991 3142 3142
intro 6230
intro 6231
mp 4317 3142 6232
intro 6233
dne 6234
mp 1991 6229 6235
intro 6236
mp 4318 6237 3142
mp 6067 3142 6238
intro 6239
gen 6240
mp 4320 6047 6241
intro 6242
dne 6243
mp 4300 3142 6244
intro 6245
gen 6246
mp 4266 4280 6247
intro 6248
dne 6249
mp 4263 3142 6250
intro 6251
gen 6252
mp 3148 3142 6253
intro 6254
dne 6255
mp 4229 3142 6256
intro 6257
gen 6258
mp 3151 4209 6259
intro 6260
dne 6261
intro 6262
intro 6263
intro 6264
intro 6265
intro 6266
intro 6267
gen 6268
gen 6269
gen 6270
gen 6271
mp 3141 3143 6272
intro 6273
imp 3096 89
imp 2492 89
spec 4170 127 4184
mp 4160 6277 4186
mp 2044 6278 3142
imp 4089 89
all 6280
imp 3036 89
all 6282
imp 6283 89
spec 1088 542 3142
spec 6284 1 6285
= 70 127
imp 3212 3048
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
= 268 809
imp 6293 89
all 6294
imp 6295 89
= 1277 809
imp 6297 89
imp 1276 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 523 6303
imp 6304 89
imp 1272 6305
imp 6306 89
imp 713 4442
all 6308
all 6309
imp 6310 1030
imp 6311 89
imp 6312 89
imp 804 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 4137
imp 6307 6322
imp 6296 6323
imp 2603 6324
all 6325
all 6326
all 6327
= 184 3006
imp 6329 89
all 6330
imp 6331 89
imp 6332 3282
all 6333
all 6334
s 2926
* 6336 5
s 6337
= 695 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 127
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
imp 6351 89
imp 6335 6352
imp 6353 89
imp 6354 89
imp 804 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 4116
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
= 268 2926
imp 6369 89
all 6370
imp 6371 89
= 1277 2926
imp 6373 89
imp 1276 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 523 6379
imp 6380 89
imp 1272 6381
imp 6382 89
imp 713 4591
all 6384
all 6385
imp 6386 1030
imp 6387 89
imp 6388 89
imp 804 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 4954
imp 6383 6398
imp 6372 6399
imp 2603 6400
all 6401
all 6402
all 6403
imp 6120 4116
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 3905 6410
imp 259 6411
imp 6404 6412
imp 6368 6413
imp 4456 4137
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 713 4758
all 6420
all 6421
imp 6422 1030
imp 6423 89
imp 6424 89
imp 804 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 5003
imp 2618 6434
imp 2607 6435
imp 2603 6436
all 6437
all 6438
all 6439
imp 6322 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 409 6445
imp 259 6446
imp 6440 6447
imp 6419 6448
all 6449
imp 1460 4954
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 2632 4903
imp 2618 6456
imp 2607 6457
imp 2603 6458
all 6459
all 6460
all 6461
imp 1678 4954
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 409 6468
imp 259 6469
imp 6462 6470
imp 6455 6471
all 6472
all 6473
spec 2656 720 3142
spec 6474 549 6475
spec 6450 542 6476
spec 6414 5 6477
mp 4071 6478 3142
mp 6328 6479 3142
= 0 5
imp 6481 89
= 2 17
imp 6483 89
all 6484
imp 6485 89
imp 4270 259
imp 112 6487
spec 225 0 3142
spec 6488 5 6489
spec 112 5 3142
mp 6486 6490 6491
= 142 394
= 3525 542
imp 6494 89
all 6495
imp 6496 89
= 5074 5
imp 6498 89
all 6499
imp 6500 89
= 394 1
imp 6502 89
imp 6501 6503
spec 204 142 3142
spec 6504 394 6505
mp 6497 6506 3142
+ 142 5
+ 394 17
= 1 6509
= 4171 394
refl 5
law 6512
subst 1125 5 0 3142 6513
add0 142
law 6515
subst 6511 0 5 6514 6516
refl 6508
law 6518
subst 6510 6508 142 6517 6519
subst 6502 6508 394 3142 6520
mp 6493 6507 6521
intro 6522
refl 0
law 6524
subst 206 0 5 3142 6525
mp 1124 6523 6526
intro 6527
mp 6482 6492 6528
mp 255 6480 6529
= 5074 549
imp 6531 89
all 6532
imp 6533 89
= 695 3462
imp 6535 89
all 6536
imp 6537 89
= 5232 5
imp 6539 89
all 6540
imp 6541 89
= 695 5
imp 6543 89
all 6544
imp 6545 89
imp 6542 6546
imp 6538 6547
= 592 17
imp 6549 89
all 6550
imp 6551 89
imp 123 4168
imp 6552 6553
all 6554
spec 140 6 3142
spec 6555 593 6556
spec 6548 542 6557
= 25 542
imp 6559 89
all 6560
imp 6561 89
= 695 6
imp 6563 89
all 6564
imp 6565 89
imp 136 6566
spec 190 5 3142
spec 6567 394 6568
+ 5 142
= 6570 394
spec 6560 142 3142
+ 17 394
= 6573 1
+ 1 394
= 4171 6575
spec 15 142 3142
spec 6576 5 6577
subst 6510 6508 6570 6578 6519
subst 6574 6508 394 3142 6579
mp 6571 6572 6580
intro 6581
mp 6562 6569 6582
mp 1046 6558 6583
mp 6534 6584 3142
mp 808 6530 6585
imp 4089 4019
imp 6587 89
spec 6290 1 3142
+ 161 931
* 142 51
+ 6591 933
= 6590 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 945 1262
all 6600
+ 2249 3037
* 17 51
+ 6603 3039
= 6602 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
= 3612 3040
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6611 6618
imp 4123 6619
+ 2247 3297
+ 2249 3299
= 6621 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
+ 142 3297
+ 127 3299
= 6630 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6629 6638
imp 4144 6639
all 6640
imp 3368 1144
all 6642
+ 2247 3354
+ 2249 3356
= 6644 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
+ 142 3354
+ 127 3356
= 6653 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6652 6661
imp 6643 6662
all 6663
all 6664
spec 2920 720 3142
spec 6665 1 6666
spec 6641 51 6667
spec 6620 17 6668
= 3525 3464
imp 6670 89
all 6671
imp 6672 89
+ 3469 394
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6673 6679
imp 6680 89
imp 6681 89
imp 3461 6682
imp 6683 89
imp 6684 89
imp 804 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
= 4171 549
imp 6694 89
all 6695
imp 6696 89
+ 542 1
= 6698 720
imp 6699 89
all 6700
imp 6701 89
imp 3515 4123
imp 6702 6703
imp 6368 6704
= 184 3266
imp 6706 89
all 6707
imp 6708 89
imp 6709 4442
all 6710
all 6711
s 900
* 6713 5
s 6714
= 695 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 127
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 89
imp 6712 6729
imp 6730 89
imp 6731 89
imp 804 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 4137
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
= 25 753
imp 6746 89
all 6747
imp 6748 89
imp 6120 4144
imp 6749 6750
imp 6745 6751
all 6752
imp 1617 4591
all 6754
all 6755
imp 6756 1636
imp 6757 89
imp 6758 89
imp 804 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 4954
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6321 6643
imp 405 6773
imp 6772 6774
all 6775
all 6776
imp 1647 5003
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 4620 1144
all 6783
imp 1678 6784
imp 405 6785
imp 6782 6786
all 6787
all 6788
all 6789
spec 1691 720 3142
spec 6790 549 6791
spec 6777 542 6792
spec 6753 142 6793
spec 6705 17 6794
mp 4071 6795 3142
= 3525 549
imp 6797 89
all 6798
imp 6799 89
= 4171 593
imp 6801 89
all 6802
imp 6803 89
= 6698 1042
imp 6805 89
all 6806
imp 6807 89
= 6698 5
imp 6809 89
all 6810
imp 6811 89
imp 6501 6812
imp 6808 6813
+ 549 1
= 6815 17
imp 6816 89
all 6817
imp 6818 89
= 6815 5
imp 6820 89
all 6821
imp 6822 89
imp 123 6823
imp 6819 6824
all 6825
spec 140 142 3142
spec 6826 591 6827
spec 6814 542 6828
spec 117 142 3142
mp 6804 6829 6830
mp 6800 6831 3142
mp 6697 6796 6832
mp 6693 6833 3142
mp 6601 6669 6834
+ 1541 3037
= 6836 3613
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
* 127 51
= 1 6844
spec 53 17 3142
refl 6603
law 6847
subst 6845 6603 17 6846 6848
+ 394 3039
= 3038 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
= 1 163
refl 70
law 6859
subst 6858 70 127 3142 6860
= 3595 3670
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 394 3037
= 6869 3613
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 6857
+ 127 3297
+ 17 3299
= 6878 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
= 3298 6631
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6886 6893
all 6894
spec 1247 720 3142
spec 6895 17 6896
spec 6877 127 6897
mp 6868 6898 3142
subst 6857 127 70 6861 6899
subst 6843 17 6603 6849 6900
mp 6599 6835 6901
mp 4018 6152 6902
intro 6903
mp 6588 6589 6904
intro 6905
mp 6292 6586 6906
intro 6907
imp 2925 916
all 6909
all 6910
= 5074 2948
imp 6912 89
all 6913
imp 6914 89
+ 2953 542
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 6911 6924
imp 6925 89
imp 6926 89
imp 804 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 1543 2948
imp 6936 89
all 6937
imp 6938 89
+ 2953 1541
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6947 89
imp 6911 6948
imp 6949 89
imp 6950 89
imp 804 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 3979 3022
all 6960
all 6961
* 542 142
s 6963
+ 6964 1
= 6965 3985
imp 6966 89
all 6967
imp 6968 89
+ 3990 6963
= 17 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6969 6975
imp 6976 89
imp 6977 89
imp 6962 6978
imp 6979 89
imp 6980 89
imp 804 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6962 3999
imp 6990 89
imp 6991 89
imp 804 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
= 163 1
imp 7000 7001
imp 6989 7002
imp 4035 3282
all 7004
all 7005
imp 7006 5429
imp 7007 89
imp 7008 89
imp 804 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7006 4055
imp 7018 89
imp 7019 89
imp 804 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 119
imp 7017 7029
all 7030
imp 4445 1485
imp 7032 89
imp 7033 89
imp 804 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 4456 119
imp 7042 7043
all 7044
all 7045
spec 1501 549 3142
spec 7046 394 7047
spec 7031 70 7048
spec 7003 127 7049
imp 541 3022
all 7051
all 7052
* 313 5
s 7054
= 6965 7055
imp 7056 89
all 7057
imp 7058 89
* 1 7055
+ 7060 6963
= 17 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7059 7066
imp 7067 89
imp 7068 89
imp 7053 7069
imp 7070 89
imp 7071 89
imp 804 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
+ 809 549
= 184 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 3022
all 7086
all 7087
* 542 127
s 7089
+ 7090 1
+ 720 394
s 7092
* 7093 5
s 7094
= 7091 7095
imp 7096 89
all 7097
imp 7098 89
* 1 7095
+ 7100 7089
= 17 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
imp 7108 89
imp 7088 7109
imp 7110 89
imp 7111 89
imp 804 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 3212 7120
+ 2926 542
= 184 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 3282
all 7127
all 7128
* 549 127
s 7130
+ 7131 1
+ 753 142
s 7133
* 7134 5
s 7135
= 7132 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 7130
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
imp 7149 89
imp 7129 7150
imp 7151 89
imp 7152 89
imp 804 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 6120 7161
all 7162
+ 900 542
= 184 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 4442
all 7169
all 7170
+ 809 142
s 7172
* 7173 5
s 7174
= 1543 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 1541
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
imp 7188 89
imp 7171 7189
imp 7190 89
imp 7191 89
imp 804 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 6321 7200
all 7201
all 7202
imp 3515 7203
imp 1537 4591
all 7205
all 7206
imp 7207 1561
imp 7208 89
imp 7209 89
imp 804 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 6397 7218
all 7219
all 7220
imp 6120 7221
all 7222
spec 1578 549 3142
spec 7223 142 7224
spec 7204 17 7225
mp 6693 7226 3142
spec 7163 5 7227
spec 7121 1 7228
mp 4089 7229 3142
subst 7080 6508 394 3142 7230
mp 6959 7050 7231
mp 6935 7232 3142
mp 6287 6908 7233
mp 89 3142 7234
intro 7235
gen 7236
mp 6281 6286 7237
intro 7238
dne 7239
mp 89 3142 7240
intro 7241
gen 7242
mp 1794 6279 7243
intro 7244
dne 7245
intro 7246
imp 3837 3924
spec 3897 5 3898
spec 7248 1 7249
mp 3095 7250 3142
mp 3871 7247 7251
intro 7252
= 127 1
imp 7254 89
imp 7255 4168
imp 665 7256
spec 225 17 3142
spec 7257 127 7258
= 3525 5
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
= 8 394
imp 7265 89
all 7266
imp 7267 89
imp 7264 7268
spec 2110 127 3142
spec 7269 17 7270
mp 6276 7271 3142
mp 1795 7259 7272
subst 1105 17 127 3142 4276
mp 3096 3142 7274
intro 7275
mp 1818 7273 7276
mp 2044 7253 7277
intro 7278
dne 7279
mp 3096 3142 7280
intro 7281
imp 7263 4179
imp 6804 7283
= 6698 17
imp 7285 89
all 7286
imp 7287 89
imp 123 6812
imp 7288 7289
all 7290
spec 140 127 3142
spec 7291 313 7292
spec 7284 17 7293
spec 117 127 3142
mp 4164 7294 7295
mp 2492 7296 3142
= 5074 394
imp 7298 89
all 7299
imp 7300 89
= 542 1
imp 7302 89
imp 6542 7303
spec 204 394 3142
spec 7304 142 7305
mp 7301 7306 3142
+ 542 17
= 1 7308
= 6698 542
add0 394
law 7311
subst 7310 0 5 6514 7312
refl 505
law 7314
subst 7309 505 394 7313 7315
subst 7302 505 142 3142 7316
mp 5119 7307 7317
intro 7318
mp 1124 7319 6526
intro 7320
mp 6482 6492 7321
mp 255 6480 7322
imp 6501 6546
imp 1856 7324
spec 6555 591 6556
spec 7325 542 7326
= 25 394
imp 7328 89
all 7329
imp 7330 89
spec 6567 142 6568
+ 5 394
= 7333 142
spec 7329 394 3142
+ 17 542
= 7336 1
+ 1 542
= 6698 7338
spec 15 394 3142
spec 7339 5 7340
subst 7309 505 7333 7341 7315
subst 7337 505 142 3142 7342
mp 7334 7335 7343
intro 7344
mp 7331 7332 7345
mp 1844 7327 7346
mp 6800 7347 3142
mp 808 7323 7348
* 394 17
+ 7350 931
* 394 51
+ 7352 933
= 7351 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 398 879
imp 945 7361
all 7362
spec 6620 127 6668
= 6698 549
imp 7365 89
all 7366
imp 7367 89
= 6815 720
imp 7369 89
all 7370
imp 7371 89
imp 7000 4123
imp 7372 7373
imp 6368 7374
spec 6753 394 6793
spec 7375 127 7376
mp 4071 7377 3142
= 6815 3462
imp 7379 89
all 7380
imp 7381 89
imp 6542 6823
imp 7382 7383
+ 720 1
= 7385 17
imp 7386 89
all 7387
imp 7388 89
= 7385 5
imp 7390 89
all 7391
imp 7392 89
imp 123 7393
imp 7389 7394
all 7395
spec 140 394 3142
spec 7396 593 7397
spec 7384 542 7398
spec 117 394 3142
mp 6808 7399 7400
mp 6534 7401 3142
mp 7368 7378 7402
mp 6935 7403 3142
mp 7363 7364 7404
+ 7089 3037
= 7406 3613
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
= 1 6591
spec 53 127 3142
refl 6844
law 7416
subst 7414 6844 127 7415 7417
+ 542 3039
= 3038 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
= 1 1225
refl 268
law 7428
subst 7427 268 17 3142 7429
= 3577 3603
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
+ 542 3037
= 7438 3613
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 7426
spec 6895 127 6896
spec 7446 17 7447
mp 7437 7448 3142
subst 7426 17 268 7430 7449
subst 7413 127 6844 7418 7450
mp 7360 7405 7451
mp 4018 6152 7452
intro 7453
mp 6588 6589 7454
intro 7455
mp 6292 7349 7456
intro 7457
= 7091 3464
imp 7459 89
all 7460
imp 7461 89
+ 3469 7089
= 17 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7462 7468
imp 7469 89
imp 7470 89
imp 3461 7471
imp 7472 89
imp 7473 89
imp 804 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
* 549 142
s 7483
+ 7484 1
= 7485 2948
imp 7486 89
all 7487
imp 7488 89
+ 2953 7483
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 89
imp 3504 7498
imp 7499 89
imp 7500 89
imp 804 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
= 1225 1
imp 3515 7510
imp 7509 7511
imp 3979 3282
all 7513
all 7514
imp 7515 5256
imp 7516 89
imp 7517 89
imp 804 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7515 3999
imp 7527 89
imp 7528 89
imp 804 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 119
imp 7526 7538
all 7539
spec 7046 142 7047
spec 7540 268 7541
spec 7512 17 7542
= 7485 7055
imp 7544 89
all 7545
imp 7546 89
+ 7060 7483
= 17 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
imp 7053 7556
imp 7557 89
imp 7558 89
imp 804 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
+ 2926 549
= 184 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 3022
all 7573
all 7574
+ 753 394
s 7576
* 7577 5
s 7578
= 7132 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 7130
= 17 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
imp 7592 89
imp 7575 7593
imp 7594 89
imp 7595 89
imp 804 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 3212 7604
imp 7168 3282
all 7606
all 7607
* 720 127
s 7609
+ 7610 1
= 7611 7175
imp 7612 89
all 7613
imp 7614 89
+ 7180 7609
= 17 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 89
imp 7608 7624
imp 7625 89
imp 7626 89
imp 804 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 6120 7635
all 7636
+ 3006 542
= 184 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 4442
all 7643
all 7644
+ 2926 142
s 7646
* 7647 5
s 7648
= 1543 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 1541
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 7662 89
imp 7645 7663
imp 7664 89
imp 7665 89
imp 804 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 6321 7674
all 7675
all 7676
imp 7000 7677
spec 7223 394 7224
spec 7678 127 7679
mp 6935 7680 3142
spec 7637 5 7681
spec 7605 1 7682
mp 4089 7683 3142
subst 7567 505 142 3142 7684
mp 7482 7543 7685
mp 6693 7686 3142
mp 269 7458 7687
mp 89 3142 7688
intro 7689
gen 7690
mp 6281 6286 7691
intro 7692
dne 7693
mp 89 3142 7694
intro 7695
gen 7696
mp 146 7297 7697
intro 7698
dne 7699
intro 7700
dne 7701
mp 3096 3142 7702
intro 7703
mp 6276 7282 7704
intro 7705
dne 7706
mp 3096 3142 7707
intro 7708
mp 3096 3142 3142
intro 7710
mp 6275 7709 7711
intro 7712
dne 7713
intro 7714
intro 7715
intro 7716
intro 7717
intro 7718
intro 7719
intro 7720
gen 7721
gen 7722
gen 7723
gen 7724
gen 7725
gen 7726
gen 7727
mp 3110 6274 7728
intro 7729
= 1194 69
imp 7731 89
all 7732
imp 7733 89
= 1194 5
imp 7735 89
all 7736
imp 7737 89
imp 7734 7738
all 7739
* 127 542
+ 7741 1648
+ 1050 1650
= 7742 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
= 1650 163
imp 7751 89
all 7752
imp 7753 89
imp 7754 1188
all 7755
+ 542 69
+ 394 70
= 7757 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7756 7765
imp 7750 7766
all 7767
* 127 549
+ 7769 860
+ 1600 862
= 7770 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
= 862 163
imp 7779 89
all 7780
imp 7781 89
imp 7782 1188
all 7783
+ 549 69
= 7785 2726
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7784 7792
imp 7778 7793
all 7794
all 7795
+ 1050 2974
+ 1600 2976
= 7797 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
= 2976 163
imp 7806 89
all 7807
imp 7808 89
imp 7809 1188
all 7810
imp 7811 2733
imp 7805 7812
all 7813
all 7814
all 7815
spec 2739 127 3142
spec 7816 17 7817
spec 7796 5 7818
spec 7768 1 7819
spec 2735 127 7820
mp 2257 7821 3142
* 5 17
= 1194 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 7738
imp 7738 7827
imp 7829 89
imp 7828 7830
imp 1682 1147
all 7832
imp 2873 298
imp 298 2873
imp 7835 89
imp 7834 7836
imp 7837 89
imp 1266 7838
spec 2912 1 3142
spec 2911 5 7840
spec 7839 142 7841
mp 7833 7842 3142
mp 7828 3142 3142
intro 7844
intro 7845
mp 7831 7843 7846
intro 7847
dne 7848
= 2129 5
imp 7850 89
all 7851
imp 7852 89
* 1 17
= 70 7854
spec 66 5 3142
spec 7855 1 7856
subst 7853 59 64 7857 3142
mp 7827 7849 7858
intro 7859
gen 7860
mp 7740 7822 7861
intro 7862
intro 7863
gen 7864
gen 7865
gen 7866
gen 7867
mp 2921 7730 7868
intro 7869
= 59 163
imp 7871 89
all 7872
imp 7873 89
imp 446 1597
imp 298 7875
all 7876
imp 7877 89
imp 2888 7878
imp 7879 89
imp 7880 89
imp 97 7881
imp 7882 89
= 55 127
imp 7884 89
all 7885
imp 7886 89
imp 527 1597
imp 446 7888
all 7889
imp 7890 89
imp 7887 7891
imp 7892 89
imp 7893 89
imp 2888 7894
imp 7895 89
= 59 161
imp 7897 89
all 7898
imp 7899 89
= 59 1308
imp 7901 89
all 7902
imp 7903 89
= 59 6591
imp 7905 89
all 7906
imp 7907 89
imp 7904 7908
imp 7900 7909
imp 7896 7910
= 55 142
imp 7912 89
all 7913
imp 7914 89
imp 398 1597
imp 527 7916
all 7917
imp 7918 89
imp 7915 7919
imp 7920 89
imp 7921 89
imp 7887 7922
imp 7923 89
= 59 6603
imp 7925 89
all 7926
imp 7927 89
imp 2869 7928
imp 2873 7929
imp 7924 7930
all 7931
imp 1682 527
imp 398 7933
all 7934
imp 7935 89
imp 2607 7936
imp 7937 89
imp 7938 89
imp 2851 7939
imp 7940 89
imp 2865 2873
imp 2869 7942
imp 7941 7943
all 7944
all 7945
spec 2880 1 3142
spec 2879 5 7947
spec 7946 51 7948
spec 7932 17 7949
spec 7911 1 7950
spec 2899 1 3142
spec 2898 5 7952
mp 1149 7953 3142
mp 7883 7951 7954
= 7854 70
spec 7872 17 3142
= 268 1461
spec 66 17 3142
spec 7958 1 7959
subst 6858 70 7854 7960 6860
mp 7956 7957 7961
intro 7962
mp 7874 7955 7963
mp 2904 7964 3142
subst 1188 6603 17 6846 7965
intro 7966
mp 2905 3142 7967
= 70 142
imp 7969 89
all 7970
imp 7971 89
= 70 1225
imp 7973 89
all 7974
imp 7975 89
imp 7972 7976
spec 279 1 3142
spec 278 17 7978
spec 7977 5 7979
mp 446 7980 3142
intro 7981
mp 2906 7968 7982
intro 7983
intro 7984
gen 7985
gen 7986
gen 7987
mp 2913 7870 7988
intro 7989
spec 97 5 3142
mp 2888 3142 7991
spec 97 1 3142
mp 97 3142 7993
spec 2883 1 3142
spec 2882 51 7995
imp 527 1147
spec 7997 1 3142
mp 446 7998 3142
mp 298 7999 3142
mp 879 7996 8000
intro 8001
intro 8002
gen 8003
mp 2891 7994 8004
intro 8005
mp 2894 7992 8006
intro 8007
intro 8008
gen 8009
gen 8010
mp 2900 7990 8011
intro 8012
spec 92 5 3142
subst 1165 5 1 3142 8014
intro 8015
gen 8016
gen 8017
mp 2884 8013 8018
intro 8019
= 59 7741
imp 8021 89
all 8022
imp 8023 89
= 59 1050
imp 8025 89
all 8026
imp 8027 89
* 142 549
= 59 8029
imp 8030 89
all 8031
imp 8032 89
* 142 542
= 59 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 298
imp 8033 8039
all 8040
imp 8041 89
imp 8028 8042
imp 8043 89
imp 8044 89
imp 8024 8045
imp 8046 89
imp 8047 89
all 8048
* 394 720
= 59 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 2751
all 8055
imp 8056 89
imp 298 8057
imp 8058 89
imp 8059 89
imp 8033 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
* 5 127
* 5 142
spec 2831 8067 3142
spec 8065 8066 8068
= 70 1600
imp 8070 89
all 8071
imp 8072 89
= 268 1050
imp 8074 89
all 8075
imp 8076 89
= 268 7741
imp 8078 89
all 8079
imp 8080 89
mp 8044 3142 3142
intro 8082
intro 8083
mp 8046 3142 8084
intro 8085
dne 8086
mp 8041 3142 3142
intro 8088
intro 8089
mp 8043 8087 8090
intro 8091
dne 8092
spec 8040 17 8093
= 2861 2861
spec 8079 394 3142
refl 2861
law 8097
mp 8095 8096 8098
intro 8099
mp 8081 8094 8100
= 2247 2247
spec 8075 142 3142
refl 2247
law 8104
mp 8102 8103 8105
intro 8106
mp 8077 8101 8107
* 142 394
= 268 8109
imp 8110 89
all 8111
imp 8112 89
= 70 8109
imp 8114 89
all 8115
imp 8116 89
imp 1165 2699
imp 1252 8118
= 1194 17
imp 8120 89
all 8121
imp 8122 89
imp 1188 7738
imp 8123 8124
all 8125
spec 2406 17 3142
spec 8126 5 8127
spec 8119 1600 8128
= 268 8034
imp 8130 89
all 8131
imp 8132 89
= 268 8029
imp 8134 89
all 8135
imp 8136 89
* 394 549
= 59 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 446
imp 8054 8143
= 70 8034
imp 8145 89
all 8146
imp 8147 89
all 8144
imp 8149 89
imp 8148 8150
= 70 8029
imp 8152 89
all 8153
imp 8154 89
imp 8151 89
imp 8156 89
imp 8155 8157
mp 8156 3142 3142
intro 8159
intro 8160
mp 8158 3142 8161
intro 8162
dne 8163
mp 8149 3142 3142
intro 8165
intro 8166
mp 8151 8164 8167
intro 8168
dne 8169
spec 8144 17 8170
mp 8137 8171 3142
mp 8133 8172 3142
mp 272 8129 8173
* 394 542
= 59 8175
imp 8176 89
all 8177
imp 8178 89
* 7350 1
= 8180 1192
imp 8181 89
all 8182
imp 8183 89
imp 1188 8184
* 542 17
* 8186 1
= 8187 2127
imp 8188 89
all 8189
imp 8190 89
imp 1188 8191
all 8192
spec 2840 127 3142
spec 8193 1 8194
spec 8185 142 8195
= 59 549
imp 8197 89
all 8198
imp 8199 89
imp 8200 1682
imp 874 8201
= 1194 542
imp 8203 89
all 8204
imp 8205 89
all 8202
imp 8207 89
imp 8206 8208
= 1194 549
imp 8210 89
all 8211
imp 8212 89
imp 8209 89
imp 8214 89
imp 8213 8215
mp 8214 3142 3142
intro 8217
intro 8218
mp 8216 3142 8219
intro 8220
dne 8221
mp 8207 3142 3142
intro 8223
intro 8224
mp 8209 8222 8225
intro 8226
dne 8227
spec 8202 1 8228
* 1225 1
= 8230 8029
imp 8231 89
all 8232
imp 8233 89
imp 2796 89
= 142 0
imp 8236 89
imp 8184 1188
imp 8237 8238
= 394 0
imp 8240 89
imp 8191 1188
imp 8241 8242
all 8243
spec 2846 127 3142
spec 8244 1 8245
spec 8239 542 8246
mp 8235 8247 3142
subst 7427 268 5 3142 7429
mp 8155 3142 3142
intro 8250
intro 8251
mp 8158 3142 8252
intro 8253
dne 8254
subst 8054 5 268 8249 8255
mp 8234 8248 8256
mp 8200 8229 8257
= 8230 8034
imp 8259 89
all 8260
imp 8261 89
spec 8239 394 8246
mp 8235 8263 3142
mp 8148 3142 3142
intro 8265
intro 8266
mp 8151 8164 8267
intro 8268
dne 8269
subst 8142 5 268 8249 8270
mp 8262 8264 8271
mp 1682 8258 8272
mp 398 8196 8273
subst 8179 268 5 3142 8274
mp 8117 8174 8275
mp 8113 3142 8276
intro 8277
gen 8278
mp 1164 8108 8279
intro 8280
dne 8281
mp 8073 3142 8282
intro 8283
gen 8284
mp 8049 8069 8285
intro 8286
dne 8287
mp 2873 3142 8288
intro 8289
= 1 2249
= 1461 0
spec 49 17 3142
subst 8292 0 5 6514 8293
refl 7823
law 8295
subst 8291 7823 0 8294 8296
spec 102 1 3142
subst 1188 0 7823 8297 8298
mp 2873 3142 8299
intro 8300
mp 2386 8290 8301
intro 8302
dne 8303
intro 8304
intro 8305
intro 8306
gen 8307
gen 8308
gen 8309
gen 8310
gen 8311
mp 2881 8020 8312
intro 8313
spec 270 1 3142
= 142 208
imp 8316 89
all 8317
spec 213 127 3142
mp 8235 8319 3142
= 163 17
* 163 208
= 8322 235
* 161 208
* 127 208
= 8324 8325
= 161 127
imp 8326 8327
* 1541 208
= 8329 236
= 1541 5
imp 8330 8331
all 8332
spec 244 163 3142
spec 8333 17 8334
spec 8328 1 8335
* 161 1
= 8337 268
* 161 394
= 8339 1
* 1308 5
* 2311 17
= 8342 1
* 1 394
= 1194 8344
spec 66 142 3142
spec 8345 17 8346
subst 8343 161 2247 8347 3142
* 5 1600
= 1 8342
* 1600 5
* 8109 17
= 8352 1
* 127 8067
* 142 2861
= 8355 1
* 8066 142
* 2247 1
* 17 1227
= 8358 8359
* 163 1
* 127 59
= 8361 8362
all 8363
spec 86 5 3142
spec 8364 127 8365
spec 8360 142 8366
* 163 142
= 8339 8344
* 1 142
= 1227 8370
spec 66 127 3142
spec 8371 5 8372
refl 8368
law 8374
subst 8369 163 8066 8373 8375
= 1 8339
* 142 70
= 8337 8378
* 1192 1
* 394 59
= 8380 8381
all 8382
spec 86 127 3142
spec 8383 5 8384
spec 8379 142 8385
subst 8377 8368 8354 8386 8375
subst 8356 8368 8357 8376 8387
subst 8356 8357 8349 8367 8388
* 127 1225
* 142 7350
= 8391 1227
spec 8345 5 8346
refl 8390
law 8394
subst 8392 1225 8067 8393 8395
* 8109 1
* 142 1194
= 8397 8398
spec 8383 142 8384
spec 8399 5 8400
subst 8353 8390 8354 8396 8401
subst 8353 8354 8349 8389 8402
= 8342 7854
spec 8345 127 8346
refl 8341
law 8406
subst 8404 1308 1600 8405 8407
subst 8343 8351 8349 8403 8408
subst 8350 8341 8349 8409 8407
subst 8340 8357 8349 8367 8376
subst 8340 8349 8341 8410 8411
subst 8340 8341 2247 8348 8412
subst 8338 142 208 3142 8413
mp 8323 8336 8414
mp 8321 3142 8415
intro 8416
gen 8417
mp 8318 8320 8418
intro 8419
dne 8420
mp 1185 8315 8421
intro 8422
mp 272 3142 8423
intro 8424
gen 8425
mp 2836 3142 8426
intro 8427
dne 8428
intro 8429
intro 8430
gen 8431
gen 8432
gen 8433
mp 2847 8314 8434
intro 8435
* 1308 1
= 8437 161
imp 8438 89
all 8439
imp 8440 89
spec 8439 1 3142
= 8341 1
* 127 70
* 142 163
= 8445 1227
refl 8444
law 8447
subst 8446 70 5 3142 8448
* 1 2249
= 1 8445
= 8445 1
* 127 7854
* 142 8066
= 8454 1
* 1 378
* 5 1308
= 8457 59
spec 8371 17 8372
refl 8456
law 8460
subst 8458 378 2249 8459 8461
* 1461 17
* 8067 1
* 5 1227
= 8464 8465
spec 86 1 3142
spec 85 127 8467
spec 8466 17 8468
* 268 17
* 1225 127
= 8471 1461
spec 8371 1 8372
refl 8470
law 8474
subst 8472 268 1461 8473 8475
= 1 8471
* 142 59
= 8230 8478
spec 8383 1 8384
spec 8479 17 8480
subst 8477 8470 8453 8481 8475
subst 8455 8470 8463 8476 8482
subst 8455 8463 8456 8469 8483
subst 8455 8456 8450 8462 8484
subst 8446 70 7854 7960 8448
subst 8452 8453 8450 8485 8486
subst 8451 8444 8450 8487 8448
* 2249 1
= 8351 1
* 17 1461
= 8354 1
* 7854 127
* 8066 1
* 5 268
= 8494 8495
spec 85 17 8467
spec 8496 127 8497
* 70 127
= 8368 8370
refl 8499
law 8501
subst 8500 70 7854 7960 8502
= 1 8368
all 8479
spec 86 17 3142
spec 8505 1 8506
spec 8363 127 8507
subst 8504 8499 8491 8508 8502
subst 8492 8499 8493 8503 8509
subst 8492 8493 8450 8498 8510
* 17 268
= 8390 268
refl 8512
law 8514
subst 8513 268 1461 8473 8515
* 1600 1
* 127 1227
= 8517 8518
spec 8505 127 8506
spec 8519 1 8520
subst 8490 8512 8491 8516 8521
subst 8490 8491 8450 8511 8522
= 8341 64
refl 2833
law 8525
subst 8524 378 2249 8459 8526
subst 8443 8489 8450 8523 8527
subst 8443 8450 8444 8488 8528
subst 8443 8444 163 8449 8529
mp 2834 8442 8530
intro 8531
mp 8441 3142 8532
intro 8533
gen 8534
mp 1187 3142 8535
intro 8536
dne 8537
intro 8538
gen 8539
gen 8540
gen 8541
mp 2841 8436 8542
intro 8543
= 25 17
imp 8545 89
all 8546
imp 8547 89
= 128 127
imp 8549 89
all 8550
imp 8551 89
imp 398 2751
all 8553
imp 8554 89
imp 298 8555
imp 8556 89
imp 8557 89
imp 527 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8552 8563
imp 1799 2826
all 8565
spec 2829 5 3142
spec 8566 5 8567
spec 8564 1 8568
spec 107 5 3142
mp 8548 8569 8570
gen 8571
gen 8572
mp 2832 8544 8573
intro 8574
= 25 313
imp 8576 89
all 8577
imp 8578 89
imp 8579 2826
all 8580
all 8581
imp 2829 8582
all 8583
= 25 0
imp 8585 89
all 8586
imp 8587 89
imp 8588 2826
all 8589
all 8590
ind 2829
imp 446 2741
all 8593
imp 8594 89
imp 92 8595
imp 8596 89
imp 8597 89
imp 298 8598
imp 8599 89
spec 2824 1 3142
= 70 17
imp 8602 89
all 8603
imp 8604 89
imp 446 446
imp 298 8606
all 8607
imp 8608 89
imp 8605 8609
imp 8610 89
imp 8611 89
imp 1188 8612
imp 8613 89
spec 1156 5 3142
mp 8588 8615 3142
subst 1125 5 0 8616 6513
spec 2749 1 3142
subst 8614 0 5 8617 8618
mp 8600 8601 8619
intro 8620
intro 8621
gen 8622
gen 8623
mp 8591 8592 8624
imp 1104 1775
= 1107 17
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 453 8631
imp 8632 89
imp 523 8633
imp 8634 89
imp 8626 8635
imp 8636 89
imp 8637 89
all 8638
spec 1141 5 3453
imp 2817 89
all 8641
imp 8642 89
imp 2789 89
all 8644
imp 7331 2826
imp 6562 2826
all 8647
spec 8648 1 3142
spec 8646 17 8649
spec 282 1 3142
spec 281 127 8651
= 128 591
imp 8653 89
all 8654
imp 8655 89
imp 665 201
imp 2048 8657
imp 123 6546
imp 2027 8659
all 8660
spec 140 208 3142
spec 8661 17 8662
spec 8658 313 8663
mp 8634 3142 3142
intro 8665
intro 8666
mp 8636 3142 8667
intro 8668
dne 8669
imp 4268 89
= 2 127
imp 8672 89
all 8673
imp 8674 89
spec 6488 17 6489
spec 112 17 3142
mp 8675 8676 8677
subst 206 0 17 3142 6525
mp 1104 3142 8679
intro 8680
mp 8671 8678 8681
mp 523 8670 8682
mp 453 3142 3142
intro 8684
intro 8685
mp 8632 8683 8686
intro 8687
dne 8688
mp 453 8664 8689
mp 8656 8690 3142
mp 1848 8652 8691
mp 393 8650 8692
imp 1682 2773
all 8694
imp 8695 89
imp 527 8696
imp 8697 89
imp 8698 89
imp 398 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
spec 8702 1 3142
imp 8236 1817
+ 1194 127
= 8707 142
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 1307 8712
imp 8713 89
imp 3767 8714
imp 8715 89
imp 8706 8716
imp 8717 89
imp 1682 298
imp 527 8719
all 8720
imp 8721 89
imp 398 8722
imp 8723 89
imp 8724 89
imp 446 8725
imp 8726 89
imp 8727 8701
imp 8718 8728
imp 8240 1709
= 246 542
imp 8731 89
all 8732
imp 8733 89
+ 2129 17
= 8735 394
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 713 8740
imp 8741 89
imp 8734 8742
imp 8743 89
imp 8730 8744
imp 8745 89
imp 8200 298
imp 446 8747
all 8748
imp 8749 89
imp 1682 8750
imp 8751 89
imp 8752 89
imp 298 8753
imp 8754 89
imp 8200 8719
all 8756
imp 8757 89
imp 398 8758
imp 8759 89
imp 8760 89
imp 1682 8761
imp 8762 89
imp 8755 8763
imp 8746 8764
all 8765
imp 3429 1800
+ 1650 17
= 8768 127
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 808 8773
imp 8774 89
imp 3434 8775
imp 8776 89
imp 8767 8777
imp 8778 89
imp 874 298
imp 446 8780
all 8781
imp 8782 89
imp 8200 8783
imp 8784 89
imp 8785 89
imp 298 8786
imp 8787 89
imp 874 2760
all 8789
imp 8790 89
imp 446 8791
imp 8792 89
imp 8793 89
imp 8200 8794
imp 8795 89
imp 8788 8796
imp 8779 8797
all 8798
all 8799
spec 2822 127 3142
spec 8800 17 8801
spec 8766 5 8802
spec 8729 1 8803
mp 2809 8804 3142
mp 2789 8805 3142
mp 2817 8705 8806
intro 8807
mp 8704 3142 8808
intro 8809
gen 8810
mp 8645 8693 8811
intro 8812
dne 8813
mp 8643 3142 8814
intro 8815
gen 8816
mp 8639 8640 8817
intro 8818
dne 8819
mp 2826 3142 8820
intro 8821
subst 8614 0 5 6514 8618
mp 8600 8601 8823
intro 8824
mp 2826 3142 8825
intro 8826
mp 2386 8822 8827
intro 8828
dne 8829
intro 8830
gen 8831
gen 8832
intro 8833
gen 8834
mp 8584 8625 8835
mp 2830 8575 8836
intro 8837
imp 398 8719
all 8839
imp 8840 89
imp 398 8841
imp 8842 89
imp 8843 89
imp 527 8844
imp 8845 89
imp 8846 8701
imp 1682 2751
all 8848
imp 8849 89
imp 298 8850
imp 8851 89
imp 8852 89
imp 398 8853
imp 8854 89
imp 446 8719
all 8856
imp 8857 89
imp 398 8858
imp 8859 89
imp 8860 89
imp 298 8861
imp 8862 89
imp 8855 8863
all 8864
spec 2771 17 3142
spec 8865 127 8866
spec 8847 1 8867
+ 142 1194
= 1203 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
+ 142 2127
+ 394 2129
= 8877 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8727 8846
imp 8885 8886
+ 394 1648
+ 127 1650
= 8888 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 398 8747
all 8897
imp 8898 89
imp 1682 8899
imp 8900 89
imp 8901 89
imp 527 8902
imp 8903 89
imp 8904 8755
imp 8896 8905
all 8906
+ 142 860
= 8908 3864
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 527 8780
all 8916
imp 8917 89
imp 8200 8918
imp 8919 89
imp 8920 89
imp 446 8921
imp 8922 89
imp 8923 8788
imp 8915 8924
all 8925
all 8926
spec 2794 127 3142
spec 8927 5 8928
spec 8907 17 8929
spec 8887 1 8930
imp 8236 1105
+ 1194 5
= 8933 142
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 1317 8938
imp 8939 89
imp 3767 8940
imp 8941 89
imp 8932 8942
imp 8943 89
= 2128 8878
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8944 8951
spec 3700 127 3701
spec 8952 5 8953
mp 2809 8954 3142
mp 8876 8931 8955
mp 2789 8956 3142
mp 2781 8868 8957
intro 8958
intro 8959
gen 8960
gen 8961
gen 8962
gen 8963
mp 2823 8838 8964
intro 8965
+ 127 69
+ 0 70
= 8967 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
spec 1190 1 3142
spec 1189 5 8976
+ 142 69
= 8978 8968
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
= 8967 2726
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
+ 142 163
= 8993 3938
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
+ 394 163
= 9001 2237
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
= 8993 2237
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9008 9015
imp 9000 9016
+ 394 1225
= 9018 1237
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
= 9018 1228
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 1235 9032
imp 9025 9033
all 9034
spec 1223 1 3142
spec 1222 5 9036
spec 9035 17 9037
spec 9017 0 9038
+ 127 70
= 8978 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9008 3945
spec 1247 1 3142
spec 1246 17 9049
spec 9048 5 9050
= 70 394
imp 9052 89
all 9053
imp 9054 89
= 2263 2273
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 9008
imp 9055 9063
= 268 542
imp 9065 89
all 9066
imp 9067 89
+ 127 1648
+ 17 1650
= 9069 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 1235
imp 9068 9078
all 9079
spec 1257 1 3142
spec 1256 127 9081
spec 9080 17 9082
spec 9064 5 9083
mp 2778 3142 3142
intro 9085
intro 9086
mp 2780 3142 9087
intro 9088
dne 9089
mp 527 3142 3142
intro 9091
intro 9092
mp 2777 9090 9093
intro 9094
dne 9095
mp 527 9084 9096
mp 1202 9097 3142
mp 9047 9051 9098
mp 8992 9039 9099
spec 1260 1 3142
spec 1259 17 9101
mp 446 3142 3142
intro 9103
intro 9104
mp 2780 3142 9105
intro 9106
dne 9107
mp 446 9102 9108
mp 8985 9100 9109
mp 8975 8977 9110
mp 298 3142 9111
mp 527 3142 9096
imp 1682 446
imp 398 9114
all 9115
imp 9116 89
imp 9055 9117
imp 9118 89
imp 9119 89
imp 7972 9120
mp 9119 3142 3142
intro 9122
intro 9123
mp 9121 3142 9124
intro 9125
dne 9126
mp 9116 3142 3142
intro 9128
intro 9129
mp 9118 9127 9130
intro 9131
dne 9132
spec 9115 1 9133
= 2725 8968
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
spec 1189 127 8976
+ 542 163
= 9143 3938
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
= 9143 2237
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9008 9157
imp 9150 9158
+ 549 1225
= 9160 1237
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
= 9160 1228
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 1235 9174
imp 9167 9175
all 9176
spec 1222 127 9036
spec 9177 17 9178
spec 9159 0 9179
= 8978 7758
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
spec 9048 127 9050
= 70 542
imp 9189 89
all 9190
imp 9191 89
= 8888 9070
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 9008
imp 9192 9200
= 268 549
imp 9202 89
all 9203
imp 9204 89
imp 3095 1235
imp 9205 9206
all 9207
spec 1256 142 9081
spec 9208 17 9209
spec 9201 127 9210
mp 398 9211 3142
+ 542 1648
= 9213 9070
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
+ 542 1650
= 1649 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9220 9228
imp 3095 3871
all 9230
spec 1247 142 3142
spec 9231 127 9232
spec 9229 17 9233
mp 2271 9234 3142
mp 8885 9212 9235
mp 9187 9188 9236
mp 2733 9180 9237
mp 446 9102 3142
mp 8985 9238 9239
mp 9141 9142 9240
mp 527 9134 9241
mp 398 9242 3142
intro 9243
intro 9244
gen 9245
mp 2783 9113 9246
intro 9247
mp 2786 9112 9248
intro 9249
intro 9250
intro 9251
gen 9252
gen 9253
gen 9254
gen 9255
mp 2795 8966 9256
intro 9257
mp 2756 3142 3142
intro 9259
intro 9260
mp 2758 3142 9261
intro 9262
dne 9263
mp 298 3142 3142
intro 9265
intro 9266
mp 2755 9264 9267
intro 9268
dne 9269
mp 298 3142 9270
mp 2758 3142 9105
intro 9272
dne 9273
mp 446 3142 9274
imp 527 446
imp 398 9276
imp 6287 89
all 9278
imp 9279 89
all 9277
imp 9281 89
imp 9280 9282
imp 9283 89
imp 9284 89
imp 7972 9285
mp 9284 3142 3142
intro 9287
intro 9288
mp 9286 3142 9289
intro 9290
dne 9291
mp 9281 3142 3142
intro 9293
intro 9294
mp 9283 9292 9295
intro 9296
dne 9297
spec 9277 1 9298
mp 527 9299 3142
mp 446 9300 3142
intro 9301
intro 9302
gen 9303
mp 2762 9275 9304
intro 9305
mp 2765 9271 9306
intro 9307
intro 9308
gen 9309
gen 9310
gen 9311
mp 2772 9258 9312
intro 9313
mp 102 3142 8298
spec 92 1 3142
mp 92 3142 9316
intro 3143
gen 9318
mp 2743 9317 9319
intro 9320
mp 2746 9315 9321
intro 9322
gen 9323
mp 2750 9314 9324
intro 9325
imp 147 89
imp 4179 89
imp 9328 7268
spec 221 127 3142
spec 9329 17 9330
mp 9327 9331 3142
= 9001 3691
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 1188
imp 1188 9339
imp 9341 89
imp 9340 9342
= 143 394
+ 542 1225
+ 549 1227
= 9345 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 1165
imp 1165 9353
imp 9355 89
imp 9354 9356
imp 9357 89
imp 9344 9358
+ 549 1192
= 9360 1195
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 2699
imp 2699 9367
imp 9369 89
imp 9368 9370
imp 9371 89
imp 4176 9372
all 9373
+ 127 2129
= 8877 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 7738
imp 7738 9382
imp 9384 89
imp 9383 9385
imp 9386 89
imp 120 9387
all 9388
all 9389
spec 2708 5 3142
spec 9390 127 9391
spec 9374 142 9392
spec 9359 1 9393
mp 1792 9394 3142
mp 9341 3142 3142
intro 9396
intro 9397
mp 9343 9395 9398
intro 9399
dne 9400
= 1650 1225
imp 9402 89
all 9403
imp 9404 89
imp 9405 1165
spec 9406 1 3142
+ 8109 1648
+ 8034 1650
= 9408 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 2722
imp 2722 9416
imp 9418 89
imp 9417 9419
+ 2249 70
= 9421 2247
+ 1600 1
= 9423 1050
+ 8175 860
+ 8138 862
= 9425 9426
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 3784
imp 3784 9433
imp 9435 89
imp 9434 9436
imp 9437 89
imp 9424 9438
+ 8109 1
= 9440 5
* 542 549
+ 9442 2974
= 9443 3879
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 3795
imp 3795 9450
imp 9452 89
imp 9451 9453
imp 9454 89
imp 9441 9455
all 9456
= 3595 3888
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
= 2976 5
imp 9465 89
all 9466
imp 9467 89
imp 9464 9468
imp 9468 9464
imp 9470 89
imp 9469 9471
imp 9472 89
imp 120 9473
all 9474
all 9475
spec 2708 394 3142
spec 9476 2249 9477
spec 9457 2247 9478
spec 9439 70 9479
+ 1600 163
= 9481 1
* 17 128
* 127 6508
= 9484 268
refl 9483
law 9486
subst 9485 128 142 3142 9487
+ 7854 2249
= 1 9484
= 9484 1
+ 1 127
* 17 9492
* 127 6570
= 9494 1
+ 70 2249
+ 163 1600
+ 1 1600
= 9497 9498
refl 9496
law 9500
subst 9499 70 7854 7960 9501
* 127 8
+ 163 268
= 9503 9504
* 142 8
+ 1225 1227
= 9506 9507
all 9508
spec 74 17 3142
spec 9509 1 9510
spec 9505 127 9511
subst 9495 9496 9489 9502 9512
+ 1 142
= 143 9514
spec 15 127 3142
spec 9515 1 9516
subst 9485 128 9492 9517 9487
subst 9491 9493 9489 9513 9518
subst 9490 9483 9489 9519 9487
+ 2249 7854
= 9423 9498
spec 15 2249 3142
spec 9522 7854 9523
= 9481 9423
refl 9421
law 9526
subst 9525 70 7854 7960 9527
subst 9482 9521 9489 9524 9528
subst 9482 9489 9483 9520 9529
subst 9482 9483 2247 9488 9530
mp 9422 9480 9531
mp 9417 3142 3142
intro 9533
intro 9534
mp 9420 9532 9535
intro 9536
dne 9537
+ 8034 1648
+ 8109 1650
= 9539 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
+ 8138 860
= 9548 3088
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
= 861 9426
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9555 9562
all 3887
spec 1247 394 3142
spec 9564 2247 9565
spec 9563 2249 9566
mp 9547 9567 3142
mp 9416 9538 9568
mp 2722 9407 9569
mp 1188 9401 9570
mp 9339 3142 9571
intro 9572
gen 9573
mp 1794 9332 9574
intro 9575
dne 9576
mp 9187 9188 9577
mp 2733 3142 9578
intro 9579
imp 9150 1188
imp 1188 9150
imp 9582 89
imp 9581 9583
= 4171 142
+ 542 1227
= 9160 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 1165
imp 1165 9593
imp 9595 89
imp 9594 9596
imp 9597 89
imp 9585 9598
+ 720 1192
= 9600 1195
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 2699
imp 2699 9607
imp 9609 89
imp 9608 9610
imp 9611 89
imp 6809 9612
all 9613
spec 9390 142 9391
spec 9614 127 9615
spec 9599 1 9616
mp 144 9617 3142
mp 9582 3142 3142
intro 9619
intro 9620
mp 9584 9618 9621
intro 9622
dne 9623
imp 9547 2722
imp 2722 9547
imp 9626 89
imp 9625 9627
+ 2247 70
= 9629 2249
+ 1050 1
= 9631 1600
+ 8175 862
= 9548 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 3784
imp 3784 9640
imp 9642 89
imp 9641 9643
imp 9644 89
imp 9632 9645
+ 8034 1
= 9647 5
* 542 720
+ 9649 2974
= 9650 3879
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 3795
imp 3795 9657
imp 9659 89
imp 9658 9660
imp 9661 89
imp 9648 9662
all 9663
spec 9476 2247 9477
spec 9664 2249 9665
spec 9646 70 9666
+ 1050 163
= 9668 1
* 17 143
* 127 505
= 9671 268
refl 9670
law 9673
subst 9672 143 127 3142 9674
+ 7854 2247
= 1 9671
= 9671 1
* 17 9514
* 127 7333
= 9680 1
+ 70 2247
+ 163 1050
+ 1 1050
= 9683 9684
refl 9682
law 9686
subst 9685 70 7854 7960 9687
spec 9505 142 9511
subst 9681 9682 9676 9688 9689
spec 6576 1 6577
subst 9672 143 9514 9691 9674
subst 9678 9679 9676 9690 9692
subst 9677 9670 9676 9693 9674
+ 2247 7854
= 9631 9684
spec 15 2247 3142
spec 9696 7854 9697
= 9668 9631
refl 9629
law 9700
subst 9699 70 7854 7960 9701
subst 9669 9695 9676 9698 9702
subst 9669 9676 9670 9694 9703
subst 9669 9670 2249 9675 9704
mp 9630 9667 9705
mp 9625 3142 3142
intro 9707
intro 9708
mp 9628 9706 9709
intro 9710
dne 9711
mp 9547 9712 3142
mp 2722 9407 9713
mp 1188 9624 9714
mp 9150 3142 9715
intro 9716
gen 9717
mp 146 3142 9718
intro 9719
dne 9720
mp 2733 3142 9721
intro 9722
mp 9327 9580 9723
intro 9724
dne 9725
intro 9726
intro 9727
gen 9728
gen 9729
gen 9730
gen 9731
gen 9732
mp 2740 9326 9733
intro 9734
+ 148 1194
= 1193 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 2699
imp 2699 9743
imp 9745 89
imp 9744 9746
+ 6509 2129
= 2263 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 7738
imp 7738 9755
imp 9757 89
imp 9756 9758
imp 9759 89
+ 2679 1650
= 9069 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 7853
imp 7853 9768
imp 9770 89
imp 9769 9771
imp 9772 89
all 9773
spec 2694 127 3142
spec 9774 17 9775
spec 9760 1 9776
mp 9744 3142 3142
intro 9778
intro 9779
mp 9747 9777 9780
intro 9781
dne 9782
= 1 150
refl 25
law 9785
subst 9784 25 5 3142 9786
subst 9062 5 25 9787 3142
mp 9743 9783 9788
intro 9789
mp 2700 3142 9790
mp 9745 3142 3142
intro 9792
intro 9793
mp 9747 9777 9794
intro 9795
dne 9796
mp 2699 9797 3142
subst 9062 25 5 3142 9798
intro 9799
mp 2701 9791 9800
intro 9801
intro 9802
gen 9803
gen 9804
gen 9805
gen 9806
mp 2709 9735 9807
intro 9808
+ 0 1227
= 1236 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
+ 0 1194
= 2112 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 2699
spec 1190 17 3142
spec 9826 1 9827
+ 2679 1225
+ 127 0
+ 9830 1227
= 9829 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
+ 2660 1192
+ 17 0
+ 9840 1194
= 9839 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
= 1203 9818
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9848 9855
+ 2658 2127
+ 2660 2129
= 9857 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 9382
all 9866
+ 2658 1648
+ 2660 1650
= 9868 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
+ 142 1648
= 9877 8889
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9876 9884
all 9885
all 9886
spec 2672 17 3142
spec 9887 1 9888
spec 9867 0 9889
spec 9856 5 9890
+ 142 127
+ 9892 1192
= 9893 1204
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
+ 5 0
= 1 9840
add0 5
law 9903
refl 9901
law 9905
subst 9902 9901 5 9904 9906
= 2112 8869
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
refl 8
law 9915
imp 1218 9914
= 2128 9375
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 2280 9924
all 9925
spec 1247 17 3142
spec 9926 5 9927
spec 9917 8 9928
mp 2687 9929 3142
subst 9914 8 8 9916 9930
subst 9900 5 9901 9907 9931
mp 9838 9891 9932
mp 9817 9828 9933
intro 9934
mp 2688 3142 9935
= 9829 1237
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
+ 9892 1194
= 2112 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9900 9951
spec 9926 8 9927
spec 9952 5 9953
+ 142 0
+ 9955 1194
= 2112 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9855 9848
imp 9382 9865
all 9965
imp 9884 9876
all 9967
all 9968
spec 2677 17 3142
spec 9969 1 9970
spec 9966 0 9971
spec 9964 5 9972
imp 2699 9825
spec 1260 17 3142
spec 9974 1 9975
mp 1165 9976 3142
mp 9817 9973 9977
subst 9963 8 8 9916 9978
subst 9900 9901 5 9904 9979
mp 9943 9954 9980
intro 9981
mp 2689 9936 9982
intro 9983
gen 9984
gen 9985
gen 9986
mp 2695 9809 9987
intro 9988
+ 127 394
+ 9990 2127
+ 127 142
+ 9992 2129
= 9991 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
+ 142 542
+ 10001 1648
+ 142 394
+ 10003 1650
= 10002 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
+ 9990 8186
= 10012 9993
imp 10013 89
all 10014
imp 10015 89
spec 10009 5 3142
spec 10014 1 3142
= 10012 1
+ 17 1193
+ 394 8186
+ 127 10021
= 10022 1
+ 17 1195
+ 127 8877
= 10025 1
+ 8344 2660
+ 9992 2127
= 1 10028
= 10028 1
+ 2660 8344
+ 9992 1361
= 10032 1
+ 8344 127
+ 17 10034
+ 1361 1
+ 127 10036
+ 1361 128
= 10037 10038
+ 142 8
+ 5 143
= 10040 10041
all 10042
spec 34 17 3142
spec 10043 8344 10044
spec 10039 127 10045
+ 127 8344
+ 17 10047
+ 142 1361
+ 127 10049
= 10050 128
spec 9515 8344 9516
refl 10048
law 10053
subst 10051 10047 10034 10052 10054
+ 9992 1
+ 127 143
= 10056 10057
+ 6508 1
= 10059 10040
all 10060
spec 23 17 3142
spec 10061 127 10062
spec 10058 8344 10063
subst 10033 10048 10035 10055 10064
subst 10033 10035 10027 10046 10065
= 10028 10056
* 1 542
= 2129 10068
spec 66 394 3142
spec 10069 1 10070
refl 2661
law 10072
subst 10067 1194 8344 10071 10073
subst 10030 10031 10027 10066 10074
subst 10029 2661 10027 10075 10073
= 10025 128
= 8877 1
= 8877 143
refl 1195
law 10080
subst 10079 1194 8344 10071 10081
subst 10078 10047 10034 10052 10082
refl 10024
law 10084
subst 10077 1195 10034 10083 10085
subst 10026 10035 10027 10046 10086
subst 10026 10027 2661 10076 10087
= 10022 128
refl 10020
law 10090
subst 10089 1193 1195 3142 10091
subst 10023 10024 2661 10088 10092
+ 979 2658
= 1 10022
+ 979 142
+ 17 10096
* 17 542
+ 10098 1
+ 127 10099
+ 10098 128
= 10100 10101
spec 10043 979 10044
spec 10102 142 10103
= 10021 1
+ 142 979
spec 6576 979 6577
= 10021 4171
spec 10069 5 10070
refl 1193
law 10110
subst 10108 1192 979 10109 10111
subst 10105 10106 10096 10107 10112
subst 10089 1193 10096 10113 10091
subst 10023 10097 10094 10104 10114
subst 10095 10020 10094 10115 10091
+ 2658 979
+ 9990 10098
= 10118 1
+ 17 10106
+ 394 10098
+ 127 10121
= 10122 128
refl 10120
law 10124
subst 10123 10106 10096 10107 10125
+ 9990 1
+ 127 4171
= 10127 10128
spec 10061 142 10062
spec 10129 979 10130
subst 10119 10120 10097 10126 10131
subst 10119 10097 10094 10104 10132
= 10012 10127
refl 2659
law 10135
subst 10134 1192 979 10109 10136
subst 10019 10117 10094 10133 10137
subst 10019 10094 10020 10116 10138
subst 10019 10020 2661 10093 10139
mp 2662 10018 10140
intro 10141
mp 10016 10017 10142
intro 10143
mp 10011 3142 10144
intro 10145
gen 10146
mp 1198 3142 10147
intro 10148
dne 10149
mp 10000 3142 10150
intro 10151
gen 10152
mp 1201 3142 10153
intro 10154
dne 10155
intro 10156
gen 10157
gen 10158
gen 10159
gen 10160
mp 2678 9989 10161
intro 10162
+ 394 1650
= 9213 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
= 10021 2264
imp 10172 89
all 10173
imp 10174 89
spec 10169 5 3142
spec 10173 1 3142
= 10020 10024
+ 1 10021
+ 1 8877
= 10179 10180
= 10021 8877
imp 10181 10182
+ 542 7130
+ 1 10184
= 10185 13
= 10184 5
imp 10186 10187
all 10188
spec 46 1193 3142
spec 10189 1195 10190
spec 10183 17 10191
= 1 10025
subst 10193 10024 10027 10087 10085
subst 10030 10027 10024 10194 10075
subst 10019 2661 10024 10195 3142
= 1 10012
subst 10197 2659 10094 10138 10136
subst 10023 10094 2659 10198 10115
subst 10023 2659 10024 10196 10199
mp 10178 10192 10200
mp 1196 10177 10201
intro 10202
mp 10175 10176 10203
intro 10204
mp 10171 3142 10205
intro 10206
gen 10207
mp 2664 3142 10208
intro 10209
dne 10210
mp 2271 3142 10211
intro 10212
gen 10213
mp 2667 3142 10214
intro 10215
dne 10216
intro 10217
gen 10218
gen 10219
gen 10220
gen 10221
mp 2673 10163 10222
intro 10223
imp 2642 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 409 10229
imp 259 10230
all 10231
imp 10232 89
imp 2148 10233
imp 10234 89
imp 10235 89
imp 219 10236
imp 10237 89
imp 10238 89
imp 259 10239
imp 10240 89
imp 10241 89
all 10242
imp 4243 2985
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 409 10249
imp 259 10250
all 10251
imp 10252 89
imp 10228 10253
imp 10254 89
imp 10255 89
imp 219 10256
imp 10257 89
imp 10258 89
imp 259 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 2148 10264
imp 259 10265
imp 1041 2641
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 1678 2985
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 1532 4019
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 409 10282
imp 259 10283
all 10284
imp 10285 89
imp 10276 10286
imp 10287 89
imp 10288 89
imp 219 10289
imp 10290 89
imp 10291 89
imp 259 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10271 10297
imp 259 10298
all 10299
spec 2168 127 3142
spec 10300 17 10301
spec 10266 1 10302
mp 259 10303 3142
mp 2143 10304 3142
imp 859 2641
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 453 10249
imp 259 10311
all 10312
imp 10228 1188
imp 10313 10314
imp 10310 10315
imp 255 10316
imp 3167 2985
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 6588 89
all 10323
imp 10324 89
imp 10325 89
imp 453 10326
imp 259 10327
all 10328
imp 10248 1188
imp 10329 10330
imp 10322 10331
imp 255 10332
all 10333
imp 1460 4019
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 1532 3048
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 453 10345
imp 259 10346
all 10347
imp 1678 4019
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 1188
imp 10348 10354
imp 10339 10355
imp 255 10356
all 10357
all 10358
spec 2359 142 3142
spec 10359 127 10360
spec 10334 1 10361
spec 10317 17 10362
mp 259 10363 3142
mp 2148 10364 3142
mp 10232 10365 3142
mp 1664 10366 3142
spec 2590 1 3142
imp 6546 1325
spec 204 5 3142
spec 10369 127 10370
imp 4168 6546
imp 1980 10372
spec 6555 183 6556
spec 10373 127 10374
spec 6567 17 6568
mp 405 10376 3142
mp 616 10375 10377
mp 2044 10378 3142
mp 2048 10371 10379
= 1 69
subst 1775 1 51 3142 3797
spec 53 5 3142
subst 8602 51 1 10382 10383
refl 59
law 10385
subst 10381 59 5 10384 10386
subst 1324 59 127 3142 10387
mp 1802 10380 10388
intro 10389
mp 2365 10368 10390
= 8495 394
* 753 542
= 184 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 916
all 10398
all 10399
* 7484 5
s 10401
= 695 10402
imp 10403 89
all 10404
imp 10405 89
* 1 10402
+ 10407 127
= 17 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10406 10413
imp 10414 89
imp 10415 89
imp 10400 10416
imp 10417 89
imp 10418 89
imp 804 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 4019
imp 10428 89
imp 10429 89
all 10430
* 809 542
= 184 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 3022
all 10437
all 10438
* 720 142
s 10440
* 10441 5
s 10442
= 695 10443
imp 10444 89
all 10445
imp 10446 89
* 1 10443
+ 10448 127
= 17 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10447 10454
imp 10455 89
imp 10456 89
imp 10439 10457
imp 10458 89
imp 10459 89
imp 804 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 3048
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 3489 4019
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 3049 89
imp 10479 89
all 10480
imp 10481 89
imp 2307 3282
all 10483
all 10484
imp 10485 2328
imp 10486 89
imp 10487 89
imp 804 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 4116
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
all 10501
imp 10482 10502
imp 1041 4116
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 2339 4137
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
all 10513
imp 10508 10514
all 10515
spec 2348 549 3142
spec 10516 542 10517
spec 10503 127 10518
mp 10478 10519 3142
spec 10473 1 10520
= 1225 0
imp 1104 10522
* 127 7350
+ 10524 1
= 10525 549
imp 10526 89
imp 1276 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 523 10532
imp 10533 89
imp 10523 10534
imp 10535 89
= 789 142
imp 10537 89
all 10538
imp 10539 89
imp 2365 1894
imp 398 10541
all 10542
imp 10543 89
imp 10540 10544
imp 10545 89
= 1227 720
imp 10547 89
all 10548
imp 10549 89
= 7350 0
imp 2796 10551
* 142 7089
+ 10553 1
= 10554 720
imp 10555 89
imp 1317 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 389 10561
imp 10562 89
imp 10552 10563
imp 10564 89
* 809 549
= 184 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 3022
all 10571
all 10572
* 720 394
s 10574
* 10575 5
s 10576
= 695 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 127
= 17 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
imp 10590 89
imp 10573 10591
imp 10592 89
imp 10593 89
imp 804 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 3048
imp 10565 10603
imp 10550 10604
imp 10546 10605
= 789 394
imp 10607 89
all 10608
imp 10609 89
imp 2365 1708
imp 1682 10611
all 10612
imp 10613 89
imp 10610 10614
imp 10615 89
= 1194 753
imp 10617 89
all 10618
imp 10619 89
imp 8236 1124
+ 7350 1
= 10622 753
imp 10623 89
imp 1991 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 3767 10629
imp 10630 89
imp 10621 10631
imp 10632 89
imp 10633 6405
imp 10620 10634
imp 10616 10635
all 10636
spec 6327 17 3142
spec 10637 1225 10638
spec 10606 1 10639
mp 2603 10640 3142
* 17 1225
= 10642 542
spec 9203 1225 3142
mp 10643 10644 3142
intro 10645
mp 9205 10641 10646
+ 10642 0
= 10648 542
imp 10649 89
imp 523 10650
imp 10651 89
imp 10529 10565
= 1318 720
imp 10654 89
imp 1317 10655
imp 10656 89
imp 10657 10633
all 10658
= 1090 753
imp 10660 89
imp 453 10661
imp 10662 89
imp 10663 6307
all 10664
all 10665
spec 1292 542 3142
spec 10666 17 10667
spec 10659 1225 10668
spec 10653 0 10669
spec 2592 17 3142
mp 2603 10671 3142
mp 523 3142 10672
+ 10524 0
= 10674 1
* 5 2247
= 1 10524
= 10524 1
* 17 8067
* 127 2861
= 10680 1
* 7823 142
= 8489 8512
spec 8364 17 8365
spec 10683 142 10684
* 69 142
* 378 394
= 10687 8344
spec 7958 5 7959
refl 10686
law 10690
subst 10688 69 7823 10689 10691
= 1 10687
= 2833 8444
spec 8505 5 8506
spec 10694 142 10695
subst 10693 10686 10679 10696 10691
subst 10681 10686 10682 10692 10697
subst 10681 10682 10676 10685 10698
= 10524 268
refl 10642
law 10701
subst 10700 1225 8067 8393 10702
subst 10678 10679 10676 10699 10703
subst 10677 10642 10676 10704 10702
+ 10676 0
add0 10676
law 10707
+ 1 0
= 10674 10709
refl 10648
law 10711
subst 10710 10642 10676 10704 10712
subst 10675 10706 10676 10708 10713
subst 10675 10676 10642 10705 10714
subst 10675 10642 542 3142 10715
mp 10649 10673 10716
intro 10717
mp 10652 10670 10718
mp 10536 10647 10719
mp 10427 10720 3142
mp 4018 10721 3142
intro 10722
mp 4018 3142 3142
intro 10724
intro 10725
mp 10428 3142 10726
intro 10727
dne 10728
mp 4018 10723 10729
intro 10730
mp 10427 3142 3142
intro 10732
intro 10733
mp 10428 3142 10734
intro 10735
dne 10736
mp 10427 10731 10737
intro 10738
mp 10429 10739 3142
mp 89 3142 10740
intro 10741
gen 10742
mp 10431 10521 10743
intro 10744
dne 10745
intro 10746
= 10642 1
* 142 69
= 10749 1
= 1227 1308
subst 10381 59 17 3142 10386
refl 378
law 10753
subst 10751 17 59 10752 10754
subst 10750 378 394 3142 10755
* 1 8066
= 1 10749
* 127 64
* 142 7823
= 10760 1
* 1 163
* 5 161
= 10763 59
refl 10762
law 10765
subst 10764 163 8066 8373 10766
* 1461 5
spec 8466 5 8468
* 268 5
* 1225 17
= 10771 7854
refl 10770
law 10773
subst 10772 268 1461 8473 10774
= 1 10771
spec 8479 5 8480
subst 10776 10770 10759 10777 10774
subst 10761 10770 10768 10775 10778
subst 10761 10768 10762 10769 10779
subst 10761 10762 10757 10767 10780
= 10749 1227
refl 8362
law 10783
subst 10782 59 64 7857 10784
subst 10750 10759 10757 10781 10785
subst 10758 8362 10757 10786 10784
* 5 1461
= 10679 1
* 64 127
* 7823 1
* 5 70
= 10791 10792
spec 85 5 8467
spec 10793 127 10794
* 59 127
= 10686 8370
refl 10796
law 10798
subst 10797 59 64 7857 10799
= 1 10686
spec 8364 1 8365
spec 84 127 10802
subst 10801 10796 10788 10803 10799
subst 10789 10796 10790 10800 10804
subst 10789 10790 10757 10795 10805
= 10642 70
refl 8495
law 10808
subst 10807 268 1461 8473 10809
subst 10748 10788 10757 10806 10810
subst 10748 10757 8362 10787 10811
subst 10748 8362 394 10756 10812
mp 10392 10747 10813
mp 89 3142 10814
intro 10815
gen 10816
mp 297 3142 10817
intro 10818
dne 10819
intro 10820
mp 2585 3142 9267
intro 10822
dne 10823
mp 298 10821 10824
intro 10825
mp 2371 3142 3142
intro 10827
intro 10828
mp 2585 3142 10829
intro 10830
dne 10831
mp 2371 10826 10832
intro 10833
mp 2586 10834 3142
mp 89 3142 10835
intro 10836
gen 10837
mp 2588 10391 10838
intro 10839
dne 10840
mp 89 3142 10841
intro 10842
gen 10843
mp 445 10367 10844
intro 10845
dne 10846
intro 10847
mp 10232 3142 3142
intro 10849
intro 10850
mp 10234 3142 10851
intro 10852
dne 10853
mp 10232 10848 10854
intro 10855
mp 2148 3142 3142
intro 10857
intro 10858
mp 10234 3142 10859
intro 10860
dne 10861
mp 2148 10856 10862
intro 10863
mp 10235 3142 3142
intro 10865
intro 10866
mp 10237 3142 10867
intro 10868
dne 10869
mp 10235 10864 10870
intro 10871
mp 219 3142 3142
intro 10873
intro 10874
mp 10237 3142 10875
intro 10876
dne 10877
mp 219 10872 10878
intro 10879
mp 10238 3142 3142
intro 10881
intro 10882
mp 10240 3142 10883
intro 10884
dne 10885
mp 10238 10880 10886
intro 10887
mp 259 3142 3142
intro 10889
intro 10890
mp 10240 3142 10891
intro 10892
dne 10893
mp 259 10888 10894
intro 10895
mp 10241 10896 3142
mp 89 3142 10897
intro 10898
gen 10899
mp 10243 10305 10900
intro 10901
dne 10902
intro 10903
intro 10904
intro 10905
intro 10906
intro 10907
gen 10908
gen 10909
gen 10910
gen 10911
mp 2657 10224 10912
intro 10913
= 246 788
imp 10915 89
all 10916
imp 10917 89
imp 2364 259
imp 10918 10919
imp 123 259
imp 255 10921
all 10922
spec 140 51 3142
spec 10923 788 10924
spec 10920 1 10925
spec 117 51 3142
mp 10918 10926 10927
mp 2364 3142 3142
intro 10929
intro 10930
mp 2370 3142 10931
intro 10932
dne 10933
mp 2364 10928 10934
intro 10935
gen 10936
mp 2593 10914 10937
intro 10938
imp 409 2590
all 10940
all 10941
= 7 6
imp 10943 89
all 10944
imp 10945 89
= 7 183
imp 10947 89
all 10948
imp 10949 89
imp 10950 2590
spec 10941 208 3142
spec 10951 1 10952
spec 107 208 3142
mp 10946 10953 10954
gen 10955
intro 10956
all 10951
imp 10941 10958
all 10959
= 7 0
imp 10961 89
all 10962
imp 10963 89
imp 10964 2590
all 10965
ind 10941
spec 196 1 3142
imp 112 201
imp 978 10969
spec 8661 0 8662
spec 10970 1 10971
mp 10964 10972 3142
spec 112 1 3142
mp 112 10973 10974
mp 195 10968 10975
intro 10976
dne 10977
intro 10978
gen 10979
mp 10966 10967 10980
spec 2401 1 3142
imp 3757 2364
imp 259 10983
spec 225 51 3142
spec 10984 1 10985
spec 6488 1 6489
mp 112 10987 10974
subst 206 0 1 3142 6525
mp 206 3142 10989
intro 10990
mp 4270 10988 10991
mp 259 10986 10992
refl 51
law 10994
subst 879 51 1 3142 10995
mp 879 3142 10996
intro 10997
mp 3757 10993 10998
mp 2364 10982 10999
mp 2372 11000 3142
imp 2371 2555
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 453 2590
spec 11007 1 3142
mp 409 11008 3142
spec 3758 1 3759
mp 2364 11010 3142
mp 3756 11011 10382
intro 11012
mp 2365 11009 11013
imp 527 89
imp 2371 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
spec 11018 1 3142
imp 1165 1188
imp 9280 11022
spec 2406 1 3142
spec 2405 5 11024
spec 11023 17 11025
mp 298 11026 3142
mp 9280 11027 3142
mp 446 10827 11028
intro 11029
mp 11003 11021 11030
intro 11031
intro 11032
mp 298 11033 10824
intro 11034
mp 2371 11035 10832
intro 11036
mp 2586 11037 3142
mp 11020 3142 11038
intro 11039
gen 11040
mp 2588 11014 11041
intro 11042
dne 11043
intro 11044
mp 409 3142 3142
intro 11046
intro 11047
mp 2392 3142 11048
intro 11049
dne 11050
mp 409 11045 11051
intro 11052
mp 2392 3142 10931
intro 11054
dne 11055
mp 2364 11053 11056
intro 11057
mp 2393 3142 3142
intro 11059
intro 11060
mp 2395 3142 11061
intro 11062
dne 11063
mp 2393 11058 11064
intro 11065
mp 2395 3142 9267
intro 11067
dne 11068
mp 298 11066 11069
intro 11070
mp 2396 11071 3142
mp 11006 3142 11072
intro 11073
gen 11074
mp 2398 11001 11075
intro 11076
dne 11077
mp 2589 3142 11078
intro 11079
imp 92 89
imp 2371 11081
imp 11082 89
spec 2587 1 3142
mp 92 10827 9316
intro 11085
mp 11083 11084 11086
intro 11087
mp 2589 3142 11088
intro 11089
mp 2372 11080 11090
intro 11091
dne 11092
mp 2589 3142 11093
intro 11094
* 788 1
= 11096 5
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 2584 11101
imp 11102 89
spec 2587 788 3142
mp 2584 3142 3142
spec 102 788 3142
subst 11100 0 1 3798 11106
mp 11100 11105 11107
intro 11108
mp 11103 11104 11109
intro 11110
mp 2589 3142 11111
intro 11112
mp 207 11095 11113
intro 11114
dne 11115
intro 11116
intro 11117
imp 1276 2590
spec 11119 1 3142
imp 136 201
imp 770 11121
spec 8661 5 8662
spec 11122 17 11123
mp 409 11124 3142
imp 6566 136
spec 282 5 3142
spec 11126 17 11127
mp 616 11128 3142
mp 405 11125 11129
mp 453 11120 11130
intro 11131
gen 11132
mp 10941 11118 11133
intro 11134
gen 11135
intro 11136
gen 11137
mp 10960 10981 11138
mp 10942 10957 11139
mp 2591 10939 11140
intro 11141
= 8 51
imp 11143 89
all 11144
imp 11145 89
imp 2577 89
imp 11146 11147
imp 2364 11148
all 11149
s 788
+ 11151 1
* 788 788
= 11152 11153
imp 11154 89
all 11155
imp 11156 89
= 11152 2424
imp 11158 89
all 11159
imp 11160 89
imp 219 11147
imp 2364 11162
all 11163
imp 11164 2584
imp 11161 11165
imp 2573 11166
spec 2568 788 3142
spec 11167 51 11168
+ 788 0
= 11170 788
spec 2571 0 3142
= 11170 1
+ 51 51
= 1 11174
= 11174 1
+ 51 0
s 11177
= 11178 208
add0 51
law 11180
refl 11178
law 11182
subst 11179 11177 51 11181 11183
addS 51 0
law 11185
subst 11176 11178 788 11184 11186
refl 11174
law 11188
subst 11175 11174 788 11187 11189
refl 788
law 11191
subst 2578 788 11174 11190 11192
+ 11174 0
add0 11174
law 11195
= 11170 10709
refl 11170
law 11198
subst 11197 788 11174 11190 11199
subst 11173 11194 11174 11196 11200
subst 11173 11174 788 11193 11201
mp 11171 11172 11202
intro 11203
mp 2573 11169 11204
+ 11151 51
= 11206 11153
spec 11155 51 3142
= 11206 1
+ 51 11174
+ 51 11210
= 1 11153
= 11153 1
* 11174 11174
= 11214 1
+ 11174 11174
+ 11174 1
+ 51 246
= 11217 11218
+ 51 5
+ 11220 1
+ 51 8
= 11221 11222
all 11223
spec 23 51 3142
spec 11224 51 11225
spec 11219 11174 11226
* 51 11174
+ 11228 11228
= 11229 1
+ 11174 11228
= 11231 11217
= 11228 1
+ 2414 2414
= 11234 1
+ 51 2414
= 11236 246
spec 56 51 3142
refl 11236
law 11239
subst 11237 2414 51 11238 11240
+ 1 2414
= 11234 11242
refl 11234
law 11244
subst 11243 2414 51 11238 11245
subst 11235 11236 11174 11241 11246
* 51 246
+ 2414 55
= 11248 11249
* 51 8
+ 790 55
= 11251 11252
all 11253
spec 74 51 3142
spec 11254 51 11255
spec 11250 51 11256
subst 11233 11234 11174 11247 11257
refl 11231
law 11259
subst 11232 11228 11174 11258 11260
+ 1 11228
= 11229 11262
refl 11229
law 11264
subst 11263 11228 11174 11258 11265
subst 11230 11231 11216 11261 11266
* 11174 1
+ 55 55
= 11268 11269
* 11220 1
+ 55 59
= 11271 11272
all 11273
spec 80 51 3142
spec 11274 51 11275
spec 11270 11174 11276
subst 11215 11229 11216 11267 11277
subst 11215 11216 11211 11227 11278
* 11174 788
= 11280 11268
refl 11280
law 11282
subst 11281 788 11174 11190 11283
* 1 788
= 11153 11285
refl 11153
law 11287
subst 11286 788 11174 11190 11288
subst 11213 11280 11214 11284 11289
subst 11213 11214 11211 11279 11290
subst 11212 11153 11211 11291 11288
+ 11210 51
= 11293 1
+ 11174 51
+ 51 11295
= 11296 246
spec 11219 51 11226
refl 11296
law 11299
subst 11297 11295 11210 11298 11300
+ 11210 1
+ 51 11217
= 11302 11303
spec 11224 11174 11225
spec 11304 51 11305
subst 11294 11296 11211 11301 11306
+ 1 51
= 11206 11308
= 11151 1
s 11174
= 1 11295
= 11295 1
s 11194
= 11314 208
refl 11314
law 11316
subst 11315 11194 11174 11196 11317
addS 11174 0
law 11319
subst 11313 11314 11311 11318 11320
refl 11295
law 11322
subst 11312 11295 11311 11321 11323
= 11151 208
refl 11151
law 11326
subst 11325 788 11174 11190 11327
subst 11310 11311 11295 11324 11328
subst 11310 11295 11210 11298 11329
refl 11206
law 11331
subst 11309 11151 11210 11330 11332
subst 11209 11293 11211 11307 11333
subst 11209 11211 11153 11292 11334
mp 11207 11208 11335
intro 11336
mp 11157 11205 11337
= 789 51
imp 11339 89
all 11340
imp 11341 89
spec 196 51 3142
imp 123 2364
imp 2483 11344
all 11345
spec 140 788 3142
spec 11346 1 11347
spec 11345 51 11348
mp 2364 11349 3142
mp 11146 11350 3142
mp 11342 11343 11351
intro 11352
intro 11353
intro 11354
gen 11355
mp 11150 11338 11356
mp 2584 11142 11357
intro 11358
= 2430 142
imp 11360 89
all 11361
imp 11362 89
= 592 2424
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11363 11368
imp 11369 89
imp 11370 123
all 11371
imp 11372 2555
imp 2364 11373
all 11374
imp 11375 89
imp 2483 11376
imp 11377 89
imp 2564 11378
imp 11378 2564
imp 11380 89
imp 11379 11381
spec 2553 5 3142
mp 11380 3142 3142
intro 11384
intro 11385
mp 11382 11383 11386
intro 11387
dne 11388
mp 2483 3142 3142
imp 294 11015
imp 2364 11391
spec 11392 1 3142
mp 2364 11393 3142
imp 6546 89
imp 11395 294
spec 2110 5 3142
spec 11396 1 11397
imp 11370 89
all 11399
spec 2471 17 3142
= 592 142
imp 11402 89
all 11403
imp 11404 89
spec 196 127 3142
* 313 313
+ 11407 1
= 11408 142
imp 11409 89
all 11410
imp 11411 89
= 592 11407
imp 11413 89
all 11414
imp 11415 89
* 591 591
= 3525 11417
imp 11418 89
all 11419
imp 11420 89
+ 11417 1
= 11422 5
imp 11423 89
all 11424
imp 11425 89
imp 11426 7263
imp 11421 11427
= 5074 17
imp 11429 89
all 11430
imp 11431 89
imp 123 6501
imp 11432 11433
all 11434
* 183 183
spec 140 313 3142
spec 11435 11436 11437
spec 11428 127 11438
mp 11416 11439 3142
= 11408 369
imp 11441 89
all 11442
imp 11443 89
= 11422 2519
imp 11445 89
all 11446
imp 11447 89
= 2520 5
imp 11449 89
all 11450
imp 11451 89
imp 11452 11426
imp 11448 11453
* 593 593
+ 11455 1
= 11456 17
imp 11457 89
all 11458
imp 11459 89
= 11456 5
imp 11461 89
all 11462
imp 11463 89
imp 123 11464
imp 11460 11465
all 11466
* 1 1
spec 140 11436 3142
spec 11467 11468 11469
spec 11454 127 11470
= 11422 69
imp 11472 89
all 11473
imp 11474 89
imp 4168 11475
imp 6552 11476
= 3525 127
imp 11478 89
all 11479
imp 11480 89
* 593 17
+ 11482 1
= 11483 163
imp 11484 89
all 11485
imp 11486 89
imp 123 11487
imp 11481 11488
all 11489
= 5074 127
imp 11491 89
all 11492
imp 11493 89
* 1042 17
+ 11495 1
= 11496 163
imp 11497 89
all 11498
imp 11499 89
imp 123 11500
imp 11494 11501
all 11502
all 11503
spec 172 183 3142
spec 11504 1 11505
spec 11490 183 11506
spec 11477 1 11507
imp 136 4168
imp 2492 11509
= 3525 17
imp 11511 89
all 11512
imp 11513 89
imp 123 7263
imp 11514 11515
all 11516
spec 140 183 3142
spec 11517 5 11518
spec 11510 1 11519
mp 2027 11520 3142
= 2430 394
imp 11522 89
all 11523
imp 11524 89
= 3525 2424
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11525 11530
imp 11531 89
imp 11532 136
spec 11533 1 3142
mp 11370 11534 3142
mp 123 11521 11535
mp 6546 11508 11536
mp 6546 11537 11536
mp 11444 11471 11538
mp 11363 3142 3142
intro 11540
intro 11541
mp 11369 3142 11542
intro 11543
dne 11544
mp 11363 11539 11545
mp 11412 11440 11546
mp 11405 11406 11547
mp 89 3142 11548
intro 11549
gen 11550
mp 11400 11401 11551
intro 11552
dne 11553
intro 11554
mp 2108 11398 11555
mp 219 11394 11556
mp 446 11557 3142
intro 11558
intro 11559
intro 11560
gen 11561
mp 11375 11390 11562
intro 11563
mp 11378 11389 11564
intro 11565
intro 11566
intro 11567
gen 11568
gen 11569
mp 2569 11359 11570
intro 11571
mp 2364 3142 10934
imp 2535 89
all 11574
spec 2471 5 3142
imp 6546 2372
imp 2597 11577
imp 1165 11578
spec 2487 5 3142
spec 11579 17 11580
mp 9280 11581 3142
mp 2483 11582 3142
= 695 183
imp 11584 89
all 11585
imp 11586 89
imp 201 6546
imp 11587 11588
spec 6555 208 6556
spec 11589 17 11590
spec 6567 1 6568
imp 11370 136
spec 11593 1 3142
mp 2535 11594 3142
mp 123 11592 11595
mp 188 11591 11596
imp 11370 1276
spec 2517 17 3142
mp 2597 3142 3142
intro 11600
intro 11601
mp 2602 3142 11602
intro 11603
dne 11604
mp 2597 11599 11605
spec 11598 1 11606
mp 2535 11607 3142
mp 453 11597 11608
mp 770 11583 11609
mp 2603 11610 3142
mp 89 3142 11611
intro 11612
gen 11613
mp 11575 11576 11614
intro 11615
dne 11616
intro 11617
intro 11618
intro 11619
gen 11620
mp 2545 11573 11621
intro 11622
intro 11623
mp 2549 3142 11624
mp 2364 10982 3142
mp 2372 11626 3142
imp 11532 123
all 11628
imp 11629 11015
imp 2364 11630
spec 11631 1 3142
spec 2389 1 3142
spec 2388 17 11633
= 64 17
spec 444 5 3142
= 7823 1
subst 10381 59 64 7857 10386
subst 11637 59 17 3142 11638
mp 11635 11636 11639
intro 11640
mp 446 11634 11641
spec 10920 17 10925
mp 10918 11643 10927
mp 2597 11644 3142
mp 523 4273 11645
mp 4268 11646 4277
intro 11647
mp 2842 11642 11648
mp 206 11649 10989
intro 11650
mp 4270 10988 11651
mp 259 10986 11652
spec 10369 17 10370
mp 770 11654 3142
subst 1324 59 17 3142 10387
mp 1800 11655 11656
intro 11657
mp 879 11658 10996
intro 11659
mp 3757 11653 11660
mp 2364 11632 11661
= 2520 142
imp 11663 89
all 11664
imp 11665 89
* 127 127
+ 11667 1
= 11668 394
imp 11669 89
all 11670
imp 11671 89
imp 11672 11533
= 2520 542
imp 11674 89
all 11675
imp 11676 89
= 2430 542
imp 11678 89
all 11679
imp 11680 89
= 5074 2424
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11681 11686
imp 11687 89
imp 11688 123
imp 11677 11689
all 11690
spec 2539 127 3142
spec 11691 5 11692
spec 11673 1 11693
all 1279
imp 11695 89
= 2520 378
imp 11697 89
all 11698
imp 11699 89
= 11668 1308
imp 11701 89
all 11702
imp 11703 89
+ 1308 1
= 11705 5
imp 11706 89
all 11707
imp 11708 89
= 11668 5
imp 11710 89
all 11711
imp 11712 89
imp 11709 11713
imp 11704 11714
* 142 142
+ 11716 1
= 11717 17
imp 11718 89
all 11719
imp 11720 89
= 11717 5
imp 11722 89
all 11723
imp 11724 89
imp 123 11725
imp 11721 11726
all 11727
spec 140 369 3142
spec 11728 69 11729
spec 11715 127 11730
= 11668 1225
imp 11732 89
all 11733
imp 11734 89
imp 136 11735
imp 1795 11736
imp 9344 89
all 11738
imp 11739 89
= 162 1192
imp 11741 89
all 11742
imp 11743 89
imp 123 11744
imp 11740 11745
all 11746
= 4171 127
imp 11748 89
all 11749
imp 11750 89
= 10622 163
imp 11752 89
all 11753
imp 11754 89
imp 123 11755
imp 11751 11756
all 11757
all 11758
spec 172 5 3142
spec 11759 17 11760
spec 11747 5 11761
spec 11737 5 11762
imp 132 89
imp 665 89
imp 11765 393
spec 221 17 3142
spec 11766 5 11767
mp 11764 11768 3142
mp 405 11763 11769
mp 8548 11770 8570
mp 11700 11731 11771
= 69 127
= 378 1
imp 11774 11709
spec 125 69 3142
spec 11775 127 11776
mp 11773 11777 3142
mp 11696 11772 11778
mp 11666 11694 11779
mp 11370 11780 3142
intro 11781
gen 11782
mp 11372 11662 11783
mp 446 11784 11641
mp 89 3142 11785
intro 11786
all 11593
spec 11631 5 3142
mp 2483 11789 3142
= 11668 142
imp 11791 89
all 11792
imp 11793 89
= 11717 394
imp 11795 89
all 11796
imp 11797 89
imp 11532 665
imp 11798 11799
spec 11691 17 11692
spec 11800 1 11801
= 11668 378
imp 11803 89
all 11804
imp 11805 89
= 11717 1308
imp 11807 89
all 11808
imp 11809 89
imp 11709 11725
imp 11810 11811
* 394 394
+ 11813 1
= 11814 17
imp 11815 89
all 11816
imp 11817 89
= 11814 5
imp 11819 89
all 11820
imp 11821 89
imp 123 11822
imp 11818 11823
all 11824
spec 140 2519 3142
spec 11825 69 11826
spec 11812 127 11827
= 143 142
imp 11829 89
all 11830
imp 11831 89
= 11717 1225
imp 11833 89
all 11834
imp 11835 89
imp 665 11836
imp 11832 11837
imp 6511 89
all 11839
imp 11840 89
= 10622 1192
imp 11842 89
all 11843
imp 11844 89
imp 123 11845
imp 11841 11846
all 11847
= 6698 127
imp 11849 89
all 11850
imp 11851 89
+ 8186 1
= 11853 163
imp 11854 89
all 11855
imp 11856 89
imp 123 11857
imp 11852 11858
all 11859
all 11860
spec 172 17 3142
spec 11861 17 11862
spec 11848 17 11863
spec 11838 5 11864
spec 107 17 3142
mp 8552 11865 11866
mp 132 11867 3142
mp 11806 11828 11868
mp 11696 11869 11778
mp 11794 11802 11870
mp 11370 11871 3142
intro 11872
gen 11873
mp 11788 11790 11874
mp 9280 11875 3142
mp 89 3142 11876
intro 11877
mp 215 11787 11878
intro 11879
dne 11880
mp 89 3142 11881
intro 11882
gen 11883
mp 297 3142 11884
intro 11885
dne 11886
intro 11887
mp 409 11888 11051
intro 11889
mp 2364 11890 11056
intro 11891
mp 2393 11892 11064
intro 11893
mp 298 11894 11069
intro 11895
mp 2396 11896 3142
mp 89 3142 11897
intro 11898
gen 11899
mp 2398 11627 11900
intro 11901
dne 11902
intro 11903
dne 11904
intro 11905
mp 2545 3142 3142
intro 11907
intro 11908
mp 2547 3142 11909
intro 11910
dne 11911
mp 2545 11906 11912
intro 11913
mp 2547 3142 10931
intro 11915
dne 11916
mp 2364 11914 11917
intro 11918
mp 2548 11919 3142
intro 11920
mp 2550 11625 11921
intro 11922
gen 11923
mp 2554 11572 11924
intro 11925
spec 2110 1 3142
spec 2109 5 11927
= 695 127
imp 11929 89
all 11930
imp 11931 89
spec 196 17 3142
+ 2424 1
= 11934 127
imp 11935 89
all 11936
imp 11937 89
= 592 11436
imp 11939 89
all 11940
imp 11941 89
+ 11436 1
= 11943 5
imp 11944 89
all 11945
imp 11946 89
imp 11947 4168
imp 11942 11948
* 208 208
spec 11517 11950 11518
spec 11949 17 11951
mp 2532 3142 3142
intro 11953
intro 11954
mp 2534 3142 11955
intro 11956
dne 11957
mp 2532 11952 11958
= 11934 2519
imp 11960 89
all 11961
imp 11962 89
= 11943 11667
imp 11964 89
all 11965
imp 11966 89
imp 11713 11947
imp 11967 11968
= 11408 17
imp 11970 89
all 11971
imp 11972 89
= 11408 5
imp 11974 89
all 11975
imp 11976 89
imp 123 11977
imp 11973 11978
all 11979
spec 140 11950 3142
spec 11980 369 11981
spec 11969 17 11982
= 11943 163
imp 11984 89
all 11985
imp 11986 89
imp 201 11987
imp 770 11988
* 313 17
+ 11990 1
= 11991 1225
imp 11992 89
all 11993
imp 11994 89
imp 123 11995
imp 2044 11996
all 11997
* 591 17
+ 11999 1
= 12000 163
imp 12001 89
all 12002
imp 12003 89
imp 123 12004
imp 2492 12005
all 12006
all 12007
spec 172 208 3142
spec 12008 5 12009
spec 11998 208 12010
spec 11989 5 12011
mp 409 12012 3142
mp 409 12013 3142
mp 11963 11983 12014
mp 2524 12015 3142
mp 11938 11959 12016
mp 11932 11933 12017
intro 12018
mp 2391 11928 12019
intro 12020
intro 12021
gen 12022
gen 12023
gen 12024
mp 2540 11926 12025
intro 12026
imp 2535 453
imp 2597 12028
spec 2514 5 3142
spec 12029 1 12030
mp 2483 12031 3142
mp 2449 12032 3142
intro 12033
gen 12034
intro 12035
gen 12036
mp 2518 12027 12037
intro 12038
imp 302 453
spec 589 5 3142
spec 12040 1 12041
= 184 17
imp 12043 89
all 12044
imp 12045 89
spec 196 5 3142
= 2520 17
imp 12048 89
all 12049
imp 12050 89
= 184 2519
imp 12052 89
all 12053
imp 12054 89
= 695 11667
imp 12056 89
all 12057
imp 12058 89
imp 11713 6546
imp 12059 12060
spec 6555 369 6556
spec 12061 5 12062
spec 2510 5 3142
mp 2483 12064 3142
mp 12055 12063 12065
= 2520 369
imp 12067 89
all 12068
imp 12069 89
= 11668 2519
imp 12071 89
all 12072
imp 12073 89
imp 11452 11713
imp 12074 12075
spec 11728 11468 11729
spec 12076 5 12077
= 11668 69
imp 12079 89
all 12080
imp 12081 89
imp 136 12082
imp 132 12083
spec 11759 1 11760
spec 170 5 12085
spec 12084 1 12086
mp 123 12087 3142
mp 123 12088 3142
mp 12070 12078 12089
mp 2442 3142 3142
intro 12091
intro 12092
mp 2448 3142 12093
intro 12094
dne 12095
mp 2442 12090 12096
mp 12051 12066 12097
mp 12046 12047 12098
intro 12099
mp 215 12042 12100
intro 12101
intro 12102
gen 12103
gen 12104
mp 2515 12039 12105
intro 12106
+ 791 1
= 12108 369
imp 12109 89
all 12110
imp 12111 89
= 7 791
imp 12113 89
all 12114
imp 12115 89
* 51 17
s 12117
= 184 12118
imp 12119 89
all 12120
imp 12121 89
+ 12118 1
= 12123 5
imp 12124 89
all 12125
imp 12126 89
imp 12127 201
imp 12122 12128
s 55
spec 8661 12130 8662
spec 12129 11468 12131
= 208 12130
= 6 1
imp 12134 201
spec 125 208 3142
spec 12135 12130 12136
= 1 791
= 791 1
spec 15 1 3142
spec 14 51 12140
+ 5 51
= 1 12142
= 12142 1
s 10709
s 9901
= 12146 208
add0 1
law 12148
refl 12145
law 12150
subst 12147 10709 1 12149 12151
addS 1 0
law 12153
subst 12144 12145 208 12152 12154
refl 11308
law 12156
subst 12143 11308 208 12155 12157
= 791 208
spec 56 1 3142
refl 12130
law 12161
subst 12159 55 1 12160 12162
subst 12139 208 11308 12158 12163
subst 12139 11308 246 12141 12164
subst 12138 12130 246 12165 12162
subst 12134 11308 246 12141 12158
subst 12134 246 12130 12166 12167
mp 12133 12137 12168
mp 12116 12132 12169
= 12123 2519
imp 12171 89
all 12172
imp 12173 89
imp 11452 12127
imp 12174 12175
* 51 127
s 12177
+ 12178 1
= 12179 17
imp 12180 89
all 12181
imp 12182 89
= 12179 5
imp 12184 89
all 12185
imp 12186 89
imp 123 12187
imp 12183 12188
all 12189
spec 140 12130 3142
spec 12190 11468 12191
spec 12176 11468 12192
= 12123 69
imp 12194 89
all 12195
imp 12196 89
imp 123 12197
imp 255 12198
imp 2483 12199
= 12123 163
imp 12201 89
all 12202
imp 12203 89
imp 123 12204
imp 255 12205
imp 2597 12206
all 12207
all 12208
spec 2504 51 3142
spec 12209 1 12210
spec 12208 1 12211
spec 12200 1 12212
mp 2364 12213 3142
mp 2364 10928 3142
mp 259 12214 12215
spec 107 1 3142
mp 107 12216 12217
mp 12112 12193 12218
= 11468 11468
= 369 1
imp 12221 11452
spec 125 11468 3142
spec 12222 11468 12223
refl 11468
law 12225
mp 12220 12224 12226
mp 2434 12219 12227
mp 12112 12170 12228
intro 12229
gen 12230
mp 2511 12107 12231
intro 12232
= 2494 11999
imp 12234 89
all 12235
imp 12236 89
* 593 127
= 1543 12238
imp 12239 89
all 12240
imp 12241 89
+ 12238 1
= 12243 5
imp 12244 89
all 12245
imp 12246 89
= 1543 5
imp 12248 89
all 12249
imp 12250 89
imp 12247 12251
imp 12242 12252
= 6965 17
imp 12254 89
all 12255
imp 12256 89
= 6965 5
imp 12258 89
all 12259
imp 12260 89
imp 123 12261
imp 12257 12262
all 12263
s 163
spec 140 12265 3142
spec 12264 7054 12266
spec 12253 70 12267
+ 161 51
+ 12269 1
= 12270 11999
imp 12271 89
all 12272
imp 12273 89
= 2494 12269
imp 12275 89
all 12276
imp 12277 89
+ 1541 51
= 1543 12279
imp 12280 89
all 12281
imp 12282 89
+ 12279 1
= 12284 5
imp 12285 89
all 12286
imp 12287 89
imp 12288 12251
imp 12283 12289
+ 163 51
spec 12264 12291 12266
spec 12290 7054 12292
= 12265 12291
= 2493 1
imp 12295 12251
spec 125 12265 3142
spec 12296 12291 12297
+ 51 8066
= 1 12269
= 12269 1
+ 8066 51
+ 2247 1
+ 1 2247
= 12303 12304
spec 15 8066 3142
spec 12305 51 12306
= 12269 11308
refl 12291
law 12309
subst 12308 163 8066 8373 12310
subst 12301 12302 12299 12307 12311
subst 12300 12291 12299 12312 12310
s 8066
+ 2247 51
= 1 12315
= 12315 1
+ 8066 0
s 12318
+ 2247 0
s 12320
= 12321 208
add0 8066
law 12323
refl 12319
law 12325
subst 12322 12318 8066 12324 12326
addS 8066 0
law 12328
subst 12317 12319 12314 12327 12329
refl 12302
law 12331
subst 12316 12302 12314 12330 12332
= 2493 208
refl 12265
law 12335
subst 12334 163 8066 8373 12336
subst 12295 12314 12302 12333 12337
subst 12295 12302 12299 12307 12338
subst 12295 12299 12291 12313 12339
mp 12294 12298 12340
mp 12278 12293 12341
+ 161 17
+ 12343 1
= 12344 11999
imp 12345 89
all 12346
imp 12347 89
= 12270 12343
imp 12349 89
all 12350
imp 12351 89
+ 1541 127
= 12284 12353
imp 12354 89
all 12355
imp 12356 89
+ 12353 1
= 12358 5
imp 12359 89
all 12360
imp 12361 89
imp 12362 12288
imp 12357 12363
+ 6963 51
+ 12365 1
= 12366 17
imp 12367 89
all 12368
imp 12369 89
= 12366 5
imp 12371 89
all 12372
imp 12373 89
imp 123 12374
imp 12370 12375
all 12376
+ 163 5
spec 140 12291 3142
spec 12377 12378 12379
spec 12364 7054 12380
= 162 161
imp 12382 89
all 12383
imp 12384 89
+ 1541 1
= 12386 1541
imp 12387 89
all 12388
imp 12389 89
+ 1541 5
= 12284 12391
imp 12392 89
all 12393
imp 12394 89
imp 259 12395
imp 12390 12396
+ 6963 1
= 12398 6963
imp 12399 89
all 12400
imp 12401 89
+ 6963 17
+ 12403 1
+ 6963 5
= 12404 12405
imp 12406 89
all 12407
imp 12408 89
imp 123 12409
imp 12402 12410
all 12411
* 549 394
+ 12413 1
= 12414 127
imp 12415 89
all 12416
imp 12417 89
+ 12413 17
+ 12419 1
= 12420 150
imp 12421 89
all 12422
imp 12423 89
imp 123 12424
imp 12418 12425
all 12426
all 12427
spec 159 163 3142
spec 12428 163 12429
spec 12412 51 12430
spec 12397 5 12431
spec 107 163 3142
mp 12385 12432 12433
mp 255 12434 3142
mp 12352 12381 12435
= 12378 7054
= 12343 1
imp 12438 12362
spec 125 12378 3142
spec 12439 7054 12440
+ 5 8066
= 1 11999
= 11999 1
+ 51 127
* 12445 5
+ 51 142
* 12447 17
= 12448 1
+ 790 163
+ 12117 161
= 12451 1
+ 5 163
+ 17 161
= 12454 25
refl 12453
law 12456
subst 12455 163 8066 8373 12457
+ 1 161
= 12451 12459
spec 56 5 3142
refl 12450
law 12462
subst 12460 790 5 12461 12463
subst 12452 12453 12442 12458 12464
* 12447 1
+ 55 1227
= 12466 12467
spec 11274 127 11275
spec 12468 5 12469
subst 12449 12450 12442 12465 12470
= 11999 7854
= 591 1
+ 127 51
spec 9515 51 9516
+ 142 51
= 1 12476
= 12476 1
s 9830
s 9955
= 12480 208
add0 127
law 12482
refl 12479
law 12484
subst 12481 9830 127 12483 12485
addS 127 0
law 12487
subst 12478 12479 313 12486 12488
refl 12474
law 12490
subst 12477 12474 313 12489 12491
subst 12473 12474 12445 12475 12492
refl 7054
law 12494
subst 12472 313 12445 12493 12495
subst 12444 12446 12442 12471 12496
subst 12443 7054 12442 12497 12495
+ 8066 5
spec 12305 5 12306
= 12343 42
refl 12378
law 12502
subst 12501 163 8066 8373 12503
subst 12438 12499 12442 12500 12504
subst 12438 12442 7054 12498 12505
mp 12437 12441 12506
mp 12348 12436 12507
mp 12274 12342 12508
mp 12237 12268 12509
= 3525 142
imp 12511 89
all 12512
imp 12513 89
= 12243 1225
imp 12515 89
all 12516
imp 12517 89
imp 136 12518
imp 12514 12519
= 11496 1192
imp 12521 89
all 12522
imp 12523 89
imp 123 12524
imp 7301 12525
all 12526
= 5232 127
imp 12528 89
all 12529
imp 12530 89
* 3462 17
+ 12532 1
= 12533 163
imp 12534 89
all 12535
imp 12536 89
imp 123 12537
imp 12531 12538
all 12539
all 12540
spec 172 313 3142
spec 12541 17 12542
spec 12527 5 12543
spec 12520 1 12544
mp 2492 12545 3142
mp 123 12546 3142
mp 12004 12510 12547
intro 12548
intro 12549
intro 12550
gen 12551
gen 12552
gen 12553
gen 12554
mp 2505 12233 12555
intro 12556
= 17 51
imp 12558 89
imp 1325 2372
imp 12559 12560
imp 1165 12561
spec 2478 5 3142
spec 12562 1 12563
mp 1188 12564 3142
= 51 5
spec 3758 5 3759
mp 2483 12567 3142
subst 1125 5 51 3142 6513
mp 12566 12568 12569
intro 12570
mp 2474 12565 12571
spec 10369 1 10370
mp 201 12573 3142
mp 202 12572 12574
intro 12575
intro 12576
intro 12577
gen 12578
gen 12579
mp 2488 12557 12580
intro 12581
mp 2368 3142 3142
intro 12583
intro 12584
mp 2370 3142 12585
intro 12586
dne 12587
spec 2367 5 12588
mp 1188 12589 3142
mp 2474 12590 3142
mp 119 3142 12591
intro 12592
intro 12593
intro 12594
intro 12595
gen 12596
gen 12597
mp 2479 12582 12598
intro 12599
= 2430 183
imp 12601 89
all 12602
imp 12603 89
= 3714 2424
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 12604 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 2471 12614
all 12615
= 2430 0
imp 12617 89
all 12618
imp 12619 89
= 246 2424
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12620 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
ind 2471
spec 12628 0 3142
mp 2421 12632 3142
intro 12633
mp 12630 12631 12634
= 2430 591
imp 12636 89
all 12637
imp 12638 89
+ 1053 1
= 12640 2424
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 2535 12650
spec 2467 5 3142
spec 12651 1 12652
mp 2449 12653 3142
mp 2465 3142 12654
intro 12655
gen 12656
mp 2470 3142 12657
intro 12658
dne 12659
intro 12660
gen 12661
mp 12616 12635 12662
mp 2472 12600 12663
intro 12664
= 11934 183
imp 12666 89
all 12667
imp 12668 89
* 3708 3708
= 3714 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
spec 2463 208 3142
* 813 813
= 7 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 11947 12684
imp 12685 89
= 8 11436
imp 12687 89
all 12688
imp 12689 89
= 2424 1
imp 12690 12691
imp 11947 12692
spec 229 11950 3142
spec 12693 6 12694
= 2455 5
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
= 8 313
imp 12701 89
all 12702
imp 12703 89
imp 12700 12704
spec 2110 6 3142
spec 12705 11950 12706
mp 12609 12707 3142
mp 12669 12695 12708
mp 2446 3142 3142
intro 12710
intro 12711
mp 2448 3142 12712
intro 12713
dne 12714
mp 2446 12709 12715
spec 2437 208 3142
subst 12686 11950 6 12716 12717
mp 12677 12678 12718
intro 12719
mp 2465 3142 12720
intro 12721
spec 2463 1 3142
= 25 183
imp 12724 89
all 12725
imp 12726 89
imp 136 11452
imp 2524 12728
= 11668 17
imp 12730 89
all 12731
imp 12732 89
imp 123 11713
imp 12733 12734
all 12735
spec 140 11468 3142
spec 12736 5 12737
spec 12729 6 12738
mp 2442 12739 12096
spec 117 5 3142
mp 12727 12740 12741
mp 12604 3142 12742
mp 12608 12743 3142
intro 12744
mp 12611 12723 12745
intro 12746
mp 2465 3142 12747
intro 12748
mp 12609 12722 12749
intro 12750
dne 12751
intro 12752
gen 12753
gen 12754
mp 2468 12665 12755
intro 12756
spec 107 11468 3142
mp 2434 3142 12758
spec 2428 1 3142
mp 2428 12759 12760
intro 12761
gen 12762
mp 2438 12757 12763
intro 12764
s 11468
+ 1 1
+ 12766 12767
= 12768 11950
spec 2426 12767 3142
+ 5 5
+ 2422 12771
= 12772 1
+ 1 11468
+ 1 12774
+ 51 12775
= 1 2424
* 246 246
* 11220 11220
= 12779 1
+ 246 12774
spec 11224 1 11225
spec 11223 12774 12782
* 1 246
+ 11248 12784
* 51 11220
* 5 11220
+ 12786 12787
= 12788 1
+ 246 12784
+ 11220 12787
= 12791 11221
= 12787 1
+ 52 11468
* 5 51
+ 12795 369
+ 1 369
= 12796 12797
spec 53 1 3142
refl 12794
law 12800
subst 12798 52 1 12799 12801
* 5 246
+ 12795 59
= 12803 12804
spec 74 1 3142
spec 73 51 12806
spec 12805 1 12807
subst 12793 12794 12774 12802 12808
refl 12790
law 12810
subst 12792 12784 12774 12809 12811
+ 1 12787
= 12788 12813
= 12786 1
+ 2414 790
= 12816 1
+ 51 55
+ 51 790
= 12819 246
refl 12818
law 12821
subst 12820 55 1 12160 12822
+ 1 790
= 12816 12824
refl 11249
law 12826
subst 12825 2414 51 11238 12827
subst 12817 12818 246 12823 12828
spec 11250 1 11256
subst 12815 11249 246 12829 12830
refl 12785
law 12832
subst 12814 11248 246 12831 12833
subst 12789 12790 12781 12812 12834
spec 11274 1 11275
spec 11273 246 12836
subst 12780 12785 12781 12835 12837
subst 12780 12781 12776 12783 12838
* 246 208
* 11220 6
= 12841 11271
refl 12840
law 12843
subst 12842 208 246 12167 12844
* 1 6
= 2424 12846
refl 11950
law 12848
subst 12847 208 246 12167 12849
subst 12691 12840 12778 12845 12850
subst 12691 12778 12776 12839 12851
subst 12777 11950 12776 12852 12849
+ 51 11468
+ 12854 12767
+ 51 369
+ 12856 12771
= 12857 1
+ 11468 12767
+ 51 12859
+ 369 12771
+ 51 12861
= 12862 246
= 12861 1
+ 11468 1
+ 1 12865
+ 369 5
+ 5 12867
= 12868 8
= 2430 12797
spec 15 11468 3142
spec 12870 1 12871
refl 12866
law 12873
subst 12869 12865 12774 12872 12874
+ 369 8
+ 5 2430
= 12876 12877
+ 2519 8
+ 5 2520
= 12879 12880
all 12881
spec 34 11468 3142
spec 12882 1 12883
spec 12878 1 12884
subst 12864 12866 12775 12875 12885
refl 12860
law 12887
subst 12863 12859 12775 12886 12888
+ 12856 1
+ 51 2430
= 12890 12891
spec 11224 11468 11225
spec 12892 12767 12893
subst 12858 12860 12776 12889 12894
+ 1 12771
= 12772 12896
= 2422 1
+ 11468 51
spec 12870 51 12871
+ 369 51
= 1 12901
= 12901 1
+ 11468 0
s 12904
+ 369 0
s 12906
= 12907 208
add0 11468
law 12909
refl 12905
law 12911
subst 12908 12904 11468 12910 12912
addS 11468 0
law 12914
subst 12903 12905 12766 12913 12915
refl 12899
law 12917
subst 12902 12899 12766 12916 12918
subst 12898 12899 12854 12900 12919
refl 12768
law 12921
subst 12897 12766 12854 12920 12922
subst 12773 12855 12776 12895 12923
subst 12773 12776 11950 12853 12924
mp 12769 12770 12925
intro 12926
gen 12927
mp 2429 12765 12928
intro 12929
+ 2408 0
= 12931 0
spec 2411 0 3142
= 12931 1
+ 0 0
add0 0
law 12936
= 12931 10709
mul0 0
law 12939
refl 12931
law 12941
subst 12938 2408 0 12940 12942
subst 12934 12935 0 12937 12943
mp 12932 12933 12944
intro 12945
mp 2413 3142 12946
= 11177 2414
spec 2416 0 3142
= 11177 1
= 1 2414
refl 2414
law 12952
subst 12951 2414 51 11238 12953
subst 12950 51 2414 12954 11181
mp 12948 12949 12955
intro 12956
mp 2418 12947 12957
intro 12958
mp 2421 12930 12959
intro 12960
= 1227 17
imp 12962 89
all 12963
imp 12964 89
= 1194 127
imp 12966 89
all 12967
imp 12968 89
= 8478 17
spec 12967 59 3142
* 394 69
= 12972 1
* 7350 5
= 12974 1
= 12974 64
refl 8230
law 12977
subst 12976 1225 127 3142 12978
subst 12975 268 17 3142 12979
= 1 12974
* 394 70
= 8180 12982
* 2127 1
* 542 59
= 12984 12985
all 12986
spec 86 142 3142
spec 12987 5 12988
spec 12983 1 12989
subst 12981 8230 8478 12990 12978
subst 12973 8230 17 12980 12991
mp 12970 12971 12992
intro 12993
mp 12969 3142 12994
intro 12995
gen 12996
mp 271 3142 12997
intro 12998
dne 12999
mp 12965 3142 13000
intro 13001
gen 13002
mp 271 3142 13003
intro 13004
dne 13005
intro 13006
intro 13007
gen 13008
gen 13009
gen 13010
mp 2407 12961 13011
intro 13012
spec 2384 1 3142
mp 2364 13014 3142
mp 2372 13015 3142
imp 453 89
imp 2364 13017
imp 13018 89
imp 13019 89
imp 446 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
spec 13023 1 3142
spec 2388 5 11633
mp 298 13027 3142
spec 4271 5 4272
spec 10920 5 10925
mp 10918 13030 10927
mp 2483 13031 3142
mp 255 13029 13032
mp 6481 13033 6514
intro 13034
mp 2386 13028 13035
mp 206 13036 10989
intro 13037
mp 4270 10988 13038
mp 259 10986 13039
mp 3757 13040 10998
mp 2364 3142 13041
spec 225 1 3142
spec 224 5 13043
spec 1582 1 3142
spec 1581 5 13045
mp 298 13046 3142
mp 2386 13047 13035
mp 219 13044 13048
mp 2373 13049 3142
mp 409 13042 13050
intro 13051
mp 2393 9265 13052
intro 13053
mp 2396 13026 13054
intro 13055
intro 13056
mp 2373 3142 3142
intro 13058
intro 13059
mp 2375 3142 13060
intro 13061
dne 13062
mp 2373 13057 13063
intro 13064
mp 2365 3142 3142
intro 13066
intro 13067
mp 2375 3142 13068
intro 13069
dne 13070
mp 2365 13065 13071
intro 13072
mp 2376 3142 3142
intro 13074
intro 13075
mp 2378 3142 13076
intro 13077
dne 13078
mp 2376 13073 13079
intro 13080
mp 2378 3142 9267
intro 13082
dne 13083
mp 298 13081 13084
intro 13085
mp 2379 13086 3142
mp 13025 3142 13087
intro 13088
gen 13089
mp 2381 13016 13090
intro 13091
dne 13092
intro 13093
intro 13094
gen 13095
mp 2402 13013 13096
intro 13097
spec 1588 1 3142
subst 298 5 0 3142 3142
mp 1587 13099 13100
mp 206 3142 13101
intro 13102
intro 13103
intro 13104
gen 13105
gen 13106
mp 2390 13098 13107
intro 13108
imp 1125 89
imp 13110 89
imp 2365 13111
imp 13112 89
imp 13113 89
imp 446 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
spec 13117 1 3142
mp 2373 13066 3142
intro 13121
mp 2376 9265 13122
intro 13123
mp 2379 13120 13124
intro 13125
mp 13119 3142 13126
intro 13127
dne 13128
intro 13129
intro 13130
gen 13131
mp 2368 10929 13132
intro 13133
mp 2371 3142 13134
intro 13135
dne 13136
intro 13137
intro 13138
gen 13139
mp 2385 13109 13140
intro 13141
+ 163 1
= 13143 17
imp 13144 89
imp 1276 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
spec 1102 1 3142
spec 1101 5 13153
mp 255 13154 3142
imp 1317 10249
imp 259 13156
spec 13157 1 3142
mp 259 13158 10992
mp 1276 13159 3142
* 753 549
+ 13161 542
= 184 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 829
all 13167
all 13168
+ 12413 142
s 13170
* 13171 5
s 13172
= 695 13173
imp 13174 89
all 13175
imp 13176 89
* 1 13173
+ 13178 127
= 17 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
imp 13186 89
imp 13169 13187
imp 13188 89
imp 13189 89
imp 804 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 2641
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
= 184 13161
imp 13204 89
all 13205
imp 13206 89
imp 13207 829
all 13208
all 13209
s 12413
* 13211 5
s 13212
= 695 13213
imp 13214 89
all 13215
imp 13216 89
* 1 13213
+ 13218 127
= 17 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
imp 13226 89
imp 13210 13227
imp 13228 89
imp 13229 89
imp 804 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 2641
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
* 809 720
= 184 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 2942
all 13249
all 13250
* 720 542
s 13252
* 13253 5
s 13254
= 695 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 127
= 17 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
imp 13268 89
imp 13251 13269
imp 13270 89
imp 13271 89
imp 804 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 2985
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
+ 13244 542
= 184 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 2942
all 13291
all 13292
+ 13252 142
s 13294
* 13295 5
s 13296
= 695 13297
imp 13298 89
all 13299
imp 13300 89
* 1 13297
+ 13302 127
= 17 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13301 13308
imp 13309 89
imp 13310 89
imp 13293 13311
imp 13312 89
imp 13313 89
imp 804 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 2985
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 10248
imp 13285 13328
imp 930 4019
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 2193 916
all 13335
all 13336
imp 13337 2214
imp 13338 89
imp 13339 89
imp 804 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 4019
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 10325
imp 13334 13354
all 13355
imp 1460 3048
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 2225 3048
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 1678 3048
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13366 13371
imp 13361 13372
all 13373
all 13374
spec 2235 394 3142
spec 13375 142 13376
spec 13356 163 13377
spec 13329 1 13378
imp 10436 2942
all 13380
all 13381
imp 13382 10457
imp 13383 89
imp 13384 89
imp 804 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 2985
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 3458 829
all 13399
all 13400
imp 13401 3478
imp 13402 89
imp 13403 89
imp 804 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 2641
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 2307 916
all 13418
all 13419
imp 13420 2328
imp 13421 89
imp 13422 89
imp 804 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 4019
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
all 13436
imp 10248 13437
imp 1041 4019
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 2339 3048
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
all 13448
imp 13443 13449
all 13450
spec 2348 394 3142
spec 13451 142 13452
spec 13438 127 13453
mp 13417 13454 3142
spec 13398 5 13455
mp 13243 13379 13456
+ 161 5
= 1 13458
refl 13143
law 13460
subst 13459 13143 17 3142 13461
subst 10248 17 13143 13462 3142
mp 13203 13457 13463
mp 10228 13160 13464
intro 13465
dne 13466
mp 1252 3142 13467
intro 13468
spec 1250 5 3142
= 161 1
= 161 162
+ 163 0
+ 161 0
= 1 13474
= 13474 1
= 13474 10709
refl 13473
law 13478
subst 13477 163 8066 8373 13479
subst 13476 12318 8066 12324 13480
subst 13475 13473 8066 13481 13479
subst 13471 8066 13473 13482 8373
subst 13472 0 1 3798 13483
subst 13471 13143 17 3142 13484
mp 8321 13470 13485
intro 13486
mp 1252 3142 13487
intro 13488
mp 207 13469 13489
intro 13490
dne 13491
intro 13492
mp 13144 3142 3142
intro 13494
intro 13495
mp 13146 3142 13496
intro 13497
dne 13498
mp 13144 13493 13499
intro 13500
mp 1276 3142 3142
intro 13502
intro 13503
mp 13146 3142 13504
intro 13505
dne 13506
mp 1276 13501 13507
intro 13508
mp 13147 13509 3142
mp 1252 3142 13510
intro 13511
gen 13512
mp 13149 3142 13513
intro 13514
dne 13515
mp 272 3142 13516
intro 13517
gen 13518
mp 13152 13155 13519
intro 13520
dne 13521
intro 13522
intro 13523
intro 13524
intro 13525
gen 13526
gen 13527
gen 13528
gen 13529
mp 2360 13142 13530
intro 13531
* 549 1042
= 184 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 1446
all 13538
all 13539
* 394 591
s 13541
* 13542 5
s 13543
= 695 13544
imp 13545 89
all 13546
imp 13547 89
* 1 13544
+ 13549 127
= 17 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13548 13555
imp 13556 89
imp 13557 89
imp 13540 13558
imp 13559 89
imp 13560 89
imp 804 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 2138
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 2344 13574
all 13575
* 542 0
= 184 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 1026
all 13582
all 13583
* 142 0
s 13585
* 13586 5
s 13587
= 695 13588
imp 13589 89
all 13590
imp 13591 89
* 1 13588
+ 13593 127
= 17 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13592 13599
imp 13600 89
imp 13601 89
imp 13584 13602
imp 13603 89
imp 13604 89
imp 804 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 2121
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
ind 2344
* 1 0
* 5 0
= 1 13621
mul0 1
law 13623
refl 13620
law 13625
subst 13622 13620 0 13624 13626
imp 1379 998
imp 13628 89
imp 13629 89
imp 804 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
+ 51 1225
+ 51 1227
= 13639 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13638 13648
imp 13649 89
imp 978 1026
all 13651
all 13652
imp 13653 1392
imp 13654 89
imp 13655 89
imp 804 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 2121
imp 13665 89
imp 13666 89
spec 13667 51 3142
spec 1009 5 3142
mp 13638 3142 13669
= 2112 1204
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
spec 2245 17 3142
spec 13677 51 13678
mp 13647 13670 13679
intro 13680
mp 13650 13668 13681
intro 13682
subst 2143 0 13620 13627 13683
mp 13618 13619 13684
+ 59 5
+ 69 17
= 13687 1
+ 64 5
* 17 6
= 1 13690
= 13690 1
* 17 11220
= 13693 1
+ 5 64
= 25 42
spec 15 5 3142
spec 13696 64 13697
+ 6603 69
= 13699 1
+ 5 59
+ 17 69
= 13702 25
refl 13701
law 13704
subst 13703 59 64 7857 13705
+ 1 69
= 13699 13707
refl 12804
law 13709
subst 13708 12795 5 10383 13710
subst 13700 13701 13695 13706 13711
* 17 246
+ 6603 70
= 13713 13714
all 9505
spec 74 5 3142
spec 13716 51 13717
spec 13715 1 13718
subst 13694 12804 13695 13712 13719
subst 13694 13695 13689 13698 13720
= 13690 70
refl 236
law 13723
subst 13722 208 246 12167 13724
subst 13692 12803 13689 13721 13725
subst 13691 236 13689 13726 13724
= 13687 42
refl 13686
law 13729
subst 13728 59 64 7857 13730
subst 13688 13689 236 13727 13731
* 720 549
= 184 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 1518
all 13738
all 13739
* 542 394
s 13741
* 13742 5
s 13743
= 695 13744
imp 13745 89
all 13746
imp 13747 89
* 1 13744
+ 13749 127
= 17 13750
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 13748 13755
imp 13756 89
imp 13757 89
imp 13740 13758
imp 13759 89
imp 13760 89
imp 804 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 1659
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
+ 13733 542
= 184 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 1518
all 13780
all 13781
+ 13741 142
s 13783
* 13784 5
s 13785
= 695 13786
imp 13787 89
all 13788
imp 13789 89
* 1 13786
+ 13791 127
= 17 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13790 13797
imp 13798 89
imp 13799 89
imp 13782 13800
imp 13801 89
imp 13802 89
imp 804 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 1659
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 2148 13816
imp 13774 13817
imp 2193 829
all 13819
all 13820
imp 13821 2214
imp 13822 89
imp 13823 89
imp 804 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 2641
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 10228 13837
imp 10310 13838
all 13839
imp 1460 2985
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 2225 2985
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 10276 13850
imp 13845 13851
all 13852
all 13853
spec 2301 127 3142
spec 13854 17 13855
spec 13840 59 13856
spec 13818 5 13857
mp 2344 13858 3142
mp 2188 13859 3142
subst 2148 13686 236 13732 13860
intro 13861
gen 13862
mp 13576 13685 13863
intro 13864
gen 13865
gen 13866
gen 13867
mp 2349 13532 13868
intro 13869
+ 720 549
= 184 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 1518
all 13876
all 13877
+ 542 394
s 13879
* 13880 5
s 13881
= 695 13882
imp 13883 89
all 13884
imp 13885 89
* 1 13882
+ 13887 127
= 17 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13886 13893
imp 13894 89
imp 13895 89
imp 13878 13896
imp 13897 89
imp 13898 89
imp 804 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 1659
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 808 1518
all 13913
all 13914
imp 13915 848
imp 13916 89
imp 13917 89
imp 804 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 1659
imp 13927 89
imp 13928 89
all 13929
+ 753 720
= 184 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 829
all 13936
all 13937
s 2189
* 13939 5
s 13940
= 695 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 127
= 17 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
imp 13954 89
imp 13938 13955
imp 13956 89
imp 13957 89
imp 804 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 2641
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
s 1308
+ 13972 1
= 13973 13882
imp 13974 89
all 13975
imp 13976 89
+ 13887 1308
= 17 13978
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 13977 13983
imp 13984 89
imp 13985 89
imp 13878 13986
imp 13987 89
imp 13988 89
imp 804 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
+ 378 1648
= 13998 1651
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13997 14006
imp 14007 89
spec 13969 59 3142
imp 3062 1636
imp 14010 89
imp 14011 89
imp 804 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
= 1543 13941
imp 14021 89
all 14022
imp 14023 89
+ 13946 1541
= 17 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 14032 89
imp 13938 14033
imp 14034 89
imp 14035 89
imp 804 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 14020 14044
+ 809 542
= 184 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 2942
all 14051
all 14052
+ 720 142
s 14054
* 14055 5
s 14056
= 7091 14057
imp 14058 89
all 14059
imp 14060 89
* 1 14057
+ 14062 7089
= 17 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14061 14068
imp 14069 89
imp 14070 89
imp 14053 14071
imp 14072 89
imp 14073 89
imp 804 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 4243 14082
all 14083
imp 1620 3075
imp 14085 89
imp 14086 89
imp 804 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 7126 916
all 14096
all 14097
= 1543 7136
imp 14099 89
all 14100
imp 14101 89
+ 7141 1541
= 17 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14102 14108
imp 14109 89
imp 14110 89
imp 14098 14111
imp 14112 89
imp 14113 89
imp 804 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 4089 14122
all 14123
all 14124
imp 13412 14125
imp 1537 3022
all 14127
all 14128
imp 14129 1561
imp 14130 89
imp 14131 89
imp 804 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 3036 14140
all 14141
all 14142
imp 4243 14143
all 14144
spec 1578 142 3142
spec 14145 127 14146
spec 14126 5 14147
mp 14095 14148 3142
spec 14084 17 14149
spec 14045 1 14150
mp 13926 14151 3142
mp 13997 3142 14152
+ 1308 860
= 14154 3088
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
+ 2414 862
= 861 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
= 9069 1651
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
= 8908 2633
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
+ 12117 862
= 14154 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 3095 14191
imp 14183 14192
+ 394 2974
= 14194 2977
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
+ 1541 2974
+ 12117 2976
= 14202 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 3878 14210
imp 14201 14211
all 14212
+ 542 931
= 14214 3603
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
+ 7089 931
+ 161 933
= 14222 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 3852 14230
imp 14221 14231
all 14232
all 14233
+ 142 3039
= 6869 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
+ 161 3039
= 6836 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 3620 14250
imp 14242 14251
all 14252
all 14253
all 14254
spec 2295 394 3142
spec 14255 5 14256
spec 14234 51 14257
spec 14213 1 14258
spec 14193 51 14259
mp 14176 14260 3142
mp 1658 14261 3142
subst 14169 59 59 10386 14262
subst 14161 2414 51 11238 14263
mp 14005 14153 14264
intro 14265
mp 14008 14009 14266
intro 14267
intro 14268
mp 1658 3142 3142
intro 14270
intro 14271
mp 13927 3142 14272
intro 14273
dne 14274
mp 1658 14269 14275
intro 14276
mp 13926 3142 3142
intro 14278
intro 14279
mp 13927 3142 14280
intro 14281
dne 14282
mp 13926 14277 14283
intro 14284
mp 13928 14285 3142
mp 13971 3142 14286
intro 14287
gen 14288
mp 13930 3142 14289
intro 14290
dne 14291
intro 14292
mp 2137 3142 3142
intro 14294
intro 14295
mp 2184 3142 14296
intro 14297
dne 14298
mp 2137 14293 14299
intro 14300
mp 1460 3142 3142
intro 14302
intro 14303
mp 2184 3142 14304
intro 14305
dne 14306
mp 1460 14301 14307
intro 14308
mp 2185 14309 3142
mp 13912 3142 14310
intro 14311
gen 14312
mp 2187 3142 14313
intro 14314
dne 14315
intro 14316
intro 14317
gen 14318
gen 14319
gen 14320
gen 14321
mp 2302 13870 14322
intro 14323
+ 1308 2127
= 14325 2282
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
+ 1308 2129
= 2281 14333
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
+ 6963 1648
+ 2311 1650
= 14341 14342
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
+ 2311 1648
= 14350 9070
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
= 14341 9070
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14357 14364
imp 14349 14365
+ 12413 860
= 14367 3864
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
= 14367 3088
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 3095 14381
imp 14374 14382
all 14383
= 3550 3879
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 3878 3837
imp 14391 14392
all 14393
all 14394
spec 1223 142 3142
spec 14395 163 14396
spec 14384 69 14397
spec 14366 70 14398
+ 8186 1648
+ 7350 1650
= 14400 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 10171 14408
+ 549 860
= 14410 3864
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
* 549 17
+ 14418 860
+ 378 862
= 14419 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14417 14427
all 14428
+ 161 2974
+ 378 2976
= 14430 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 14391 14438
all 14439
all 14440
spec 2182 142 3142
spec 14441 127 14442
spec 14429 17 14443
spec 14409 5 14444
mp 2271 14445 3142
mp 14340 14399 14446
+ 2247 1648
+ 2249 1650
= 14448 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 9884 14456
+ 394 860
= 14458 3864
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
+ 2861 860
+ 2249 862
= 14466 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14465 14474
all 14475
+ 2247 2974
+ 2249 2976
= 14477 14478
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14391 14485
all 14486
all 14487
spec 2261 142 3142
spec 14488 5 14489
spec 14476 1 14490
spec 14457 17 14491
mp 2280 14492 3142
mp 14332 14447 14493
intro 14494
intro 14495
gen 14496
gen 14497
gen 14498
gen 14499
gen 14500
mp 2296 14324 14501
intro 14502
* 542 378
+ 1050 14504
= 14505 2711
imp 14506 89
all 14507
imp 14508 89
spec 9545 69 3142
+ 2247 12972
+ 2249 12982
= 14511 14512
spec 14507 70 3142
= 14505 1
* 17 1193
* 127 10021
= 14517 1
* 17 1195
* 127 8877
= 14520 1
* 1 2861
+ 14522 2249
* 542 163
+ 1600 14524
= 1 14525
= 14525 1
+ 2249 14522
spec 9522 14522 9523
= 14525 9423
= 14524 1
* 394 7854
* 542 8066
= 14533 1
* 1 7350
* 5 7089
= 14536 59
spec 10069 17 10070
refl 14535
law 14539
subst 14537 7350 2861 14538 14540
* 8344 17
* 1361 1
* 5 2129
= 14543 14544
spec 85 394 8467
spec 14545 17 14546
* 1194 17
* 2127 127
= 14549 1461
refl 14548
law 14551
subst 14550 1194 8344 10071 14552
= 1 14549
* 1648 1
* 549 59
= 14555 14556
all 14557
spec 86 394 3142
spec 14558 1 14559
spec 12986 17 14560
subst 14554 14548 14532 14561 14552
subst 14534 14548 14542 14553 14562
subst 14534 14542 14535 14547 14563
subst 14534 14535 14522 14541 14564
= 14524 2129
refl 12982
law 14567
subst 14566 70 7854 7960 14568
subst 14531 14532 14522 14565 14569
refl 14512
law 14571
subst 14530 12982 14522 14570 14572
subst 14527 14528 14523 14529 14573
subst 14526 14512 14523 14574 14572
* 17 10034
+ 1361 142
* 127 14577
= 14578 1
* 17 8344
+ 14580 2249
* 127 1361
+ 14582 1600
= 14583 9498
= 14582 1
* 7854 394
spec 8496 394 8497
* 70 394
* 163 542
= 14589 10068
refl 14588
law 14591
subst 14590 70 7854 7960 14592
= 1 14589
spec 8363 394 8507
subst 14594 14588 14580 14595 14592
subst 14585 14588 14586 14593 14596
subst 14585 14586 14522 14587 14597
refl 14581
law 14599
subst 14584 14580 14522 14598 14600
* 127 10036
+ 14582 268
= 14602 14603
spec 9509 8344 9510
spec 14604 127 14605
subst 14579 14581 14523 14601 14606
= 14520 268
refl 14519
law 14609
subst 14608 1195 10034 10083 14610
subst 14521 14576 14523 14607 14611
subst 14521 14523 14512 14575 14612
= 14517 268
refl 14516
law 14615
subst 14614 1193 1195 3142 14616
subst 14518 14519 14512 14613 14617
* 5 2861
+ 14619 2247
= 1 14517
* 17 10096
+ 10098 394
* 127 14623
= 14624 1
* 17 979
+ 14626 2247
* 127 10098
+ 14628 1050
= 14629 9684
= 14628 1
* 7823 394
spec 10683 394 10684
* 69 394
* 378 542
= 14635 10068
refl 14634
law 14637
subst 14636 69 7823 10689 14638
= 1 14635
spec 10694 394 10695
subst 14640 14634 14626 14641 14638
subst 14631 14634 14632 14639 14642
subst 14631 14632 14619 14633 14643
refl 14627
law 14645
subst 14630 14626 14619 14644 14646
* 127 10099
+ 14628 268
= 14648 14649
spec 9509 979 9510
spec 14650 142 14651
subst 14625 14627 14620 14647 14652
subst 14614 1193 10096 10113 14616
subst 14518 14622 14620 14653 14654
subst 14621 14516 14620 14655 14616
+ 2247 14619
spec 9696 14619 9697
= 14505 9631
= 14504 1
* 394 7823
* 542 2249
= 14662 1
* 5 7350
* 17 7089
= 14665 70
refl 14664
law 14667
subst 14666 7350 2861 14538 14668
* 979 17
* 10098 1
* 17 2129
= 14671 14672
spec 8364 394 8365
spec 14673 17 14674
* 1192 17
* 8186 127
= 14677 1461
refl 14676
law 14679
subst 14678 1192 979 10109 14680
= 1 14677
* 542 70
= 8187 14683
spec 14558 5 14559
spec 14684 17 14685
subst 14682 14676 14661 14686 14680
subst 14663 14676 14670 14681 14687
subst 14663 14670 14664 14675 14688
subst 14663 14664 14619 14669 14689
= 14504 2129
refl 12972
law 14692
subst 14691 69 7823 10689 14693
subst 14660 14661 14619 14690 14694
refl 14511
law 14696
subst 14659 12972 14619 14695 14697
subst 14515 14657 14620 14658 14698
subst 14515 14620 14516 14656 14699
subst 14515 14516 14512 14618 14700
mp 14513 14514 14701
intro 14702
mp 14509 14510 14703
intro 14704
mp 9547 3142 14705
intro 14706
gen 14707
mp 1198 3142 14708
intro 14709
dne 14710
mp 2718 3142 14711
intro 14712
gen 14713
mp 1201 3142 14714
intro 14715
dne 14716
intro 14717
gen 14718
gen 14719
gen 14720
gen 14721
mp 2262 14503 14722
intro 14723
* 17 0
+ 5 14725
+ 5 70
= 14726 14727
imp 14728 89
all 14729
imp 14730 89
spec 2242 0 3142
+ 1 13621
= 14733 14733
spec 14729 0 3142
refl 14733
law 14736
mp 14734 14735 14737
intro 14738
mp 14731 14732 14739
intro 14740
gen 14741
gen 14742
mp 2246 14724 14743
intro 14744
imp 13930 89
imp 14020 2641
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14020 89
all 14752
imp 4243 89
all 14754
imp 14755 89
spec 1088 142 3142
spec 14756 17 14757
imp 3458 2942
all 14759
all 14760
imp 14761 3478
imp 14762 89
imp 14763 89
imp 804 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 2985
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
spec 14775 1 3142
mp 14020 3142 3142
+ 161 860
= 14780 2633
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
+ 161 862
= 861 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
+ 1541 2976
= 3586 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
= 14202 3830
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 3878
imp 14803 14811
imp 3852 3602
imp 9464 14813
all 14814
+ 142 3037
= 14816 3621
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
= 14816 3613
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 3620 14830
imp 14823 14831
all 14832
all 14833
spec 1223 542 3142
spec 14834 1 14835
spec 14815 70 14836
spec 14812 51 14837
= 14780 3088
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
= 2975 14796
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14810 14852
spec 3897 70 3898
spec 14853 1 14854
+ 12177 2976
= 2975 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
+ 7350 2974
= 14864 14203
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14201 14871
= 14214 3888
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
+ 8186 931
+ 378 933
= 14880 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14879 14888
all 14889
+ 161 3037
+ 378 3039
= 14891 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14823 14899
all 14900
all 14901
spec 2182 542 3142
spec 14902 17 14903
spec 14890 51 14904
spec 14872 1 14905
mp 14183 14906 3142
subst 14863 70 70 6860 14907
subst 14810 55 1 12160 14908
mp 14845 14855 14909
mp 14795 14838 14910
= 592 13941
imp 14912 89
all 14913
imp 14914 89
+ 13946 142
= 17 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14915 14921
imp 14922 89
imp 14923 89
imp 13938 14924
imp 14925 89
imp 14926 89
imp 804 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
+ 809 753
= 184 14936
imp 14937 89
all 14938
imp 14939 89
imp 14940 2942
all 14941
all 14942
s 13871
* 14944 5
s 14945
= 6965 14946
imp 14947 89
all 14948
imp 14949 89
* 1 14946
+ 14951 6963
= 17 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14950 14957
imp 14958 89
imp 14959 89
imp 14943 14960
imp 14961 89
imp 14962 89
imp 804 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
= 695 14946
imp 14972 89
all 14973
imp 14974 89
+ 14951 127
= 17 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14975 14981
imp 14982 89
imp 14983 89
imp 14943 14984
imp 14985 89
imp 14986 89
imp 804 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 7001
imp 14971 14996
+ 2926 809
= 184 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 916
all 15003
all 15004
s 13931
* 15006 5
s 15007
= 592 15008
imp 15009 89
all 15010
imp 15011 89
* 1 15008
+ 15013 142
= 17 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
imp 15021 89
imp 15005 15022
imp 15023 89
imp 15024 89
imp 804 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
= 695 15008
imp 15034 89
all 15035
imp 15036 89
+ 15013 127
= 17 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 89
imp 15005 15046
imp 15047 89
imp 15048 89
imp 804 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 119
imp 15033 15058
all 15059
imp 3201 1485
imp 15061 89
imp 15062 89
imp 804 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 3212 119
imp 15071 15072
all 15073
all 15074
spec 1501 394 3142
spec 15075 9892 15076
spec 15060 70 15077
spec 14997 5 15078
= 7091 14946
imp 15080 89
all 15081
imp 15082 89
+ 14951 7089
= 17 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15083 15089
imp 15090 89
imp 15091 89
imp 14943 15092
imp 15093 89
imp 15094 89
imp 804 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 14772 15103
imp 14098 7150
imp 15105 89
imp 15106 89
imp 804 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 4089 15115
all 15116
imp 13401 6682
imp 15118 89
imp 15119 89
imp 804 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 7168 3022
all 15129
all 15130
imp 15131 7189
imp 15132 89
imp 15133 89
imp 804 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 3036 15142
all 15143
all 15144
imp 2973 15145
imp 1537 3282
all 15147
all 15148
imp 15149 1561
imp 15150 89
imp 15151 89
imp 804 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 6120 15160
all 15161
all 15162
imp 4089 15163
all 15164
spec 1578 394 3142
spec 15165 142 15166
spec 15146 17 15167
mp 15128 15168 3142
spec 15117 127 15169
spec 15104 1 15170
mp 14020 15171 3142
mp 14044 15079 15172
mp 14935 15173 3142
subst 6858 70 5 15174 6860
subst 2984 5 70 15175 3142
mp 14787 14911 15176
mp 2640 14779 15177
intro 15178
mp 14748 14778 15179
intro 15180
mp 14777 3142 15181
intro 15182
gen 15183
mp 14753 14758 15184
intro 15185
dne 15186
intro 15187
mp 13908 3142 14272
intro 15189
dne 15190
mp 1658 15188 15191
intro 15192
mp 13907 3142 3142
intro 15194
intro 15195
mp 13908 3142 15196
intro 15197
dne 15198
mp 13907 15193 15199
intro 15200
mp 13909 15201 3142
mp 14751 3142 15202
intro 15203
gen 15204
mp 13911 3142 15205
intro 15206
dne 15207
intro 15208
mp 2137 15209 14299
intro 15210
mp 1460 15211 14307
intro 15212
mp 2185 15213 3142
mp 14746 3142 15214
intro 15215
gen 15216
mp 2187 3142 15217
intro 15218
dne 15219
intro 15220
intro 15221
gen 15222
gen 15223
gen 15224
gen 15225
mp 2236 14745 15226
intro 15227
+ 1541 14504
= 15229 14333
imp 15230 89
all 15231
imp 15232 89
spec 14347 69 3142
+ 161 12972
+ 378 12982
= 15235 15236
spec 15231 70 3142
= 15229 1
* 1193 17
* 10021 127
= 15241 1
* 1195 17
* 8877 127
= 15244 1
+ 1308 14524
= 1 15246
= 15246 1
+ 1 14524
= 15246 15249
refl 15236
law 15251
subst 15250 378 2249 8459 15252
subst 15248 14512 14528 14573 15253
subst 15248 14528 14523 14529 15254
subst 15247 15236 14523 15255 15252
* 10034 17
* 14577 127
= 15258 1
+ 14542 378
* 1361 127
+ 15261 1308
= 15262 1
+ 14522 378
* 5 7741
+ 15265 1308
+ 15265 1
= 15266 15267
refl 15264
law 15269
subst 15268 378 2249 8459 15270
+ 1 1308
= 15262 15272
= 15261 1
subst 15274 14535 14522 14541 14547
refl 15260
law 15276
subst 15273 14542 14522 15275 15277
subst 15263 15264 14523 15271 15278
* 14577 1
+ 14543 1227
= 15280 15281
* 17 549
+ 15283 5
* 15284 1
* 15283 1
+ 15286 59
= 15285 15287
all 15288
spec 80 8344 3142
spec 15289 127 15290
spec 15282 17 15291
subst 15259 15260 14523 15279 15292
= 15244 1461
refl 15243
law 15295
subst 15294 1195 10034 10083 15296
subst 15245 15257 14523 15293 15297
subst 15245 14523 15236 15256 15298
= 15241 1461
refl 15240
law 15301
subst 15300 1193 1195 3142 15302
subst 15242 15243 15236 15299 15303
= 1 15241
* 10096 17
* 14623 127
= 15307 1
+ 14670 161
* 10098 127
+ 15310 1541
= 15311 1
+ 14619 161
* 17 7741
+ 15314 1541
+ 15314 1
= 15315 15316
refl 15313
law 15318
subst 15317 161 2247 8347 15319
+ 1 1541
= 15311 15321
= 15310 1
subst 15323 14664 14619 14669 14675
refl 15309
law 15325
subst 15322 14670 14619 15324 15326
subst 15312 15313 14620 15320 15327
* 14623 1
+ 14671 1194
= 15329 15330
+ 7769 5
* 15332 1
* 7769 1
+ 15334 59
= 15333 15335
all 15336
spec 80 979 3142
spec 15337 142 15338
spec 15331 17 15339
subst 15308 15309 14620 15328 15340
subst 15300 1193 10096 10113 15302
subst 15242 15306 14620 15341 15342
subst 15305 15240 14620 15343 15302
+ 1 14504
= 15229 15345
refl 15235
law 15347
subst 15346 161 2247 8347 15348
subst 15239 14511 14657 14698 15349
subst 15239 14657 14620 14658 15350
subst 15239 14620 15240 15344 15351
subst 15239 15240 15236 15304 15352
mp 15237 15238 15353
intro 15354
mp 15233 15234 15355
intro 15356
mp 14349 3142 15357
intro 15358
gen 15359
mp 1198 3142 15360
intro 15361
dne 15362
mp 14340 3142 15363
intro 15364
gen 15365
mp 1201 3142 15366
intro 15367
dne 15368
intro 15369
gen 15370
gen 15371
gen 15372
gen 15373
mp 2183 15228 15374
intro 15375
imp 10243 89
imp 2143 15377
imp 259 15378
imp 409 15379
all 15380
all 15381
imp 10950 15379
imp 409 10266
all 15384
spec 15385 208 3142
spec 15383 1 15386
mp 10946 15387 10954
gen 15388
intro 15389
all 15383
imp 15381 15391
all 15392
imp 10964 2166
all 15394
ind 15381
mp 15395 15396 10980
imp 2150 89
imp 15398 89
imp 259 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 107 2156
imp 15406 89
imp 15407 89
imp 259 15408
imp 15409 89
spec 10242 1 3142
mp 107 3142 12217
mp 2143 3142 3142
imp 453 10229
imp 15414 89
imp 15415 89
imp 259 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
spec 15419 1 3142
mp 2148 11046 3142
intro 15423
mp 15398 10889 15424
intro 15425
mp 15401 15422 15426
intro 15427
mp 15421 3142 15428
intro 15429
intro 15430
intro 15431
gen 15432
mp 2152 15413 15433
intro 15434
mp 2155 15412 15435
intro 15436
mp 15407 10889 15437
intro 15438
mp 15410 15411 15439
intro 15440
mp 15377 3142 15441
intro 15442
imp 294 10256
imp 15444 89
imp 15445 89
imp 259 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 409 10326
imp 259 15452
all 15453
imp 15454 89
imp 10248 15455
imp 15456 89
imp 15457 89
imp 219 15458
imp 15459 89
imp 15460 89
imp 259 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 10228 15466
imp 259 15467
imp 453 15468
spec 15469 1 3142
mp 409 15470 3142
mp 259 15471 3142
mp 2148 15472 3142
imp 393 15458
imp 15474 89
imp 15475 89
imp 259 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
spec 15479 1 3142
imp 136 123
imp 405 15483
spec 140 1 3142
spec 139 5 15485
spec 15484 17 15486
mp 219 15487 3142
imp 6546 136
imp 4160 15489
= 143 17
imp 15491 89
all 15492
imp 15493 89
imp 123 665
imp 15494 15495
all 15496
spec 140 5 3142
spec 15497 6 15498
spec 15490 17 15499
mp 12727 15500 12741
mp 770 15501 3142
mp 405 15488 15502
mp 294 3142 15503
mp 10228 3142 3142
mp 10252 15505 3142
intro 15506
mp 10255 15504 15507
intro 15508
mp 15445 10889 15509
intro 15510
mp 15448 15482 15511
intro 15512
intro 15513
mp 10252 3142 3142
intro 15515
intro 15516
mp 10254 3142 15517
intro 15518
dne 15519
mp 10252 15514 15520
intro 15521
intro 15505
intro 15523
mp 10254 3142 15524
intro 15525
dne 15526
mp 10228 15522 15527
intro 15528
mp 10255 3142 3142
intro 15530
intro 15531
mp 10257 3142 15532
intro 15533
dne 15534
mp 10255 15529 15535
intro 15536
mp 10257 3142 10875
intro 15538
dne 15539
mp 219 15537 15540
intro 15541
mp 10258 3142 3142
intro 15543
intro 15544
mp 10260 3142 15545
intro 15546
dne 15547
mp 10258 15542 15548
intro 15549
mp 10260 3142 10891
intro 15551
dne 15552
mp 259 15550 15553
intro 15554
mp 10261 15555 3142
mp 15481 3142 15556
intro 15557
gen 15558
mp 10263 15473 15559
intro 15560
dne 15561
intro 15562
mp 2150 3142 10859
intro 15564
dne 15565
mp 2148 15563 15566
intro 15567
mp 2150 3142 11048
intro 15569
dne 15570
mp 409 15568 15571
intro 15572
mp 15398 3142 3142
intro 15574
intro 15575
mp 15400 3142 15576
intro 15577
dne 15578
mp 15398 15573 15579
intro 15580
mp 15400 3142 10891
intro 15582
dne 15583
mp 259 15581 15584
intro 15585
mp 15401 15586 3142
mp 15451 3142 15587
intro 15588
gen 15589
mp 15403 3142 15590
intro 15591
dne 15592
mp 15377 3142 15593
intro 15594
mp 15405 15443 15595
intro 15596
dne 15597
intro 15598
intro 15599
intro 15600
imp 1276 15468
spec 15602 1 3142
mp 453 15603 11130
intro 15604
gen 15605
mp 15385 15601 15606
intro 15607
gen 15608
intro 15609
gen 15610
mp 15393 15397 15611
mp 15382 15390 15612
gen 15613
gen 15614
mp 2169 15376 15615
intro 15616
imp 219 89
spec 589 1 3142
spec 588 5 15619
mp 15618 15620 3142
mp 201 3142 15621
intro 15622
dne 15623
intro 15624
gen 15625
gen 15626
mp 2111 15617 15627
intro 15628
imp 136 6546
imp 11932 15630
spec 6555 5 6556
spec 15631 5 15632
imp 2100 89
imp 541 4345
imp 1307 15635
all 15636
all 15637
all 15638
imp 2074 1276
imp 2048 15640
all 15641
all 15642
imp 558 1317
imp 541 15644
all 15645
all 15646
imp 2023 11932
imp 453 15648
imp 1925 15649
imp 15647 15650
imp 729 1276
imp 713 15652
all 15653
all 15654
* 313 720
s 15656
= 7 15657
imp 15658 89
all 15659
imp 15660 89
* 1 15657
+ 15662 5
= 753 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15661 15668
imp 15669 89
imp 762 37
imp 15670 15671
imp 808 15672
imp 6079 15673
all 15674
all 15675
all 15676
* 6 542
s 15678
= 184 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 17
= 549 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15692 89
imp 1317 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15699 6552
imp 409 15700
imp 15677 15701
imp 15655 15702
all 15703
imp 762 1276
imp 541 15705
all 15706
all 15707
imp 713 1873
imp 1918 15709
all 15710
all 15711
all 15712
* 6 549
s 15714
= 184 15715
imp 15716 89
all 15717
imp 15718 89
* 1 15715
+ 15720 17
= 720 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15719 15726
imp 15727 89
imp 15728 89
imp 1276 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15735 2027
imp 409 15736
imp 15713 15737
imp 15708 15738
all 15739
all 15740
= 809 551
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 548 15746
imp 15747 89
imp 15748 1276
imp 541 15749
all 15750
all 15751
= 2926 1700
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 1698 15757
imp 15758 89
= 2926 722
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 719 15764
imp 15765 89
imp 15766 37
imp 15759 15767
imp 713 15768
imp 1918 15769
all 15770
all 15771
all 15772
= 753 2009
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 2007 15778
imp 15779 89
imp 15780 89
imp 1276 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15787 2027
imp 409 15788
imp 15773 15789
imp 15752 15790
all 15791
all 15792
all 15793
spec 2035 127 3142
spec 15794 17 15795
spec 15741 5 15796
spec 15704 5 15797
spec 15651 1 15798
mp 15643 15799 3142
mp 15639 15800 3142
mp 409 15801 3142
mp 15634 15802 3142
mp 12046 15633 15803
mp 8548 15804 8570
mp 12046 12047 15805
intro 15806
dne 15807
intro 15808
gen 15809
intro 15810
intro 15811
gen 15812
gen 15813
gen 15814
mp 2107 15629 15815
intro 15816
imp 762 355
imp 808 15818
all 15819
all 15820
imp 15821 89
imp 847 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 1871 355
imp 1617 15830
all 15831
all 15832
imp 15833 89
imp 1635 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
* 183 809
s 15843
= 7 15844
imp 15845 89
all 15846
imp 15847 89
* 1 15844
+ 15849 5
= 2926 15850
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 15848 15855
imp 15856 89
imp 15857 355
imp 713 15858
all 15859
all 15860
imp 15861 89
imp 709 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
all 15870
= 900 722
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 719 15876
imp 15877 89
imp 15878 355
imp 713 15879
all 15880
all 15881
imp 15882 89
imp 709 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
all 15891
all 15892
spec 745 142 3142
spec 15893 127 15894
spec 15871 17 15895
spec 15842 1 15896
= 695 2946
imp 15898 89
all 15899
imp 15900 89
= 184 2946
imp 15902 89
all 15903
imp 15904 89
imp 15905 1949
imp 15901 15906
all 15907
all 15908
all 15909
= 184 3462
imp 15911 89
all 15912
imp 15913 89
imp 15914 1992
all 15915
all 15916
= 394 348
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 337 15922
imp 15923 89
imp 15924 3438
imp 15905 15925
all 15926
all 15927
= 695 3983
imp 15929 89
all 15930
imp 15931 89
= 184 3983
imp 15933 89
all 15934
imp 15935 89
= 542 647
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 646 15941
imp 15942 89
= 542 673
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 671 15948
imp 15949 89
imp 15950 37
imp 15943 15951
imp 15936 15952
imp 15932 15953
all 15954
all 15955
all 15956
imp 15957 7301
imp 15928 15958
imp 355 3905
imp 15936 15960
all 15961
all 15962
= 695 4039
imp 15964 89
all 15965
imp 15966 89
= 184 4039
imp 15968 89
all 15969
imp 15970 89
imp 15971 1949
imp 15967 15972
all 15973
all 15974
all 15975
= 5232 542
imp 15977 89
all 15978
imp 15979 89
imp 15976 15980
imp 15963 15981
all 15982
spec 2000 127 3142
spec 1962 591 15984
spec 15983 5 15985
spec 15959 1 15986
imp 1743 89
imp 1741 3438
imp 4330 15989
imp 15857 3905
imp 3458 15991
all 15992
spec 15993 5 3142
spec 15990 1 15994
mp 808 15995 3142
imp 15857 2074
imp 3458 15997
all 15998
all 15999
* 183 2926
s 16001
= 7 16002
imp 16003 89
all 16004
imp 16005 89
* 1 16002
+ 16007 5
= 900 16008
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 16006 16013
imp 16014 89
imp 16015 558
imp 2925 16016
all 16017
all 16018
imp 654 1741
imp 4330 16020
imp 16019 16021
* 183 900
s 16023
= 7 16024
imp 16025 89
all 16026
imp 16027 89
* 1 16024
+ 16029 5
= 3006 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 16028 16035
imp 16036 89
imp 16037 729
imp 3979 16038
all 16039
all 16040
imp 2074 15857
imp 3458 16042
imp 16041 16043
all 16044
* 183 3006
s 16046
= 7 16047
imp 16048 89
all 16049
imp 16050 89
* 1 16047
+ 16052 5
= 3266 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16051 16058
imp 16059 89
imp 16060 762
imp 541 16061
all 16062
all 16063
imp 558 16015
imp 770 16065
imp 16064 16066
all 16067
all 16068
* 183 3266
s 16070
= 7 16071
imp 16072 89
all 16073
imp 16074 89
* 1 16071
+ 16076 5
= 4426 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16075 16082
imp 16083 89
imp 16084 15748
imp 541 16085
all 16086
all 16087
= 720 673
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 671 16093
imp 16094 89
imp 16095 16037
imp 770 16096
imp 16088 16097
all 16098
all 16099
all 16100
* 183 4426
s 16102
= 7 16103
imp 16104 89
all 16105
imp 16106 89
* 1 16103
+ 16108 5
= 4575 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16107 16114
imp 16115 89
imp 16116 558
imp 541 16117
all 16118
all 16119
imp 777 16060
imp 770 16121
imp 16120 16122
all 16123
all 16124
all 16125
all 16126
= 4742 755
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 752 16132
imp 16133 89
imp 16134 558
imp 541 16135
all 16136
all 16137
= 4426 551
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 548 16143
imp 16144 89
imp 777 16145
imp 770 16146
imp 16138 16147
all 16148
all 16149
all 16150
all 16151
all 16152
spec 786 720 3142
spec 16153 549 16154
spec 16127 127 16155
spec 16101 17 16156
spec 16069 542 16157
spec 16045 5 16158
spec 16022 1 16159
mp 16000 16160 3142
mp 808 16161 3142
mp 355 16162 3142
mp 762 15996 16163
intro 16164
imp 1325 6546
imp 136 16166
spec 225 5 3142
spec 16167 542 16168
spec 11126 542 11127
mp 15914 16170 3142
mp 4075 16169 16171
mp 15988 16172 3142
mp 808 16165 16173
mp 1991 3142 16174
intro 16175
* 3462 127
s 16177
= 3525 16178
imp 16179 89
all 16180
imp 16181 89
* 1 16178
+ 16183 394
= 142 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16182 16189
imp 16190 89
= 7 16178
imp 16192 89
all 16193
imp 16194 89
+ 16183 5
= 142 16196
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 16195 16201
imp 16202 89
* 2946 142
s 16204
= 184 16205
imp 16206 89
all 16207
imp 16208 89
* 1 16205
+ 16210 17
= 394 16211
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 16209 16216
imp 16217 89
= 7 16205
imp 16219 89
all 16220
imp 16221 89
+ 16210 5
= 394 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 16222 16228
imp 16229 89
imp 16230 119
imp 16218 16231
* 3983 394
s 16233
= 184 16234
imp 16235 89
all 16236
imp 16237 89
* 1 16234
+ 16239 17
= 542 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 16238 16245
imp 16246 89
= 7 16234
imp 16248 89
all 16249
imp 16250 89
+ 16239 5
= 542 16252
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 16251 16257
imp 16258 89
imp 16259 119
imp 16247 16260
all 16261
imp 1893 119
imp 4697 16263
all 16264
all 16265
= 720 492
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 490 16271
imp 16272 89
= 720 647
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 646 16278
imp 16279 89
imp 16280 119
imp 16273 16281
all 16282
all 16283
all 16284
spec 660 127 3142
spec 16285 17 16286
spec 16266 542 16287
spec 16262 1 16288
spec 16232 142 16289
subst 2094 5 542 3142 3142
mp 16203 16290 16291
mp 16191 16292 3142
subst 1775 1 142 16293 3797
subst 3438 142 1 16294 3142
mp 1991 3142 16295
intro 16296
mp 15988 16176 16297
intro 16298
dne 16299
intro 16300
intro 16301
gen 16302
gen 16303
mp 15917 15987 16304
= 17 549
imp 16306 89
= 5 549
imp 16308 89
* 591 809
s 16310
= 7 16311
imp 16312 89
all 16313
imp 16314 89
* 1 16311
+ 16316 5
= 2926 16317
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16315 16322
imp 16323 89
* 313 809
s 16325
= 7 16326
imp 16327 89
all 16328
imp 16329 89
* 1 16326
+ 16331 5
= 2926 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16330 16337
imp 16338 89
imp 16339 3096
imp 16324 16340
imp 4701 16341
imp 4538 16342
* 593 2926
s 16344
= 7 16345
imp 16346 89
all 16347
imp 16348 89
* 1 16345
+ 16350 5
= 900 16351
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 16349 16356
imp 16357 89
= 142 5
imp 16015 16359
imp 16358 16360
imp 2925 16361
imp 4845 16362
all 16363
= 695 2926
imp 16365 89
all 16366
imp 16367 89
* 313 900
s 16369
= 7 16370
imp 16371 89
all 16372
imp 16373 89
* 1 16370
+ 16375 5
= 3006 16376
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
imp 16374 16381
imp 16382 89
imp 16037 37
imp 16383 16384
imp 3979 16385
imp 16368 16386
all 16387
all 16388
spec 16389 17 3142
spec 16364 5 16390
spec 16343 1 16391
mp 4330 16392 3142
mp 1617 16393 3142
* 591 394
s 16395
= 7 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 5
= 542 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
imp 16409 16324
imp 4538 16410
imp 16041 16411
imp 4035 16061
all 16413
all 16414
imp 2925 16065
imp 16415 16416
all 16417
imp 16084 1871
imp 541 16419
all 16420
all 16421
imp 729 16037
imp 770 16423
imp 16422 16424
all 16425
all 16426
= 2926 551
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 548 16432
imp 16433 89
imp 16116 16434
imp 541 16435
all 16436
all 16437
= 753 673
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 671 16443
imp 16444 89
imp 16445 16060
imp 770 16446
imp 16438 16447
all 16448
all 16449
all 16450
* 183 4575
s 16452
= 7 16453
imp 16454 89
all 16455
imp 16456 89
* 1 16453
+ 16458 5
= 4742 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16457 16464
imp 16465 89
imp 16466 558
imp 541 16467
all 16468
all 16469
imp 777 16084
imp 770 16471
imp 16470 16472
all 16473
all 16474
all 16475
all 16476
= 4861 755
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 752 16482
imp 16483 89
imp 16484 558
imp 541 16485
all 16486
all 16487
= 4575 551
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 548 16493
imp 16494 89
imp 777 16495
imp 770 16496
imp 16488 16497
all 16498
all 16499
all 16500
all 16501
all 16502
spec 786 753 3142
spec 16503 720 16504
spec 16477 142 16505
spec 16451 127 16506
spec 16427 549 16507
spec 16418 17 16508
spec 16412 1 16509
mp 16019 16510 3142
mp 4330 16511 3142
mp 654 16512 3142
mp 1741 16394 16513
imp 2061 16339
imp 4701 16515
imp 16041 16516
spec 16418 5 16508
spec 16517 1 16518
mp 16019 16519 3142
mp 1617 16520 3142
mp 777 16521 3142
mp 1871 16514 16522
intro 16523
= 25 720
imp 16525 89
all 16526
imp 16527 89
spec 16167 549 16168
spec 11126 549 11127
mp 15905 16530 3142
mp 16528 16529 16531
mp 16309 16532 3142
mp 1617 16524 16533
mp 37 3142 16534
intro 16535
* 6 809
s 16537
= 5232 16538
imp 16539 89
all 16540
imp 16541 89
* 1 16538
+ 16543 549
= 2926 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
imp 16551 89
imp 1943 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
= 5074 1728
imp 16558 89
all 16559
imp 16560 89
+ 1733 542
= 809 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16561 16567
imp 16568 89
imp 16569 89
imp 4330 16570
imp 16571 89
spec 16555 17 3142
mp 4330 3142 3142
= 5074 16205
imp 16575 89
all 16576
imp 16577 89
+ 16210 542
= 394 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16578 16584
imp 16585 89
* 4039 542
s 16587
= 184 16588
imp 16589 89
all 16590
imp 16591 89
* 1 16588
+ 16593 17
= 549 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16592 16599
imp 16600 89
= 7 16588
imp 16602 89
all 16603
imp 16604 89
+ 16593 5
= 549 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16605 16611
imp 16612 89
imp 16613 119
imp 16601 16614
all 16615
= 184 1694
imp 16617 89
all 16618
imp 16619 89
+ 1699 17
= 720 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16620 16626
imp 16627 89
imp 1707 119
imp 16628 16629
all 16630
all 16631
= 753 492
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 490 16637
imp 16638 89
= 753 647
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 646 16644
imp 16645 89
imp 16646 119
imp 16639 16647
all 16648
all 16649
all 16650
spec 660 142 3142
spec 16651 127 16652
spec 16632 549 16653
spec 16616 1 16654
spec 16261 394 16655
subst 2016 5 549 3142 3142
mp 16230 16656 16657
mp 16586 16658 3142
subst 16324 1 394 16659 16513
mp 16569 16574 16660
intro 16661
mp 16572 16573 16662
intro 16663
mp 16557 3142 16664
intro 16665
dne 16666
mp 37 3142 16667
intro 16668
mp 16309 16536 16669
intro 16670
dne 16671
intro 16672
= 128 720
imp 16674 89
all 16675
imp 16676 89
spec 7257 549 7258
= 592 6
imp 16679 89
all 16680
imp 16681 89
imp 16682 665
spec 282 17 3142
spec 16683 549 16684
mp 15901 16685 3142
mp 16677 16678 16686
mp 16307 16687 3142
mp 4330 16673 16688
mp 37 3142 16689
intro 16690
= 5074 1858
imp 16692 89
all 16693
imp 16694 89
+ 1863 542
= 809 16696
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 16695 16701
imp 16702 89
imp 16703 89
imp 1617 16704
imp 16705 89
spec 16555 5 3142
subst 2016 17 549 3142 3142
mp 16230 16656 16708
mp 16586 16709 3142
subst 16339 1 394 16710 16522
mp 16703 4483 16711
intro 16712
mp 16706 16707 16713
intro 16714
mp 16557 3142 16715
intro 16716
dne 16717
intro 16718
mp 1617 16719 16533
mp 37 3142 16720
intro 16721
subst 1125 5 549 3142 6513
subst 7254 549 5 16723 3142
mp 37 3142 16724
intro 16725
mp 16309 16722 16726
intro 16727
dne 16728
mp 37 3142 16729
intro 16730
mp 16307 16691 16731
intro 16732
dne 16733
intro 16734
intro 16735
intro 16736
intro 16737
gen 16738
gen 16739
gen 16740
mp 15910 16305 16741
intro 16742
mp 15821 3142 3142
intro 16744
intro 16745
mp 15823 3142 16746
intro 16747
dne 16748
mp 15821 16743 16749
intro 16750
mp 847 3142 3142
intro 16752
intro 16753
mp 15823 3142 16754
intro 16755
dne 16756
mp 847 16751 16757
intro 16758
mp 15824 16759 3142
mp 12514 3142 16760
intro 16761
gen 16762
mp 15826 3142 16763
intro 16764
dne 16765
mp 2492 3142 16766
intro 16767
gen 16768
mp 15829 15897 16769
intro 16770
dne 16771
intro 16772
intro 16773
intro 16774
intro 16775
gen 16776
gen 16777
gen 16778
gen 16779
gen 16780
mp 2036 15817 16781
intro 16782
imp 541 1968
all 16784
all 16785
imp 1954 8656
imp 16786 16787
all 16788
all 16789
all 16790
imp 2000 16791
all 16792
imp 355 10964
imp 541 16794
all 16795
all 16796
= 128 0
imp 16798 89
all 16799
imp 16800 89
imp 1954 16801
imp 16797 16802
all 16803
all 16804
all 16805
ind 2000
= 7 12118
imp 16808 89
all 16809
imp 16810 89
* 1 12118
+ 16812 5
= 127 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16820 89
all 16821
imp 15924 89
all 16823
imp 16824 89
all 16825
spec 365 5 3142
spec 16826 1 16827
spec 363 0 16828
= 143 0
imp 16830 89
all 16831
imp 16832 89
= 7 12178
imp 16834 89
all 16835
imp 16836 89
* 1 12178
+ 16838 5
= 142 16839
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 16837 16844
imp 16845 89
imp 16846 10964
imp 3767 16847
imp 777 10964
imp 713 16849
all 16850
spec 16851 0 3142
spec 16848 1 16852
= 0 127
imp 16854 89
= 2 142
imp 16856 89
all 16857
imp 16858 89
spec 6488 127 6489
spec 112 127 3142
mp 16859 16860 16861
subst 206 0 127 3142 6525
mp 2796 3142 16863
intro 16864
mp 16855 16862 16865
mp 389 16853 16866
mp 16820 16867 3142
mp 10964 10972 16868
mp 112 16869 10974
mp 195 10968 16870
intro 16871
dne 16872
mp 16833 3142 16873
intro 16874
gen 16875
mp 16822 16829 16876
intro 16877
dne 16878
mp 16801 3142 16879
intro 16880
spec 112 0 3142
subst 1155 0 17 4277 16882
mp 16801 3142 16883
intro 16884
mp 2842 16881 16885
intro 16886
dne 16887
intro 16888
intro 16889
gen 16890
gen 16891
gen 16892
mp 16806 16807 16893
mp 2842 4267 3142
= 143 593
imp 16896 89
all 16897
imp 16898 89
= 8 1042
imp 16900 89
all 16901
imp 16902 89
refl 127
law 16904
subst 1894 127 208 3142 16905
= 184 591
imp 16907 89
all 16908
imp 16909 89
imp 16910 2076
imp 1980 16911
all 16912
all 16913
all 16914
= 7 3462
imp 16916 89
all 16917
imp 16918 89
imp 777 16919
imp 616 16920
all 16921
all 16922
= 7 809
imp 16924 89
all 16925
imp 16926 89
imp 355 16927
imp 541 16928
all 16929
all 16930
imp 1954 16677
imp 16931 16932
all 16933
all 16934
all 16935
= 7 2926
imp 16937 89
all 16938
imp 16939 89
imp 355 16940
imp 541 16941
all 16942
all 16943
= 128 753
imp 16945 89
all 16946
imp 16947 89
imp 1954 16948
imp 16944 16949
all 16950
all 16951
all 16952
= 542 348
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 337 16958
imp 16959 89
= 7 2946
imp 16961 89
all 16962
imp 16963 89
imp 16960 16964
imp 16910 16965
all 16966
all 16967
= 695 593
imp 16969 89
all 16970
imp 16971 89
= 549 647
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 646 16977
imp 16978 89
imp 4366 37
imp 16979 16980
imp 1844 16981
imp 16972 16982
all 16983
all 16984
all 16985
imp 16986 1046
imp 16968 16987
imp 16953 16988
= 7 900
imp 16990 89
all 16991
imp 16992 89
imp 355 16993
imp 541 16994
all 16995
all 16996
= 128 809
imp 16998 89
all 16999
imp 17000 89
imp 1954 17001
imp 16997 17002
all 17003
all 17004
all 17005
= 7 3983
imp 17007 89
all 17008
imp 17009 89
imp 355 17010
imp 1844 17011
all 17012
all 17013
imp 1976 6538
imp 17014 17015
imp 17006 17016
all 17017
= 7 3006
imp 17019 89
all 17020
imp 17021 89
imp 355 17022
imp 541 17023
all 17024
all 17025
= 128 2926
imp 17027 89
all 17028
imp 17029 89
imp 1954 17030
imp 17026 17031
all 17032
all 17033
all 17034
= 7 4039
imp 17036 89
all 17037
imp 17038 89
imp 355 17039
imp 1844 17040
all 17041
all 17042
imp 1976 15901
imp 17043 17044
imp 17035 17045
all 17046
all 17047
spec 1986 142 3142
spec 17048 1 17049
spec 17018 17 17050
spec 16989 5 17051
mp 16936 17052 3142
imp 2074 16964
imp 770 17054
all 17055
all 17056
subst 17057 127 208 3142 3142
mp 16923 17053 17058
subst 4350 127 208 3142 3142
mp 16915 17059 17060
subst 16903 208 127 16906 17061
mp 16899 3142 17062
intro 17063
gen 17064
mp 4266 16895 17065
intro 17066
dne 17067
mp 8656 3142 17068
intro 17069
= 8 593
imp 17071 89
all 17072
imp 17073 89
spec 112 313 3142
subst 17074 0 17 4277 17075
mp 8656 3142 17076
intro 17077
mp 2842 17070 17078
intro 17079
dne 17080
intro 17081
intro 17082
gen 17083
gen 17084
gen 17085
intro 17086
gen 17087
mp 16793 16894 17088
mp 2001 16783 17089
intro 17090
s 11999
= 7 17092
imp 17093 89
all 17094
imp 17095 89
* 1 17092
+ 17097 5
= 127 17098
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 17096 17103
imp 17104 89
imp 17105 89
all 17106
spec 363 17 16828
= 1 753
= 5 394
imp 17109 17110
imp 17109 89
imp 17112 119
imp 17113 89
imp 17111 17114
imp 17115 89
imp 17116 89
imp 1707 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 355 17122
imp 1617 17123
all 17124
all 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
= 1 809
imp 17132 1743
imp 17132 89
imp 17134 119
imp 17135 89
imp 17133 17136
imp 17137 89
imp 17138 89
imp 15670 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 355 17144
imp 541 17145
all 17146
all 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
= 1 2926
imp 17155 1743
imp 17155 89
imp 17157 119
imp 17158 89
imp 17156 17159
imp 17160 89
imp 17161 89
imp 1741 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 355 17167
imp 541 17168
all 17169
all 17170
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
all 17177
imp 16339 1750
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 355 17183
imp 541 17184
all 17185
all 17186
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
all 17193
all 17194
= 900 1734
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 1732 17200
imp 17201 89
imp 17202 1750
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 355 17207
imp 541 17208
all 17209
all 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
all 17217
all 17218
all 17219
spec 1790 17 3142
spec 17220 5 17221
spec 17195 142 17222
spec 17178 1 17223
spec 17154 127 17224
= 3525 1042
imp 17226 89
all 17227
imp 17228 89
= 5074 3462
imp 17230 89
all 17231
imp 17232 89
imp 1617 1944
all 17234
all 17235
imp 3458 1949
imp 4701 17237
all 17238
all 17239
all 17240
imp 17241 89
imp 17236 17242
imp 17243 89
= 5232 6
imp 17245 89
all 17246
imp 17247 89
imp 6823 17248
spec 190 394 3142
spec 17249 542 17250
imp 15924 16927
imp 3458 17252
all 17253
all 17254
imp 2925 15952
imp 4667 17256
all 17257
all 17258
all 17259
imp 17260 7372
imp 17255 17261
imp 2925 16941
all 17263
all 17264
imp 3979 1949
imp 16368 17266
all 17267
all 17268
all 17269
= 7385 753
imp 17271 89
all 17272
imp 17273 89
imp 17270 17274
imp 17265 17275
all 17276
spec 17005 394 3142
spec 17277 5 17278
spec 17262 1 17279
mp 17236 17280 3142
mp 17241 17281 3142
mp 7368 17251 17282
intro 17283
mp 17241 3142 3142
intro 17285
intro 17286
mp 17243 3142 17287
intro 17288
dne 17289
mp 17241 17284 17290
intro 17291
mp 17236 3142 3142
intro 17293
intro 17294
mp 17243 3142 17295
intro 17296
dne 17297
mp 17236 17292 17298
intro 17299
* 1042 142
s 17301
= 695 17302
imp 17303 89
all 17304
imp 17305 89
* 1 17302
+ 17307 127
= 394 17308
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 17306 17313
imp 17314 89
imp 15936 1920
imp 15932 17316
all 17317
all 17318
all 17319
imp 558 17010
imp 15905 17321
all 17322
all 17323
imp 729 17039
imp 15936 17325
all 17326
all 17327
imp 15971 15672
imp 15967 17329
all 17330
all 17331
all 17332
* 3462 394
s 17334
= 7 17335
imp 17336 89
all 17337
imp 17338 89
* 1 17335
+ 17340 5
= 542 17341
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
imp 17339 17346
imp 17347 89
imp 17132 1802
imp 17349 17136
imp 17350 89
imp 17351 89
imp 15670 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 777 17357
imp 3458 17358
all 17359
all 17360
imp 777 16927
imp 3458 17362
all 17363
all 17364
imp 2925 2076
imp 4667 17366
all 17367
all 17368
all 17369
imp 17370 89
imp 17365 17371
imp 17372 89
imp 17361 17373
imp 17348 17374
imp 17333 17375
imp 17328 17376
imp 15971 1849
all 17378
all 17379
= 695 6336
imp 17381 89
all 17382
imp 17383 89
= 184 6336
imp 17385 89
all 17386
imp 17387 89
imp 17388 1873
imp 17384 17389
all 17390
all 17391
all 17392
* 2946 542
s 17394
= 7 17395
imp 17396 89
all 17397
imp 17398 89
* 1 17395
+ 17400 5
= 549 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17399 17406
imp 17407 89
imp 2074 1906
imp 2925 17409
all 17410
all 17411
imp 2925 15640
all 17413
all 17414
imp 3979 4345
imp 16368 17416
all 17417
all 17418
all 17419
imp 17420 89
imp 17415 17421
imp 17422 89
imp 17412 17423
imp 17408 17424
imp 17393 17425
imp 17380 17426
all 17427
imp 1871 1848
imp 1844 17429
all 17430
all 17431
imp 15857 37
imp 16339 17433
imp 1046 17434
imp 1856 17435
all 17436
all 17437
all 17438
imp 16339 1901
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 558 17444
imp 541 17445
all 17446
all 17447
imp 17448 1928
imp 1707 17449
imp 17439 17450
imp 17432 17451
all 17452
all 17453
imp 15857 1848
imp 1844 17455
all 17456
all 17457
* 313 2926
s 17459
= 7 17460
imp 17461 89
all 17462
imp 17463 89
* 1 17460
+ 17465 5
= 900 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17464 17471
imp 17472 89
imp 16015 37
imp 17473 17474
imp 1046 17475
imp 1856 17476
all 17477
all 17478
all 17479
= 720 551
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 548 17485
imp 17486 89
imp 17473 1901
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17487 17492
imp 541 17493
all 17494
all 17495
imp 17487 1276
imp 541 17497
all 17498
all 17499
= 753 1700
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 1698 17505
imp 17506 89
= 753 722
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 719 17512
imp 17513 89
imp 17514 37
imp 17507 17515
imp 713 17516
imp 1918 17517
all 17518
all 17519
all 17520
imp 17521 89
imp 17500 17522
imp 17523 89
imp 17496 17524
imp 15670 17525
imp 17480 17526
imp 17458 17527
all 17528
all 17529
all 17530
imp 16015 1848
imp 1844 17532
all 17533
all 17534
imp 1046 16385
imp 1856 17536
all 17537
all 17538
all 17539
imp 16383 1901
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 558 17545
imp 541 17546
all 17547
all 17548
imp 17549 1928
imp 1741 17550
imp 17540 17551
imp 17535 17552
all 17553
all 17554
all 17555
all 17556
= 3006 755
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 752 17562
imp 17563 89
imp 17564 1848
imp 1844 17565
all 17566
all 17567
= 3266 1734
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 1732 17573
imp 17574 89
= 3266 1864
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 1862 17580
imp 17581 89
imp 17582 37
imp 17575 17583
imp 1046 17584
imp 1856 17585
all 17586
all 17587
all 17588
= 2926 1886
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 1884 17594
imp 17595 89
imp 17575 1901
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 558 17601
imp 541 17602
all 17603
all 17604
imp 17605 1928
imp 17596 17606
imp 17589 17607
imp 17568 17608
all 17609
all 17610
all 17611
all 17612
all 17613
spec 1938 142 3142
spec 17614 127 17615
spec 17557 5 17616
spec 17531 1 17617
spec 17454 394 17618
spec 17428 542 17619
spec 17377 17 17620
mp 17324 17621 3142
mp 17320 17622 3142
mp 17315 17623 3142
mp 17126 17624 3142
mp 17244 17300 17625
mp 17233 3142 17626
intro 17627
gen 17628
mp 17128 3142 17629
intro 17630
dne 17631
mp 17229 3142 17632
intro 17633
gen 17634
mp 17131 17225 17635
intro 17636
dne 17637
mp 597 3142 17638
intro 17639
gen 17640
mp 17107 17108 17641
intro 17642
dne 17643
intro 17644
intro 17645
intro 17646
gen 17647
gen 17648
gen 17649
gen 17650
mp 1987 17091 17651
intro 17652
imp 16324 1716
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 1707 17658
imp 1918 17659
imp 6153 17110
imp 6153 89
imp 17662 119
imp 17663 89
imp 17661 17664
imp 17665 89
imp 17666 89
imp 17473 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 762 17672
imp 808 17673
all 17674
spec 17675 5 3142
spec 17660 1 17676
mp 541 17677 3142
mp 558 17678 3142
imp 1105 89
= 4171 542
imp 17681 89
all 17682
imp 17683 89
imp 17110 1894
imp 17110 89
imp 17686 1775
imp 17687 89
imp 17685 17688
imp 17689 89
imp 17690 1991
imp 1827 17691
imp 6562 17692
imp 17684 17693
imp 1743 1708
imp 15988 1775
imp 17696 89
imp 17695 17697
imp 17698 89
imp 17699 3438
imp 17686 17700
imp 4075 17701
imp 7368 17702
all 17703
imp 16308 1125
imp 16309 1775
imp 17706 89
imp 17705 17707
imp 17708 89
imp 17709 3905
imp 1801 17710
imp 16528 17711
imp 16677 17712
all 17713
all 17714
spec 1815 142 3142
spec 17715 127 17716
spec 17704 1 17717
spec 17694 5 17718
= 3525 6
imp 17720 89
all 17721
imp 17722 89
imp 17723 4179
spec 282 127 3142
spec 17724 142 17725
* 1042 753
s 17727
= 592 17728
imp 17729 89
all 17730
imp 17731 89
* 1 17728
+ 17733 142
= 809 17734
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 17732 17739
imp 17740 89
= 5074 1042
imp 17742 89
all 17743
imp 17744 89
= 5232 3462
imp 17746 89
all 17747
imp 17748 89
* 3462 809
s 17750
= 7 17751
imp 17752 89
all 17753
imp 17754 89
* 1 17751
+ 17756 5
= 2926 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17755 17762
imp 17763 89
imp 17764 1967
imp 17749 17765
imp 16015 16919
imp 15905 17767
all 17768
spec 17769 394 3142
spec 17766 127 17770
spec 107 593 3142
mp 17745 17771 17772
mp 17741 17773 3142
mp 597 17726 17774
mp 11740 17719 17775
= 7 593
imp 17777 89
all 17778
imp 17779 89
spec 281 142 8651
= 592 3462
imp 17782 89
all 17783
imp 17784 89
imp 16324 1967
imp 17785 17786
spec 17769 17 3142
spec 17787 1 17788
= 592 549
imp 17790 89
all 17791
imp 17792 89
imp 6823 4168
imp 17793 17794
spec 11517 394 11518
spec 17795 593 17796
mp 1918 17797 3142
mp 6808 17798 7400
mp 1856 17789 17799
mp 1741 17800 3142
mp 17780 17781 17801
mp 7268 17776 17802
= 17 394
imp 4168 7255
spec 204 17 3142
spec 17805 394 17806
mp 1918 17807 3142
= 592 1728
imp 17809 89
all 17810
imp 17811 89
+ 1733 142
= 809 17813
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
imp 17812 17818
imp 17819 89
= 127 542
imp 17764 17821
imp 16324 17822
imp 17749 17823
imp 17785 17824
= 3525 2946
imp 17826 89
all 17827
imp 17828 89
imp 15905 16361
imp 17829 17830
all 17831
imp 15936 16385
imp 15932 17833
all 17834
all 17835
spec 17836 17 3142
spec 17832 394 17837
spec 17825 127 17838
mp 1856 17839 17799
mp 17745 17840 17772
subst 16324 1 127 3142 3142
mp 17820 17841 17842
mp 17741 17843 3142
mp 17804 17808 17844
intro 17845
mp 17680 17803 17846
mp 1900 17847 3142
intro 17848
mp 1900 3142 3142
intro 17850
intro 17851
mp 1902 3142 17852
intro 17853
dne 17854
mp 1900 17849 17855
intro 17856
mp 1741 3142 3142
intro 17858
intro 17859
mp 1902 3142 17860
intro 17861
dne 17862
mp 1741 17857 17863
intro 17864
mp 1903 17865 3142
mp 541 3142 17866
intro 17867
gen 17868
mp 1905 17679 17869
intro 17870
dne 17871
intro 17872
intro 17873
gen 17874
gen 17875
mp 1914 3142 17876
* 591 720
s 17878
= 7 17879
imp 17880 89
all 17881
imp 17882 89
* 1 17879
+ 17884 5
= 753 17885
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
imp 17883 17890
imp 17891 89
imp 16358 17667
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17892 17897
imp 17793 17898
imp 16383 1750
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 1871 17904
imp 1617 17905
all 17906
spec 17907 17 3142
spec 17899 1 17908
mp 1918 17909 3142
mp 1707 17910 3142
* 591 2926
s 17912
= 7 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 5
= 900 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
imp 6153 17804
imp 17662 1324
imp 17928 89
imp 17927 17929
imp 17930 89
imp 17931 89
imp 17926 17932
imp 17933 89
imp 17934 89
all 17935
= 184 15657
imp 17937 89
all 17938
imp 17939 89
+ 15662 17
= 753 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17940 17946
imp 17947 89
= 592 720
imp 17949 89
all 17950
imp 17951 89
* 591 753
s 17953
= 7 17954
imp 17955 89
all 17956
imp 17957 89
* 1 17954
+ 17959 5
= 809 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17958 17965
imp 17966 89
* 593 900
s 17968
= 7 17969
imp 17970 89
all 17971
imp 17972 89
* 1 17969
+ 17974 5
= 3006 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 17973 17980
imp 17981 89
imp 17982 1750
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17967 17987
imp 17952 17988
* 313 3006
s 17990
= 7 17991
imp 17992 89
all 17993
imp 17994 89
* 1 17991
+ 17996 5
= 3266 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17995 18002
imp 18003 89
= 1 720
imp 18005 16308
imp 18005 89
imp 18007 119
imp 18008 89
imp 18006 18009
imp 18010 89
imp 18011 89
imp 18004 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 15857 18017
imp 3458 18018
all 18019
spec 18020 17 3142
spec 17989 5 18021
mp 6079 18022 3142
mp 17948 18023 3142
= 592 2946
imp 18025 89
all 18026
imp 18027 89
= 5074 3983
imp 18029 89
all 18030
imp 18031 89
= 3525 3983
imp 18033 89
all 18034
imp 18035 89
* 1042 900
s 18037
= 7 18038
imp 18039 89
all 18040
imp 18041 89
* 1 18038
+ 18043 5
= 3006 18044
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 18042 18049
imp 18050 89
imp 17982 5119
imp 18051 18052
imp 18036 18053
imp 18032 18054
= 5232 4039
imp 18056 89
all 18057
imp 18058 89
* 3462 3006
s 18060
= 7 18061
imp 18062 89
all 18063
imp 18064 89
* 1 18061
+ 18066 5
= 3266 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 18065 18072
imp 18073 89
= 542 5
imp 16060 18075
imp 18074 18076
imp 15971 18077
imp 18059 18078
all 18079
* 313 3266
s 18081
= 7 18082
imp 18083 89
all 18084
imp 18085 89
* 1 18082
+ 18087 5
= 4426 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18086 18093
imp 18094 89
imp 16084 37
imp 18095 18096
imp 17388 18097
imp 17384 18098
all 18099
all 18100
spec 18101 142 3142
spec 18080 127 18102
spec 18055 1 18103
= 7385 2946
imp 18105 89
all 18106
imp 18107 89
= 3525 720
imp 18109 89
all 18110
imp 18111 89
= 5074 753
imp 18113 89
all 18114
imp 18115 89
+ 753 1
= 18117 5
imp 18118 89
all 18119
imp 18120 89
imp 18121 6501
imp 18116 18122
= 5232 17
imp 18124 89
all 18125
imp 18126 89
imp 123 6542
imp 18127 18128
all 18129
spec 140 591 3142
spec 18130 549 18131
spec 18123 3462 18132
mp 18112 18133 3142
spec 117 549 3142
mp 18108 18134 18135
mp 17829 18104 18136
= 3525 753
imp 18138 89
all 18139
imp 18140 89
imp 18121 7263
imp 18141 18142
spec 11435 549 11437
spec 18143 3462 18144
mp 17952 18145 3142
mp 18108 18146 18135
mp 18028 18137 18147
imp 1743 17804
imp 15988 37
imp 18150 89
imp 18149 18151
imp 18152 89
= 17 542
imp 18154 89
imp 16306 6153
imp 16307 1125
imp 18157 89
imp 18156 18158
imp 18159 89
imp 16308 6153
imp 18161 17707
imp 18162 89
imp 18163 37
imp 18160 18164
imp 15988 18165
imp 18155 18166
= 127 549
imp 18168 89
= 127 720
imp 18170 1742
imp 18170 89
imp 18172 1105
imp 18173 89
imp 18171 18174
imp 18175 89
= 5 720
imp 18177 1742
imp 18177 89
imp 18179 1775
imp 18180 89
imp 18178 18181
imp 18182 89
imp 18183 1323
imp 18176 18184
imp 16309 18185
imp 18169 18186
all 18187
= 17 720
imp 18189 89
= 17 753
imp 18191 18005
imp 18191 89
imp 18193 1125
imp 18194 89
imp 18192 18195
imp 18196 89
= 5 753
imp 18198 18005
imp 18198 89
imp 18200 1775
imp 18201 89
imp 18199 18202
imp 18203 89
imp 18204 37
imp 18197 18205
imp 18179 18206
imp 18190 18207
all 18208
all 18209
= 17 809
imp 18211 1105
imp 18211 89
imp 18213 1125
imp 18214 89
imp 18212 18215
imp 18216 89
= 5 809
imp 18218 1105
imp 18218 89
imp 18220 1775
imp 18221 89
imp 18219 18222
imp 18223 89
imp 18224 37
imp 18217 18225
imp 1804 18226
imp 1818 18227
all 18228
all 18229
all 18230
spec 1839 542 3142
spec 18231 394 18232
spec 18210 5 18233
spec 18188 1 18234
spec 18167 17 18235
= 142 549
spec 6504 549 6505
mp 18112 18238 3142
* 2946 2926
s 18240
= 5074 18241
imp 18242 89
all 18243
imp 18244 89
* 1 18241
+ 18246 542
= 900 18247
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
imp 18245 18252
imp 18253 89
= 5074 16345
imp 18255 89
all 18256
imp 18257 89
+ 16350 542
= 900 18259
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 18258 18264
imp 18265 89
= 5405 2946
imp 18267 89
all 18268
imp 18269 89
+ 3983 1
= 18271 3983
imp 18272 89
all 18273
imp 18274 89
* 3983 900
s 18276
= 7 18277
imp 18278 89
all 18279
imp 18280 89
* 1 18277
+ 18282 5
= 3006 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18281 18288
imp 18289 89
= 394 720
imp 18290 18291
imp 18051 18292
imp 18275 18293
imp 18032 18294
spec 18080 549 18102
spec 18295 394 18296
mp 17829 18297 18136
spec 107 3462 3142
mp 18270 18298 18299
subst 18051 5 394 3142 3142
mp 18266 18300 18301
mp 18254 18302 3142
mp 18237 18239 18303
intro 18304
mp 17686 18236 18305
= 142 1
imp 18307 89
imp 7263 18308
spec 204 127 3142
spec 18309 549 18310
mp 17952 18311 3142
= 5074 17913
imp 18313 89
all 18314
imp 18315 89
+ 17918 542
= 900 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18316 18322
imp 18323 89
= 142 720
imp 18290 18325
imp 17982 18326
imp 18275 18327
imp 18036 18328
= 5074 4039
imp 18330 89
all 18331
imp 18332 89
* 1042 3006
s 18334
= 7 18335
imp 18336 89
all 18337
imp 18338 89
* 1 18335
+ 18340 5
= 3266 18341
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
imp 18339 18346
imp 18347 89
= 394 5
imp 16060 18349
imp 18348 18350
imp 15971 18351
imp 18333 18352
all 18353
spec 18101 127 3142
spec 18354 549 18355
spec 18329 394 18356
mp 18028 18357 18147
mp 18270 18358 18299
subst 17982 1 394 3142 3142
mp 18324 18359 18360
mp 18254 18361 3142
mp 18168 18312 18362
intro 18363
mp 1711 18306 18364
mp 18153 18365 3142
mp 17931 18366 3142
subst 18051 5 1 18367 3142
mp 16358 18148 18368
mp 17926 18369 3142
intro 18370
mp 17931 3142 3142
intro 18372
intro 18373
mp 17933 3142 18374
intro 18375
dne 18376
mp 17931 18371 18377
intro 18378
mp 17926 3142 3142
intro 18380
intro 18381
mp 17933 3142 18382
intro 18383
dne 18384
mp 17926 18379 18385
intro 18386
mp 17934 18387 3142
mp 1772 3142 18388
intro 18389
gen 18390
mp 17936 18024 18391
intro 18392
dne 18393
intro 18394
mp 1715 3142 3142
intro 18396
intro 18397
mp 17654 3142 18398
intro 18399
dne 18400
mp 1715 18395 18401
intro 18402
mp 16324 3142 3142
intro 18404
intro 18405
mp 17654 3142 18406
intro 18407
dne 18408
mp 16324 18403 18409
intro 18410
mp 17655 18411 3142
mp 3096 3142 18412
intro 18413
gen 18414
mp 17657 17911 18415
intro 18416
dne 18417
intro 18418
intro 18419
intro 18420
intro 18421
gen 18422
gen 18423
gen 18424
mp 1925 17877 18425
intro 18426
intro 18427
intro 18428
intro 18429
intro 18430
gen 18431
gen 18432
gen 18433
gen 18434
gen 18435
gen 18436
gen 18437
mp 1939 17653 18438
intro 18439
mp 1828 3142 3142
intro 18441
intro 18442
mp 1830 3142 18443
intro 18444
dne 18445
mp 1827 18446 3142
mp 1822 3142 3142
intro 18448
intro 18449
mp 1824 3142 18450
intro 18451
dne 18452
mp 1821 18453 3142
subst 1775 1 17 18454 3797
subst 7254 1 5 18447 18455
mp 37 3142 18456
intro 18457
mp 1826 3142 3142
intro 18459
intro 18460
mp 1830 3142 18461
intro 18462
dne 18463
mp 1709 18464 3142
subst 7254 1 127 18465 18455
mp 1817 3142 18466
intro 18467
dne 18468
mp 37 3142 18469
intro 18470
mp 1827 18458 18471
intro 18472
dne 18473
mp 37 3142 18474
intro 18475
mp 1820 3142 3142
intro 18477
intro 18478
mp 1824 3142 18479
intro 18480
dne 18481
mp 1819 18482 3142
subst 1775 1 5 18447 3797
subst 1324 1 127 18483 18484
mp 1802 3142 18485
intro 18486
dne 18487
mp 37 3142 18488
intro 18489
subst 1125 5 142 3142 6513
subst 7254 142 5 18491 3142
mp 37 3142 18492
intro 18493
mp 1827 18490 18494
intro 18495
dne 18496
mp 37 3142 18497
intro 18498
mp 1821 18476 18499
intro 18500
dne 18501
intro 18502
intro 18503
intro 18504
intro 18505
gen 18506
gen 18507
gen 18508
gen 18509
gen 18510
mp 1840 18440 18511
intro 18512
mp 1805 3142 3142
intro 18514
intro 18515
mp 1807 3142 18516
intro 18517
dne 18518
mp 1804 18519 3142
subst 1775 1 5 18520 3797
spec 16167 127 16168
mp 1799 18522 3142
mp 1804 18523 3142
subst 1317 5 1 18521 18524
mp 1276 3142 18525
intro 18526
mp 1803 3142 3142
intro 18528
intro 18529
mp 1807 3142 18530
intro 18531
dne 18532
mp 1802 18533 3142
subst 1775 1 17 18534 3797
mp 1795 7259 3142
subst 1324 127 17 7274 3142
mp 1800 3142 18537
intro 18538
mp 1818 18536 18539
subst 1317 17 1 18535 18540
mp 1276 3142 18541
intro 18542
mp 1804 18527 18543
intro 18544
dne 18545
intro 18546
intro 18547
intro 18548
intro 18549
gen 18550
gen 18551
gen 18552
gen 18553
mp 1816 18513 18554
intro 18555
imp 15670 17667
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 409 18564
all 18565
imp 16339 18012
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 355 18571
imp 541 18572
all 18573
all 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18566 18581
imp 1742 1709
imp 18583 1747
imp 18584 89
imp 18585 89
imp 1741 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 409 18594
all 18595
imp 17109 1743
imp 18597 17114
imp 18598 89
imp 18599 89
imp 17473 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 355 18605
imp 541 18606
all 18607
all 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18596 18615
all 18616
imp 16339 1716
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 409 18625
all 18626
imp 355 17904
imp 541 18628
all 18629
all 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18627 18637
all 18638
all 18639
= 900 1700
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 1698 18645
imp 18646 89
imp 18647 1716
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 409 18655
all 18656
imp 17575 1750
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 355 18662
imp 541 18663
all 18664
all 18665
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18657 18672
all 18673
all 18674
all 18675
spec 1770 142 3142
spec 18676 127 18677
spec 18640 17 18678
spec 18617 5 18679
spec 18582 1 18680
imp 558 89
all 18682
imp 729 89
all 18684
imp 18685 89
= 753 348
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 337 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
all 18696
spec 365 394 3142
spec 18697 142 18698
spec 18686 1 18699
imp 17892 17667
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 17690 89
all 18709
imp 18154 1708
imp 18155 1775
imp 18712 89
imp 18711 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18168 1125
imp 18169 1775
imp 18720 89
imp 18719 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
all 18726
spec 1785 1 3142
spec 1784 142 18728
spec 18727 127 18729
spec 18718 1 18730
* 593 753
s 18732
= 7 18733
imp 18734 89
all 18735
imp 18736 89
* 1 18733
+ 18738 5
= 809 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18737 18744
imp 18745 89
imp 18746 1750
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
spec 18752 1 3142
imp 16628 18709
imp 18756 89
spec 18703 5 3142
mp 16628 3142 3142
mp 17690 18759 3142
intro 18760
mp 18757 18758 18761
intro 18762
mp 18705 18755 18763
intro 18764
mp 18754 3142 18765
intro 18766
gen 18767
mp 18710 18731 18768
intro 18769
dne 18770
mp 18708 3142 18771
intro 18772
gen 18773
mp 18683 18700 18774
intro 18775
dne 18776
intro 18777
gen 18778
mp 1726 18681 18779
gen 18780
gen 18781
gen 18782
gen 18783
gen 18784
mp 1791 18556 18785
intro 18786
imp 3096 1775
= 1 1
imp 6275 18789
imp 18790 89
imp 18788 18791
imp 18792 89
spec 1780 1 3142
dne 7711
intro 18795
mp 18788 3142 18796
intro 3797
mp 18790 18797 18798
intro 18799
mp 18793 18794 18800
intro 18801
mp 1782 3142 18802
intro 18803
= 5 5
imp 3096 18805
imp 6275 119
imp 18807 89
imp 18806 18808
imp 18809 89
spec 1780 5 3142
intro 6513
mp 18806 3142 18812
mp 18807 18813 18796
intro 18814
mp 18810 18811 18815
intro 18816
mp 1782 3142 18817
intro 18818
mp 6275 18804 18819
intro 18820
dne 18821
gen 18822
gen 18823
gen 18824
gen 18825
mp 1786 18787 18826
intro 18827
imp 10950 1724
all 18829
imp 1844 1756
all 18831
all 18832
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18830 18839
imp 1766 18840
all 18841
imp 1893 1901
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 10964 18850
all 18851
imp 355 18561
imp 978 18853
all 18854
all 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18852 18862
ind 1766
= 0 348
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
imp 337 18869
imp 18870 89
imp 18871 1721
imp 978 18872
all 18873
all 18874
imp 18875 89
all 18876
imp 18877 89
spec 18860 0 3142
* 183 0
s 18880
= 7 18881
imp 18882 89
all 18883
imp 18884 89
* 1 18881
+ 18886 5
= 0 18887
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
imp 18885 18892
imp 18893 89
imp 18894 18847
imp 978 18895
all 18896
all 18897
spec 18876 0 3142
= 695 0
imp 18900 89
all 18901
imp 18902 89
imp 112 6546
imp 18903 18904
spec 6555 0 6556
spec 18905 5 18906
mp 978 18907 3142
mp 6486 18908 6491
mp 12046 12047 18909
intro 18910
dne 18911
intro 18912
intro 18913
gen 18914
gen 18915
mp 18898 18899 18916
intro 18917
mp 18878 18879 18918
intro 18919
intro 18920
mp 18863 18864 18921
imp 317 18564
spec 18923 1 3142
spec 11122 6 11123
mp 409 18925 3142
mp 12727 18926 12741
mp 10950 18924 18927
intro 18928
gen 18929
mp 1726 3142 18930
imp 1046 18572
all 18932
all 18933
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 17109 18177
imp 18941 17114
imp 18942 89
imp 18943 89
imp 17473 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 355 18949
imp 15914 18950
all 18951
all 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
* 593 720
s 18960
= 7 18961
imp 18962 89
all 18963
imp 18964 89
* 1 18961
+ 18966 5
= 753 18967
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 18965 18972
imp 18973 89
imp 18974 17667
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
= 695 313
imp 18982 89
all 18983
imp 18984 89
imp 1755 89
all 18986
imp 18987 89
imp 1848 18988
spec 18989 17 3142
spec 107 183 3142
mp 18985 18990 18991
imp 17132 18198
imp 18993 17136
imp 18994 89
imp 18995 89
imp 16383 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 355 19001
imp 15905 19002
all 19003
all 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 558 355
imp 1617 19012
all 19013
all 19014
imp 19015 89
imp 1635 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 3458 730
all 19024
all 19025
imp 19026 89
imp 3477 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 713 15818
all 19036
all 19037
imp 19038 89
imp 709 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
all 19047
= 809 722
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 719 19053
imp 19054 89
imp 19055 355
imp 713 19056
all 19057
all 19058
imp 19059 89
imp 709 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
all 19068
all 19069
spec 745 17 3142
spec 19070 5 19071
spec 19048 127 19072
spec 19035 1 19073
imp 17155 18218
imp 19075 17159
imp 19076 89
imp 19077 89
imp 18004 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 355 19083
imp 15936 19084
all 19085
all 19086
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
= 1 900
= 5 2926
imp 19094 19095
imp 19094 89
imp 19097 119
imp 19098 89
imp 19096 19099
imp 19100 89
imp 19101 89
imp 18095 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 355 19107
imp 15971 19108
all 19109
all 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 15924 19083
imp 15936 19118
all 19119
all 19120
imp 19121 89
all 19122
imp 19123 89
spec 19115 5 3142
spec 19122 1 3142
* 591 3006
s 19127
= 7 19128
imp 19129 89
all 19130
imp 19131 89
* 1 19128
+ 19133 5
= 3266 19134
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
imp 19132 19139
imp 19140 89
imp 19141 19078
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 1707 19146
imp 4701 19147
imp 762 19107
imp 2925 19149
all 19150
spec 19151 5 3142
spec 19148 1 19152
mp 1617 19153 3142
imp 762 2074
imp 2925 19155
all 19156
all 19157
imp 1871 558
imp 3979 19159
all 19160
all 19161
imp 654 1707
imp 4701 19163
imp 19162 19164
imp 15857 729
imp 4035 19166
all 19167
all 19168
imp 2074 762
imp 2925 19170
imp 19169 19171
all 19172
imp 16015 762
imp 541 19174
all 19175
all 19176
imp 558 1871
imp 770 19178
imp 19177 19179
all 19180
all 19181
imp 16037 15748
imp 541 19183
all 19184
all 19185
imp 16095 15857
imp 770 19187
imp 19186 19188
all 19189
all 19190
all 19191
imp 16060 558
imp 541 19193
all 19194
all 19195
imp 777 16015
imp 770 19197
imp 19196 19198
all 19199
all 19200
all 19201
all 19202
= 4426 755
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 752 19208
imp 19209 89
imp 19210 558
imp 541 19211
all 19212
all 19213
= 3006 551
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 548 19219
imp 19220 89
imp 777 19221
imp 770 19222
imp 19214 19223
all 19224
all 19225
all 19226
all 19227
all 19228
spec 786 542 3142
spec 19229 394 19230
spec 19203 127 19231
spec 19192 17 19232
spec 19182 549 19233
spec 19173 5 19234
spec 19165 1 19235
mp 19158 19236 3142
mp 1617 19237 3142
mp 355 19238 3142
mp 558 19154 19239
intro 19240
mp 1617 19241 16533
mp 19001 3142 19242
intro 19243
imp 17155 18211
imp 17157 1324
imp 19246 89
imp 19245 19247
imp 19248 89
imp 19249 89
imp 16060 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
* 4039 3006
s 19256
= 7 19257
imp 19258 89
all 19259
imp 19260 89
* 1 19257
+ 19262 5
= 3266 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19261 19268
imp 19269 89
imp 19270 19078
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
* 2946 127
s 19276
= 7 19277
imp 19278 89
all 19279
imp 19280 89
* 1 19277
+ 19282 5
= 142 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19281 19288
imp 19289 89
= 3525 19277
imp 19291 89
all 19292
imp 19293 89
+ 19282 394
= 142 19295
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
imp 19294 19300
imp 19301 89
* 3983 142
s 19303
= 5074 19304
imp 19305 89
all 19306
imp 19307 89
* 1 19304
+ 19309 542
= 394 19310
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
imp 19308 19315
imp 19316 89
= 7 19304
imp 19318 89
all 19319
imp 19320 89
+ 19309 5
= 394 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 19321 19327
imp 19328 89
imp 19329 6502
imp 19317 19330
* 4039 394
s 19332
= 184 19333
imp 19334 89
all 19335
imp 19336 89
* 1 19333
+ 19338 17
= 542 19339
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
imp 19337 19344
imp 19345 89
= 7 19333
imp 19347 89
all 19348
imp 19349 89
+ 19338 5
= 542 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 19350 19356
imp 19357 89
imp 19358 119
imp 19346 19359
all 19360
spec 16266 549 16287
spec 19361 142 19362
spec 19331 1 19363
mp 19302 19364 3142
subst 2094 5 549 3142 3142
mp 19290 19365 19366
subst 19275 142 1 19367 3142
subst 19255 549 5 16723 19368
mp 19001 3142 19369
intro 19370
mp 16309 19244 19371
intro 19372
dne 19373
intro 19374
intro 19375
gen 19376
gen 19377
mp 19005 19126 19378
intro 19379
mp 19124 19125 19380
intro 19381
intro 19382
mp 19015 3142 3142
intro 19384
intro 19385
mp 19017 3142 19386
intro 19387
dne 19388
mp 19015 19383 19389
intro 19390
mp 1635 3142 3142
intro 19392
intro 19393
mp 19017 3142 19394
intro 19395
dne 19396
mp 1635 19391 19397
intro 19398
mp 19018 19399 3142
mp 19117 3142 19400
intro 19401
gen 19402
mp 19020 3142 19403
intro 19404
dne 19405
mp 19093 3142 19406
intro 19407
gen 19408
mp 19023 19074 19409
intro 19410
dne 19411
mp 19011 3142 19412
intro 19413
gen 19414
mp 18981 18992 19415
intro 19416
dne 19417
mp 18959 3142 19418
intro 19419
gen 19420
mp 1761 3142 19421
intro 19422
dne 19423
mp 18940 3142 19424
intro 19425
gen 19426
mp 1764 18931 19427
intro 19428
dne 19429
intro 19430
intro 19431
gen 19432
mp 18842 18922 19433
gen 19434
gen 19435
gen 19436
gen 19437
mp 1771 18828 19438
intro 19439
imp 8200 1147
all 19441
imp 874 1262
all 19443
imp 3167 89
all 19445
imp 6281 89
spec 1088 394 3142
spec 19447 5 19448
imp 3179 7361
all 19450
imp 398 3838
all 19452
imp 1682 879
imp 298 19454
all 19455
imp 1684 19456
spec 1151 127 3142
spec 19457 549 19458
= 14864 2977
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
+ 7089 69
= 19467 1602
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
imp 19474 1684
spec 1612 1 3142
spec 1611 127 19476
spec 19475 549 19477
subst 4018 5 268 8249 3142
mp 19466 19478 19479
mp 19453 19459 19480
intro 19481
= 592 2948
imp 19483 89
all 19484
imp 19485 89
+ 2953 142
= 17 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19486 19492
imp 19493 89
imp 19494 89
imp 2945 19495
imp 19496 89
imp 19497 89
imp 804 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
= 7091 2948
imp 19507 89
all 19508
imp 19509 89
+ 2953 7089
= 17 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 19510 19516
imp 19517 89
imp 19518 89
imp 2945 19519
imp 19520 89
imp 19521 89
imp 804 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
= 7485 3985
imp 19531 89
all 19532
imp 19533 89
+ 3990 7483
= 17 19535
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 19534 19540
imp 19541 89
imp 19542 89
imp 3982 19543
imp 19544 89
imp 19545 89
imp 804 19546
imp 19547 89
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 4010 7510
imp 19554 19555
imp 4038 5429
imp 19557 89
imp 19558 89
imp 804 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 4066 119
imp 19567 19568
all 19569
imp 3285 1485
imp 19571 89
imp 19572 89
imp 804 19573
imp 19574 89
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 3296 119
imp 19581 19582
all 19583
all 19584
spec 1501 542 3142
spec 19585 394 19586
spec 19570 268 19587
spec 19556 5 19588
imp 541 916
all 19590
all 19591
imp 19592 7556
imp 19593 89
imp 19594 89
imp 804 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 1617 916
all 19604
all 19605
imp 19606 1636
imp 19607 89
imp 19608 89
imp 804 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
+ 809 720
= 184 19618
imp 19619 89
all 19620
imp 19621 89
imp 19622 916
all 19623
all 19624
s 1533
* 19626 5
s 19627
= 7132 19628
imp 19629 89
all 19630
imp 19631 89
* 1 19628
+ 19633 7130
= 17 19634
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 19632 19639
imp 19640 89
imp 19641 89
imp 19625 19642
imp 19643 89
imp 19644 89
imp 804 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19617 19653
imp 7126 3022
all 19655
all 19656
= 7611 7136
imp 19658 89
all 19659
imp 19660 89
+ 7141 7609
= 17 19662
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 19661 19667
imp 19668 89
imp 19669 89
imp 19657 19670
imp 19671 89
imp 19672 89
imp 804 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
imp 3036 19681
all 19682
= 5074 3464
imp 19684 89
all 19685
imp 19686 89
+ 3469 542
= 17 19688
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19687 19693
imp 19694 89
imp 19695 89
imp 14761 19696
imp 19697 89
imp 19698 89
imp 804 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 6911 2962
imp 19708 89
imp 19709 89
imp 804 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 7608 7189
imp 19719 89
imp 19720 89
imp 804 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
all 19727
imp 19728 89
imp 6120 19729
all 19730
all 19731
imp 19718 19732
imp 1537 4442
all 19734
all 19735
imp 19736 1561
imp 19737 89
imp 19738 89
imp 804 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 6321 19747
all 19748
all 19749
imp 3036 19750
all 19751
spec 1578 542 3142
spec 19752 142 19753
spec 19733 127 19754
mp 19707 19755 3142
spec 19683 17 19756
spec 19654 1 19757
mp 3167 19758 3142
subst 19603 148 394 3142 19759
mp 19530 19589 19760
mp 19506 19761 3142
mp 1162 19482 19762
mp 19451 3142 19763
intro 19764
gen 19765
mp 19446 19449 19766
intro 19767
dne 19768
intro 19769
mp 2640 3142 3142
intro 19771
intro 19772
mp 13413 3142 19773
intro 19774
dne 19775
mp 2640 19770 19776
intro 19777
mp 13412 3142 3142
intro 19779
intro 19780
mp 13413 3142 19781
intro 19782
dne 19783
mp 13412 19778 19784
intro 19785
mp 13414 19786 3142
mp 19444 3142 19787
intro 19788
gen 19789
mp 13416 3142 19790
intro 19791
dne 19792
mp 19442 3142 19793
intro 19794
gen 19795
mp 404 3142 19796
intro 19797
dne 19798
intro 19799
intro 19800
intro 19801
gen 19802
gen 19803
gen 19804
gen 19805
gen 19806
mp 1692 19440 19807
intro 19808
spec 1598 1 3142
+ 51 69
= 19811 8968
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
spec 1189 51 8976
+ 8109 69
= 19820 8968
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
+ 8109 70
= 19811 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
+ 51 163
+ 8175 268
= 19836 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
+ 8175 163
= 19845 2237
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
= 19836 2237
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19852 19859
imp 19844 19860
= 13639 1237
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
= 13639 1228
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 1235 19875
imp 19868 19876
all 19877
spec 1222 51 9036
spec 19878 2249 19879
spec 19861 0 19880
= 19820 1602
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
= 1176 19837
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19852 19895
spec 1246 2249 9049
spec 19896 51 19897
+ 8109 163
+ 51 268
= 19899 19900
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
+ 8175 1225
= 19908 1228
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 19852
imp 9280 19916
imp 1211 1235
imp 2851 19918
all 19919
spec 1256 5 9081
spec 19920 2249 19921
spec 19917 51 19922
mp 298 19923 3142
mp 19907 19924 3142
mp 19888 19898 19925
mp 19835 19881 19926
= 59 1600
imp 19928 89
all 19929
imp 19930 89
spec 1259 2249 9101
spec 7977 127 7979
mp 446 19933 3142
mp 19931 19932 19934
mp 19827 19927 19935
mp 19818 19819 19936
mp 1597 19810 19937
intro 19938
intro 19939
gen 19940
intro 19941
gen 19942
gen 19943
gen 19944
mp 1613 19809 19945
intro 19946
spec 1592 1 3142
spec 1591 51 19948
mp 1597 19949 3142
mp 97 19950 7993
intro 19951
gen 19952
mp 1599 19947 19953
intro 19954
imp 294 1324
imp 136 19956
spec 229 5 3142
spec 19957 1 19958
imp 207 136
imp 1165 19960
spec 1582 5 3142
spec 19961 1 19962
mp 1188 19963 3142
mp 207 19964 3142
mp 123 19959 19965
mp 2386 13047 3142
mp 219 19966 19967
mp 119 3142 19968
intro 19969
subst 119 0 5 6514 3142
intro 19971
= 48 17
imp 19973 89
all 19974
imp 19975 89
spec 1588 5 3142
subst 446 1 0 3142 3142
mp 19976 19977 19978
mp 1124 19972 19979
subst 1775 1 5 19980 3797
mp 119 3142 19981
intro 19982
mp 207 19970 19983
intro 19984
dne 19985
mp 119 3142 19986
intro 19987
subst 1324 0 1 3798 3142
intro 19989
mp 206 19990 13101
mp 119 3142 19991
intro 19992
mp 2386 19988 19993
intro 19994
dne 19995
intro 19996
intro 19997
gen 19998
gen 19999
mp 1593 19955 20000
intro 20001
spec 49 1 3142
* 0 5
= 1 20004
refl 48
law 20006
subst 20005 48 5 3142 20007
subst 1324 48 0 20003 20008
mp 1124 3142 20009
intro 20010
gen 20011
mp 1586 3142 20012
intro 20013
dne 20014
intro 20015
gen 20016
mp 1589 20002 20017
intro 20018
all 13145
imp 20020 89
= 128 163
imp 20022 89
all 20023
imp 20024 89
= 143 161
imp 20026 89
all 20027
imp 20028 89
= 162 5
imp 20030 89
all 20031
imp 20032 89
imp 20033 665
imp 20029 20034
spec 4182 70 4183
spec 20035 5 20036
= 143 1225
imp 20038 89
all 20039
imp 20040 89
imp 259 20041
spec 289 17 3142
spec 20042 1 20043
mp 259 20044 10992
mp 20025 20037 20045
imp 7001 20033
spec 125 70 3142
spec 20047 5 20048
mp 1185 20049 3142
mp 20021 20046 20050
intro 20051
mul0 17
law 20053
= 163 268
subst 20055 1 0 3142 6860
subst 7001 14725 0 20054 20056
subst 6858 70 5 3142 6860
subst 1324 70 0 20057 20058
mp 1124 3142 20059
intro 20060
mp 207 20052 20061
mp 132 3142 20062
intro 20063
gen 20064
mp 1187 3142 20065
intro 20066
dne 20067
intro 20068
intro 20069
gen 20070
gen 20071
mp 1583 20019 20072
intro 20073
imp 1046 1518
all 20075
all 20076
imp 20077 1419
imp 20078 89
imp 20079 89
imp 804 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
+ 720 1042
= 184 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 1518
all 20094
all 20095
+ 542 591
s 20097
* 20098 5
s 20099
= 1543 20100
imp 20101 89
all 20102
imp 20103 89
* 1 20100
+ 20105 1541
= 17 20106
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 20104 20111
imp 20112 89
imp 20113 89
imp 20096 20114
imp 20115 89
imp 20116 89
imp 804 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20088 20125
all 20126
imp 1574 20127
all 20128
imp 978 1446
all 20130
all 20131
imp 20132 1392
imp 20133 89
imp 20134 89
imp 804 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
+ 549 0
= 184 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 1446
all 20149
all 20150
+ 394 0
s 20152
* 20153 5
s 20154
= 13973 20155
imp 20156 89
all 20157
imp 20158 89
* 1 20155
+ 20160 1308
= 17 20161
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
imp 20159 20166
imp 20167 89
imp 20168 89
imp 20151 20169
imp 20170 89
imp 20171 89
imp 804 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20143 20180
all 20181
ind 1574
+ 720 0
= 184 20184
imp 20185 89
all 20186
imp 20187 89
imp 20188 1518
all 20189
all 20190
+ 542 0
s 20192
* 20193 5
s 20194
= 695 20195
imp 20196 89
all 20197
imp 20198 89
* 1 20195
+ 20200 127
= 17 20201
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20199 20206
imp 20207 89
imp 20208 89
imp 20191 20209
imp 20210 89
imp 20211 89
imp 804 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 978 1518
all 20221
all 20222
imp 20223 1392
imp 20224 89
imp 20225 89
imp 804 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
imp 20234 879
spec 1405 127 3142
spec 20235 1 20236
mp 20143 20237 3142
subst 1775 1 51 20238 3797
subst 8602 51 1 20239 10383
subst 10381 59 5 20240 10386
imp 541 1518
all 20242
all 20243
= 3525 7055
imp 20245 89
all 20246
imp 20247 89
+ 7060 394
= 17 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20248 20254
imp 20255 89
imp 20256 89
imp 20244 20257
imp 20258 89
imp 20259 89
imp 804 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
= 1 9830
add0 17
law 20270
refl 9840
law 20272
subst 20269 9840 17 20271 20273
subst 20268 17 9840 20274 3142
subst 20220 5 59 20241 20275
intro 20276
gen 20277
mp 20182 20183 20278
= 5 8344
imp 20280 89
imp 859 20281
imp 20282 89
imp 20283 89
all 20284
imp 15914 829
all 20286
all 20287
s 593
* 20289 5
s 20290
= 695 20291
imp 20292 89
all 20293
imp 20294 89
* 1 20291
+ 20296 127
= 17 20297
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
imp 20295 20302
imp 20303 89
imp 20304 89
imp 20288 20305
imp 20306 89
imp 20307 89
imp 804 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
= 5 10068
imp 20317 89
imp 3420 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20316 20323
imp 1046 2942
all 20325
all 20326
imp 20327 1419
imp 20328 89
imp 20329 89
imp 804 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
* 1 549
= 5 20339
imp 20340 89
imp 930 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20338 20346
all 20347
spec 1471 142 3142
spec 20348 5 20349
spec 20324 1 20350
mp 20088 20351 3142
+ 753 3462
= 184 20353
imp 20354 89
all 20355
imp 20356 89
imp 20357 829
all 20358
all 20359
+ 549 593
s 20361
* 20362 5
s 20363
= 6965 20364
imp 20365 89
all 20366
imp 20367 89
* 1 20364
+ 20369 6963
= 17 20370
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 20368 20375
imp 20376 89
imp 20377 89
imp 20360 20378
imp 20379 89
imp 20380 89
imp 804 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
+ 809 2946
= 184 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 2942
all 20395
all 20396
s 20089
* 20398 5
s 20399
= 695 20400
imp 20401 89
all 20402
imp 20403 89
* 1 20400
+ 20405 127
= 17 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 20404 20411
imp 20412 89
imp 20413 89
imp 20397 20414
imp 20415 89
imp 20416 89
imp 804 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
* 268 394
* 1225 542
= 20427 1
* 127 8344
* 142 1361
= 20430 1227
subst 1125 5 8344 3142 6513
refl 20429
law 20433
subst 20431 8344 5 20432 20434
* 1 1050
= 1 20430
= 20430 1
* 1461 394
spec 8466 394 8468
= 20427 10068
refl 20426
law 20442
subst 20441 268 1461 8473 20443
= 1 20427
spec 8479 394 8480
subst 20445 20426 20429 20446 20443
subst 20438 20426 20439 20444 20447
subst 20438 20439 20436 20440 20448
subst 20437 20429 20436 20449 20434
subst 20428 20439 20436 20440 20444
subst 20428 20436 20429 20450 20451
subst 20428 20429 163 20435 20452
imp 541 2942
all 20454
all 20455
* 7483 753
s 20457
+ 20458 1
= 20459 7055
imp 20460 89
all 20461
imp 20462 89
+ 7060 20457
= 17 20464
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 20463 20469
imp 20470 89
imp 20471 89
imp 20456 20472
imp 20473 89
imp 20474 89
imp 804 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
s 148
+ 142 183
+ 394 127
s 20486
= 20487 1
+ 51 2658
+ 394 313
= 1 20490
= 20490 1
+ 51 17
+ 142 20493
+ 394 12445
= 20495 1
+ 51 148
+ 51 20486
= 20498 246
spec 6576 17 6577
refl 20497
law 20501
subst 20499 148 2658 20500 20502
+ 394 246
+ 51 4171
= 20504 20505
+ 542 8
+ 5 6698
= 20507 20508
all 20509
spec 34 142 3142
spec 20510 51 20511
spec 20506 17 20512
subst 20496 20497 20489 20503 20513
= 20490 4171
= 313 1
+ 17 51
= 128 9492
spec 15 17 3142
spec 20518 51 20519
= 1 12474
= 12474 1
s 9840
= 12479 208
refl 20523
law 20525
subst 20524 9840 17 20271 20526
addS 17 0
law 20528
subst 20522 20523 183 20527 20529
refl 20517
law 20531
subst 20521 20517 183 20530 20532
subst 20516 20517 20493 20520 20533
refl 20485
law 20535
subst 20515 183 20493 20534 20536
subst 20492 20494 20489 20514 20537
subst 20491 20485 20489 20538 20536
+ 2658 51
+ 9990 51
= 20541 1
+ 17 12447
+ 127 246
+ 51 128
= 20544 20545
spec 10043 51 10044
spec 20546 142 20547
+ 17 12476
+ 394 51
+ 127 20550
= 20551 128
spec 6576 51 6577
refl 20549
law 20554
subst 20552 12476 12447 20553 20555
spec 10129 51 10130
subst 20542 20549 20543 20556 20557
subst 20542 20543 20489 20548 20558
s 2658
= 1 20541
+ 2658 0
s 20562
+ 9990 0
s 20564
= 20565 208
add0 2658
law 20567
refl 20563
law 20569
subst 20566 20562 2658 20568 20570
addS 2658 0
law 20572
subst 20542 20563 20560 20571 20573
refl 20540
law 20575
subst 20561 20540 20560 20574 20576
= 20487 208
refl 20484
law 20579
subst 20578 148 2658 20500 20580
subst 20488 20560 20540 20577 20581
subst 20488 20540 20489 20559 20582
subst 20488 20489 20485 20539 20583
+ 753 549
= 184 20585
imp 20586 89
all 20587
imp 20588 89
imp 20589 829
all 20590
all 20591
+ 549 394
s 20593
* 20594 5
s 20595
= 7091 20596
imp 20597 89
all 20598
imp 20599 89
* 1 20596
+ 20601 7089
= 17 20602
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 20600 20607
imp 20608 89
imp 20609 89
imp 20592 20610
imp 20611 89
imp 20612 89
imp 804 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 19622 2942
all 20622
all 20623
= 695 19628
imp 20625 89
all 20626
imp 20627 89
+ 19633 127
= 17 20629
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 20628 20634
imp 20635 89
imp 20636 89
imp 20624 20637
imp 20638 89
imp 20639 89
imp 804 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
s 19618
= 184 20649
imp 20650 89
all 20651
imp 20652 89
imp 20653 2942
all 20654
all 20655
* 127 753
s 20657
+ 20658 1
s 19626
* 20660 5
s 20661
= 20659 20662
imp 20663 89
all 20664
imp 20665 89
* 1 20662
+ 20667 20657
= 17 20668
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 20666 20673
imp 20674 89
imp 20675 89
imp 20656 20676
imp 20677 89
imp 20678 89
imp 804 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20648 20687
imp 1046 916
all 20689
all 20690
* 127 809
s 20692
+ 20693 1
= 20694 1055
imp 20695 89
all 20696
imp 20697 89
+ 1060 20692
= 17 20699
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 20698 20704
imp 20705 89
imp 20706 89
imp 20691 20707
imp 20708 89
imp 20709 89
imp 804 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 4089 20718
all 20719
spec 1083 394 3142
spec 20720 148 20721
spec 20688 268 20722
imp 20624 19642
imp 20724 89
imp 20725 89
imp 804 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 3420 20734
spec 20735 1 3142
mp 859 20736 3142
mp 20621 20723 20737
subst 20483 20484 20485 20584 20738
subst 20425 20426 163 20453 20739
intro 20740
mp 20280 3142 3142
intro 20742
intro 20743
mp 20282 3142 20744
intro 20745
dne 20746
mp 20280 20741 20747
intro 20748
mp 859 3142 3142
intro 20750
intro 20751
mp 20282 3142 20752
intro 20753
dne 20754
mp 859 20749 20755
intro 20756
mp 20283 20757 3142
mp 20389 3142 20758
intro 20759
gen 20760
mp 20285 20352 20761
intro 20762
dne 20763
intro 20764
gen 20765
intro 20766
gen 20767
mp 20129 20279 20768
intro 20769
gen 20770
gen 20771
gen 20772
mp 1579 20074 20773
intro 20774
imp 15914 1446
all 20776
all 20777
= 592 20291
imp 20779 89
all 20780
imp 20781 89
+ 20296 142
= 17 20783
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
imp 20782 20788
imp 20789 89
imp 20790 89
imp 20778 20791
imp 20792 89
imp 20793 89
imp 804 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
all 20800
imp 20801 89
imp 20778 20305
imp 20803 89
imp 20804 89
imp 804 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 119
imp 20802 20814
all 20815
all 20816
imp 1500 20817
all 20818
= 592 791
imp 20820 89
all 20821
imp 20822 89
+ 796 142
= 17 20824
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
imp 20823 20829
imp 20830 89
imp 20831 89
imp 13653 20832
imp 20833 89
imp 20834 89
imp 804 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 13664 119
imp 20843 20844
all 20845
all 20846
ind 1500
imp 20143 879
spec 1405 17 3142
spec 20849 1 20850
mp 13664 20851 3142
subst 1775 1 51 20852 3797
spec 20849 5 20850
mp 20843 20854 3142
subst 1324 51 1 20853 20855
intro 20856
intro 20857
gen 20858
gen 20859
mp 20847 20848 20860
= 17 8370
imp 20862 89
imp 1647 20863
imp 20864 89
imp 20865 89
all 20866
imp 15905 1518
all 20868
all 20869
s 1042
* 20871 5
s 20872
= 695 20873
imp 20874 89
all 20875
imp 20876 89
* 1 20873
+ 20878 127
= 17 20879
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 20877 20884
imp 20885 89
imp 20886 89
imp 20870 20887
imp 20888 89
imp 20889 89
imp 804 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 13412 20281
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 20898 20903
imp 1046 829
all 20905
all 20906
imp 20907 1419
imp 20908 89
imp 20909 89
imp 804 20910
imp 20911 89
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 3167 20318
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20918 20923
all 20924
spec 1471 127 3142
spec 20925 17 20926
spec 20904 5 20927
mp 20802 20928 3142
= 17 8344
imp 20930 89
imp 13412 20931
imp 20932 89
imp 20933 89
all 20934
= 592 20873
imp 20936 89
all 20937
imp 20938 89
+ 20878 142
= 17 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20939 20945
imp 20946 89
imp 20947 89
imp 20870 20948
imp 20949 89
imp 20950 89
imp 804 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 15936 829
all 20960
all 20961
s 3462
* 20963 5
s 20964
= 695 20965
imp 20966 89
all 20967
imp 20968 89
* 1 20965
+ 20970 127
= 17 20971
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
imp 20969 20976
imp 20977 89
imp 20978 89
imp 20962 20979
imp 20980 89
imp 20981 89
imp 804 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 2973 20318
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20990 20995
spec 20348 127 20349
spec 20996 5 20997
mp 20959 20998 3142
= 10098 1
mp 20930 3142 3142
intro 21001
intro 21002
mp 20932 3142 21003
intro 21004
dne 21005
subst 1105 17 8344 21006 4276
= 10098 10068
imp 13401 4830
imp 21009 89
imp 21010 89
imp 804 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
imp 2945 5098
imp 21020 89
imp 21021 89
imp 804 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 2973 1324
imp 21030 21031
imp 3982 5256
imp 21033 89
imp 21034 89
imp 804 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 4010 119
imp 21043 21044
all 21045
spec 21046 5 3142
spec 21032 1 21047
= 127 979
imp 21049 89
imp 21019 21050
mp 21019 3142 3142
intro 21052
intro 21053
mp 21051 3142 21054
intro 21055
dne 21056
mp 21019 21048 21057
mp 20932 3142 19781
intro 21059
dne 21060
mp 13412 21058 21061
refl 979
law 21063
subst 21008 5 1 21062 21064
subst 21000 8344 17 21007 21065
mp 21049 3142 3142
intro 21067
intro 21068
mp 21051 3142 21069
intro 21070
dne 21071
subst 18307 979 17 21066 21072
mp 3096 3142 21073
intro 21074
gen 21075
mp 20935 20999 21076
intro 21077
dne 21078
mp 37 3142 21079
intro 21080
gen 21081
mp 20867 20929 21082
intro 21083
dne 21084
intro 21085
intro 21086
gen 21087
gen 21088
intro 21089
gen 21090
mp 20819 20861 21091
gen 21092
mp 1502 20775 21093
intro 21094
imp 20867 89
= 127 8344
imp 21097 89
imp 13412 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
s 11482
= 7 21104
imp 21105 89
all 21106
imp 21107 89
* 1 21104
+ 21109 5
= 127 21110
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
imp 21108 21115
imp 21116 89
imp 21117 89
all 21118
spec 363 127 16828
= 142 10068
imp 21121 89
imp 2973 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
spec 21125 1 3142
= 142 797
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
imp 795 21133
imp 21134 89
= 542 1510
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 1509 21140
imp 21141 89
imp 16960 21142
imp 1617 21143
all 21144
all 21145
= 184 1622
imp 21147 89
all 21148
imp 21149 89
+ 1627 17
= 142 21151
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 21150 21156
imp 21157 89
imp 21158 89
imp 21146 21159
imp 21160 89
imp 21161 89
imp 21135 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
spec 13410 17 3142
= 789 12118
imp 21169 89
all 21170
imp 21171 89
+ 16812 51
= 127 21173
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
imp 21172 21178
imp 21179 89
* 813 142
s 21181
= 1433 21182
imp 21183 89
all 21184
imp 21185 89
* 1 21182
+ 21187 1431
= 394 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
imp 21186 21193
imp 21194 89
imp 777 21195
imp 808 21196
all 21197
all 21198
imp 21199 21118
imp 21200 89
imp 21201 89
imp 21180 21202
imp 21203 89
spec 21165 5 3142
mp 21180 3142 3142
* 2454 394
s 21207
= 1505 21208
imp 21209 89
all 21210
imp 21211 89
* 1 21208
+ 21213 1503
= 542 21214
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
imp 21212 21219
imp 21220 89
imp 2061 21221
imp 15901 21222
* 813 542
s 21224
= 812 21225
imp 21226 89
all 21227
imp 21228 89
* 1 21225
+ 21230 810
= 549 21231
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 21229 21236
imp 21237 89
imp 558 21238
imp 15936 21239
all 21240
spec 21241 5 3142
spec 21223 1 21242
imp 7393 6546
imp 4330 21244
spec 6555 542 6556
spec 21245 1042 21246
mp 808 21247 3142
spec 117 542 3142
mp 7382 21248 21249
mp 15914 21243 21250
mp 777 21251 3142
intro 21252
intro 21253
gen 21254
gen 21255
mp 21199 3142 21256
mp 21117 21257 3142
intro 21258
mp 21201 21206 21259
intro 21260
mp 21204 21205 21261
intro 21262
mp 21167 21168 21263
intro 21264
mp 13412 3142 21265
* 20289 17
s 21267
= 1363 21268
imp 21269 89
all 21270
imp 21271 89
* 1 21268
+ 21273 1361
= 127 21274
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21272 21279
imp 21280 89
= 592 21268
imp 21282 89
all 21283
imp 21284 89
+ 21273 142
= 127 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 21285 21291
imp 21292 89
* 20871 127
s 21294
= 3525 21295
imp 21296 89
all 21297
imp 21298 89
* 1 21295
+ 21300 394
= 142 21301
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
imp 21299 21306
imp 21307 89
= 7 21295
imp 21309 89
all 21310
imp 21311 89
+ 21300 5
= 142 21313
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 21312 21318
imp 21319 89
imp 21320 18307
imp 21308 21321
* 20963 142
s 21323
= 184 21324
imp 21325 89
all 21326
imp 21327 89
* 1 21324
+ 21329 17
= 394 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 21328 21335
imp 21336 89
= 7 21324
imp 21338 89
all 21339
imp 21340 89
+ 21329 5
= 394 21342
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
imp 21341 21347
imp 21348 89
imp 21349 119
imp 21337 21350
all 21351
= 184 414
imp 21353 89
all 21354
imp 21355 89
+ 2053 17
= 542 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21356 21362
imp 21363 89
imp 2061 119
imp 21364 21365
all 21366
all 21367
= 549 492
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 490 21373
imp 21374 89
imp 16979 119
imp 21375 21376
all 21377
all 21378
all 21379
spec 660 17 3142
spec 21380 5 21381
spec 21368 591 21382
spec 21352 127 21383
spec 21322 8344 21384
mp 21293 21385 3142
= 3525 593
imp 21387 89
all 21388
imp 21389 89
* 1042 127
s 21391
= 7 21392
imp 21393 89
all 21394
imp 21395 89
* 1 21392
+ 21397 5
= 142 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21396 21403
imp 21404 89
= 1013 21295
imp 21406 89
all 21407
imp 21408 89
+ 21300 1011
= 142 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21409 21415
imp 21416 89
imp 21405 21417
imp 17745 21418
imp 15914 21196
all 21420
spec 21421 142 3142
spec 21419 1 21422
spec 107 591 3142
mp 21390 21423 21424
mp 21117 21425 3142
mp 21281 21386 21426
mp 21097 21266 21427
intro 21428
mp 21100 21128 21429
intro 21430
mp 21127 3142 21431
intro 21432
gen 21433
mp 21119 21120 21434
intro 21435
dne 21436
intro 21437
mp 1418 3142 3142
intro 21439
intro 21440
mp 1420 3142 21441
intro 21442
dne 21443
mp 1418 21438 21444
intro 21445
mp 1049 3142 3142
intro 21447
intro 21448
mp 1420 3142 21449
intro 21450
dne 21451
mp 1049 21446 21452
intro 21453
mp 1421 3142 3142
intro 21455
intro 21456
mp 1423 3142 21457
intro 21458
dne 21459
mp 1421 21454 21460
intro 21461
mp 804 3142 3142
intro 21463
intro 21464
mp 1423 3142 21465
intro 21466
dne 21467
mp 804 21462 21468
intro 21469
mp 1424 21470 3142
mp 21103 3142 21471
intro 21472
gen 21473
mp 1426 3142 21474
intro 21475
dne 21476
mp 21096 3142 21477
intro 21478
gen 21479
mp 1429 3142 21480
intro 21481
dne 21482
intro 21483
gen 21484
gen 21485
gen 21486
mp 1472 21095 21487
intro 21488
= 592 12118
imp 21490 89
all 21491
imp 21492 89
+ 16812 142
= 127 21494
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 21493 21499
imp 21500 89
imp 16820 7254
imp 21501 21502
= 184 12178
imp 21504 89
all 21505
imp 21506 89
+ 16838 17
= 142 21508
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 21507 21513
imp 21514 89
imp 16846 119
imp 21515 21516
all 21517
= 542 492
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 490 21523
imp 21524 89
imp 15943 119
imp 21525 21526
all 21527
all 21528
all 21529
spec 660 5 3142
spec 21530 1 21531
spec 658 0 21532
spec 21518 17 21533
spec 21503 51 21534
mp 1391 21535 3142
mp 804 21536 3142
intro 21537
mp 1391 3142 3142
intro 21539
intro 21540
mp 1393 3142 21541
intro 21542
dne 21543
mp 1391 21538 21544
intro 21545
mp 1379 3142 3142
intro 21547
intro 21548
mp 1393 3142 21549
intro 21550
dne 21551
mp 1379 21546 21552
intro 21553
mp 1394 3142 3142
intro 21555
intro 21556
mp 1396 3142 21557
intro 21558
dne 21559
mp 1394 21554 21560
intro 21561
mp 1396 3142 21465
intro 21563
dne 21564
mp 804 21562 21565
intro 21566
mp 1397 21567 3142
mp 12558 3142 21568
intro 21569
gen 21570
mp 1399 3142 21571
intro 21572
dne 21573
mp 2473 3142 21574
intro 21575
gen 21576
mp 1402 3142 21577
intro 21578
dne 21579
intro 21580
gen 21581
gen 21582
mp 1406 21489 21583
intro 21584
imp 1104 206
= 13143 142
imp 21587 89
imp 1276 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 523 21593
imp 21594 89
imp 21586 21595
imp 21596 89
imp 21597 89
all 21598
= 1090 394
imp 21600 89
imp 453 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
imp 255 21606
imp 21607 89
imp 1294 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
spec 1302 17 3142
spec 21613 5 21614
+ 394 1227
= 1226 21616
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
spec 21621 1 3142
+ 127 14725
= 14727 21625
spec 1351 0 3142
= 1176 1
+ 163 17
= 21629 1
* 127 0
+ 142 21631
= 1 21632
= 21632 1
= 21632 143
refl 21625
law 21636
subst 21635 14725 0 20054 21637
subst 21634 9830 127 12483 21638
subst 21633 21625 127 21639 21637
imp 1104 1802
+ 268 17
= 21642 142
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
imp 770 21647
imp 21648 89
imp 523 21649
imp 21650 89
imp 21641 21651
imp 21652 89
imp 2796 1124
= 162 394
imp 21655 89
imp 1317 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 389 21661
imp 21662 89
imp 21654 21663
imp 21664 89
imp 2796 1894
+ 1227 5
= 21667 394
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 1276 21672
imp 21673 89
imp 389 21674
imp 21675 89
imp 21666 21676
imp 21677 89
imp 21678 21587
imp 21665 21679
= 10622 542
imp 21681 89
imp 1991 21682
imp 21683 89
imp 21684 89
all 21685
imp 21686 89
imp 3767 21687
imp 21688 89
imp 10621 21689
imp 21690 89
imp 8236 1708
= 8933 542
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 1317 21697
imp 21698 89
imp 3767 21699
imp 21700 89
imp 21692 21701
imp 21702 89
imp 21703 1319
imp 21691 21704
all 21705
= 1277 549
imp 21707 89
imp 1276 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 523 21713
imp 21714 89
imp 1272 21715
imp 21716 89
imp 1104 6153
= 1107 549
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 453 21723
imp 21724 89
imp 523 21725
imp 21726 89
imp 21718 21727
imp 21728 89
= 1090 542
imp 21729 21730
imp 21717 21731
all 21732
all 21733
spec 1347 127 3142
spec 21734 17 21735
spec 21706 1 21736
spec 21680 5 21737
mp 21597 21738 3142
mp 21653 21739 3142
subst 21630 127 21625 21640 21740
+ 7854 5
= 1 21629
= 21629 42
refl 1127
law 21745
subst 21744 70 7854 7960 21746
subst 21743 1127 21742 21747 21746
+ 5 7854
spec 13696 7854 13697
= 1176 25
refl 14727
law 21752
subst 21751 70 7854 7960 21753
subst 21628 21749 21742 21750 21754
subst 21628 21742 1127 21748 21755
subst 21628 1127 21625 21741 21756
mp 21626 21627 21757
intro 21758
mp 1353 21624 21759
intro 21760
mp 21623 3142 21761
intro 21762
gen 21763
mp 21599 21615 21764
intro 21765
dne 21766
intro 21767
gen 21768
gen 21769
gen 21770
mp 1360 21585 21771
intro 21772
imp 2796 1104
= 11705 394
imp 21775 89
imp 1317 21776
imp 21777 89
imp 21778 89
all 21779
imp 21780 89
imp 389 21781
imp 21782 89
imp 21774 21783
imp 21784 89
imp 21678 1281
imp 21785 21786
imp 389 21787
imp 21703 1322
imp 21691 21789
imp 3767 21790
all 21791
imp 21730 89
imp 453 21793
imp 21794 89
imp 21729 21795
imp 21717 21796
imp 523 21797
all 21798
all 21799
spec 1341 127 3142
spec 21800 17 21801
spec 21792 5 21802
spec 21788 1 21803
mp 523 21804 8682
mp 1288 21805 3142
mp 1118 21806 3142
mp 1091 3142 3142
intro 21808
intro 21809
mp 1093 21807 21810
intro 21811
dne 21812
mp 1091 3142 21813
intro 21814
= 475 1
mp 1106 3142 3142
intro 21817
intro 21818
mp 1117 3142 21819
intro 21820
dne 21821
mp 1104 21822 3142
spec 3 1 3142
= 475 13
spec 49 5 3142
= 378 7854
refl 69
law 21828
subst 21827 17 0 3142 21829
subst 11774 20004 0 21826 21830
refl 1090
law 21832
subst 21825 69 0 21831 21833
subst 21816 2 1 21824 21834
subst 21816 1 127 21823 21835
mp 1091 3142 21836
intro 21837
mp 2842 21815 21838
intro 21839
dne 21840
intro 21841
intro 21842
gen 21843
gen 21844
gen 21845
gen 21846
mp 1348 21773 21847
intro 21848
mp 1285 3142 3142
intro 21850
intro 21851
mp 1287 3142 21852
intro 21853
dne 21854
mp 523 21855 3142
= 475 142
imp 21857 89
imp 2048 21858
imp 21859 89
= 2798 394
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 2048 21865
imp 21866 89
imp 1307 21862
imp 21868 89
+ 2311 1
= 21870 542
imp 21871 89
imp 1991 21872
imp 21873 89
imp 7254 1801
+ 1308 5
= 21876 394
imp 21877 89
imp 541 21878
imp 21879 89
+ 2311 17
= 21881 542
imp 21882 89
imp 1918 21883
imp 21884 89
+ 1192 1
= 21886 542
imp 21887 89
imp 1991 21888
imp 21889 89
imp 16359 1325
imp 21891 89
imp 21890 21892
imp 21885 21893
+ 13741 127
= 21895 549
imp 21896 89
imp 17793 21897
imp 21898 89
+ 2127 1
= 21900 549
imp 21901 89
imp 3438 21902
imp 21903 89
imp 18349 7255
imp 21905 89
imp 21904 21906
imp 21899 21907
all 21908
+ 2303 17
= 21910 720
imp 21911 89
imp 4330 21912
imp 21913 89
+ 1648 1
= 21915 720
imp 21916 89
imp 3905 21917
imp 21918 89
imp 18075 1325
imp 21920 89
imp 21919 21921
imp 21914 21922
all 21923
all 21924
+ 7609 17
= 21926 753
imp 21927 89
imp 4701 21928
imp 21929 89
+ 860 1
= 21931 753
imp 21932 89
imp 1943 21933
imp 21934 89
imp 21935 1327
imp 21930 21936
all 21937
all 21938
all 21939
= 1309 809
imp 21941 89
imp 1307 21942
imp 21943 89
= 1318 809
imp 21945 89
imp 1317 21946
imp 21947 89
imp 21948 1327
imp 21944 21949
all 21950
all 21951
all 21952
all 21953
spec 1334 394 3142
spec 21954 142 21955
spec 21940 127 21956
spec 21925 5 21957
spec 21909 1 21958
spec 21894 17 21959
mp 21880 21960 3142
mp 21869 21961 3142
mp 1800 3142 3142
intro 21963
intro 21964
mp 21875 21962 21965
intro 21966
dne 21967
subst 21874 5 17 21968 3142
intro 21969
mp 1307 3142 3142
mp 21861 21971 3142
intro 21972
mp 21869 21970 21973
mp 1313 3142 21974
intro 21975
gen 21976
mp 21863 3142 21977
intro 21978
dne 21979
intro 21980
mp 21864 3142 3142
intro 21982
intro 21983
mp 21866 3142 21984
intro 21985
dne 21986
mp 21864 21981 21987
intro 21988
mp 2048 3142 3142
intro 21990
intro 21991
mp 21866 3142 21992
intro 21993
dne 21994
mp 2048 21989 21995
intro 21996
imp 2796 1709
imp 389 21867
imp 21999 89
imp 21998 22000
mp 21999 3142 3142
intro 22002
intro 22003
mp 22001 3142 22004
intro 22005
dne 22006
mp 389 22007 3142
mp 21867 21997 22008
intro 22009
mp 1278 3142 3142
intro 22011
intro 22012
mp 1280 3142 22013
intro 22014
dne 22015
mp 1278 22010 22016
intro 22017
mp 1280 3142 13504
intro 22019
dne 22020
mp 1276 22018 22021
intro 22022
mp 1281 22023 3142
mp 21860 3142 22024
intro 22025
gen 22026
mp 1283 21856 22027
intro 22028
dne 22029
intro 22030
intro 22031
intro 22032
gen 22033
gen 22034
gen 22035
gen 22036
mp 1342 21849 22037
intro 22038
= 394 208
imp 22040 89
all 22041
spec 367 142 3142
= 246 313
imp 22044 89
all 22045
imp 22046 89
= 246 591
imp 22048 89
all 22049
imp 22050 89
imp 4168 259
imp 22051 22052
spec 10923 183 10924
spec 22053 142 22054
imp 112 250
spec 190 0 3142
spec 22056 17 22057
mp 8675 22058 8677
mp 22047 22055 22059
intro 21971
intro 22061
mp 1312 3142 22062
intro 22063
dne 22064
mp 1307 22060 22065
mp 3767 22043 22066
= 142 17
imp 1323 89
imp 22068 22069
imp 22070 89
* 208 142
+ 22072 127
= 22073 542
imp 22074 89
imp 16682 22075
imp 22076 89
* 208 17
+ 22078 5
= 22079 542
imp 22080 89
imp 188 22081
imp 22082 89
= 8 542
imp 22084 89
all 22085
imp 22086 89
imp 22087 6502
imp 6812 22088
spec 229 142 3142
spec 22089 17 22090
+ 4301 17
= 22092 549
+ 58 142
= 22094 549
imp 22095 393
imp 22093 22096
imp 11587 22097
= 592 313
imp 22099 89
all 22100
imp 22101 89
* 183 5
+ 22103 127
= 22104 720
* 183 1
+ 22106 394
= 22107 720
imp 22108 219
imp 22105 22109
imp 22102 22110
all 22111
= 3525 591
imp 22113 89
all 22114
imp 22115 89
+ 7054 142
= 22117 753
= 617 753
imp 22119 219
imp 22118 22120
imp 22116 22121
all 22122
all 22123
= 599 809
= 602 809
imp 22126 219
imp 22125 22127
imp 597 22128
all 22129
all 22130
all 22131
= 599 2926
= 602 2926
imp 22134 219
imp 22133 22135
imp 597 22136
all 22137
all 22138
all 22139
all 22140
spec 611 542 3142
spec 22141 1 22142
spec 22132 5 22143
spec 22124 127 22144
spec 22112 17 22145
spec 22098 142 22146
mp 188 22147 3142
mp 22080 22148 3142
mp 22074 22149 3142
mp 11751 22091 22150
= 3525 183
imp 22152 89
all 22153
imp 22154 89
+ 2002 142
= 22156 549
+ 58 17
= 22158 549
imp 22159 22087
imp 22157 22160
imp 22155 22161
= 5074 313
imp 22163 89
all 22164
imp 22165 89
+ 22103 394
= 22167 720
+ 22106 127
= 22169 720
imp 22170 219
imp 22168 22171
imp 22166 22172
all 22173
= 5232 591
imp 22175 89
all 22176
imp 22177 89
+ 7054 542
= 22179 753
imp 22180 22120
imp 22178 22181
all 22182
all 22183
spec 22132 127 22143
spec 22184 5 22185
spec 22174 142 22186
spec 22162 17 22187
mp 16682 22188 3142
mp 22074 22189 3142
mp 22080 22190 3142
mp 3975 22151 22191
mp 22068 3142 22192
+ 22072 5
= 22073 22194
= 9514 42
imp 22196 22068
= 6575 13
imp 22198 18349
all 22199
spec 46 127 3142
spec 22200 5 22201
spec 22197 22072 22202
= 22156 1
= 549 1
= 22092 22158
refl 142
law 22207
subst 1708 142 17 22192 22208
refl 22079
law 22210
subst 22206 17 142 22209 22211
= 1 22092
subst 22213 22079 542 3142 22211
subst 22205 22079 22194 22212 22214
subst 22204 542 22194 22215 3142
mp 22195 22203 22216
mp 1323 22193 22217
intro 22218
intro 22219
mp 22080 3142 3142
intro 22221
intro 22222
mp 22082 3142 22223
intro 22224
dne 22225
mp 22080 22220 22226
intro 22227
mp 188 3142 3142
intro 22229
intro 22230
mp 22082 3142 22231
intro 22232
dne 22233
mp 188 22228 22234
intro 22235
+ 1461 17
= 22237 549
imp 22238 89
imp 6546 22239
imp 22240 89
subst 22241 394 208 3142 3142
mp 22083 22236 22242
intro 22243
mp 22074 3142 3142
intro 22245
intro 22246
mp 22076 3142 22247
intro 22248
dne 22249
mp 22074 22244 22250
intro 22251
mp 16682 3142 3142
intro 22253
intro 22254
mp 22076 3142 22255
intro 22256
dne 22257
mp 16682 22252 22258
intro 22259
+ 8344 142
= 22261 549
imp 22262 89
imp 7263 22263
imp 22264 89
subst 22265 394 208 3142 3142
mp 22077 22260 22266
mp 22071 3142 22267
intro 22268
gen 22269
mp 22042 22067 22270
intro 22271
dne 22272
intro 22273
intro 22274
gen 22275
gen 22276
gen 22277
gen 22278
gen 22279
gen 22280
mp 1335 22039 22281
intro 22282
= 1090 142
imp 22284 89
imp 453 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
imp 259 22293
spec 1102 5 3142
spec 22294 1 22295
mp 259 22296 10992
imp 21599 89
imp 2796 206
imp 1322 89
all 22300
imp 22301 89
imp 389 22302
imp 22303 89
imp 22299 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
spec 22307 5 3142
imp 1281 21785
imp 1322 21691
all 22312
imp 21795 21717
all 22314
all 22315
spec 1292 127 3142
spec 22316 17 22317
spec 22313 5 22318
spec 22311 1 22319
mp 1094 22320 3142
mp 1288 22310 22321
intro 22322
mp 22309 3142 22323
intro 22324
gen 22325
mp 1096 3142 22326
intro 22327
dne 22328
mp 22298 3142 22329
intro 22330
gen 22331
mp 1099 22297 22332
intro 22333
dne 22334
mp 1301 3142 22335
intro 22336
= 0 0
imp 206 22338
+ 13621 1
= 22340 17
imp 22341 89
imp 409 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 259 22347
imp 22348 89
imp 22339 22349
imp 22350 89
spec 1299 0 3142
intro 6525
mp 22339 3142 22353
spec 4271 1 4272
mp 259 22355 3142
mp 4269 22356 3798
intro 22357
dne 22358
intro 22359
mp 22348 22354 22360
intro 22361
mp 22351 22352 22362
intro 22363
mp 1301 3142 22364
intro 22365
mp 207 22337 22366
intro 22367
dne 22368
gen 22369
gen 22370
mp 1303 22283 22371
intro 22372
= 246 183
imp 22374 89
all 22375
imp 22376 89
imp 201 259
imp 22377 22378
spec 10923 208 10924
spec 22379 17 22380
spec 22056 1 22057
mp 112 22382 10974
mp 250 22381 22383
mp 1093 3142 8686
intro 22385
dne 22386
mp 453 22384 22387
mp 523 4273 22388
mp 4268 22389 4277
intro 22390
dne 22391
intro 22392
mp 1272 3142 22393
spec 1282 1 3142
mp 1094 22395 3142
intro 22396
intro 22397
mp 1285 22394 22398
intro 22399
intro 22400
gen 22401
gen 22402
gen 22403
gen 22404
mp 1293 22373 22405
intro 22406
imp 527 7361
spec 22408 1 3142
spec 1189 17 8976
= 9001 1349
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 9015 9008
imp 22417 22418
= 9345 1237
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
= 9345 1228
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 1235 22433
imp 22426 22434
all 22435
spec 1222 17 9036
spec 22436 5 22437
spec 22419 0 22438
imp 9015 1356
spec 1246 5 9049
spec 22440 17 22441
= 8877 2273
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 9015
imp 9055 22450
spec 9080 5 9082
spec 22451 17 22452
mp 527 22453 3142
imp 9062 8951
= 1649 8889
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
imp 9077 22462
all 22463
spec 1247 127 3142
spec 22464 17 22465
spec 22455 5 22466
mp 1202 22467 3142
mp 8876 22454 22468
mp 8992 22442 22469
mp 9047 22439 22470
spec 1259 5 9101
mp 298 22472 3142
mp 8975 22471 22473
mp 8985 22410 22474
mp 446 22409 22475
mp 527 22476 3142
intro 22477
intro 22478
gen 22479
intro 22480
intro 22481
gen 22482
gen 22483
gen 22484
mp 1271 22407 22485
intro 22486
= 1226 9810
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
+ 17 21631
= 22495 1177
imp 22496 89
all 22497
imp 22498 89
spec 22492 0 3142
= 14726 8968
spec 22497 1 3142
= 22495 1
+ 0 163
= 1 22504
= 22504 1
+ 0 7854
spec 3 7854 3142
= 22504 2
refl 8968
law 22510
subst 22509 70 7854 7960 22511
subst 22506 22507 7854 22508 22512
subst 22505 8968 7854 22513 22511
subst 7001 7854 8968 22514 7960
subst 1324 70 8968 22515 20058
= 22495 25
refl 14726
law 22518
subst 22517 14725 0 20054 22519
subst 22503 9901 5 9904 22520
subst 22503 5 8968 22516 22521
mp 22501 22502 22522
intro 22523
mp 22499 22500 22524
intro 22525
mp 22494 3142 22526
intro 22527
gen 22528
mp 1187 3142 22529
intro 22530
dne 22531
intro 22532
gen 22533
gen 22534
mp 1261 22487 22535
intro 22536
= 8888 3112
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
+ 542 860
= 22545 4210
imp 22546 89
all 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
* 549 378
+ 394 22553
= 22554 3112
imp 22555 89
all 22556
imp 22557 89
spec 22550 69 3142
* 542 69
+ 142 22560
+ 127 14683
= 22561 22562
spec 22556 70 3142
= 22554 1
* 8186 5
+ 142 22566
* 7130 17
+ 394 22568
= 22569 1
+ 127 8187
* 7130 5
+ 142 22572
= 22573 1
* 1 10098
+ 22575 127
* 549 163
+ 142 22577
= 1 22578
= 22578 1
+ 127 22575
spec 9515 22575 9516
= 22578 143
= 22577 1
* 542 7854
* 549 8066
= 22586 1
* 1 8186
* 5 7130
= 22589 59
= 1650 20339
spec 66 542 3142
spec 22591 17 22592
refl 22588
law 22594
subst 22590 8186 10098 22593 22595
* 10068 17
* 1011 1
* 5 1650
= 22598 22599
spec 85 542 8467
spec 22600 17 22601
* 2129 17
* 1648 127
= 22604 1461
spec 22591 1 22592
refl 22603
law 22607
subst 22605 2129 10068 22606 22608
= 1 22604
* 860 1
* 720 59
= 22611 22612
all 22613
spec 86 542 3142
spec 22614 1 22615
spec 14557 17 22616
subst 22610 22603 22585 22617 22608
subst 22587 22603 22597 22609 22618
subst 22587 22597 22588 22602 22619
subst 22587 22588 22575 22596 22620
= 22577 1650
refl 14683
law 22623
subst 22622 70 7854 7960 22624
subst 22584 22585 22575 22621 22625
refl 22562
law 22627
subst 22583 14683 22575 22626 22628
subst 22580 22581 22576 22582 22629
subst 22579 22562 22576 22630 22628
= 22573 143
= 22572 1
* 7769 5
= 22634 1
* 17 10068
* 127 1011
= 22637 1
* 7854 542
spec 8496 542 8497
* 70 542
* 163 549
= 22642 20339
refl 22641
law 22644
subst 22643 70 7854 7960 22645
= 1 22642
spec 8363 542 8507
subst 22647 22641 22636 22648 22645
subst 22638 22641 22639 22646 22649
subst 22638 22639 22575 22640 22650
* 127 1648
= 22652 268
refl 14672
law 22654
subst 22653 2129 10068 22606 22655
* 127 1650
= 15334 22657
spec 8505 542 8506
spec 22658 1 22659
subst 22635 14672 22636 22656 22660
subst 22635 22636 22575 22651 22661
= 22572 64
refl 8187
law 22664
subst 22663 8186 10098 22593 22665
subst 22633 14671 22575 22662 22666
refl 22571
law 22668
subst 22632 8187 22575 22667 22669
subst 22574 22581 22576 22582 22670
subst 22574 22576 22562 22631 22671
+ 142 64
= 8877 22673
= 1 7130
refl 8186
law 22676
subst 22675 8186 394 3142 22677
subst 22674 394 8186 22678 10081
subst 10078 22571 22562 22672 22679
subst 10105 1195 22562 22680 3142
+ 394 7854
= 22569 22682
refl 22567
law 22684
subst 22683 8186 394 3142 22685
subst 22570 1193 22562 22681 22686
* 5 10098
+ 22688 142
= 1 22569
+ 142 22688
spec 6576 22688 6577
= 22569 4171
= 22568 1
* 10098 5
* 7769 17
= 22696 1
* 17 1361
* 127 15283
= 22699 1
* 7823 542
spec 10683 542 10684
* 69 542
* 378 549
= 22704 20339
refl 22703
law 22706
subst 22705 69 7823 10689 22707
= 1 22704
spec 10694 542 10695
subst 22709 22703 22698 22710 22707
subst 22700 22703 22701 22708 22711
subst 22700 22701 22688 22702 22712
* 17 2127
* 127 14418
= 22715 268
spec 22591 5 22592
refl 22714
law 22718
subst 22716 2127 1361 22717 22719
spec 22658 5 22659
subst 22697 22714 22698 22720 22721
subst 22697 22698 22688 22713 22722
= 22568 7854
refl 22566
law 22725
subst 22724 8186 10098 22593 22726
subst 22694 22695 22688 22723 22727
subst 22693 22566 22688 22728 22685
subst 22570 22691 22689 22692 22729
subst 22690 22567 22689 22730 22685
= 22554 4171
= 22553 1
* 542 7823
* 549 2249
= 22735 1
* 5 8186
* 17 7130
= 22738 70
refl 22737
law 22740
subst 22739 8186 10098 22593 22741
* 1361 17
* 17 1650
= 15286 22744
spec 8364 542 8365
spec 22745 17 22746
* 2127 17
* 14418 127
= 22749 1461
refl 22748
law 22751
subst 22750 2127 1361 22717 22752
= 1 22749
* 14418 1
* 549 70
= 22755 22756
spec 22614 5 22615
spec 22757 17 22758
subst 22754 22748 22734 22759 22752
subst 22736 22748 22743 22753 22760
subst 22736 22743 22737 22747 22761
subst 22736 22737 22688 22742 22762
= 22553 1650
refl 22560
law 22765
subst 22764 69 7823 10689 22766
subst 22733 22734 22688 22763 22767
refl 22561
law 22769
subst 22732 22560 22688 22768 22770
subst 22565 22691 22689 22692 22771
subst 22565 22689 22567 22731 22772
subst 22565 22567 22562 22687 22773
mp 22563 22564 22774
intro 22775
mp 22558 22559 22776
intro 22777
mp 22552 3142 22778
intro 22779
gen 22780
mp 1198 3142 22781
intro 22782
dne 22783
mp 22544 3142 22784
intro 22785
gen 22786
mp 1201 3142 22787
intro 22788
dne 22789
mp 9382 3142 22790
intro 22791
gen 22792
mp 1251 3142 22793
intro 22794
dne 22795
intro 22796
intro 22797
gen 22798
gen 22799
gen 22800
gen 22801
mp 1258 22537 22802
intro 22803
spec 8883 1 3142
= 1228 1226
spec 8871 5 3142
+ 142 7350
= 1 22808
refl 1226
law 22810
subst 22809 1226 1228 3142 22811
mp 22806 22807 22812
intro 22813
mp 8873 22805 22814
intro 22815
mp 8885 3142 22816
intro 22817
gen 22818
mp 1231 3142 22819
intro 22820
dne 22821
mp 8876 3142 22822
intro 22823
gen 22824
mp 1234 3142 22825
intro 22826
dne 22827
intro 22828
gen 22829
gen 22830
gen 22831
mp 1248 22804 22832
intro 22833
= 2263 9375
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
= 9213 3112
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
all 22846
imp 22847 89
= 14410 4210
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
+ 720 2974
= 22856 4244
imp 22857 89
all 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
* 720 148
+ 549 22864
= 22865 4210
imp 22866 89
all 22867
imp 22868 89
spec 22861 150 3142
* 549 150
+ 542 22871
* 549 25
+ 142 22873
= 22872 22874
spec 22867 25 3142
= 22865 1
+ 10184 1648
+ 549 10440
* 720 17
+ 22879 22880
= 22881 1
+ 394 14418
+ 22883 1648
+ 542 7609
+ 22885 22880
= 22886 1
+ 8888 14418
+ 542 22880
+ 22889 7609
= 22890 1
+ 3112 14418
+ 14458 7609
= 22893 1
+ 15283 142
+ 20339 22895
* 720 150
+ 394 22897
= 1 22898
= 22898 1
+ 20339 15283
+ 142 22901
* 127 720
+ 1431 22903
+ 394 22904
= 22905 1
+ 142 15283
+ 20339 22907
+ 394 22903
+ 1431 22909
+ 1431 1
= 22910 22911
spec 6576 15283 6577
refl 22908
law 22914
subst 22912 22907 22895 22913 22915
+ 394 22911
+ 1431 4171
= 22917 22918
spec 20510 20339 20511
spec 22919 15283 22920
subst 22906 22908 22896 22916 22921
= 22898 4171
= 22897 1
* 549 42
+ 5 127
* 720 22926
= 22927 1
+ 1650 14418
+ 860 7609
= 22930 1
+ 20339 14418
+ 1431 7609
= 22933 22911
* 1 720
= 862 22935
spec 66 549 3142
spec 22936 17 22937
refl 22932
law 22939
subst 22934 14418 15283 22938 22940
+ 1 7609
= 22930 22942
spec 22936 1 22937
refl 22929
law 22945
subst 22943 1650 20339 22944 22946
subst 22931 22932 22901 22941 22947
* 720 8
+ 860 862
= 22949 22950
* 753 8
+ 2974 2976
= 22952 22953
all 22954
spec 74 549 3142
spec 22955 1 22956
spec 22951 17 22957
subst 22928 22929 22901 22948 22958
= 22897 862
spec 20518 1 20519
refl 22873
law 22962
subst 22960 25 42 22961 22963
subst 22924 22925 22901 22959 22964
refl 22874
law 22966
subst 22923 22873 22901 22965 22967
subst 22900 22902 22896 22922 22968
subst 22899 22874 22896 22969 22967
+ 20339 142
+ 22971 15283
+ 1431 394
+ 22973 22903
= 22974 1
+ 22973 1
= 22976 22918
* 17 753
+ 22978 5
+ 22979 1
+ 22978 8
= 22980 22981
all 22982
spec 23 20339 3142
spec 22983 142 22984
spec 22977 15283 22985
subst 22975 22908 22896 22916 22986
+ 22971 14418
+ 22973 7609
= 22989 22976
refl 22988
law 22991
subst 22990 14418 15283 22938 22992
= 22893 22942
= 14458 1
+ 142 20339
spec 6576 20339 6577
= 14458 4171
refl 3112
law 22999
subst 22998 1650 20339 22944 23000
subst 22995 22996 22971 22997 23001
refl 22892
law 23003
subst 22994 3112 22971 23002 23004
subst 22894 22988 22972 22993 23005
subst 22894 22972 22896 22987 23006
subst 22894 22896 22874 22970 23007
= 22890 22942
refl 22888
law 23010
subst 23009 8888 3112 3142 23011
subst 22891 22892 22874 23008 23012
+ 15283 394
+ 1011 23014
= 1 22890
+ 1011 394
+ 23017 15283
* 17 720
+ 23019 542
+ 23020 22903
= 23021 1
+ 394 15283
+ 1011 23023
+ 542 22903
+ 23019 23025
+ 23019 1
= 23026 23027
spec 7339 15283 7340
refl 23024
law 23030
subst 23028 23023 23014 23029 23031
+ 23020 1
+ 23019 6698
= 23033 23034
+ 20657 5
+ 23036 1
+ 20657 8
= 23037 23038
all 23039
spec 23 1011 3142
spec 23040 394 23041
spec 23035 15283 23042
subst 23022 23024 23015 23032 23043
+ 23017 14418
+ 23020 7609
= 23046 23033
refl 23045
law 23048
subst 23047 14418 15283 22938 23049
= 22889 1
+ 394 1011
spec 7339 1011 7340
= 22889 6698
spec 22936 5 22937
refl 8888
law 23056
subst 23054 1648 1011 23055 23057
subst 23051 23052 23017 23053 23058
subst 23009 8888 23017 23059 23011
subst 22891 23045 23018 23050 23060
subst 22891 23018 23015 23044 23061
subst 23016 22888 23015 23062 23011
+ 23014 1011
+ 22903 542
+ 23065 23019
= 23066 1
+ 15283 23017
+ 22903 23027
+ 22903 1
+ 23019 23070
= 23069 23071
* 142 753
+ 23073 8
+ 23073 1
+ 5 23075
= 23074 23076
all 23077
spec 34 15283 3142
spec 23078 1011 23079
spec 23072 394 23080
+ 15283 23052
+ 542 23019
+ 22903 23083
= 23084 23070
refl 23082
law 23086
subst 23085 23052 23017 23053 23087
+ 23065 1
+ 22903 6698
= 23089 23090
+ 23073 5
+ 23092 1
= 23093 23074
all 23094
spec 23 15283 3142
spec 23095 394 23096
spec 23091 1011 23097
subst 23067 23082 23068 23088 23098
subst 23067 23068 23015 23081 23099
+ 23014 1648
+ 23065 22880
= 23102 23089
refl 23101
law 23104
subst 23103 1648 1011 23055 23105
+ 1 22880
= 22886 23107
= 22885 1
= 22885 6698
refl 22883
law 23111
subst 23110 14418 15283 22938 23112
subst 23109 23023 23014 23029 23113
refl 22884
law 23115
subst 23108 22883 23014 23114 23116
subst 22887 23101 23064 23106 23117
subst 22887 23064 23015 23100 23118
subst 22887 23015 22888 23063 23119
subst 22887 22888 22874 23013 23120
= 22881 23107
refl 22878
law 23123
subst 23122 10184 22883 3142 23124
subst 22882 22884 22874 23121 23125
+ 7769 542
+ 1011 23127
= 1 22881
+ 23127 1011
* 142 720
+ 23131 549
+ 23132 23019
= 23133 1
+ 1011 542
+ 7769 23135
+ 23131 23027
+ 23131 1
+ 23019 23138
= 23137 23139
* 394 753
+ 23141 8
+ 23141 1
+ 5 23143
= 23142 23144
all 23145
spec 34 7769 3142
spec 23146 1011 23147
spec 23140 542 23148
+ 542 1011
+ 7769 23150
+ 549 23019
+ 23131 23152
= 23153 23138
+ 1 549
= 6815 23155
spec 15 542 3142
spec 23156 1011 23157
refl 23151
law 23159
subst 23154 23150 23135 23158 23160
+ 23132 1
+ 23131 6815
= 23162 23163
+ 23141 5
+ 23165 1
= 23166 23142
all 23167
spec 23 7769 3142
spec 23168 542 23169
spec 23164 1011 23170
subst 23134 23151 23136 23161 23171
subst 23134 23136 23128 23149 23172
+ 23127 1648
+ 23132 22880
= 23175 23162
refl 23174
law 23177
subst 23176 1648 1011 23055 23178
= 22879 1
+ 542 7769
spec 23156 7769 23157
= 22879 6815
spec 22936 127 22937
refl 10184
law 23185
subst 23183 7130 7769 23184 23186
subst 23180 23181 23127 23182 23187
subst 23122 10184 23127 23188 23124
subst 22882 23174 23130 23179 23189
subst 22882 23130 23128 23173 23190
subst 23129 22878 23128 23191 23124
+ 1011 7769
+ 542 23193
+ 23019 23131
+ 549 23195
= 23196 1
+ 1011 23181
+ 549 23131
+ 23019 23199
= 23200 23027
refl 23198
law 23202
subst 23201 23181 23127 23182 23203
+ 549 23027
+ 23019 6815
= 23205 23206
+ 720 8
+ 5 7385
= 23208 23209
all 23210
spec 34 542 3142
spec 23211 1011 23212
spec 23207 7769 23213
subst 23197 23198 23128 23204 23214
= 22865 6815
= 22864 1
* 549 22926
* 720 2658
= 23219 1
+ 1648 7130
+ 22880 10440
= 23222 1
+ 1011 7130
+ 23019 10440
= 23225 23027
refl 23224
law 23227
subst 23226 7130 7769 23184 23228
+ 1 10440
= 23222 23230
refl 23221
law 23232
subst 23231 1648 1011 23055 23233
subst 23223 23224 23193 23229 23234
* 720 25
+ 22880 862
= 23236 23237
spec 22955 5 22956
spec 23238 127 23239
subst 23220 23221 23193 23235 23240
= 22864 862
spec 9515 5 9516
refl 22871
law 23244
subst 23242 150 22926 23243 23245
subst 23217 23218 23193 23241 23246
refl 22872
law 23248
subst 23216 22871 23193 23247 23249
subst 22877 23194 23128 23215 23250
subst 22877 23128 22878 23192 23251
subst 22877 22878 22874 23126 23252
mp 22875 22876 23253
intro 23254
mp 22869 22870 23255
intro 23256
mp 22863 3142 23257
intro 23258
gen 23259
mp 22540 3142 23260
intro 23261
dne 23262
mp 22855 3142 23263
intro 23264
gen 23265
mp 22543 3142 23266
intro 23267
dne 23268
mp 22848 3142 23269
intro 23270
gen 23271
mp 1198 3142 23272
intro 23273
dne 23274
mp 22841 3142 23275
intro 23276
gen 23277
mp 1201 3142 23278
intro 23279
dne 23280
intro 23281
intro 23282
gen 23283
gen 23284
gen 23285
gen 23286
mp 1224 22834 23287
intro 23288
+ 127 161
= 1227 23290
imp 23291 89
all 23292
imp 23293 89
= 1227 161
imp 23295 89
all 23296
imp 23297 89
= 1194 6508
imp 23299 89
all 23300
imp 23301 89
= 1194 142
imp 23303 89
all 23304
imp 23305 89
imp 23302 23306
imp 7738 23307
= 2129 18
imp 23309 89
all 23310
imp 23311 89
= 2129 17
imp 23313 89
all 23314
imp 23315 89
imp 23312 23316
imp 7853 23317
all 23318
spec 1174 127 3142
spec 23319 17 23320
spec 23308 163 23321
= 163 163
spec 23296 5 3142
refl 163
law 23325
mp 23323 23324 23326
intro 23327
mp 23298 23322 23328
= 268 1176
spec 23292 1 3142
= 1 23290
refl 1176
law 23333
subst 23332 1176 1177 3142 23334
+ 0 1225
= 1 23336
= 23336 1
+ 0 1461
spec 3 1461 3142
= 23336 2
refl 1177
law 23342
subst 23341 268 1461 8473 23343
subst 23338 23339 1461 23340 23344
subst 23337 1177 1461 23345 23343
subst 7510 1461 1177 23346 8473
subst 7510 1177 1176 23335 23347
mp 23330 23331 23348
intro 23349
mp 23294 23329 23350
mp 1252 3142 23351
intro 23352
gen 23353
mp 1180 3142 23354
intro 23355
dne 23356
mp 272 3142 23357
intro 23358
gen 23359
mp 1183 3142 23360
intro 23361
dne 23362
intro 23363
gen 23364
gen 23365
mp 1191 23289 23366
intro 23367
+ 5 17
= 268 23369
imp 23370 89
all 23371
imp 23372 89
= 1227 18
imp 23374 89
all 23375
imp 23376 89
imp 23377 2699
imp 12965 23378
= 1194 18
imp 23380 89
all 23381
imp 23382 89
imp 23383 7738
imp 8123 23384
all 23385
spec 1169 17 3142
spec 23386 1 23387
spec 23379 5 23388
mp 1165 23389 3142
spec 13696 1 13697
subst 2699 8 13 23391 3142
mp 23373 23390 23392
intro 23393
intro 23394
gen 23395
gen 23396
gen 23397
mp 1175 23368 23398
intro 23399
= 1227 2679
imp 23401 89
all 23402
+ 9892 1
= 23404 142
imp 23405 89
all 23406
imp 23407 89
spec 102 142 3142
subst 7853 0 17 4277 23409
intro 23410
spec 1156 17 3142
+ 0 142
= 10056 23413
imp 23414 89
all 23415
imp 23416 89
+ 0 5
= 10059 23418
imp 23419 89
all 23420
imp 23421 89
imp 23422 16833
+ 505 1
= 23424 18
imp 23425 89
all 23426
imp 23427 89
imp 23428 4175
all 23429
spec 181 17 3142
spec 23430 0 23431
spec 23423 127 23432
= 23404 23413
imp 23434 89
all 23435
imp 23436 89
= 10056 9892
imp 23438 89
all 23439
imp 23440 89
+ 10003 1
= 23442 2197
imp 23443 89
all 23444
imp 23445 89
+ 2197 1
= 23447 5
imp 23448 89
all 23449
imp 23450 89
= 23442 5
imp 23452 89
all 23453
imp 23454 89
imp 23451 23455
imp 23446 23456
+ 0 127
+ 394 542
+ 23459 1
= 23460 17
imp 23461 89
all 23462
imp 23463 89
= 23460 5
imp 23465 89
all 23466
imp 23467 89
imp 123 23468
imp 23464 23469
all 23470
spec 140 2660 3142
spec 23471 2679 23472
spec 23457 23458 23473
= 2660 2679
= 9992 1
imp 23476 23455
spec 125 2660 3142
spec 23477 2679 23478
= 1 9892
spec 9515 17 9516
refl 2679
law 23482
subst 23480 2679 2660 23481 23483
mp 23475 23479 23484
mp 23441 23474 23485
= 143 23413
imp 23487 89
all 23488
imp 23489 89
= 23447 394
imp 23491 89
all 23492
imp 23493 89
imp 4179 23451
imp 23494 23495
+ 13879 1
= 23497 17
imp 23498 89
all 23499
imp 23500 89
= 23497 5
imp 23502 89
all 23503
imp 23504 89
imp 123 23505
imp 23501 23506
all 23507
spec 140 2679 3142
spec 23508 127 23509
spec 23496 23458 23510
mp 23408 23511 3142
= 127 23458
imp 18307 4179
spec 125 127 3142
spec 23514 23458 23515
= 1 23413
spec 3 127 3142
refl 23458
law 23519
subst 23517 23458 127 23518 23520
mp 23513 23516 23521
mp 23490 23512 23522
mp 23437 23486 23523
mp 23417 23433 23524
mp 16801 23412 23525
mp 1104 23411 23526
intro 23527
= 21886 142
imp 23529 89
all 23530
imp 23531 89
= 23404 1192
imp 23533 89
all 23534
imp 23535 89
= 23447 8186
imp 23537 89
all 23538
imp 23539 89
= 11853 5
imp 23541 89
all 23542
imp 23543 89
imp 23544 23451
imp 23540 23545
spec 23508 1227 23509
spec 23546 127 23547
= 2679 1227
= 9892 1
imp 23550 23451
spec 125 2679 3142
spec 23551 1227 23552
= 1 1192
refl 1227
law 23555
subst 23554 1227 2679 3142 23556
mp 23549 23553 23557
mp 23536 23548 23558
= 10622 142
imp 23560 89
all 23561
imp 23562 89
= 21886 7350
imp 23564 89
all 23565
imp 23566 89
= 11853 7089
imp 23568 89
all 23569
imp 23570 89
+ 7089 1
= 23572 5
imp 23573 89
all 23574
imp 23575 89
imp 23576 23544
imp 23571 23577
+ 7130 1
= 23579 17
imp 23580 89
all 23581
imp 23582 89
= 23579 5
imp 23584 89
all 23585
imp 23586 89
imp 123 23587
imp 23583 23588
all 23589
spec 140 1227 3142
spec 23590 1225 23591
spec 23578 127 23592
imp 7310 89
all 23594
imp 23595 89
= 11853 2127
imp 23597 89
all 23598
imp 23599 89
imp 123 23600
imp 23596 23601
= 6815 549
imp 23603 89
all 23604
imp 23605 89
+ 14418 1
= 23607 1648
imp 23608 89
all 23609
imp 23610 89
imp 123 23611
imp 23606 23612
all 23613
= 7385 127
imp 23615 89
all 23616
imp 23617 89
+ 22880 1
= 23619 163
imp 23620 89
all 23621
imp 23622 89
imp 123 23623
imp 23618 23624
all 23625
all 23626
spec 172 142 3142
spec 23627 142 23628
spec 23614 1 23629
spec 23602 5 23630
spec 107 142 3142
mp 11841 23631 23632
imp 302 294
spec 221 5 3142
spec 23634 1 23635
mp 215 23636 3142
mp 219 23633 23637
mp 23567 23593 23638
= 1225 127
= 7350 1
imp 23641 23576
spec 125 1225 3142
spec 23642 127 23643
mp 23640 23644 3142
mp 23563 23639 23645
mp 23532 23559 23646
mp 23408 23528 23647
mp 12969 3142 23648
intro 23649
= 2129 142
imp 23651 89
all 23652
imp 23653 89
spec 23652 1 3142
= 8869 9892
+ 1 2127
= 23657 9514
= 2127 142
imp 23658 23659
+ 1 14418
= 23661 13
= 14418 5
imp 23662 23663
all 23664
spec 46 1194 3142
spec 23665 127 23666
spec 23660 142 23667
= 2263 1
+ 7350 1194
+ 7089 2127
= 23671 1
* 394 25
* 542 150
= 23674 1
= 23674 2129
refl 23673
law 23677
subst 23676 25 5 3142 23678
subst 23675 1192 9892 3142 23679
= 1 23674
* 542 128
+ 7089 2129
= 23682 23683
* 549 8
+ 1648 1650
= 23685 23686
all 23687
spec 74 394 3142
spec 23688 17 23689
spec 23684 1 23690
subst 23681 23673 23670 23691 23678
subst 23672 23673 9892 23680 23692
= 2263 23657
= 1 7089
refl 7350
law 23696
subst 23695 7350 142 3142 23697
refl 8869
law 23699
subst 23694 142 7350 23698 23700
subst 23669 23670 9892 23693 23701
mp 23656 23668 23702
mp 12966 23655 23703
intro 23704
mp 23654 3142 23705
intro 23706
gen 23707
mp 122 3142 23708
intro 23709
dne 23710
mp 12969 3142 23711
intro 23712
mp 215 23650 23713
intro 23714
dne 23715
mp 12969 3142 23716
intro 23717
gen 23718
mp 23403 3142 23719
intro 23720
dne 23721
mp 12965 3142 23722
intro 23723
gen 23724
mp 271 3142 23725
intro 23726
dne 23727
intro 23728
intro 23729
gen 23730
gen 23731
gen 23732
mp 1170 23400 23733
intro 23734
spec 229 1 3142
spec 228 0 23736
mp 1155 23737 3142
mp 112 23738 10974
intro 23739
gen 23740
mp 1157 23735 23741
intro 23742
intro 8000
intro 23744
gen 23745
intro 23746
gen 23747
gen 23748
mp 1152 23743 23749
intro 23750
imp 1118 89
all 23752
imp 23753 89
imp 21678 89
all 23755
imp 23756 89
spec 23755 1 3142
imp 1281 21678
imp 1322 21703
all 23760
imp 21795 21729
all 23762
all 23763
spec 1122 127 3142
spec 23764 17 23765
spec 23761 5 23766
spec 23759 1 23767
mp 1094 23768 3142
mp 1118 23758 23769
intro 23770
mp 23757 3142 23771
intro 23772
gen 23773
mp 1096 3142 23774
intro 23775
dne 23776
mp 23754 3142 23777
intro 23778
gen 23779
mp 1099 22297 23780
intro 23781
dne 23782
mp 1141 3142 23783
intro 23784
imp 206 18805
+ 59 17
= 23787 17
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
imp 201 23792
imp 23793 89
imp 259 23794
imp 23795 89
imp 23786 23796
imp 23797 89
spec 1139 5 3142
mp 23786 3142 18812
mp 23795 23800 22360
intro 23801
mp 23798 23799 23802
intro 23803
mp 1141 3142 23804
intro 23805
mp 207 23785 23806
intro 23807
dne 23808
gen 23809
gen 23810
mp 1143 23751 23811
intro 23812
mp 1106 3142 22393
mp 453 3142 22387
spec 1109 5 3142
mp 1093 3142 21810
intro 23817
dne 23818
mp 1091 23816 23819
intro 23820
mp 1111 23815 23821
intro 23822
intro 23823
mp 1115 23814 23824
intro 23825
intro 23826
gen 23827
gen 23828
gen 23829
gen 23830
mp 1123 23813 23831
intro 23832
spec 367 1 3142
mp 259 23834 3142
imp 21593 89
all 23836
imp 23837 89
imp 21606 89
all 23839
imp 23840 89
subst 1125 5 208 3142 6513
+ 22106 5
= 23843 142
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
imp 10950 23848
imp 23849 89
imp 23850 89
all 23851
spec 330 1 3142
spec 329 17 23853
+ 7054 1
= 23855 394
imp 23856 89
imp 1848 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
all 23863
imp 23864 89
+ 598 1
= 23866 542
imp 23867 89
imp 17780 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
all 23874
imp 23875 89
spec 23874 1 3142
imp 616 23845
imp 23878 89
spec 23860 5 3142
mp 616 3142 3142
mp 23844 23881 3142
intro 23882
mp 23879 23880 23883
intro 23884
mp 23862 23877 23885
intro 23886
mp 23876 3142 23887
intro 23888
gen 23889
mp 23846 3142 23890
intro 23891
dne 23892
intro 23893
mp 23847 3142 3142
intro 23895
intro 23896
mp 23849 3142 23897
intro 23898
dne 23899
mp 23847 23894 23900
intro 23901
mp 10950 3142 3142
intro 23903
intro 23904
mp 23849 3142 23905
intro 23906
dne 23907
mp 10950 23902 23908
intro 23909
mp 23850 23910 3142
mp 23865 3142 23911
intro 23912
gen 23913
mp 23852 23854 23914
intro 23915
dne 23916
subst 23841 208 5 23842 23917
mp 23838 3142 23918
intro 23919
gen 23920
mp 211 23835 23921
intro 23922
dne 23923
intro 23924
gen 23925
gen 23926
mp 1103 23833 23927
intro 23928
imp 1430 89
all 23930
imp 23931 89
imp 1087 23932
all 23933
imp 1403 89
all 23935
imp 23936 89
ind 1087
spec 23935 51 3142
spec 1009 1 3142
mp 1009 23939 23940
intro 23941
mp 23937 23938 23942
imp 20813 89
all 23944
imp 23945 89
spec 23944 7854 3142
s 7741
+ 23948 1
= 23949 20291
imp 23950 89
all 23951
imp 23952 89
+ 20296 7741
= 17 23954
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
imp 23953 23959
imp 23960 89
imp 23961 89
imp 20778 23962
imp 23963 89
imp 23964 89
imp 804 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 1460 23973
s 7769
+ 23975 1
= 23976 1055
imp 23977 89
all 23978
imp 23979 89
+ 1060 7769
= 17 23981
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
imp 23980 23986
imp 23987 89
imp 23988 89
imp 20077 23989
imp 23990 89
imp 23991 89
imp 804 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 1532 24000
all 24001
spec 1083 17 3142
spec 24002 5 24003
spec 23974 1 24004
mp 1041 24005 3142
mp 1080 23947 24006
intro 24007
mp 23946 3142 24008
intro 24009
gen 24010
mp 1086 3142 24011
intro 24012
dne 24013
intro 24014
gen 24015
mp 23934 23943 24016
gen 24017
mp 1089 23929 24018
intro 24019
s 8034
+ 24021 1
= 24022 20291
imp 24023 89
all 24024
imp 24025 89
+ 20296 8034
= 17 24027
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
imp 24026 24032
imp 24033 89
imp 24034 89
imp 20778 24035
imp 24036 89
imp 24037 89
imp 804 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
all 24044
imp 24045 89
s 8138
+ 24047 1
= 24048 20873
imp 24049 89
all 24050
imp 24051 89
+ 20878 8138
= 17 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
imp 24052 24058
imp 24059 89
imp 24060 89
imp 20870 24061
imp 24062 89
imp 24063 89
imp 804 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 2074 355
imp 15905 24073
all 24074
all 24075
imp 24076 89
imp 24060 24077
imp 24078 89
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
all 24083
imp 15936 19012
all 24085
all 24086
imp 24087 89
imp 20978 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 17514 355
imp 713 24097
all 24098
all 24099
imp 24100 89
imp 709 24101
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
all 24109
all 24110
spec 745 5 3142
spec 24111 1 24112
spec 743 313 24113
spec 24096 2247 24114
s 9649
+ 24116 1
= 24117 20965
imp 24118 89
all 24119
imp 24120 89
+ 20970 9649
= 17 24122
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
imp 24121 24127
imp 24128 89
imp 24129 89
imp 20962 24130
imp 24131 89
imp 24132 89
imp 804 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 15971 2942
all 24142
all 24143
* 549 753
s 24145
+ 24146 1
s 2946
* 24148 5
s 24149
= 24147 24150
imp 24151 89
all 24152
imp 24153 89
* 1 24150
+ 24155 24145
= 17 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 24154 24161
imp 24162 89
imp 24163 89
imp 24144 24164
imp 24165 89
imp 24166 89
imp 804 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
= 127 797
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
imp 795 24180
imp 24181 89
= 394 821
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 819 24187
imp 24188 89
imp 15924 24189
imp 15936 24190
all 24191
all 24192
= 127 24122
imp 24194 89
all 24195
imp 24196 89
imp 24197 89
imp 24121 24198
imp 24199 89
imp 24200 89
imp 24193 24201
imp 24202 89
imp 24203 89
imp 24182 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
spec 24173 5 3142
spec 24207 1 3142
= 789 12178
imp 24212 89
all 24213
imp 24214 89
+ 16838 51
= 142 24216
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
imp 24215 24221
imp 24222 89
= 246 1042
imp 24224 89
all 24225
imp 24226 89
= 246 3462
imp 24228 89
all 24229
imp 24230 89
* 51 142
s 24232
= 7 24233
imp 24234 89
all 24235
imp 24236 89
* 1 24233
+ 24238 5
= 394 24239
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
imp 24237 24244
imp 24245 89
imp 24246 16820
imp 24231 24247
spec 24075 0 3142
spec 24248 51 24249
spec 250 394 3142
mp 24227 24250 24251
mp 24223 24252 3142
mp 804 3142 24253
* 813 394
s 24255
= 1505 24256
imp 24257 89
all 24258
imp 24259 89
* 1 24256
+ 24261 1503
= 542 24262
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 24260 24267
imp 24268 89
= 3714 2946
imp 24270 89
all 24271
imp 24272 89
= 2455 3983
imp 24274 89
all 24275
imp 24276 89
* 2454 542
s 24278
= 7 24279
imp 24280 89
all 24281
imp 24282 89
* 1 24279
+ 24284 5
= 549 24285
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24283 24290
imp 24291 89
* 2454 142
s 24293
= 7 24294
imp 24295 89
all 24296
imp 24297 89
* 1 24294
+ 24299 5
= 394 24300
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
imp 24298 24305
imp 24306 89
imp 24292 24307
imp 24277 24308
imp 729 2074
imp 15971 24310
all 24311
spec 24312 6 3142
spec 24309 22935 24313
= 2455 6
imp 24315 89
all 24316
imp 24317 89
imp 6546 24318
spec 190 6 3142
spec 24319 549 24320
mp 1617 24321 3142
mp 24273 24314 24322
= 812 24279
imp 24324 89
all 24325
imp 24326 89
+ 24284 810
= 549 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
imp 24327 24333
imp 24334 89
imp 1893 24335
imp 4701 24336
* 813 549
s 24338
= 2929 24339
imp 24340 89
all 24341
imp 24342 89
* 1 24339
+ 24344 2927
= 720 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
imp 24343 24350
imp 24351 89
imp 729 24352
imp 2925 24353
all 24354
spec 24355 5 3142
spec 24337 1 24356
mp 1617 24357 3142
all 24312
imp 17388 763
all 24360
all 24361
imp 654 1893
imp 15932 24363
imp 24362 24364
= 184 6713
imp 24366 89
all 24367
imp 24368 89
imp 1871 729
imp 24369 24370
all 24371
all 24372
imp 2074 729
imp 15971 24374
imp 24373 24375
all 24376
imp 15857 762
imp 541 24378
all 24379
all 24380
imp 558 762
imp 770 24382
imp 24381 24383
all 24384
all 24385
imp 16015 15748
imp 541 24387
all 24388
all 24389
imp 16095 1871
imp 770 24391
imp 24390 24392
all 24393
all 24394
all 24395
imp 16037 558
imp 541 24397
all 24398
all 24399
imp 777 15857
imp 770 24401
imp 24400 24402
all 24403
all 24404
all 24405
all 24406
= 3266 755
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
imp 752 24412
imp 24413 89
imp 24414 558
imp 541 24415
all 24416
all 24417
= 900 551
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 548 24423
imp 24424 89
imp 777 24425
imp 770 24426
imp 24418 24427
all 24428
all 24429
all 24430
all 24431
all 24432
spec 786 394 3142
spec 24433 142 24434
spec 24407 127 24435
spec 24396 17 24436
spec 24386 3462 24437
spec 24377 5 24438
spec 24365 1 24439
mp 24359 24440 3142
mp 15905 24441 3142
mp 355 24442 3142
mp 2074 24358 24443
mp 24269 24323 24444
intro 24445
mp 1617 24446 16533
mp 1517 3142 24447
intro 24448
* 17 809
s 24450
+ 24451 1
* 3708 142
s 24453
= 24452 24454
imp 24455 89
all 24456
imp 24457 89
* 1 24454
+ 24459 24450
= 394 24460
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 24458 24465
imp 24466 89
s 3983
* 24468 142
s 24469
= 812 24470
imp 24471 89
all 24472
imp 24473 89
* 1 24470
+ 24475 810
= 394 24476
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
imp 24474 24481
imp 24482 89
= 5232 19277
imp 24484 89
all 24485
imp 24486 89
+ 19282 549
= 142 24488
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
imp 24487 24493
imp 24494 89
= 5405 19304
imp 24496 89
all 24497
imp 24498 89
+ 19309 720
= 394 24500
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 24499 24505
imp 24506 89
imp 19329 22205
imp 24507 24508
spec 19361 542 19362
spec 24509 1 24510
* 2946 394
s 24512
= 5232 24513
imp 24514 89
all 24515
imp 24516 89
* 1 24513
+ 24518 549
= 542 24519
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
imp 24517 24524
imp 24525 89
* 3983 542
s 24527
= 7 24528
imp 24529 89
all 24530
imp 24531 89
* 1 24528
+ 24533 5
= 549 24534
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 24532 24539
imp 24540 89
imp 24541 19329
imp 18275 24542
spec 24312 549 3142
spec 24543 542 24544
mp 18270 24545 18299
mp 24526 24546 3142
mp 24495 24511 24547
mp 19290 24548 19366
subst 24483 542 1 24549 3142
subst 24467 549 5 16723 24550
mp 1517 3142 24551
intro 24552
mp 16309 24449 24553
intro 24554
dne 24555
intro 24556
intro 24557
gen 24558
gen 24559
mp 20870 3142 24560
mp 24060 24561 3142
intro 24562
mp 24063 24254 24563
intro 24564
mp 24066 24211 24565
intro 24566
mp 24209 24210 24567
intro 24568
intro 24569
mp 24076 3142 3142
intro 24571
intro 24572
mp 24078 3142 24573
intro 24574
dne 24575
mp 24076 24570 24576
intro 24577
mp 24060 3142 3142
intro 24579
intro 24580
mp 24078 3142 24581
intro 24582
dne 24583
mp 24060 24578 24584
intro 24585
mp 24079 24586 3142
mp 24175 3142 24587
intro 24588
gen 24589
mp 24081 3142 24590
intro 24591
dne 24592
mp 24141 3142 24593
intro 24594
gen 24595
mp 24084 24115 24596
intro 24597
dne 24598
intro 24599
mp 709 3142 3142
intro 24601
intro 24602
mp 1031 3142 24603
intro 24604
dne 24605
mp 709 24600 24606
intro 24607
mp 1029 3142 3142
intro 24609
intro 24610
mp 1031 3142 24611
intro 24612
dne 24613
mp 1029 24608 24614
intro 24615
mp 1032 3142 3142
intro 24617
intro 24618
mp 1034 3142 24619
intro 24620
dne 24621
mp 1032 24616 24622
intro 24623
mp 1034 3142 21465
intro 24625
dne 24626
mp 804 24624 24627
intro 24628
mp 1035 24629 3142
mp 24072 3142 24630
intro 24631
gen 24632
mp 1037 3142 24633
intro 24634
dne 24635
mp 24046 3142 24636
intro 24637
gen 24638
mp 1040 3142 24639
intro 24640
dne 24641
intro 24642
gen 24643
gen 24644
gen 24645
mp 1084 24020 24646
intro 24647
= 51 797
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 795 24653
imp 24654 89
= 51 348
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
imp 337 24660
imp 24661 89
s 8067
+ 24663 1
= 24664 815
imp 24665 89
all 24666
imp 24667 89
+ 820 8067
= 51 24669
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
imp 24668 24674
imp 24675 89
imp 24662 24676
imp 978 24677
all 24678
all 24679
imp 24655 89
imp 24680 24681
imp 24682 89
imp 24683 89
imp 24655 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
spec 1007 51 3142
s 2414
= 789 24691
imp 24692 89
all 24693
imp 24694 89
* 1 24691
+ 24696 51
= 51 24697
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 24695 24702
imp 24703 89
* 183 51
s 24705
= 7 24706
imp 24707 89
all 24708
imp 24709 89
* 1 24706
+ 24711 5
= 51 24712
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
imp 24710 24717
imp 24718 89
+ 12314 1
* 813 51
s 24721
= 24720 24722
imp 24723 89
all 24724
imp 24725 89
* 1 24722
+ 24727 8066
= 51 24728
imp 24729 89
all 24730
imp 24731 89
imp 24732 89
imp 24726 24733
imp 24734 89
imp 24719 24735
imp 978 24736
all 24737
all 24738
imp 24704 89
imp 24739 24740
imp 24741 89
imp 24742 89
imp 24704 24743
imp 24744 89
spec 24687 51 3142
= 11170 24691
spec 24693 0 3142
= 1 24691
= 24691 1
= 24691 208
refl 24691
law 24752
subst 24751 2414 51 11238 24753
subst 24750 788 11174 11190 24754
subst 24749 24691 11174 24755 24753
subst 11173 11174 24691 24756 11201
mp 24747 24748 24757
intro 24758
mp 24695 3142 24759
* 0 24691
+ 24761 51
= 51 24762
spec 24699 0 3142
= 1 24762
= 24762 1
+ 0 51
spec 3 51 3142
= 24762 11308
= 24761 1
* 0 11174
spec 49 11174 3142
= 24761 48
refl 24761
law 24774
subst 24773 24691 11174 24755 24775
subst 24770 24771 0 24772 24776
refl 24762
law 24778
subst 24769 24761 0 24777 24779
subst 24766 24767 51 24768 24780
subst 24765 24762 51 24781 24779
mp 24763 24764 24782
intro 24783
mp 24701 24760 24784
intro 24785
mp 24704 3142 24786
mp 24739 3142 18916
mp 24704 24788 24786
intro 24789
mp 24742 24787 24790
intro 24791
mp 24745 24746 24792
intro 24793
mp 24689 24690 24794
intro 24795
gen 24796
mp 1010 24648 24797
intro 24798
imp 10950 897
all 24800
imp 1844 960
all 24802
all 24803
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 24801 24810
imp 970 24811
all 24812
+ 313 1650
= 1649 24814
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 8200 880
all 24822
imp 24823 89
imp 2048 24824
imp 24825 89
imp 24826 89
imp 24821 24827
imp 24828 89
imp 24829 89
imp 13926 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
imp 10964 24838
all 24839
imp 355 3193
imp 978 24841
all 24842
all 24843
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 24840 24850
ind 970
imp 18871 894
imp 978 24853
all 24854
all 24855
imp 24856 89
all 24857
imp 24858 89
spec 24848 0 3142
imp 18894 24835
imp 978 24861
all 24862
all 24863
spec 24857 0 3142
mp 24864 24865 18916
intro 24866
mp 24859 24860 24867
intro 24868
intro 24869
mp 24851 24852 24870
imp 317 3196
spec 24872 1 3142
mp 10950 24873 18927
intro 24874
gen 24875
mp 899 3142 24876
imp 1046 3239
all 24878
all 24879
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
imp 355 6099
imp 15914 24887
all 24888
all 24889
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
all 24894
imp 24895 89
imp 14772 3188
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
all 24902
imp 959 89
all 24904
imp 24905 89
imp 1848 24906
spec 24907 17 3142
mp 18985 24908 18991
imp 355 4467
imp 15905 24910
all 24911
all 24912
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 355 4634
imp 15936 24920
all 24921
all 24922
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 355 4801
imp 15971 24930
all 24931
all 24932
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
all 24937
imp 24938 89
imp 15924 4634
imp 15936 24940
all 24941
all 24942
imp 24943 89
all 24944
imp 24945 89
spec 24937 5 3142
spec 24944 1 3142
imp 6767 4629
imp 24949 89
imp 24950 89
all 24951
imp 24952 89
imp 1707 24953
imp 4701 24954
imp 2925 4802
all 24956
spec 24957 5 3142
spec 24955 1 24958
mp 1617 24959 3142
mp 558 24960 19239
intro 24961
mp 1617 24962 16533
mp 4467 3142 24963
intro 24964
+ 591 4608
= 4607 24966
imp 24967 89
all 24968
imp 24969 89
imp 24970 89
all 24971
imp 24972 89
imp 4620 4672
all 24974
imp 24975 89
imp 16368 24976
imp 24977 89
imp 24978 89
imp 24973 24979
imp 24980 89
imp 24981 89
imp 6397 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 6709 4591
all 24988
all 24989
imp 24990 6729
imp 24991 89
imp 24992 89
imp 804 24993
imp 24994 89
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
all 24999
imp 25000 89
imp 25001 4629
imp 25002 89
imp 25003 89
all 25004
imp 25005 89
subst 25006 142 1 19367 3142
subst 24987 549 5 16723 25007
mp 4467 3142 25008
intro 25009
mp 16309 24965 25010
intro 25011
dne 25012
intro 25013
intro 25014
gen 25015
gen 25016
mp 24913 24948 25017
intro 25018
mp 24946 24947 25019
intro 25020
intro 25021
mp 19015 25022 19389
intro 25023
mp 1635 25024 19397
intro 25025
mp 19018 25026 3142
mp 24939 3142 25027
intro 25028
gen 25029
mp 19020 3142 25030
intro 25031
dne 25032
mp 24929 3142 25033
intro 25034
gen 25035
mp 19023 19074 25036
intro 25037
dne 25038
mp 24919 3142 25039
intro 25040
gen 25041
mp 24903 24909 25042
intro 25043
dne 25044
mp 24896 3142 25045
intro 25046
gen 25047
mp 965 3142 25048
intro 25049
dne 25050
mp 24886 3142 25051
intro 25052
gen 25053
mp 968 24877 25054
intro 25055
dne 25056
intro 25057
intro 25058
gen 25059
mp 24813 24871 25060
gen 25061
gen 25062
gen 25063
mp 974 24799 25064
intro 25065
imp 1707 89
all 25067
imp 762 89
all 25069
imp 25070 89
= 809 348
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
imp 337 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
all 25081
spec 365 542 3142
spec 25082 394 25083
spec 25071 5 25084
= 184 4540
imp 25086 89
all 25087
imp 25088 89
+ 4545 17
= 549 25090
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25089 25095
imp 25096 89
imp 4553 119
imp 25097 25098
* 593 549
s 25100
= 184 25101
imp 25102 89
all 25103
imp 25104 89
* 1 25101
+ 25106 17
= 720 25107
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 25105 25112
imp 25113 89
= 7 25101
imp 25115 89
all 25116
imp 25117 89
+ 25106 5
= 720 25119
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
imp 25118 25124
imp 25125 89
imp 25126 119
imp 25114 25127
all 25128
imp 15670 119
imp 17948 25130
all 25131
all 25132
= 809 492
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
imp 490 25138
imp 25139 89
= 809 647
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
imp 646 25145
imp 25146 89
imp 25147 119
imp 25140 25148
all 25149
all 25150
all 25151
spec 660 394 3142
spec 25152 142 25153
spec 25133 17 25154
spec 25129 1 25155
spec 25099 5 25156
imp 17892 4553
imp 3059 25158
imp 713 24370
all 25160
spec 25161 17 3142
spec 25159 1 25162
mp 2044 25163 3142
mp 1707 25164 3142
mp 2061 25157 25165
mp 21364 25166 3142
subst 17892 1 5 25167 3142
mp 16628 3142 25168
intro 25169
gen 25170
mp 25068 25085 25171
intro 25172
dne 25173
intro 25174
intro 25175
intro 25176
gen 25177
gen 25178
gen 25179
gen 25180
gen 25181
gen 25182
gen 25183
mp 787 25066 25184
intro 25185
imp 393 298
imp 259 25187
all 25188
+ 6509 1
= 25190 5
imp 25191 89
all 25192
imp 25193 89
imp 25194 89
imp 25189 25195
imp 25196 89
imp 25197 89
imp 259 25198
imp 25199 89
imp 25200 89
all 25201
+ 542 127
+ 25203 1
= 25204 5
imp 25205 89
all 25206
imp 25207 89
imp 25208 89
imp 301 25209
imp 25210 89
imp 25211 89
imp 259 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
spec 311 128 3142
spec 25217 5 25218
imp 1484 15822
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 729 680
imp 713 25228
all 25229
all 25230
imp 25231 89
all 25232
imp 7268 298
imp 259 25234
all 25235
imp 762 680
imp 808 25237
all 25238
all 25239
imp 25240 89
all 25241
imp 25242 89
imp 6812 25243
imp 25236 25244
imp 259 25245
imp 1871 680
imp 541 25247
all 25248
all 25249
imp 25250 89
all 25251
imp 25252 89
imp 6823 25253
imp 301 25254
imp 259 25255
all 25256
imp 16434 680
imp 541 25258
all 25259
all 25260
imp 25261 89
all 25262
imp 25263 89
imp 7393 25264
imp 301 25265
imp 259 25266
all 25267
all 25268
spec 693 142 3142
spec 25269 127 25270
spec 25257 17 25271
spec 25246 1 25272
mp 259 25273 3142
mp 25189 25274 3142
= 4171 6509
imp 25276 89
all 25277
imp 25278 89
= 6698 25203
imp 25280 89
all 25281
imp 25282 89
imp 25208 6812
imp 25283 25284
spec 6826 6508 6827
spec 25285 1 25286
= 6508 6508
spec 25277 5 3142
mp 25288 25289 6519
intro 25290
mp 25279 25287 25291
mp 25194 25292 3142
mp 4179 25275 25293
imp 3537 15834
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
s 12238
= 592 25303
imp 25304 89
all 25305
imp 25306 89
* 1 25303
+ 25308 142
= 5 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 25307 25314
imp 25315 89
= 142 2067
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 2065 25321
imp 25322 89
= 127 2067
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
imp 2065 25328
imp 25329 89
imp 25323 25330
imp 808 25331
all 25332
all 25333
imp 25334 89
imp 25316 25335
imp 25336 89
imp 25337 89
all 25338
imp 7268 446
imp 259 25340
all 25341
imp 22087 527
imp 259 25343
all 25344
= 184 17302
imp 25346 89
all 25347
imp 25348 89
+ 17307 17
= 5 25350
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
imp 25349 25355
imp 25356 89
= 394 551
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 548 25362
imp 25363 89
imp 25364 565
imp 1617 25365
all 25366
all 25367
imp 25368 89
imp 25357 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 294 25374
imp 25345 25375
imp 523 25376
imp 294 398
imp 259 25378
all 25379
= 5 21357
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
imp 21356 25385
imp 25386 89
= 542 722
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
imp 719 25392
imp 25393 89
= 127 722
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
imp 719 25399
imp 25400 89
imp 25394 25401
imp 541 25402
all 25403
all 25404
imp 25405 89
imp 25387 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 393 25411
imp 25380 25412
imp 389 25413
all 25414
spec 581 1 3142
spec 580 5 25416
spec 25415 127 25417
spec 25377 17 25418
mp 255 25419 3142
mp 25342 25420 3142
= 25204 17
imp 25422 89
all 25423
imp 25424 89
= 128 25203
imp 25426 89
all 25427
imp 25428 89
+ 549 142
= 143 25430
imp 25431 89
all 25432
imp 25433 89
+ 25430 1
= 25435 5
imp 25436 89
all 25437
imp 25438 89
imp 25439 665
imp 25434 25440
spec 4182 6509 4183
spec 25441 5 25442
= 6573 6509
spec 25427 394 3142
spec 20518 394 20519
mp 25444 25445 25446
intro 25447
mp 25429 25443 25448
mp 25425 25449 3142
mp 132 25421 25450
imp 3458 15858
all 25452
all 25453
imp 25454 89
imp 19695 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
spec 25461 1 3142
imp 762 25330
imp 808 25465
all 25466
all 25467
imp 25468 89
imp 25316 25469
imp 25470 89
spec 25297 17 3142
mp 25316 3142 3142
= 394 1886
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 1884 25478
imp 25479 89
= 142 1886
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 1884 25485
imp 25486 89
imp 25480 25487
imp 4330 25488
= 394 722
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 719 25494
imp 25495 89
imp 25394 25496
imp 3458 25497
all 25498
spec 25499 5 3142
spec 25489 1 25500
mp 808 25501 3142
imp 1741 25480
imp 4330 25503
imp 15857 25394
imp 3458 25505
all 25506
spec 25507 5 3142
spec 25504 1 25508
mp 808 25509 3142
mp 762 25510 3142
mp 25323 25502 25511
intro 25512
intro 25513
gen 25514
gen 25515
mp 25468 25473 25516
intro 25517
mp 25471 25472 25518
intro 25519
mp 25299 25464 25520
intro 25521
intro 25522
mp 25334 3142 3142
intro 25524
intro 25525
mp 25336 3142 25526
intro 25527
dne 25528
mp 25334 25523 25529
intro 25530
intro 25473
intro 25532
mp 25336 3142 25533
intro 25534
dne 25535
mp 25316 25531 25536
intro 25537
mp 25337 25538 3142
mp 25463 3142 25539
intro 25540
gen 25541
mp 25339 25451 25542
intro 25543
dne 25544
mp 25302 3142 25545
intro 25546
gen 25547
mp 25233 25294 25548
intro 25549
dne 25550
intro 25551
mp 25194 3142 3142
intro 25553
intro 25554
mp 25196 3142 25555
intro 25556
dne 25557
mp 25194 25552 25558
intro 25559
mp 25189 3142 3142
intro 25561
intro 25562
mp 25196 3142 25563
intro 25564
dne 25565
mp 25189 25560 25566
intro 25567
mp 25197 3142 3142
intro 25569
intro 25570
mp 25199 3142 25571
intro 25572
dne 25573
mp 25197 25568 25574
intro 25575
mp 25199 3142 10891
intro 25577
dne 25578
mp 259 25576 25579
intro 25580
mp 25200 25581 3142
mp 25227 3142 25582
intro 25583
gen 25584
mp 25202 25219 25585
intro 25586
dne 25587
gen 25588
gen 25589
gen 25590
gen 25591
mp 746 25186 25592
intro 25593
imp 729 25330
imp 2048 25595
all 25596
all 25597
imp 25598 89
all 25599
imp 25600 89
imp 294 25601
all 25602
spec 25602 5 3142
mp 8548 25604 8570
intro 25605
imp 16910 25595
all 25607
all 25608
imp 25609 89
all 25610
imp 25611 89
imp 453 25612
imp 25602 25613
all 25614
imp 978 681
all 25616
all 25617
imp 25618 89
all 25619
imp 25620 89
imp 6486 25621
ind 25602
imp 2074 18871
imp 978 25624
all 25625
all 25626
spec 25619 0 3142
mp 25627 25628 18916
intro 25629
intro 25630
mp 25622 25623 25631
mp 294 3142 3142
imp 762 565
imp 1844 25634
all 25635
all 25636
imp 25637 89
all 25638
imp 25639 89
imp 1893 89
all 25641
spec 18686 5 18699
imp 1871 25401
imp 1046 25644
all 25645
all 25646
imp 25647 89
all 25648
imp 25649 89
= 184 16396
imp 25651 89
all 25652
imp 25653 89
+ 16401 17
= 5 25655
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
imp 25654 25660
imp 25661 89
imp 25496 25401
imp 713 25663
all 25664
all 25665
imp 25666 89
imp 25662 25667
imp 25668 89
imp 25669 89
all 25670
imp 7268 1682
imp 259 25672
all 25673
* 593 542
s 25675
= 184 25676
imp 25677 89
all 25678
imp 25679 89
* 1 25676
+ 25681 17
= 5 25682
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 25680 25687
imp 25688 89
= 542 755
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 752 25694
imp 25695 89
= 127 755
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 752 25701
imp 25702 89
imp 25696 25703
imp 808 25704
all 25705
all 25706
imp 25707 89
imp 25689 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 7268 25713
imp 25674 25714
imp 3767 25715
imp 294 8200
imp 259 25717
all 25718
= 5 16621
imp 25720 89
all 25721
imp 25722 89
imp 25723 89
imp 16620 25724
imp 25725 89
= 549 1864
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
imp 1862 25731
imp 25732 89
= 127 1864
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
imp 1862 25738
imp 25739 89
imp 25733 25740
imp 541 25741
all 25742
all 25743
imp 25744 89
imp 25726 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 22087 25750
imp 25719 25751
imp 8734 25752
all 25753
imp 17487 565
imp 541 25755
all 25756
all 25757
imp 25758 89
imp 537 25759
imp 25760 89
imp 25761 89
all 25762
imp 25763 89
imp 294 25764
imp 530 25765
imp 523 25766
all 25767
all 25768
spec 581 5 3142
spec 25769 127 25770
spec 25754 17 25771
spec 25716 1 25772
mp 389 25773 3142
= 8 549
imp 25775 89
all 25776
imp 25777 89
imp 25778 1682
imp 259 25779
spec 25780 1 3142
mp 259 25781 3142
imp 4179 123
imp 7331 25783
spec 139 127 15485
spec 25784 394 25785
mp 393 25786 3142
mp 4028 25787 3142
mp 22087 25782 25788
intro 25789
intro 25790
gen 25791
mp 401 25774 25792
= 6815 142
imp 25794 89
all 25795
imp 25796 89
imp 7393 123
imp 16528 25798
spec 139 542 15485
spec 25799 127 25800
= 8 720
imp 25802 89
all 25803
imp 25804 89
imp 4720 25805
= 8 753
imp 25807 89
all 25808
imp 25809 89
imp 762 25810
all 25811
= 8 809
imp 25813 89
all 25814
imp 25815 89
imp 25078 25816
all 25817
all 25818
spec 586 542 3142
spec 25819 394 25820
spec 25812 17 25821
spec 25806 1 25822
mp 1893 25823 3142
mp 25778 25801 25824
mp 25797 25825 3142
mp 393 25793 25826
imp 15857 25703
imp 15914 25828
all 25829
all 25830
imp 25831 89
all 25832
imp 25833 89
spec 25832 1 3142
= 542 15663
imp 25836 89
all 25837
imp 25838 89
imp 25839 89
imp 15661 25840
imp 25841 89
= 142 15663
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
imp 15661 25847
imp 25848 89
imp 25842 25849
imp 6079 25850
= 394 1864
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 1862 25856
imp 25857 89
imp 25733 25858
imp 1617 25859
all 25860
spec 25861 5 3142
spec 25851 1 25862
mp 713 25863 3142
imp 16339 25842
imp 6079 25865
imp 16015 25733
imp 1617 25867
all 25868
spec 25869 5 3142
spec 25866 1 25870
mp 713 25871 3142
mp 1871 25872 3142
mp 25496 25864 25873
intro 25874
spec 16167 394 16168
spec 11126 394 11127
mp 1046 25877 3142
mp 6562 25876 25878
mp 17686 25879 3142
mp 713 25875 25880
mp 25401 3142 25881
intro 25882
* 6 720
s 25884
= 184 25885
imp 25886 89
all 25887
imp 25888 89
* 1 25885
+ 25890 17
= 142 25891
imp 25892 89
all 25893
imp 25894 89
imp 25895 89
imp 25889 25896
imp 25897 89
subst 1125 5 394 3142 6513
= 7 17728
imp 25900 89
all 25901
imp 25902 89
+ 17733 5
= 809 25904
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 25903 25909
imp 25910 89
* 3462 720
s 25912
= 7 25913
imp 25914 89
all 25915
imp 25916 89
* 1 25913
+ 25918 5
= 142 25919
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
imp 25917 25924
imp 25925 89
= 3525 17751
imp 25927 89
all 25928
imp 25929 89
+ 17756 394
= 2926 25931
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
imp 25930 25936
imp 25937 89
imp 17764 18307
imp 25938 25939
= 184 18241
imp 25941 89
all 25942
imp 25943 89
+ 18246 17
= 900 25945
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
imp 25944 25950
imp 25951 89
= 7 18241
imp 25953 89
all 25954
imp 25955 89
+ 18246 5
= 900 25957
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 25956 25962
imp 25963 89
imp 25964 119
imp 25952 25965
all 25966
= 184 16370
imp 25968 89
all 25969
imp 25970 89
+ 16375 17
= 3006 25972
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
imp 25971 25977
imp 25978 89
imp 16383 119
imp 25979 25980
all 25981
all 25982
= 3266 492
imp 25984 89
all 25985
imp 25986 89
imp 25987 89
imp 490 25988
imp 25989 89
= 3266 647
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 646 25995
imp 25996 89
imp 25997 119
imp 25990 25998
all 25999
all 26000
all 26001
spec 660 753 3142
spec 26002 720 26003
spec 25983 394 26004
spec 25967 127 26005
spec 25940 1 26006
mp 17741 26007 3142
mp 25911 26008 3142
subst 25926 127 1 26009 3142
intro 26010
= 184 16538
imp 26012 89
all 26013
imp 26014 89
+ 16543 17
= 2926 26016
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
imp 26015 26021
imp 26022 89
subst 6153 394 5 25899 6155
subst 26023 5 394 26024 3142
mp 25911 26011 26025
subst 25898 394 5 25899 26026
mp 25401 3142 26027
intro 26028
mp 17686 25883 26029
intro 26030
dne 26031
intro 26032
intro 26033
gen 26034
gen 26035
mp 25647 25835 26036
intro 26037
intro 26038
mp 25666 3142 3142
intro 26040
intro 26041
mp 25668 3142 26042
intro 26043
dne 26044
mp 25666 26039 26045
intro 26046
mp 25662 3142 3142
intro 26048
intro 26049
mp 25668 3142 26050
intro 26051
dne 26052
mp 25662 26047 26053
intro 26054
mp 25669 26055 3142
mp 25834 3142 26056
intro 26057
gen 26058
mp 25671 25827 26059
intro 26060
dne 26061
mp 25650 3142 26062
intro 26063
gen 26064
mp 25642 25643 26065
intro 26066
dne 26067
mp 25640 3142 26068
intro 26069
gen 26070
mp 25600 25633 26071
intro 26072
dne 26073
intro 26074
imp 201 123
imp 12727 26076
spec 139 208 15485
spec 26077 17 26078
spec 117 1 3142
mp 117 26079 26080
mp 453 26081 3142
mp 294 26075 26082
intro 26083
intro 26084
gen 26085
mp 25615 25632 26086
mp 25603 25606 26087
intro 26088
intro 26089
intro 26090
gen 26091
gen 26092
gen 26093
gen 26094
mp 694 25594 26095
intro 26096
+ 500 5
= 26098 394
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
imp 646 26103
imp 26104 89
+ 500 17
= 26106 394
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
imp 490 26111
imp 26112 89
= 695 16396
imp 26114 89
all 26115
imp 26116 89
* 16396 1
+ 26118 127
= 26119 542
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
imp 26117 26124
imp 26125 89
+ 26118 5
= 26127 542
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
imp 16400 26132
imp 26133 89
imp 26134 1324
imp 26126 26135
* 25676 1
+ 26137 17
= 26138 549
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
imp 25680 26143
imp 26144 89
= 7 25676
imp 26146 89
all 26147
imp 26148 89
+ 26137 5
= 26150 549
imp 26151 89
all 26152
imp 26153 89
imp 26154 89
imp 26149 26155
imp 26156 89
imp 26157 119
imp 26145 26158
all 26159
= 617 720
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 616 26165
imp 26166 89
= 319 720
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 317 26172
imp 26173 89
imp 26174 119
imp 26167 26175
all 26176
all 26177
spec 636 142 3142
spec 26178 332 26179
spec 26160 5 26180
spec 26136 1 26181
imp 16409 26134
* 544 1
+ 26184 5
= 26185 549
imp 26186 89
all 26187
imp 26188 89
imp 26189 89
imp 548 26190
imp 26191 89
imp 558 26192
all 26193
= 720 348
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 337 26199
imp 26200 89
= 339 720
imp 26202 89
all 26203
imp 26204 89
imp 26205 89
imp 337 26206
imp 26207 89
imp 26201 26208
all 26209
all 26210
spec 641 142 3142
spec 26211 127 26212
spec 26194 17 26213
spec 26183 5 26214
mp 499 26215 3142
mp 26113 26182 26216
spec 26183 1 26214
mp 654 26218 3142
mp 26105 26217 26219
intro 26220
intro 26221
gen 26222
gen 26223
gen 26224
gen 26225
gen 26226
mp 661 26097 26227
intro 26228
mp 337 3142 3142
intro 26230
intro 26231
mp 354 3142 26232
intro 26233
dne 26234
mp 337 3142 26235
mp 352 3142 3142
intro 26237
intro 26238
mp 354 3142 26239
intro 26240
dne 26241
spec 26108 1 3142
* 458 5
+ 26244 17
= 26245 1
subst 1708 142 348 3142 22208
= 26245 42
= 500 491
spec 66 333 3142
spec 26249 1 26250
refl 339
law 26252
subst 26248 338 347 26251 26253
subst 26246 348 142 26247 26254
mp 340 26243 26255
intro 26256
mp 26110 3142 26257
intro 26258
gen 26259
mp 351 26242 26260
intro 26261
dne 26262
mp 343 26236 26263
intro 26264
intro 26265
gen 26266
gen 26267
gen 26268
gen 26269
mp 642 26229 26270
intro 26271
imp 603 89
all 26273
+ 598 17
= 599 26275
= 9514 9492
imp 26277 1772
spec 22200 17 22201
spec 26278 598 26279
+ 11482 142
= 26281 1
* 593 1
+ 26283 127
+ 11482 127
= 26284 26285
= 592 1042
imp 26287 89
all 26288
imp 26289 89
+ 833 127
= 26291 542
+ 26283 142
= 26293 542
imp 26294 219
imp 26292 26295
imp 26290 26296
= 3525 3462
imp 26298 89
all 26299
imp 26300 89
+ 1621 142
= 26302 549
* 1042 1
+ 26304 394
= 26305 549
imp 26306 219
imp 26303 26307
imp 26301 26308
all 26309
= 5074 2946
imp 26311 89
all 26312
imp 26313 89
+ 3463 394
= 26315 720
* 3462 1
+ 26317 17
= 26318 720
imp 26319 219
imp 26316 26320
imp 26314 26321
all 26322
all 26323
= 592 3983
imp 26325 89
all 26326
imp 26327 89
+ 2947 127
= 26329 753
* 2946 1
+ 26331 17
= 26332 753
imp 26333 219
imp 26330 26334
imp 26328 26335
all 26336
all 26337
all 26338
all 22132
spec 611 394 3142
spec 26340 142 26341
spec 26339 17 26342
spec 26324 127 26343
spec 26310 1 26344
spec 26297 5 26345
mp 16972 26346 3142
mp 603 26347 3142
mp 600 26348 3142
mp 123 19959 26349
= 26281 542
= 26284 542
imp 26352 294
imp 26351 26353
imp 17229 26354
+ 1621 394
= 26356 549
+ 26304 142
= 26358 549
imp 26359 219
imp 26357 26360
imp 17233 26361
all 26362
= 5232 2946
imp 26364 89
all 26365
imp 26366 89
+ 3463 542
= 26368 720
imp 26369 26320
imp 26367 26370
all 26371
all 26372
spec 26339 127 26342
spec 26373 17 26374
spec 26363 5 26375
spec 26355 1 26376
mp 597 26377 3142
mp 600 26378 3142
mp 603 26379 3142
mp 219 26350 26380
subst 1125 5 1 26381 6513
subst 1775 1 5 26382 3797
refl 26275
law 26384
subst 26286 5 1 26383 26385
= 1 26291
refl 602
law 26388
subst 26387 602 394 3142 26389
subst 7302 602 26275 26386 26390
subst 26282 394 26275 26391 3142
mp 26276 26280 26392
mp 3096 3142 26393
intro 26394
gen 26395
mp 26274 3142 26396
intro 26397
dne 26398
mp 37 3142 26399
intro 26400
gen 26401
mp 620 3142 26402
intro 26403
dne 26404
intro 26405
mp 628 3142 3142
intro 26407
intro 26408
mp 630 3142 26409
intro 26410
dne 26411
mp 628 26406 26412
intro 26413
mp 317 3142 3142
intro 26415
intro 26416
mp 630 3142 26417
intro 26418
dne 26419
mp 317 26414 26420
intro 26421
mp 631 26422 3142
intro 26423
mp 621 3142 3142
intro 26425
intro 26426
mp 623 3142 26427
intro 26428
dne 26429
mp 621 26424 26430
intro 26431
intro 23881
intro 26433
mp 623 3142 26434
intro 26435
dne 26436
mp 616 26432 26437
intro 26438
mp 624 26439 3142
intro 26440
intro 26441
gen 26442
gen 26443
gen 26444
gen 26445
mp 637 26272 26446
intro 26447
s 26281
+ 26449 1
= 26450 26281
imp 26451 89
all 26452
imp 26453 89
spec 196 599 3142
+ 26291 1
= 26456 26281
imp 26457 89
all 26458
imp 26459 89
= 26450 26291
imp 26461 89
all 26462
imp 26463 89
+ 21391 394
s 26465
+ 26466 1
+ 11495 142
= 26467 26468
imp 26469 89
all 26470
imp 26471 89
+ 26468 1
= 26473 5
imp 26474 89
all 26475
imp 26476 89
= 26467 5
imp 26478 89
all 26479
imp 26480 89
imp 26477 26481
imp 26472 26482
* 3462 142
+ 26484 542
s 26485
+ 26486 1
= 26487 17
imp 26488 89
all 26489
imp 26490 89
= 26487 5
imp 26492 89
all 26493
imp 26494 89
imp 123 26495
imp 26491 26496
all 26497
s 599
spec 140 26499 3142
spec 26498 602 26500
spec 26483 599 26501
+ 11482 593
+ 26503 1
= 26504 26291
imp 26505 89
all 26506
imp 26507 89
= 26450 26503
imp 26509 89
all 26510
imp 26511 89
+ 21391 1042
= 26467 26513
imp 26514 89
all 26515
imp 26516 89
+ 26513 1
= 26518 5
imp 26519 89
all 26520
imp 26521 89
imp 26522 26481
imp 26517 26523
+ 598 591
spec 26498 26525 26500
spec 26524 602 26526
+ 11482 591
+ 26528 1
= 26529 26503
imp 26530 89
all 26531
imp 26532 89
= 26450 26528
imp 26534 89
all 26535
imp 26536 89
+ 21391 593
= 26467 26538
imp 26539 89
all 26540
imp 26541 89
+ 26538 1
= 26543 5
imp 26544 89
all 26545
imp 26546 89
imp 26547 26481
imp 26542 26548
+ 598 313
spec 26498 26550 26500
spec 26549 26525 26551
= 26499 26550
= 26449 1
imp 26554 26481
spec 125 26499 3142
spec 26555 26550 26556
= 1 26528
addS 598 127
law 26559
refl 26550
law 26561
subst 26558 26550 26499 26560 26562
mp 26553 26557 26563
mp 26537 26552 26564
= 11483 11482
imp 26566 89
all 26567
imp 26568 89
+ 21391 1
= 26570 21391
imp 26571 89
all 26572
imp 26573 89
+ 21391 5
= 26543 26575
imp 26576 89
all 26577
imp 26578 89
imp 7263 26579
imp 26574 26580
+ 26484 1
= 26582 26484
imp 26583 89
all 26584
imp 26585 89
+ 26484 17
+ 26587 1
+ 26484 5
= 26588 26589
imp 26590 89
all 26591
imp 26592 89
imp 123 26593
imp 26586 26594
all 26595
+ 24512 1
= 26597 127
imp 26598 89
all 26599
imp 26600 89
+ 24512 17
+ 26602 1
= 26603 150
imp 26604 89
all 26605
imp 26606 89
imp 123 26607
imp 26601 26608
all 26609
all 26610
spec 159 598 3142
spec 26611 598 26612
spec 26596 313 26613
spec 26581 591 26614
spec 107 598 3142
mp 26569 26615 26616
mp 597 26617 3142
mp 26533 26565 26618
mp 26512 26527 26619
+ 833 1
= 26621 26291
imp 26622 89
all 26623
imp 26624 89
= 26504 833
imp 26626 89
all 26627
imp 26628 89
= 26518 11495
imp 26630 89
all 26631
imp 26632 89
= 11496 5
imp 26634 89
all 26635
imp 26636 89
imp 26637 26522
imp 26633 26638
+ 26484 3462
+ 26640 1
= 26641 17
imp 26642 89
all 26643
imp 26644 89
= 26641 5
imp 26646 89
all 26647
imp 26648 89
imp 123 26649
imp 26645 26650
all 26651
spec 140 26525 3142
spec 26652 601 26653
spec 26639 602 26654
* 593 183
+ 26656 1
= 26657 833
imp 26658 89
all 26659
imp 26660 89
= 26504 26656
imp 26662 89
all 26663
imp 26664 89
* 1042 313
= 26518 26666
imp 26667 89
all 26668
imp 26669 89
+ 26666 1
= 26671 5
imp 26672 89
all 26673
imp 26674 89
imp 26675 26522
imp 26670 26676
* 591 6
spec 26652 26678 26653
spec 26677 601 26679
= 26525 26678
= 26503 1
imp 26682 26522
spec 125 26525 3142
spec 26683 26678 26684
= 1 26656
mulS 591 5
law 26687
refl 26678
law 26689
subst 26686 26678 26525 26688 26690
mp 26681 26685 26691
mp 26665 26680 26692
= 26671 1621
imp 26694 89
all 26695
imp 26696 89
imp 6546 26697
imp 17745 26698
= 12533 3463
imp 26700 89
all 26701
imp 26702 89
imp 123 26703
imp 17749 26704
all 26705
= 5405 127
imp 26707 89
all 26708
imp 26709 89
* 2946 17
+ 26711 1
= 26712 163
imp 26713 89
all 26714
imp 26715 89
imp 123 26716
imp 26710 26717
all 26718
all 26719
spec 172 591 3142
spec 26720 591 26721
spec 26706 6 26722
spec 26699 1 26723
mp 21390 26724 21424
mp 201 26725 3142
mp 26661 26693 26726
mp 26629 26655 26727
= 602 602
spec 26623 17 3142
mp 26729 26730 26389
intro 26731
mp 26625 26728 26732
mp 26508 26620 26733
mp 26464 26502 26734
= 602 599
= 26291 1
imp 26737 26477
spec 125 602 3142
spec 26738 599 26739
= 1 26281
refl 599
law 26742
subst 26741 599 394 3142 26743
subst 26737 394 599 26744 3142
mp 26736 26740 26745
mp 26460 26735 26746
mp 26454 26455 26747
intro 26748
mp 201 26749 15621
intro 26750
dne 26751
intro 26752
intro 26753
intro 26754
gen 26755
gen 26756
gen 26757
gen 26758
gen 26759
gen 26760
mp 612 26448 26761
intro 26762
mp 219 13044 23637
imp 1324 136
spec 125 5 3142
spec 26765 1 26766
subst 1775 1 5 3142 3797
mp 119 26767 26768
mp 123 3142 26769
intro 26770
mp 2373 26764 26771
intro 26772
gen 26773
gen 26774
mp 590 26763 26775
intro 26776
+ 5 347
= 26778 142
spec 7329 347 3142
* 5 458
+ 17 26781
= 26782 1
spec 13696 347 13697
subst 26783 348 142 26247 26784
mp 26779 26780 26785
intro 26786
mp 7331 3142 26787
intro 26788
gen 26789
mp 351 26242 26790
intro 26791
dne 26792
intro 26793
gen 26794
gen 26795
gen 26796
gen 26797
mp 587 26777 26798
intro 26799
* 2003 1
* 16396 17
s 26802
= 26801 26803
imp 26804 89
all 26805
imp 26806 89
imp 1276 26807
all 26808
imp 26809 89
all 26810
imp 219 398
imp 259 26812
all 26813
* 15679 1
* 1880 17
s 26816
= 26815 26817
imp 26818 89
all 26819
imp 26820 89
imp 453 26821
all 26822
imp 26823 89
all 26824
imp 26825 89
imp 26814 26826
imp 389 26827
spec 472 17 3142
spec 26828 5 26829
mp 523 26830 3142
mp 530 26831 3142
+ 16401 127
= 5 26833
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
imp 26117 26838
imp 26839 89
imp 729 25401
imp 713 26841
all 26842
all 26843
imp 26844 89
imp 26840 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
s 26244
* 457 394
+ 26852 17
* 26851 26853
+ 394 26854
= 26855 492
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
imp 490 26860
imp 26861 89
* 25676 127
s 26863
* 25675 549
+ 26865 142
* 26864 26866
+ 549 26867
= 26868 551
imp 26869 89
all 26870
imp 26871 89
imp 26872 89
imp 548 26873
imp 26874 89
imp 558 26875
imp 541 26876
all 26877
all 26878
imp 26879 89
imp 26862 26880
imp 26881 89
s 338
* 332 142
+ 26884 5
* 26883 26885
+ 142 26886
spec 26848 26887 3142
= 25 457
imp 26889 89
all 26890
imp 26891 89
spec 6567 332 6568
= 143 457
imp 26894 89
all 26895
imp 26896 89
imp 4179 136
imp 3975 26898
spec 15497 127 15498
spec 26899 332 26900
mp 1799 26901 3142
+ 24232 1
= 26903 457
imp 26904 89
all 26905
imp 26906 89
= 143 24232
imp 26908 89
all 26909
imp 26910 89
* 51 394
= 4171 26912
imp 26913 89
all 26914
imp 26915 89
+ 26912 1
= 26917 5
imp 26918 89
all 26919
imp 26920 89
imp 26921 4179
imp 26916 26922
spec 7291 12177 7292
spec 26923 332 26924
= 127 12177
spec 23514 12177 23515
= 1 24232
spec 56 127 3142
refl 12177
law 26930
subst 26928 12177 127 26929 26931
mp 26926 26927 26932
mp 26911 26925 26933
= 26917 598
imp 26935 89
all 26936
imp 26937 89
imp 4179 26938
imp 22051 26939
= 246 593
imp 26941 89
all 26942
imp 26943 89
+ 12117 1
= 26945 833
imp 26946 89
all 26947
imp 26948 89
imp 123 26949
imp 26944 26950
all 26951
= 26945 163
imp 26953 89
all 26954
imp 26955 89
imp 123 26956
imp 523 26957
all 26958
all 26959
spec 172 51 3142
spec 26960 183 26961
spec 26952 127 26962
spec 26940 127 26963
spec 250 17 3142
mp 22047 26964 26965
spec 107 127 3142
mp 11832 26966 26967
mp 26907 26934 26968
mp 26897 26902 26969
mp 26892 26893 26970
mp 490 3142 26971
* 1 26885
+ 26973 142
* 26974 333
+ 26975 5
= 26887 26976
spec 26857 26974 3142
s 500
* 26979 26853
+ 394 26980
* 1 26853
+ 26982 394
* 26983 458
+ 26984 17
= 26981 26985
s 26118
* 16395 542
+ 26988 5
* 26987 26989
+ 542 26990
* 1 26989
+ 26992 542
* 26993 16396
+ 26994 5
= 26991 26995
all 26996
s 26137
* 25675 17
+ 26999 5
* 26998 27000
+ 17 27001
* 1 27000
+ 27003 17
* 27004 25676
+ 27005 5
= 27002 27006
all 27007
all 27008
spec 485 332 3142
spec 27009 142 27010
spec 26997 5 27011
spec 26986 1 27012
mp 26977 26978 27013
intro 27014
mp 26859 26972 27015
intro 27016
mp 26862 3142 27017
= 26184 26867
imp 27019 89
all 27020
imp 27021 89
* 1694 1
= 27023 5
imp 27024 89
all 27025
imp 27026 89
+ 720 5
= 27028 16621
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 16620 27033
imp 27034 89
imp 27027 27035
imp 16628 27036
+ 26988 127
* 26803 27038
= 184 17879
imp 27040 89
all 27041
imp 27042 89
+ 17884 17
= 753 27044
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
imp 27043 27049
imp 27050 89
* 17879 1
= 27052 5
imp 27053 89
all 27054
imp 27055 89
+ 753 5
= 27057 27044
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 27043 27062
imp 27063 89
imp 27056 27064
imp 27051 27065
all 27066
= 184 1728
imp 27068 89
all 27069
imp 27070 89
+ 1733 17
= 809 27072
imp 27073 89
all 27074
imp 27075 89
imp 27076 89
imp 27071 27077
imp 27078 89
* 1728 1
= 27080 5
imp 27081 89
all 27082
imp 27083 89
+ 809 5
= 27085 27072
imp 27086 89
all 27087
imp 27088 89
imp 27089 89
imp 27071 27090
imp 27091 89
imp 27084 27092
imp 27079 27093
all 27094
all 27095
= 2926 492
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 490 27101
imp 27102 89
+ 2926 5
= 27104 492
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
imp 490 27109
imp 27110 89
imp 504 27111
imp 27103 27112
all 27113
all 27114
all 27115
spec 518 542 3142
spec 27116 394 27117
spec 27096 5 27118
spec 27067 1 27119
spec 27037 27039 27120
mp 558 27121 3142
= 26184 26864
imp 27123 89
all 27124
imp 27125 89
* 1042 549
s 27127
* 27128 142
s 27129
= 27023 27130
imp 27131 89
all 27132
imp 27133 89
* 27130 5
= 27023 27135
imp 27136 89
all 27137
imp 27138 89
imp 27134 27139
= 27052 17
imp 27141 89
all 27142
imp 27143 89
= 27052 69
imp 27145 89
all 27146
imp 27147 89
imp 27144 27148
all 27149
spec 279 2003 3142
spec 27150 26803 27151
spec 27140 27038 27152
* 15715 1
= 27154 27130
imp 27155 89
all 27156
imp 27157 89
imp 1991 27158
spec 27159 5 3142
mp 541 27160 3142
mp 27126 27153 27161
mp 27022 27122 27162
intro 27163
intro 27164
gen 27165
gen 27166
mp 26879 27018 27167
intro 27168
mp 26882 26888 27169
intro 27170
mp 26850 3142 27171
intro 27172
gen 27173
mp 26811 26832 27174
intro 27175
dne 27176
intro 27177
intro 27178
intro 27179
gen 27180
gen 27181
gen 27182
gen 27183
mp 582 26800 27184
intro 27185
mp 490 3142 3142
intro 27187
intro 27188
mp 498 3142 27189
intro 27190
dne 27191
mp 490 3142 27192
mp 496 3142 3142
intro 27194
intro 27195
mp 498 3142 27196
intro 27197
dne 27198
= 7308 26833
imp 27200 89
all 27201
imp 27202 89
= 26118 17
imp 27204 89
all 27205
+ 549 127
+ 25681 142
= 27207 27208
imp 27209 89
all 27210
imp 27211 89
* 8 16396
+ 27213 127
= 7308 27214
spec 27210 8 3142
* 18 25676
+ 27217 142
= 9492 27218
* 5 16396
+ 27220 127
subst 1742 542 27221 3142 3762
* 17 25676
+ 27223 142
+ 27224 1
= 27225 27218
* 25676 5
= 1 27227
refl 26118
law 27229
subst 27228 26118 17 3142 27230
subst 1105 17 26118 27231 4276
+ 27224 27227
= 27233 1
* 1 8109
* 5 8109
+ 979 127
+ 27236 27237
+ 5 27238
+ 8344 27239
+ 27235 27240
+ 1 27241
= 1 27218
= 27218 1
+ 27236 979
+ 5 27245
+ 8344 27246
+ 27235 27247
+ 1 27248
+ 27249 127
* 5 8175
* 17 8175
+ 27252 10098
+ 17 27253
+ 1361 27254
+ 27251 27255
+ 5 27256
+ 27257 142
= 27258 1
+ 27248 127
+ 1 27260
+ 27256 142
+ 5 27262
= 27263 8
= 27262 1
+ 27247 127
+ 27235 27266
+ 27255 142
+ 27251 27268
+ 27251 1
= 27269 27270
= 27268 1
+ 27246 127
+ 8344 27273
+ 27254 142
+ 1361 27275
= 27276 10036
= 27275 1
+ 27245 127
+ 5 27279
+ 27253 142
+ 17 27281
= 27282 25
+ 27253 1
+ 27252 10099
= 27284 27285
* 127 9442
+ 27287 5
+ 27288 1
+ 27287 8
= 27289 27290
all 27291
spec 23 27236 3142
spec 27292 979 27293
spec 27286 127 27294
refl 27280
law 27296
subst 27283 27279 27238 27295 27297
+ 27254 1
+ 17 27284
= 27299 27300
+ 127 8
= 174 27302
all 27303
spec 23 5 3142
spec 27304 27245 27305
spec 27301 127 27306
subst 27278 27280 27239 27298 27307
refl 27274
law 27309
subst 27277 27273 27239 27308 27310
+ 27255 1
+ 1361 27299
= 27312 27313
+ 15284 1
+ 15283 8
= 27315 27316
all 27317
spec 23 8344 3142
spec 27318 27246 27319
spec 27314 127 27320
subst 27272 27274 27240 27311 27321
refl 27267
law 27323
subst 27271 27266 27240 27322 27324
+ 27256 1
+ 27251 27312
= 27326 27327
* 17 9442
+ 27329 5
+ 27330 1
+ 27329 8
= 27331 27332
all 27333
spec 23 27235 3142
spec 27334 27247 27335
spec 27328 127 27336
subst 27265 27267 27241 27325 27337
refl 27261
law 27339
subst 27264 27260 27241 27338 27340
+ 27257 1
+ 5 27326
= 27342 27343
spec 23 1 3142
spec 22 27248 27345
spec 27344 127 27346
subst 27259 27261 27242 27341 27347
= 27218 9514
= 27217 1
+ 8109 394
+ 51 27351
* 13 27352
+ 8175 542
+ 51 27354
* 23369 27355
= 27356 1
+ 27235 8344
+ 1 27358
+ 27359 27246
+ 27251 1361
+ 5 27361
+ 27362 27254
= 27363 1
+ 27358 27246
+ 1 27365
+ 27361 27254
+ 5 27367
= 27368 8
+ 27361 1
+ 27251 10036
= 27370 27371
spec 27334 8344 27335
spec 27372 27246 27373
refl 27366
law 27375
subst 27369 27365 27248 27374 27376
+ 27362 1
+ 5 27370
= 27378 27379
spec 22 27358 27345
spec 27380 27246 27381
subst 27364 27366 27249 27377 27382
* 1 27352
* 5 27352
+ 27384 27385
* 5 27355
* 17 27355
+ 27387 27388
= 27389 1
+ 27359 27385
+ 27362 27388
= 27392 27378
= 27388 1
* 5 27351
+ 12795 27395
* 17 27354
+ 6603 27397
= 27398 1
+ 5 27395
+ 17 27397
= 27401 25
+ 8175 1
* 17 27403
+ 27252 70
= 27404 27405
spec 13716 8109 13717
spec 27406 394 27407
refl 27400
law 27409
subst 27402 27395 27245 27408 27410
+ 1 27397
= 27398 27412
refl 27396
law 27414
subst 27413 12795 5 10383 27415
subst 27399 27400 27246 27411 27416
spec 13715 27351 13718
subst 27394 27396 27246 27417 27418
refl 27391
law 27420
subst 27393 27385 27246 27419 27421
+ 1 27388
= 27389 27423
= 27387 1
* 1 27351
+ 52 27426
* 5 27354
+ 12795 27428
= 27429 1
+ 1 27426
+ 5 27428
= 27432 8
* 5 27403
+ 27251 59
= 27434 27435
spec 73 8109 12806
spec 27436 394 27437
refl 27431
law 27439
subst 27433 27426 27358 27438 27440
+ 1 27428
= 27429 27442
refl 27427
law 27444
subst 27443 52 1 12799 27445
subst 27430 27431 27359 27441 27446
spec 12805 27351 12807
subst 27425 27427 27359 27447 27448
refl 27386
law 27450
subst 27424 27384 27359 27449 27451
subst 27390 27391 27360 27422 27452
* 23369 1
+ 59 70
= 27454 27455
spec 80 1 3142
spec 79 5 27457
spec 27456 27352 27458
subst 27357 27386 27360 27453 27459
subst 27357 27360 27249 27383 27460
* 13 16396
* 23369 25676
= 27463 27454
= 25676 1
+ 27351 51
+ 27354 51
= 27467 1
+ 51 394
+ 8109 27469
+ 8175 246
+ 51 27403
= 27471 27472
+ 9442 8
+ 9442 1
+ 5 27475
= 27474 27476
all 27477
spec 34 8109 3142
spec 27478 51 27479
spec 27473 394 27480
+ 8109 20550
+ 542 51
+ 8175 27483
= 27484 27403
spec 7339 51 7340
refl 27482
law 27487
subst 27485 20550 27469 27486 27488
+ 27354 1
+ 8175 6698
= 27490 27491
+ 9442 5
+ 27493 1
= 27494 27474
all 27495
spec 23 8109 3142
spec 27496 394 27497
spec 27492 51 27498
subst 27468 27482 27470 27489 27499
subst 27468 27470 27352 27481 27500
s 27351
= 1 27467
+ 27351 0
s 27504
+ 27354 0
s 27506
= 27507 208
add0 27351
law 27509
refl 27505
law 27511
subst 27508 27504 27351 27510 27512
addS 27351 0
law 27514
subst 27468 27505 27502 27513 27515
refl 27466
law 27517
subst 27503 27466 27502 27516 27518
= 25676 208
= 25675 1
* 12447 394
* 27469 542
= 27523 1
+ 394 8109
spec 7339 8109 7340
+ 26912 8109
* 51 542
+ 27528 8175
+ 1 8175
= 27529 27530
spec 56 394 3142
refl 27527
law 27533
subst 27531 26912 394 27532 27534
* 27469 1
+ 55 1194
= 27536 27537
spec 11274 142 11275
spec 27538 394 27539
subst 27524 27527 27525 27535 27540
subst 27524 27525 27351 27526 27541
= 25675 10068
= 593 1
= 1 20550
= 20550 1
= 20153 208
refl 12480
law 27548
subst 27547 9955 142 6516 27549
addS 142 0
law 27551
subst 27546 12480 591 27550 27552
refl 12476
law 27554
subst 27545 12476 591 27553 27555
subst 27544 12476 12447 20553 27556
refl 16395
law 27558
subst 27543 591 12447 27557 27559
subst 27521 27522 27351 27542 27560
refl 16396
law 27562
subst 27520 16395 27351 27561 27563
subst 27465 27502 27466 27519 27564
subst 27465 27466 27352 27501 27565
refl 27462
law 27567
subst 27464 16396 27352 27566 27568
= 27217 25681
refl 27213
law 27571
subst 27570 8 13 23391 27572
subst 27350 27462 27353 27569 27573
subst 27350 27353 27249 27461 27574
refl 27214
law 27576
subst 27349 27213 27249 27575 27577
subst 27244 27250 27242 27348 27578
subst 27243 27214 27242 27579 27577
+ 27239 27359
+ 10098 142
+ 27252 27582
+ 17 27583
+ 27584 27362
= 27585 1
+ 8344 27238
+ 27235 27587
+ 1 27588
+ 5 27589
+ 1361 27583
+ 27251 27591
+ 5 27592
+ 17 27593
= 27594 1
+ 5 27588
+ 1 27596
+ 17 27592
+ 5 27598
= 27599 8
= 27598 1
+ 5 27587
+ 27235 27602
+ 17 27591
+ 27251 27604
= 27605 27270
+ 17 10036
+ 1361 25
= 27607 27608
+ 5 128
= 27302 27610
all 27611
spec 34 5 3142
spec 27612 8344 27613
spec 27609 27238 27614
refl 27603
law 27616
subst 27606 27602 27240 27615 27617
+ 17 27270
+ 27251 25
= 27619 27620
spec 27612 27235 27613
spec 27621 27587 27622
subst 27601 27603 27241 27618 27623
refl 27597
law 27625
subst 27600 27596 27241 27624 27626
spec 27612 1 27613
spec 32 27588 27628
subst 27595 27597 27242 27627 27629
+ 27238 27359
+ 5 27631
+ 27583 27362
+ 17 27633
= 27634 25
= 27633 1
+ 8344 27237
+ 27235 27637
+ 1 27638
+ 27236 27639
+ 1361 27582
+ 27251 27641
+ 5 27642
+ 27252 27643
= 27644 1
+ 27236 27638
+ 1 27646
+ 27252 27642
+ 5 27648
= 27649 8
= 27648 1
+ 27236 27637
+ 27235 27652
+ 27252 27641
+ 27251 27654
= 27655 27270
+ 27252 10036
+ 27252 1
+ 1361 27658
= 27657 27659
+ 27287 1
+ 5 27661
= 27290 27662
all 27663
spec 34 27236 3142
spec 27664 8344 27665
spec 27660 27237 27666
refl 27653
law 27668
subst 27656 27652 27587 27667 27669
+ 27252 27270
+ 27251 27658
= 27671 27672
spec 27664 27235 27665
spec 27673 27637 27674
subst 27651 27653 27588 27670 27675
refl 27647
law 27677
subst 27650 27646 27588 27676 27678
+ 27252 8
+ 5 27658
= 27680 27681
spec 27664 1 27665
spec 27682 27638 27683
subst 27645 27647 27589 27679 27684
+ 27237 27359
+ 27236 27686
+ 27582 27362
+ 27252 27688
= 27689 27658
= 27688 1
+ 27235 10034
+ 1 27692
+ 979 27693
+ 27251 14577
+ 5 27695
+ 10098 27696
= 27697 1
+ 979 27692
+ 1 27699
+ 10098 27695
+ 5 27701
= 27702 8
= 27701 1
+ 979 10034
+ 27235 27705
+ 10098 14577
+ 27251 27707
= 27708 27270
+ 10098 10036
+ 1361 10099
= 27710 27711
+ 7769 8
+ 7769 1
+ 5 27714
= 27713 27715
all 27716
spec 34 979 3142
spec 27717 8344 27718
spec 27712 127 27719
refl 27706
law 27721
subst 27709 27705 27637 27720 27722
+ 10098 27270
+ 27251 10099
= 27724 27725
spec 27717 27235 27718
spec 27726 10034 27727
subst 27704 27706 27638 27723 27728
refl 27700
law 27730
subst 27703 27699 27638 27729 27731
+ 10098 8
+ 5 10099
= 27733 27734
spec 27717 1 27718
spec 27735 27692 27736
subst 27698 27700 27639 27732 27737
+ 127 27359
+ 979 27739
+ 142 27362
+ 10098 27741
= 27742 10099
= 27741 1
+ 127 27358
+ 1 27745
+ 142 27361
+ 5 27747
= 27748 8
= 27747 1
+ 27235 10047
+ 27251 10049
= 27752 27270
refl 27751
law 27754
subst 27753 10047 10034 10052 27755
+ 142 27270
+ 27251 143
= 27757 27758
+ 394 8
+ 5 4171
= 27760 27761
all 27762
spec 34 127 3142
spec 27763 27235 27764
spec 27759 8344 27765
subst 27750 27751 27692 27756 27766
refl 27746
law 27768
subst 27749 27745 27692 27767 27769
spec 27763 1 27764
spec 10042 27358 27771
subst 27744 27746 27693 27770 27772
refl 27740
law 27774
subst 27743 27739 27693 27773 27775
+ 27582 1
+ 10098 143
= 27777 27778
+ 15332 1
= 27780 27713
all 27781
spec 23 979 3142
spec 27782 127 27783
spec 27779 27359 27784
subst 27691 27740 27694 27776 27785
subst 27691 27694 27639 27738 27786
refl 27687
law 27788
subst 27690 27686 27639 27787 27789
+ 27583 1
+ 27252 27777
= 27791 27792
spec 27292 27237 27293
spec 27793 27359 27794
subst 27636 27687 27640 27790 27795
subst 27636 27640 27589 27685 27796
refl 27632
law 27798
subst 27635 27631 27589 27797 27799
+ 27584 1
+ 17 27791
= 27801 27802
spec 27304 27238 27305
spec 27803 27359 27804
subst 27586 27632 27590 27800 27805
subst 27586 27590 27242 27630 27806
+ 27239 26118
+ 27584 27227
= 27809 27801
= 27227 1
* 27352 1
* 27355 5
= 27813 1
* 27351 1
+ 55 27815
* 27354 5
+ 790 27817
= 27818 1
+ 1 27815
+ 5 27817
= 27821 8
= 27817 1
+ 8397 1194
* 8175 5
+ 27825 2127
= 27826 1
+ 27235 1194
+ 27251 2127
= 27829 27270
refl 27828
law 27831
subst 27830 1194 8344 10071 27832
= 27826 23657
= 27825 1
* 142 8344
* 394 1361
= 27837 1
* 8370 394
* 979 1
* 5 1194
= 27840 27841
spec 85 142 8467
spec 27842 394 27843
* 1227 394
* 1192 542
= 27846 10068
spec 8345 1 8346
refl 27845
law 27849
subst 27847 1227 8370 27848 27850
= 1 27846
spec 12987 1 12988
spec 8382 394 27853
subst 27852 27845 27836 27854 27850
subst 27838 27845 27839 27851 27855
subst 27838 27839 27235 27844 27856
* 394 2127
= 27858 1194
refl 8398
law 27860
subst 27859 1194 8344 10071 27861
* 8175 1
* 394 2129
= 27863 27864
spec 12987 394 12988
spec 27865 1 27866
subst 27835 8398 27836 27862 27867
subst 27835 27836 27235 27857 27868
refl 27824
law 27870
subst 27834 8397 27235 27869 27871
subst 27827 27828 27358 27833 27872
* 27354 1
+ 27863 2129
= 27874 27875
* 27493 1
* 9442 1
+ 27878 59
= 27877 27879
all 27880
spec 80 8109 3142
spec 27881 394 27882
spec 27876 1 27883
subst 27823 27824 27358 27873 27884
refl 27820
law 27886
subst 27822 27815 27358 27885 27887
+ 1 27817
= 27818 27889
refl 27816
law 27891
subst 27890 55 1 12160 27892
subst 27819 27820 27359 27888 27893
* 27355 1
+ 55 27874
= 27895 27896
spec 11274 27351 11275
spec 27897 1 27898
subst 27814 27816 27359 27894 27899
= 27227 64
subst 27901 16396 27352 27566 27230
subst 27811 27812 27359 27900 27902
refl 27808
law 27904
subst 27810 26118 27359 27903 27905
+ 1 27227
= 27233 27907
= 27224 1
= 27224 9514
= 27223 1
= 27223 70
refl 27220
law 27913
subst 27912 16396 27352 27566 27914
subst 27911 27385 27246 27419 27915
refl 27221
law 27917
subst 27910 27220 27246 27916 27918
subst 27909 27273 27239 27308 27919
+ 27221 26118
refl 27921
law 27922
subst 27908 27221 27239 27920 27923
subst 27234 27808 27581 27906 27924
subst 27234 27581 27242 27807 27925
subst 27234 27242 27214 27580 27926
subst 27226 26118 17 27232 27927
subst 27219 27221 542 27222 27928
mp 27215 27216 27929
intro 27930
mp 27212 3142 27931
intro 27932
gen 27933
mp 27206 3142 27934
intro 27935
dne 27936
mp 27203 3142 27937
intro 27938
gen 27939
mp 495 27199 27940
intro 27941
dne 27942
mp 509 27193 27943
intro 27944
intro 27945
intro 27946
gen 27947
gen 27948
gen 27949
gen 27950
gen 27951
mp 519 27186 27952
intro 27953
* 696 1309
+ 127 27955
= 27956 1
* 17 11667
* 1 27958
+ 17 2249
+ 5 27960
+ 27959 27961
+ 8450 27962
+ 10757 27963
+ 64 27964
* 5 1309
+ 27966 127
* 27967 591
+ 27968 17
= 1 27969
= 27969 1
+ 27959 27960
+ 8450 27972
+ 10757 27973
+ 64 27974
+ 27975 5
* 127 11716
* 5 27977
+ 127 1600
+ 27978 27979
+ 8349 27980
+ 10676 27981
+ 7823 27982
+ 27983 17
= 27984 1
+ 27974 5
+ 64 27986
+ 27982 17
+ 7823 27988
+ 7823 1
= 27989 27990
= 27988 1
+ 27973 5
+ 10757 27993
+ 27981 17
+ 10676 27995
+ 10676 1
= 27996 27997
= 27995 1
+ 27972 5
+ 8450 28000
+ 27980 17
+ 8349 28002
+ 8349 1
= 28003 28004
= 28002 1
+ 27960 5
+ 27959 28007
+ 27979 17
+ 27978 28009
+ 27978 1
= 28010 28011
= 28009 1
+ 5 2249
+ 17 28014
+ 127 25
+ 17 128
= 28016 28017
spec 10043 5 10044
spec 28018 2249 28019
+ 2249 5
+ 17 28021
+ 1600 17
+ 127 28023
= 28024 128
spec 9522 5 9523
refl 28022
law 28027
subst 28025 28021 28014 28026 28028
+ 27979 1
+ 127 9423
= 28030 28031
spec 10061 2249 10062
spec 28032 5 28033
subst 28013 28022 28015 28029 28034
subst 28013 28015 27961 28020 28035
refl 28008
law 28037
subst 28012 28007 27961 28036 28038
+ 27980 1
+ 27978 28030
= 28040 28041
* 142 11813
* 17 28043
+ 28044 5
+ 28045 1
+ 28044 8
= 28046 28047
all 28048
spec 23 27959 3142
spec 28049 27960 28050
spec 28042 5 28051
subst 28006 28008 27962 28039 28052
refl 28001
law 28054
subst 28005 28000 27962 28053 28055
+ 27981 1
+ 8349 28040
= 28057 28058
* 17 8109
+ 28060 5
+ 28061 1
+ 28060 8
= 28062 28063
all 28064
spec 23 8450 3142
spec 28065 27972 28066
spec 28059 5 28067
subst 27999 28001 27963 28056 28068
refl 27994
law 28070
subst 27998 27993 27963 28069 28071
+ 27982 1
+ 10676 28057
= 28073 28074
* 17 1050
+ 28076 5
+ 28077 1
+ 28076 8
= 28078 28079
all 28080
spec 23 10757 3142
spec 28081 27973 28082
spec 28075 5 28083
subst 27992 27994 27964 28072 28084
refl 27987
law 28086
subst 27991 27986 27964 28085 28087
+ 27983 1
+ 7823 28073
= 28089 28090
+ 28021 1
+ 2249 8
= 28092 28093
all 28094
spec 23 64 3142
spec 28095 27974 28096
spec 28091 5 28097
subst 27985 27987 27965 28088 28098
= 27969 42
= 27968 1
+ 8450 17
+ 64 28102
* 28103 12445
+ 8349 127
+ 7823 28105
* 28106 12447
= 28107 1
+ 64 10757
+ 28109 27973
+ 7823 10676
+ 28111 1
+ 7823 27997
= 28112 28113
spec 28095 10757 28096
spec 28114 27973 28115
* 64 12445
* 28102 12445
+ 28117 28118
* 7823 12447
* 28105 12447
+ 28120 28121
= 28122 1
+ 28109 28118
+ 28111 28121
= 28125 28112
= 28121 1
+ 8450 27959
+ 28128 27960
+ 8349 27978
+ 28130 1
+ 8349 28011
= 28131 28132
spec 28065 27959 28066
spec 28133 27960 28134
* 8450 12445
* 17 12445
+ 28136 28137
* 8349 12447
* 127 12447
+ 28139 28140
= 28141 1
+ 28128 28137
+ 28130 28140
= 28144 28131
= 28140 1
+ 6603 2249
+ 6844 1600
= 28148 9498
refl 28147
law 28150
subst 28149 6603 17 6846 28151
* 127 246
+ 6844 268
= 28153 28154
spec 9509 51 9510
spec 28155 127 28156
subst 28146 28147 27960 28152 28157
refl 28143
law 28159
subst 28145 28137 27960 28158 28160
+ 1 28140
= 28141 28162
= 28139 1
* 8450 51
* 8450 127
+ 28165 28166
* 8349 51
* 8349 142
+ 28168 28169
= 28170 1
+ 8450 28166
+ 8349 28169
= 28173 28004
= 28169 1
* 2249 127
* 1 28176
* 1600 142
* 5 28178
= 28179 59
spec 8519 127 8520
refl 28177
law 28182
subst 28180 28176 27958 28181 28183
* 8349 1
* 5 8517
= 28185 28186
spec 85 2249 8467
spec 28187 127 28188
subst 28175 28177 27959 28184 28189
refl 28172
law 28191
subst 28174 28166 27959 28190 28192
+ 1 28169
= 28170 28194
spec 53 8450 3142
refl 28167
law 28197
subst 28195 28165 8450 28196 28198
subst 28171 28172 28128 28193 28199
* 8349 246
+ 28168 28185
= 28201 28202
* 28060 8
* 28060 5
* 28060 1
+ 28205 28206
= 28204 28207
all 28208
spec 74 8450 3142
spec 28209 51 28210
spec 28203 127 28211
subst 28164 28167 28128 28200 28212
refl 28138
law 28214
subst 28163 28136 28128 28213 28215
subst 28142 28143 28129 28161 28216
* 28105 1
+ 28185 268
= 28218 28219
* 28061 1
+ 28206 59
= 28221 28222
all 28223
spec 80 8450 3142
spec 28224 17 28225
spec 28220 12445 28226
subst 28127 28138 28129 28217 28227
subst 28127 28129 27973 28135 28228
refl 28124
law 28230
subst 28126 28118 27973 28229 28231
+ 1 28121
= 28122 28233
= 28120 1
* 64 51
+ 28236 10790
* 7823 51
+ 28238 10682
= 28239 1
+ 64 10790
+ 7823 10682
= 28242 27990
refl 28241
law 28244
subst 28243 10790 10757 10795 28245
+ 1 10682
= 28239 28247
spec 53 64 3142
refl 28237
law 28250
subst 28248 28236 64 28249 28251
subst 28240 28241 28109 28246 28252
* 7823 246
+ 28238 10791
= 28254 28255
* 2249 8
* 2249 5
+ 28258 8489
= 28257 28259
all 28260
spec 74 64 3142
spec 28261 51 28262
spec 28256 127 28263
subst 28235 28237 28109 28253 28264
refl 28119
law 28266
subst 28234 28117 28109 28265 28267
subst 28123 28124 28110 28232 28268
* 28106 1
+ 10791 28218
= 28270 28271
* 28021 1
+ 8489 59
= 28273 28274
all 28275
spec 80 64 3142
spec 28276 28102 28277
spec 28272 12445 28278
subst 28108 28119 28110 28269 28279
subst 28108 28110 27975 28116 28280
* 28103 313
* 28106 591
= 28283 28270
refl 28282
law 28285
subst 28284 313 12445 12493 28286
* 1 591
= 27968 28288
= 27967 1
+ 64 8450
+ 28291 17
+ 7823 8349
+ 28293 1
+ 7823 28004
= 28294 28295
spec 28095 8450 28096
spec 28296 17 28297
= 27967 9492
= 27966 1
* 1 28014
* 5 25
+ 7823 59
= 28302 28303
spec 73 5 12806
spec 28304 2249 28305
= 27966 59
= 1309 1
= 1309 42
refl 475
law 28310
subst 28309 378 2249 8459 28311
subst 28308 28021 28014 28026 28312
refl 478
law 28314
subst 28307 475 28014 28313 28315
subst 28300 28301 28291 28306 28316
refl 479
law 28318
subst 28299 478 28291 28317 28319
subst 28290 28292 28103 28298 28320
refl 480
law 28322
subst 28289 479 28103 28321 28323
subst 28101 28282 28104 28287 28324
subst 28101 28104 27975 28281 28325
refl 481
law 28327
subst 28100 480 27975 28326 28328
subst 27971 27976 27965 28099 28329
subst 27970 481 27965 28330 28328
+ 27959 28014
+ 8450 28332
+ 10757 28333
+ 64 28334
+ 17 28335
+ 17 1600
+ 27978 28337
+ 8349 28338
+ 10676 28339
+ 7823 28340
+ 127 28341
= 28342 1
+ 17 28334
+ 64 28344
+ 127 28340
+ 7823 28346
= 28347 27990
= 28346 1
+ 17 28333
+ 10757 28350
+ 127 28339
+ 10676 28352
= 28353 27997
= 28352 1
+ 17 28332
+ 8450 28356
+ 127 28338
+ 8349 28358
= 28359 28004
= 28358 1
+ 27959 28015
+ 127 28337
+ 27978 28363
= 28364 28011
refl 28362
law 28366
subst 28365 28015 27961 28020 28367
+ 127 28011
+ 27978 128
= 28369 28370
spec 10043 27959 10044
spec 28371 28014 28372
subst 28361 28362 27962 28368 28373
refl 28357
law 28375
subst 28360 28356 27962 28374 28376
+ 127 28004
+ 8349 128
= 28378 28379
spec 10043 8450 10044
spec 28380 28332 28381
subst 28355 28357 27963 28377 28382
refl 28351
law 28384
subst 28354 28350 27963 28383 28385
+ 127 27997
+ 10676 128
= 28387 28388
spec 10043 10757 10044
spec 28389 28333 28390
subst 28349 28351 27964 28386 28391
refl 28345
law 28393
subst 28348 28344 27964 28392 28394
+ 127 27990
+ 7823 128
= 28396 28397
spec 10043 64 10044
spec 28398 28334 28399
subst 28343 28345 27965 28395 28400
= 27956 128
= 27955 1
+ 1 1461
+ 51 28404
* 28405 28014
+ 5 8067
+ 51 28407
* 28408 28337
= 28409 1
+ 10757 28128
+ 64 28411
+ 28014 28412
+ 10676 28130
+ 7823 28414
+ 28337 28415
= 28416 1
+ 27959 2249
+ 8450 28418
+ 10757 28419
+ 64 28420
+ 5 28421
+ 27978 1600
+ 8349 28423
+ 10676 28424
+ 7823 28425
+ 17 28426
= 28427 1
+ 5 28420
+ 64 28429
+ 17 28425
+ 7823 28431
= 28432 27990
= 28431 1
+ 5 28419
+ 10757 28435
+ 17 28424
+ 10676 28437
= 28438 27997
= 28437 1
+ 5 28418
+ 8450 28441
+ 17 28423
+ 8349 28443
= 28444 28004
+ 17 28011
+ 27978 25
= 28446 28447
spec 27612 27959 27613
spec 28448 2249 28449
refl 28442
law 28451
subst 28445 28441 28332 28450 28452
+ 17 28004
+ 8349 25
= 28454 28455
spec 27612 8450 27613
spec 28456 28418 28457
subst 28440 28442 28333 28453 28458
refl 28436
law 28460
subst 28439 28435 28333 28459 28461
+ 17 27997
+ 10676 25
= 28463 28464
spec 27612 10757 27613
spec 28465 28419 28466
subst 28434 28436 28334 28462 28467
refl 28430
law 28469
subst 28433 28429 28334 28468 28470
+ 17 27990
+ 7823 25
= 28472 28473
spec 27612 64 27613
spec 28474 28420 28475
subst 28428 28430 28335 28471 28476
+ 2249 28412
+ 5 28478
+ 1600 28415
+ 17 28480
= 28481 25
= 28480 1
+ 2249 28411
+ 64 28484
+ 1600 28414
+ 7823 28486
= 28487 27990
= 28486 1
+ 2249 28128
+ 10757 28490
+ 1600 28130
+ 10676 28492
= 28493 27997
= 28492 1
+ 2249 27959
+ 8450 28496
+ 1600 27978
+ 8349 28498
= 28499 28004
spec 9522 27959 9523
refl 28497
law 28502
subst 28500 28496 28418 28501 28503
+ 1600 28004
+ 8349 9423
= 28505 28506
+ 8109 8
+ 5 9440
= 28508 28509
all 28510
spec 34 2249 3142
spec 28511 8450 28512
spec 28507 27959 28513
subst 28495 28497 28419 28504 28514
refl 28491
law 28516
subst 28494 28490 28419 28515 28517
+ 1600 27997
+ 10676 9423
= 28519 28520
spec 28511 10757 28512
spec 28521 28128 28522
subst 28489 28491 28420 28518 28523
refl 28485
law 28525
subst 28488 28484 28420 28524 28526
+ 1600 27990
+ 7823 9423
= 28528 28529
spec 28511 64 28512
spec 28530 28411 28531
subst 28483 28485 28421 28527 28532
refl 28479
law 28534
subst 28482 28478 28421 28533 28535
+ 28337 1
+ 17 9423
= 28537 28538
spec 27304 2249 27305
spec 28539 28412 28540
subst 28417 28479 28422 28536 28541
subst 28417 28422 28335 28477 28542
* 51 28014
* 28404 28014
+ 28544 28545
* 51 28337
* 28407 28337
+ 28547 28548
= 28549 1
+ 28014 28545
+ 28337 28548
= 28552 28537
= 28548 1
+ 10757 27959
+ 28291 28555
+ 10676 27978
+ 28293 28557
= 28558 1
+ 8450 28555
+ 64 28560
+ 8349 28557
+ 7823 28562
= 28563 27990
+ 8349 27997
+ 10676 28004
= 28565 28566
+ 28060 1
+ 5 28568
= 28063 28569
all 28570
spec 34 8450 3142
spec 28571 10757 28572
spec 28567 27959 28573
refl 28561
law 28575
subst 28564 28560 28411 28574 28576
spec 28296 28555 28297
subst 28559 28561 28412 28577 28578
* 1461 28014
+ 28301 28580
* 5 28337
* 8067 28337
+ 28582 28583
= 28584 1
+ 28291 28580
+ 28293 28583
= 28587 28294
= 28583 1
* 1461 2249
+ 10768 28590
* 8067 17
* 8067 1600
+ 28592 28593
= 28594 1
+ 10757 28590
+ 10676 28593
= 28597 27997
= 28593 1
* 127 2249
* 1 28600
* 142 1600
* 5 28602
= 28603 59
= 28602 1
* 378 127
* 1308 142
= 28607 8370
refl 28606
law 28609
subst 28608 378 2249 8459 28610
= 1 28607
* 142 268
= 8437 28613
spec 8383 17 8384
spec 28614 127 28615
subst 28612 28606 28600 28616 28610
subst 28605 28606 28176 28611 28617
subst 28605 28176 27958 28181 28618
refl 28601
law 28620
subst 28604 28600 27958 28619 28621
spec 8466 2249 8468
subst 28599 28601 27959 28622 28623
refl 28596
law 28625
subst 28598 28590 27959 28624 28626
+ 1 28593
= 28594 28628
= 28592 1
subst 28630 10762 10757 10767 10769
refl 28591
law 28632
subst 28629 10768 10757 28631 28633
subst 28595 28596 28555 28627 28634
* 8067 25
+ 28592 8464
= 28636 28637
* 2861 8
* 2861 5
* 2861 1
+ 28640 28641
= 28639 28642
all 28643
spec 74 1461 3142
spec 28644 5 28645
spec 28638 2249 28646
subst 28589 28591 28555 28635 28647
refl 28586
law 28649
subst 28588 28580 28555 28648 28650
+ 1 28583
= 28584 28652
refl 28581
law 28654
subst 28653 28301 28291 28306 28655
subst 28585 28586 28556 28651 28656
* 28407 1
+ 59 8464
= 28658 28659
spec 79 1461 27457
spec 28660 28014 28661
subst 28554 28581 28556 28657 28662
subst 28554 28556 28412 28579 28663
refl 28551
law 28665
subst 28553 28545 28412 28664 28666
+ 1 28548
= 28549 28668
= 28547 1
* 51 2249
+ 790 28671
* 51 1600
+ 12117 28673
= 28674 1
+ 5 28671
+ 17 28673
= 28677 25
spec 56 2249 3142
refl 28676
law 28680
subst 28678 28671 2249 28679 28681
+ 1 28673
= 28674 28683
refl 28672
law 28685
subst 28684 790 5 12461 28686
subst 28675 28676 28014 28682 28687
* 51 25
+ 12117 55
= 28689 28690
spec 11254 5 11255
spec 28691 2249 28692
subst 28670 28672 28014 28688 28693
refl 28546
law 28695
subst 28669 28544 28014 28694 28696
subst 28550 28551 28413 28667 28697
* 28408 1
+ 55 28658
= 28699 28700
spec 11274 28404 11275
spec 28701 28014 28702
subst 28410 28546 28413 28698 28703
subst 28410 28413 28335 28543 28704
* 28405 475
* 28408 1309
= 28707 28699
refl 28706
law 28709
subst 28708 475 28014 28313 28710
* 1 1309
= 27955 28712
= 696 1
+ 28404 51
+ 28407 51
= 28716 1
+ 51 1461
+ 1 28718
+ 5 246
= 28720 11222
spec 34 1 3142
spec 33 51 28722
spec 28721 1461 28723
+ 1461 51
+ 1 28725
+ 8067 51
+ 5 28727
= 28728 8
+ 8067 1
+ 1 8067
= 28730 28731
spec 15 1461 3142
spec 28732 51 28733
refl 28726
law 28735
subst 28729 28725 28718 28734 28736
+ 28407 1
+ 5 28730
= 28738 28739
spec 22 1461 27345
spec 28740 51 28741
subst 28717 28726 28719 28737 28742
subst 28717 28719 28405 28724 28743
s 28404
= 1 28716
+ 28404 0
s 28747
+ 28407 0
s 28749
= 28750 208
add0 28404
law 28752
refl 28748
law 28754
subst 28751 28747 28404 28753 28755
addS 28404 0
law 28757
subst 28717 28748 28745 28756 28758
refl 28715
law 28760
subst 28746 28715 28745 28759 28761
= 696 208
= 598 1
* 12445 1
* 12447 5
= 28766 1
+ 55 268
+ 790 1225
= 28769 1
+ 1 268
+ 5 1225
= 28772 8
refl 28771
law 28774
subst 28773 268 1461 8473 28775
+ 1 1225
= 28769 28777
refl 28768
law 28779
subst 28778 55 1 12160 28780
subst 28770 28771 28404 28776 28781
spec 12468 1 12469
subst 28767 28768 28404 28782 28783
= 598 64
refl 318
law 28786
subst 28785 313 12445 12493 28787
subst 28764 28765 28404 28784 28788
refl 474
law 28790
subst 28763 318 28404 28789 28791
subst 28714 28745 28715 28762 28792
subst 28714 28715 28405 28744 28793
refl 476
law 28795
subst 28713 474 28405 28794 28796
subst 28403 28706 28406 28711 28797
subst 28403 28406 28335 28705 28798
refl 477
law 28800
subst 28402 476 28335 28799 28801
subst 27957 28336 27965 28401 28802
subst 27957 27965 481 28331 28803
gen 28804
gen 28805
gen 28806
gen 28807
mp 486 27954 28808
intro 28809
imp 453 26807
all 28811
imp 28812 89
all 28813
imp 28814 89
imp 219 28815
all 28816
spec 28816 1 3142
mp 107 28818 12217
intro 28819
imp 317 26807
all 28821
imp 28822 89
all 28823
imp 28824 89
imp 409 28825
imp 28816 28826
all 28827
imp 10964 464
all 28829
imp 28830 89
all 28831
imp 28832 89
imp 112 28833
ind 28816
* 4302 1
* 333 0
s 28837
= 28836 28838
imp 28839 89
all 28840
imp 28841 89
imp 10964 28842
all 28843
spec 28831 0 3142
mp 28844 28845 10980
intro 28846
intro 28847
mp 28834 28835 28848
spec 26077 5 26078
mp 117 28850 26080
mp 409 28851 3142
mp 219 3142 28852
* 25676 17
s 28854
= 26815 28855
imp 28856 89
all 28857
imp 28858 89
imp 1848 28859
all 28860
imp 28861 89
all 28862
imp 28863 89
* 414 5
= 28865 26987
imp 28866 89
all 28867
imp 28868 89
imp 28869 89
all 28870
* 544 5
= 28872 26998
imp 28873 89
all 28874
imp 28875 89
imp 28876 89
all 28877
imp 28878 89
imp 1276 28879
imp 11832 28880
imp 25674 28881
imp 3767 28882
imp 22087 8200
imp 259 28884
all 28885
* 715 5
s 27023
= 28887 28888
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
imp 409 28895
imp 7331 28896
imp 28886 28897
imp 8734 28898
all 28899
imp 393 874
imp 259 28901
all 28902
* 748 5
* 15657 1
s 28905
= 28904 28906
imp 28907 89
all 28908
imp 28909 89
imp 28910 89
all 28911
imp 28912 89
imp 409 28913
imp 405 28914
imp 28903 28915
imp 3434 28916
all 28917
all 28918
spec 430 127 3142
spec 28919 17 28920
spec 28900 17 28921
spec 28883 5 28922
mp 389 28923 3142
mp 401 28924 3142
mp 8552 28925 11866
mp 770 28926 3142
* 27128 17
s 28928
= 27154 28929
imp 28930 89
all 28931
imp 28932 89
imp 17780 28933
all 28934
imp 28935 89
all 28936
imp 28937 89
* 25885 1
* 25913 17
s 28940
= 28939 28941
imp 28942 89
all 28943
imp 28944 89
imp 1967 28945
all 28946
imp 28947 89
all 28948
imp 28949 89
* 142 28929
+ 28951 17
* 27128 28952
s 28953
= 27154 28954
imp 28955 89
all 28956
imp 28957 89
imp 17780 28958
all 28959
* 17 26987
+ 28961 1
spec 28948 28962 3142
* 748 1
= 28964 5
imp 28965 89
all 28966
imp 28967 89
s 27227
* 26864 28969
* 127 28969
+ 28971 5
* 25676 28972
s 28973
= 1 28954
* 27128 1
s 28976
* 142 28977
+ 28978 1
* 27128 28979
s 28980
* 27130 28977
= 28981 28982
* 25913 1
s 28984
* 5 28985
+ 28986 1
* 25913 28987
s 28988
* 25913 5
s 28990
* 28991 28985
= 28989 28992
all 28993
spec 441 25676 3142
spec 28994 127 28995
spec 28983 5 28996
refl 28974
law 28998
subst 28975 28974 28970 28997 28999
* 27130 28929
= 27154 29001
imp 29002 89
all 29003
imp 29004 89
* 25913 394
s 29006
= 28964 29007
imp 29008 89
all 29009
imp 29010 89
* 29007 5
= 28964 29012
imp 29013 89
all 29014
imp 29015 89
imp 29011 29016
= 27080 17
imp 29018 89
all 29019
imp 29020 89
= 27080 69
imp 29022 89
all 29023
imp 29024 89
imp 29021 29025
all 29026
* 208 542
s 29028
spec 279 29029 3142
spec 29027 26864 29030
spec 29017 28969 29031
= 28939 29007
imp 29033 89
all 29034
imp 29035 89
imp 1991 29036
spec 29037 1 3142
spec 224 142 13043
mp 17780 17781 3142
mp 7268 29039 29040
mp 1896 29041 3142
mp 1317 29038 29042
mp 27158 29032 29043
mp 29005 3142 29044
intro 29045
* 25913 127
s 29047
* 29007 29048
= 28939 29049
imp 29050 89
all 29051
imp 29052 89
subst 1775 1 142 3142 3797
* 1042 720
s 29055
* 29056 1
= 29057 5
imp 29058 89
all 29059
imp 29060 89
* 28969 26864
= 1 29001
* 27130 1
* 1 27130
= 29064 29065
spec 66 26864 3142
spec 29066 28969 29067
refl 28970
law 29069
subst 29063 28970 29062 29068 29070
* 25101 1
= 29072 28929
imp 29073 89
all 29074
imp 29075 89
= 29057 29048
imp 29077 89
all 29078
imp 29079 89
* 29048 5
= 29057 29081
imp 29082 89
all 29083
imp 29084 89
imp 29080 29085
* 3462 753
s 29087
* 29088 1
= 29089 17
imp 29090 89
all 29091
imp 29092 89
= 29089 69
imp 29094 89
all 29095
imp 29096 89
imp 29093 29097
all 29098
spec 279 4540 3142
spec 29099 28969 29100
spec 29086 26864 29101
* 4540 17
= 29103 28969
spec 29074 17 3142
mp 29104 29105 3142
intro 29106
mp 29076 29102 29107
subst 29061 29062 28970 29071 29108
subst 29053 142 1 29054 29109
mp 29005 3142 29110
intro 29111
mp 1896 29046 29112
intro 29113
dne 29114
subst 28968 28970 28974 29000 29115
intro 29116
gen 29117
mp 28960 28963 29118
intro 29119
mp 28950 3142 29120
intro 29121
gen 29122
mp 28868 3142 29123
intro 29124
dne 29125
mp 28938 3142 29126
intro 29127
gen 29128
mp 28871 28927 29129
intro 29130
dne 29131
mp 28864 3142 29132
intro 29133
gen 29134
mp 28814 28853 29135
intro 29136
dne 29137
intro 29138
intro 29139
gen 29140
mp 28828 28849 29141
mp 28817 28820 29142
intro 29143
intro 29144
gen 29145
gen 29146
mp 473 28810 29147
intro 29148
* 17 12265
+ 29150 5
* 127 29151
s 29152
= 29153 1
* 5 2519
* 1 29155
+ 7854 7823
+ 29156 29157
+ 51 29158
s 378
* 29160 12265
= 1 29161
= 29161 1
+ 51 7823
+ 51 7854
* 29164 29165
+ 51 2249
* 29167 12299
= 29168 1
+ 29156 7823
+ 29165 29170
* 5 27958
+ 29172 2249
+ 12299 29173
= 29174 1
+ 7854 29170
+ 51 29176
+ 8066 29173
+ 51 29178
= 29179 246
+ 29172 1
+ 8066 29181
+ 8066 1
+ 29172 29183
= 29182 29184
+ 2247 8
+ 5 12303
= 29186 29187
all 29188
spec 34 7854 3142
spec 29189 29156 29190
spec 29185 7823 29191
refl 29177
law 29193
subst 29180 29176 29158 29192 29194
+ 12299 1
+ 51 29183
= 29196 29197
spec 11224 7854 11225
spec 29198 29170 29199
subst 29175 29177 29159 29195 29200
* 51 29165
* 7823 29165
+ 29202 29203
* 51 12299
* 2249 12299
+ 29205 29206
= 29207 1
+ 29165 29203
+ 12299 29206
= 29210 29196
= 29206 1
+ 7823 29156
+ 2249 1
+ 1 2249
= 29214 29215
spec 15 7823 3142
spec 29216 29156 29217
* 7823 7854
+ 28238 29219
* 2249 51
* 2249 8066
+ 29221 29222
= 29223 1
+ 7823 29219
+ 2249 29222
= 29226 29214
= 29222 1
* 1 2519
* 5 29229
* 5 11667
* 17 29231
= 29232 1
* 64 2519
spec 10793 2519 10794
* 59 2519
* 69 11667
* 1 11667
= 29237 29238
refl 29236
law 29240
subst 29239 59 64 7857 29241
= 1 29237
spec 84 2519 10802
subst 29243 29236 29230 29244 29241
subst 29233 29236 29234 29242 29245
subst 29233 29234 29156 29235 29246
* 17 7854
* 5 29248
* 127 8066
* 17 29250
= 29251 70
= 29250 1
* 7854 17
spec 8496 17 8497
* 70 17
* 163 127
= 29257 1461
refl 29256
law 29259
subst 29258 70 7854 7960 29260
= 1 29257
spec 8363 17 8507
subst 29262 29256 29248 29263 29260
subst 29253 29256 29254 29261 29264
subst 29253 29254 29229 29255 29265
refl 29249
law 29267
subst 29252 29248 29229 29266 29268
spec 10683 7854 10684
subst 29228 29249 29230 29269 29270
subst 29228 29230 29156 29247 29271
refl 29225
law 29273
subst 29227 29219 29156 29272 29274
+ 1 29222
= 29223 29276
spec 53 7823 3142
refl 29220
law 29279
subst 29277 28238 7823 29278 29280
subst 29224 29225 29213 29275 29281
* 2249 246
+ 29221 8489
= 29283 29284
* 1600 8
+ 8351 8517
= 29286 29287
all 29288
spec 74 7823 3142
spec 29289 51 29290
spec 29285 7854 29291
subst 29212 29220 29213 29282 29292
subst 29212 29213 29170 29218 29293
refl 29209
law 29295
subst 29211 29203 29170 29294 29296
+ 1 29206
= 29207 29298
= 29205 1
* 51 7854
+ 2414 29301
* 51 8066
+ 2414 29303
= 29304 1
+ 51 29301
+ 51 29303
= 29307 246
spec 56 7854 3142
refl 29306
law 29310
subst 29308 29301 7854 29309 29311
+ 1 29303
= 29304 29313
refl 29302
law 29315
subst 29314 2414 51 11238 29316
subst 29305 29306 29165 29312 29317
spec 11250 7854 11256
subst 29300 29302 29165 29318 29319
refl 29204
law 29321
subst 29299 29202 29165 29320 29322
subst 29208 29209 29171 29297 29323
* 29167 1
+ 55 8489
= 29325 29326
spec 11274 7823 11275
spec 29327 29165 29328
subst 29169 29204 29171 29324 29329
subst 29169 29171 29159 29201 29330
* 29164 432
* 29167 12265
= 29333 29325
= 12265 1
+ 7854 51
+ 1 8066
= 29183 29337
spec 15 7854 3142
spec 29338 51 29339
s 7854
= 1 12302
= 12302 1
+ 7854 0
s 29344
= 12319 208
add0 7854
law 29347
refl 29345
law 29349
subst 29346 29344 7854 29348 29350
addS 7854 0
law 29352
subst 29343 29345 29341 29351 29353
refl 29336
law 29355
subst 29342 29336 29341 29354 29356
= 12265 208
refl 432
law 29359
subst 29358 70 7854 7960 29360
subst 29335 29341 29336 29357 29361
subst 29335 29336 29165 29340 29362
refl 29332
law 29364
subst 29334 432 29165 29363 29365
* 1 12265
= 29161 29367
= 29160 1
+ 7823 51
spec 29216 51 29217
s 7823
+ 2249 51
= 1 29373
= 29373 1
+ 7823 0
s 29376
+ 2249 0
s 29378
= 29379 208
add0 7823
law 29381
refl 29377
law 29383
subst 29380 29376 7823 29382 29384
addS 7823 0
law 29386
subst 29375 29377 29372 29385 29387
refl 29370
law 29389
subst 29374 29370 29372 29388 29390
= 29160 208
refl 437
law 29393
subst 29392 69 7823 10689 29394
subst 29369 29372 29370 29391 29395
subst 29369 29370 29164 29371 29396
refl 438
law 29398
subst 29368 437 29164 29397 29399
subst 29163 29332 29166 29366 29400
subst 29163 29166 29159 29331 29401
subst 29162 438 29159 29402 29399
+ 29158 51
+ 8066 2249
+ 29172 29405
+ 29406 51
= 29407 1
+ 51 29157
+ 29156 29409
+ 29172 246
+ 51 29181
= 29411 29412
* 17 27977
+ 29414 8
+ 29414 1
+ 5 29416
= 29415 29417
all 29418
spec 34 29156 3142
spec 29419 51 29420
spec 29413 29157 29421
+ 29157 51
+ 29156 29423
+ 29405 51
+ 29172 29425
= 29426 29181
= 29425 1
+ 7854 29164
+ 8066 246
= 29430 29197
spec 29189 51 29190
spec 29431 7823 29432
+ 7854 29370
+ 8066 29373
= 29435 29183
refl 29434
law 29437
subst 29436 29370 29164 29371 29438
+ 29405 1
+ 8066 29214
= 29440 29441
+ 2247 5
+ 29443 1
= 29444 29186
all 29445
spec 23 7854 3142
spec 29446 7823 29447
spec 29442 51 29448
subst 29428 29434 29429 29439 29449
subst 29428 29429 29409 29433 29450
refl 29424
law 29452
subst 29427 29423 29409 29451 29453
+ 29406 1
+ 29172 29440
= 29455 29456
+ 29414 5
+ 29458 1
= 29459 29415
all 29460
spec 23 29156 3142
spec 29461 29157 29462
spec 29457 51 29463
subst 29408 29424 29410 29454 29464
subst 29408 29410 29159 29422 29465
s 29158
= 1 29407
+ 29158 0
s 29469
+ 29406 0
s 29471
= 29472 208
add0 29158
law 29474
refl 29470
law 29476
subst 29473 29469 29158 29475 29477
addS 29158 0
law 29479
subst 29408 29470 29467 29478 29480
refl 29404
law 29482
subst 29468 29404 29467 29481 29483
= 29153 208
= 29152 1
* 1 7823
+ 29487 5
+ 1 29488
* 17 29489
* 5 2249
+ 29491 17
+ 5 29492
* 127 29493
= 29494 1
* 17 29488
+ 70 29496
* 127 29492
+ 163 29498
= 29499 1
+ 7854 29496
+ 8066 29498
= 29502 29183
= 29498 1
* 17 29487
+ 29505 69
* 127 29491
+ 29507 378
= 29508 1
+ 29156 69
+ 29172 378
= 29511 29181
refl 29510
law 29513
subst 29512 69 7823 10689 29514
+ 1 378
= 29508 29516
= 29507 1
* 17 7823
* 1 29519
* 5 28600
= 29521 59
= 28600 1
* 7823 17
spec 10683 17 10684
* 69 17
= 28606 1461
refl 29526
law 29528
subst 29527 69 7823 10689 29529
= 1 28606
spec 10694 17 10695
subst 29531 29526 29519 29532 29529
subst 29523 29526 29524 29530 29533
subst 29523 29524 29155 29525 29534
refl 29520
law 29536
subst 29522 29519 29155 29535 29537
* 7854 7823
spec 8496 7823 8497
* 70 7823
* 163 2249
= 29542 8450
refl 29541
law 29544
subst 29543 70 7854 7960 29545
= 1 29542
spec 8363 7823 8507
subst 29547 29541 29505 29548 29545
subst 29518 29541 29539 29546 29549
subst 29518 29539 29520 29540 29550
subst 29518 29520 29156 29538 29551
refl 29506
law 29553
subst 29517 29505 29156 29552 29554
subst 29509 29510 29170 29515 29555
+ 29491 1
* 127 29557
+ 29507 268
= 29558 29559
spec 9509 29487 9510
spec 29560 5 29561
subst 29504 29506 29170 29556 29562
refl 29501
law 29564
subst 29503 29496 29170 29563 29565
+ 1 29498
= 29499 29567
refl 29497
law 29569
subst 29568 70 7854 7960 29570
subst 29500 29501 29176 29566 29571
spec 9505 29488 9511
subst 29495 29497 29176 29572 29573
subst 29495 29176 29158 29192 29574
= 29152 268
= 29151 1
+ 29488 1
+ 29492 5
= 29579 1
+ 29487 13
+ 29491 8
+ 5 29557
= 29582 29583
* 17 1600
+ 29585 8
+ 29585 1
+ 5 29587
= 29586 29588
all 29589
spec 34 29487 3142
spec 29590 1 29591
spec 29584 5 29592
+ 29487 8
+ 29491 18
= 29595 29557
refl 29594
law 29597
subst 29596 8 13 23391 29598
+ 29492 1
+ 29491 25
= 29600 29601
+ 29585 5
+ 29603 1
= 29604 29586
all 29605
spec 23 29487 3142
spec 29606 5 29607
spec 29602 1 29608
subst 29580 29594 29581 29599 29609
subst 29580 29581 29489 29593 29610
= 29151 13
= 29150 1
* 5 29165
* 17 12299
= 29615 1
+ 5 29487
spec 13696 29487 13697
* 5 7854
+ 12795 29619
* 17 8066
+ 6603 29621
= 29622 1
+ 5 29619
+ 17 29621
= 29625 25
= 29621 1
* 64 17
spec 10793 17 10794
* 59 17
* 69 127
= 29631 1461
refl 29630
law 29633
subst 29632 59 64 7857 29634
= 1 29631
spec 84 17 10802
subst 29636 29630 29619 29637 29634
subst 29627 29630 29628 29635 29638
subst 29627 29628 29487 29629 29639
refl 29624
law 29641
subst 29626 29619 29487 29640 29642
+ 1 29621
= 29622 29644
refl 29620
law 29646
subst 29645 12795 5 10383 29647
subst 29623 29624 29617 29643 29648
spec 13715 7854 13718
subst 29616 29620 29617 29649 29650
subst 29616 29617 29488 29618 29651
= 29150 70
refl 433
law 29654
subst 29653 432 29165 29363 29655
subst 29613 29614 29488 29652 29656
refl 434
law 29658
subst 29612 433 29488 29657 29659
subst 29577 29578 29489 29611 29660
refl 435
law 29662
subst 29576 434 29489 29661 29663
subst 29486 29490 29158 29575 29664
refl 436
law 29666
subst 29485 435 29158 29665 29667
subst 29154 29467 29404 29484 29668
subst 29154 29404 29159 29466 29669
subst 29154 29159 438 29403 29670
gen 29671
gen 29672
gen 29673
mp 442 29149 29674
intro 29675
* 1880 5
* 4540 1
s 29678
= 29677 29679
imp 29680 89
all 29681
imp 29682 89
imp 29683 89
all 29684
imp 29685 89
= 58 394
imp 29687 89
all 29688
spec 25673 208 3142
spec 250 1 3142
mp 250 29690 29691
spec 8658 127 8663
+ 208 5
= 29694 17
spec 451 5 3142
+ 6 17
= 29697 1
+ 51 13
+ 183 5
= 1 29700
= 29700 1
+ 20493 5
= 29703 1
+ 51 18
= 29705 246
refl 11222
law 29707
subst 29706 8 13 23391 29708
+ 20493 1
+ 51 25
= 29710 29711
spec 11224 5 11225
spec 29712 1 29713
subst 29704 11222 29699 29709 29714
= 29700 13
= 183 1
spec 13696 51 13697
= 1 20517
= 20517 1
= 20523 208
refl 12146
law 29722
subst 29721 9901 5 9904 29723
addS 5 0
law 29725
subst 29720 12146 6 29724 29726
refl 12142
law 29728
subst 29719 12142 6 29727 29729
subst 29717 12142 11220 29718 29730
refl 7
law 29732
subst 29716 6 11220 29731 29733
subst 29702 11221 29699 29715 29734
subst 29701 7 29699 29735 29733
+ 246 5
spec 11223 5 12782
= 29697 42
refl 29694
law 29740
subst 29739 208 246 12167 29741
subst 29698 29737 29699 29738 29742
subst 29698 29699 7 29736 29743
subst 29698 7 17 3142 29744
mp 29695 29696 29745
intro 29746
mp 453 29693 29747
mp 1795 29748 3142
mp 1276 29692 29749
* 4707 5
s 29072
= 29751 29752
imp 29753 89
all 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
* 1880 1
* 1879 1879
* 1879 29761
s 29762
= 29760 29763
imp 29764 89
all 29765
= 246 1879
imp 29767 89
all 29768
imp 29769 89
spec 376 410 3142
= 246 598
imp 29772 89
all 29773
imp 29774 89
imp 259 29775
imp 22051 29776
spec 266 183 3142
spec 29777 394 29778
mp 22047 29779 26965
mp 8734 29780 3142
mp 29770 29771 29781
* 18961 5
s 29057
= 29783 29784
imp 29785 89
all 29786
imp 29787 89
imp 29788 89
all 29789
imp 29790 89
* 591 4706
* 11999 29792
+ 29793 5
* 4707 29794
= 29795 29752
imp 29796 89
all 29797
imp 29798 89
* 313 1879
* 7054 29800
+ 29801 1
spec 29789 29802 3142
* 1880 29802
* 4540 29801
s 29805
= 29804 29806
spec 29797 29801 3142
= 29795 1
* 1880 29801
+ 29810 29760
* 4707 29793
+ 29812 29751
= 29813 1
+ 29810 29763
* 4706 4706
* 4706 29816
s 29817
+ 29812 29818
= 29819 1
* 543 29801
s 29821
+ 29810 29822
* 1693 29793
s 29824
+ 29812 29825
= 29826 1
+ 1880 543
* 29828 29801
s 29829
+ 4707 1693
* 29831 29793
s 29832
* 1 29793
s 29834
= 29833 29835
= 1 25101
= 25101 1
+ 313 183
* 29839 542
s 29840
+ 591 313
* 29842 549
s 29843
= 29844 1
+ 1879 543
s 29846
= 1 29831
+ 4707 1
+ 4706 1
s 29850
= 29849 29851
spec 11 1879 3142
spec 29852 543 29853
refl 29828
law 29855
subst 29848 29828 29847 29854 29856
= 29844 208
* 29842 1
+ 601 318
= 29859 29860
+ 593 5
* 29862 1
+ 26283 59
= 29863 29864
all 29865
spec 80 313 3142
spec 29866 183 29867
spec 29861 542 29868
refl 29841
law 29870
subst 29858 29840 29846 29869 29871
subst 29845 29847 29828 29857 29872
s 20339
= 25101 29874
+ 313 17
s 29876
= 1 29842
addS 313 17
law 29879
refl 29839
law 29881
subst 29878 29839 29877 29880 29882
= 593 208
+ 591 127
= 1 29885
refl 29876
law 29887
subst 29886 29876 142 3142 29888
refl 591
law 29890
subst 29884 142 29876 29889 29891
subst 27544 29877 29839 29883 29892
refl 4540
law 29894
subst 29875 591 29839 29893 29895
subst 29838 29841 29828 29873 29896
subst 29837 4540 29828 29897 29895
refl 29830
law 29899
subst 29836 29828 4540 29898 29900
+ 29810 29821
s 29902
+ 29812 29824
s 29904
= 29905 208
= 1 29832
* 29831 1
* 4707 1
* 1693 1
+ 29909 29910
= 29908 29911
+ 18961 5
* 29913 1
* 18961 1
+ 29915 59
= 29914 29916
all 29917
spec 80 1880 3142
spec 29918 543 29919
spec 29912 29801 29920
refl 29829
law 29922
subst 29907 29829 29902 29921 29923
refl 29903
law 29925
subst 29906 29902 29829 29924 29926
addS 29810 29821
law 29928
subst 29827 29903 29830 29927 29929
subst 29827 29830 29806 29901 29930
+ 29812 208
= 29819 29932
= 1 29824
= 29824 1
* 183 7054
* 542 29800
* 29936 29937
* 549 29792
* 1 29939
= 29940 29817
* 313 11999
= 1 29942
= 29942 1
* 313 22103
* 591 11990
= 29946 601
refl 29945
law 29948
subst 29947 22103 542 3142 29949
+ 29491 8066
+ 7823 29951
+ 5 29952
= 1 29946
= 29946 1
+ 5 7823
* 12445 29956
* 12447 27960
= 29958 1
+ 29956 29951
+ 27960 1
+ 17 29214
= 29961 29962
spec 27304 7823 27305
spec 29963 29951 29964
* 51 29956
* 127 29956
+ 29966 29967
* 51 27960
* 142 27960
+ 29969 29970
= 29971 1
+ 29956 29967
+ 27960 29970
= 29974 29961
= 29970 1
+ 8066 29491
spec 12305 29491 12306
* 127 7823
+ 163 29979
* 142 2249
+ 161 29981
= 29982 1
+ 8066 29979
+ 2247 29981
= 29985 12303
= 29981 1
* 5 378
* 17 1308
= 29989 70
refl 29988
law 29991
subst 29990 378 2249 8459 29992
* 8066 17
spec 8360 17 8366
* 163 17
* 161 127
= 29997 1461
refl 29996
law 29999
subst 29998 163 8066 8373 30000
= 1 29997
spec 8379 17 8385
subst 30002 29996 29979 30003 30000
subst 29987 29996 29994 30001 30004
subst 29987 29994 29988 29995 30005
subst 29987 29988 29491 29993 30006
refl 29984
law 30008
subst 29986 29979 29491 30007 30009
+ 1 29981
= 29982 30011
refl 29980
law 30013
subst 30012 163 8066 8373 30014
subst 29983 29984 29977 30010 30015
* 142 25
+ 161 1227
= 30017 30018
* 394 8
+ 1192 1194
= 30020 30021
all 30022
spec 74 127 3142
spec 30023 5 30024
spec 30019 7823 30025
subst 29976 29980 29977 30016 30026
subst 29976 29977 29951 29978 30027
refl 29973
law 30029
subst 29975 29967 29951 30028 30030
+ 1 29970
= 29971 30032
= 29969 1
* 51 7823
+ 790 30035
+ 12117 28671
= 30037 1
+ 5 30035
+ 17 28671
= 30040 25
spec 56 7823 3142
refl 30039
law 30043
subst 30041 30035 7823 30042 30044
+ 1 28671
= 30037 30046
refl 30036
law 30048
subst 30047 790 5 12461 30049
subst 30038 30039 29956 30045 30050
spec 28691 7823 28692
subst 30034 30036 29956 30051 30052
refl 29968
law 30054
subst 30033 29966 29956 30053 30055
subst 29972 29973 29960 30031 30056
spec 12468 29956 12469
subst 29959 29968 29960 30057 30058
subst 29959 29960 29953 29965 30059
* 12445 22103
* 12447 11990
= 30062 12466
= 11990 1
* 20493 5
* 12445 17
= 30066 1
+ 790 69
+ 12117 378
= 30069 1
+ 5 69
+ 17 378
= 30072 25
refl 30071
law 30074
subst 30073 69 7823 10689 30075
= 30069 29516
refl 30068
law 30078
subst 30077 790 5 12461 30079
subst 30070 30071 29956 30076 30080
= 28765 28768
spec 11274 17 11275
spec 30082 5 30083
subst 30067 30068 29956 30081 30084
= 11990 7854
refl 22103
law 30087
subst 30086 183 20493 20534 30088
subst 30064 30065 29956 30085 30089
refl 30061
law 30091
subst 30063 22103 29956 30090 30092
* 1 11990
= 29946 30094
subst 30095 313 12445 12493 29949
subst 29955 30061 29957 30093 30096
subst 29955 29957 29953 30060 30097
subst 29954 29945 29953 30098 29949
* 20493 12442
+ 17 2247
* 12445 30101
= 30102 1
+ 7823 29491
+ 12442 30104
+ 2249 29585
+ 30101 30106
= 30107 1
+ 8066 30104
+ 5 30109
+ 2247 30106
+ 17 30111
= 30112 25
= 30111 1
+ 7823 29977
+ 2247 29585
+ 2249 30116
= 30117 29214
refl 30115
law 30119
subst 30118 29977 29951 29978 30120
+ 2247 29214
+ 2249 12303
= 30122 30123
+ 1050 8
+ 5 9631
= 30125 30126
all 30127
spec 34 8066 3142
spec 30128 7823 30129
spec 30124 29491 30130
subst 30114 30115 29952 30121 30131
refl 30110
law 30133
subst 30113 30109 29952 30132 30134
+ 30101 1
+ 17 12303
= 30136 30137
spec 27304 8066 27305
spec 30138 30104 30139
subst 30108 30110 29953 30135 30140
* 51 12442
* 17 12442
+ 30142 30143
* 51 30101
* 127 30101
+ 30145 30146
= 30147 1
+ 12442 30143
+ 30101 30146
= 30150 30136
= 30146 1
+ 69 29621
* 127 2247
+ 378 30154
= 30155 1
+ 7823 29621
+ 2249 30154
= 30158 29214
= 30154 1
* 7823 127
spec 10683 127 10684
* 378 142
= 30163 8370
refl 29631
law 30165
subst 30164 69 7823 10689 30166
= 1 30163
spec 10694 127 10695
subst 30168 29631 29621 30169 30166
subst 30160 29631 30161 30167 30170
subst 30160 30161 29491 30162 30171
refl 30157
law 30173
subst 30159 29621 29491 30172 30174
+ 1 30154
= 30155 30176
refl 30153
law 30178
subst 30177 69 7823 10689 30179
subst 30156 30157 30104 30175 30180
* 127 25
+ 378 268
= 30182 30183
spec 9509 5 9510
spec 30184 8066 30185
subst 30152 30153 30104 30181 30186
refl 30149
law 30188
subst 30151 30143 30104 30187 30189
+ 1 30146
= 30147 30191
= 30145 1
+ 790 29303
* 51 2247
+ 12117 30195
= 30196 1
+ 5 29303
+ 17 30195
= 30199 25
spec 56 8066 3142
refl 30198
law 30202
subst 30200 29303 8066 30201 30203
+ 1 30195
= 30196 30205
refl 30194
law 30207
subst 30206 790 5 12461 30208
subst 30197 30198 12442 30204 30209
spec 28691 8066 28692
subst 30193 30194 12442 30210 30211
refl 30144
law 30213
subst 30192 30142 12442 30212 30214
subst 30148 30149 30105 30190 30215
spec 30082 12442 30083
subst 30103 30144 30105 30216 30217
subst 30103 30105 29953 30141 30218
* 20493 7054
* 12445 11999
= 30221 28765
refl 30220
law 30223
subst 30222 7054 12442 12497 30224
* 1 11999
= 29942 30226
refl 29936
law 30228
subst 30227 183 20493 20534 30229
subst 29944 30220 30100 30225 30230
subst 29944 30100 29953 30219 30231
subst 29944 29953 29945 30099 30232
subst 29944 29945 1879 29950 30233
subst 29943 29936 1879 30234 30229
* 4706 1
= 30236 29817
= 1 29939
= 29939 1
* 542 313
* 30240 1879
* 549 591
* 30242 4706
* 1 4706
= 30243 30244
spec 22591 313 22592
refl 30241
law 30247
subst 30245 30240 1879 30246 30248
= 1 30243
* 30242 1
* 549 601
= 30251 30252
spec 22614 313 22615
spec 30253 1879 30254
subst 30250 30241 29937 30255 30248
subst 30239 30241 29761 30249 30256
refl 29937
law 30258
subst 30238 29937 29761 30257 30259
refl 29762
law 30261
subst 30237 29761 29937 30260 30262
subst 29941 1879 29936 30235 30263
* 11999 1
* 1693 30265
* 29942 1650
= 30266 30267
* 17878 59
* 598 862
= 30269 30270
all 30271
* 11482 59
* 833 70
= 30273 30274
all 30275
all 30276
spec 384 183 3142
spec 30277 542 30278
spec 30272 7054 30279
spec 30268 29800 30280
subst 29935 29938 29762 30264 30281
refl 29821
law 30283
subst 29934 29821 29762 30282 30284
refl 29815
law 30286
subst 29933 29762 29821 30285 30287
subst 29820 29823 29806 29931 30288
+ 29812 1
= 29813 30290
refl 29811
law 30292
subst 30291 29760 29763 3142 30293
subst 29814 29815 29806 30289 30294
+ 29793 1
* 4707 30296
+ 29812 29909
= 30297 30298
* 18961 8
+ 29783 29915
= 30300 30301
all 30302
spec 74 1880 3142
spec 30303 29801 30304
spec 30299 1 30305
subst 29809 29811 29806 30295 30306
mp 29807 29808 30307
intro 30308
mp 29799 29803 30309
intro 30310
mp 29791 3142 30311
intro 30312
gen 30313
mp 29766 29782 30314
intro 30315
dne 30316
mp 29759 3142 30317
intro 30318
gen 30319
mp 29689 29750 30320
intro 30321
dne 30322
mp 29686 3142 30323
intro 30324
gen 30325
mp 408 3142 30326
intro 30327
dne 30328
intro 30329
intro 30330
intro 30331
intro 30332
gen 30333
gen 30334
gen 30335
gen 30336
mp 431 29676 30337
intro 30338
* 1308 69
= 30340 1
* 127 83
* 127 69
* 142 30343
= 30344 1
* 127 10792
* 161 163
= 1 30347
spec 8379 70 8385
refl 380
law 30350
subst 30348 380 30346 30349 30351
= 30344 1227
= 30343 1
* 17 163
= 1 30355
= 30355 1
= 30355 70
refl 10792
law 30359
subst 30358 70 7854 7960 30360
subst 30357 29619 29487 29640 30361
subst 30356 10792 29487 30362 30360
* 17 64
= 29979 1
* 1 69
= 29988 59
refl 30366
law 30368
subst 30367 69 7823 10689 30369
* 7854 5
spec 8496 5 8497
* 70 5
= 29996 7854
refl 30373
law 30375
subst 30374 70 7854 7960 30376
= 1 29996
spec 8363 5 8507
subst 30378 30373 30364 30379 30376
subst 30365 30373 30371 30377 30380
subst 30365 30371 30366 30372 30381
subst 30365 30366 29487 30370 30382
= 30343 268
refl 83
law 30385
subst 30384 59 64 7857 30386
subst 30354 30364 29487 30383 30387
subst 30354 29487 10792 30363 30388
refl 30342
law 30390
subst 30353 83 10792 30389 30391
subst 30345 30346 380 30352 30392
spec 28614 59 28615
subst 30341 30342 380 30393 30394
gen 30395
gen 30396
gen 30397
gen 30398
mp 385 30339 30399
intro 30400
* 17 2519
s 30402
= 22106 30403
imp 30404 89
all 30405
imp 30406 89
s 59
* 6 30408
= 30409 371
spec 30405 30408 3142
s 64
* 208 30412
* 1 11468
s 30414
= 30413 30415
* 6 5
s 30417
* 3708 30418
= 30419 1
+ 11468 30414
+ 11468 30421
+ 11468 30422
+ 1 30423
+ 1 30424
+ 1 30425
+ 51 30426
+ 51 30427
* 208 11950
s 30429
* 6 2424
s 30431
= 1 30432
= 30432 1
+ 30427 51
+ 369 370
+ 369 30436
+ 369 30437
+ 5 30438
+ 5 30439
+ 5 30440
+ 51 30441
+ 30442 51
= 30443 1
+ 30426 51
+ 51 30445
+ 30441 51
+ 51 30447
= 30448 246
= 30447 1
+ 51 30425
+ 1 30451
spec 28721 30425 28723
+ 30425 51
+ 1 30454
+ 30440 51
+ 5 30456
= 30457 8
= 30456 1
+ 51 30424
+ 1 30460
spec 28721 30424 28723
+ 30424 51
+ 1 30463
+ 30439 51
+ 5 30465
= 30466 8
= 30465 1
+ 51 30423
+ 1 30469
spec 28721 30423 28723
+ 30423 51
+ 1 30472
+ 30438 51
+ 5 30474
= 30475 8
= 30474 1
+ 51 30422
+ 11468 30478
+ 369 246
= 30480 12891
spec 12882 51 12883
spec 30481 30422 30482
+ 30422 51
+ 11468 30484
+ 30437 51
+ 369 30486
= 30487 2430
= 30486 1
+ 51 30421
+ 11468 30490
spec 30481 30421 30482
+ 30421 51
+ 11468 30493
+ 30436 51
+ 369 30495
= 30496 2430
= 30495 1
+ 51 30414
+ 11468 30499
spec 30481 30414 30482
+ 30414 51
+ 11468 30502
+ 370 51
+ 369 30504
= 30505 2430
+ 370 1
+ 1 370
= 30507 30508
spec 15 30414 3142
spec 30509 51 30510
refl 30503
law 30512
subst 30506 30502 30499 30511 30513
+ 30436 1
+ 369 30507
= 30515 30516
+ 2519 5
+ 30518 1
= 30519 12879
all 30520
spec 23 11468 3142
spec 30521 30414 30522
spec 30517 51 30523
subst 30498 30503 30500 30514 30524
subst 30498 30500 30490 30501 30525
refl 30494
law 30527
subst 30497 30493 30490 30526 30528
+ 30437 1
+ 369 30515
= 30530 30531
spec 30521 30421 30522
spec 30532 51 30533
subst 30489 30494 30491 30529 30534
subst 30489 30491 30478 30492 30535
refl 30485
law 30537
subst 30488 30484 30478 30536 30538
+ 30438 1
+ 369 30530
= 30540 30541
spec 30521 30422 30522
spec 30542 51 30543
subst 30477 30485 30479 30539 30544
subst 30477 30479 30469 30483 30545
refl 30473
law 30547
subst 30476 30472 30469 30546 30548
+ 30439 1
+ 5 30540
= 30550 30551
spec 22 30423 27345
spec 30552 51 30553
subst 30468 30473 30470 30549 30554
subst 30468 30470 30460 30471 30555
refl 30464
law 30557
subst 30467 30463 30460 30556 30558
+ 30440 1
+ 5 30550
= 30560 30561
spec 22 30424 27345
spec 30562 51 30563
subst 30459 30464 30461 30559 30564
subst 30459 30461 30451 30462 30565
refl 30455
law 30567
subst 30458 30454 30451 30566 30568
+ 30441 1
+ 5 30560
= 30570 30571
spec 22 30425 27345
spec 30572 51 30573
subst 30450 30455 30452 30569 30574
subst 30450 30452 30427 30453 30575
refl 30446
law 30577
subst 30449 30445 30427 30576 30578
+ 30442 1
+ 51 30570
= 30580 30581
spec 11224 30426 11225
spec 30582 51 30583
subst 30444 30446 30428 30579 30584
s 30427
= 1 30443
+ 30427 0
s 30588
+ 30442 0
s 30590
= 30591 208
add0 30427
law 30593
refl 30589
law 30595
subst 30592 30588 30427 30594 30596
addS 30427 0
law 30598
subst 30444 30589 30586 30597 30599
refl 30435
law 30601
subst 30587 30435 30586 30600 30602
= 30432 208
= 30431 1
* 246 12776
+ 5 369
+ 5 30607
+ 51 30608
* 11220 30609
= 30610 1
+ 1 30422
+ 12776 30612
+ 5 30437
+ 30609 30614
= 30615 1
+ 12775 30612
+ 51 30617
+ 30608 30614
+ 51 30619
= 30620 246
= 30619 1
+ 12774 30612
+ 1 30623
+ 30607 30614
+ 5 30625
= 30626 8
= 30625 1
+ 11468 30612
+ 1 30629
+ 369 30614
+ 5 30631
= 30632 8
spec 12878 30422 12884
refl 30630
law 30635
subst 30633 30629 30424 30634 30636
+ 30607 1
= 30638 12877
spec 22 11468 27345
spec 30639 30612 30640
subst 30628 30630 30425 30637 30641
refl 30624
law 30643
subst 30627 30623 30425 30642 30644
+ 30608 1
+ 5 30638
= 30646 30647
spec 22 12774 27345
spec 30648 30612 30649
subst 30622 30624 30426 30645 30650
refl 30618
law 30652
subst 30621 30617 30426 30651 30653
+ 30609 1
+ 51 30646
= 30655 30656
spec 11224 12775 11225
spec 30657 30612 30658
subst 30616 30618 30427 30654 30659
* 51 12776
* 1 12776
+ 30661 30662
* 51 30609
* 5 30609
+ 30664 30665
= 30666 1
+ 12776 30662
+ 30609 30665
= 30669 30655
= 30665 1
* 1 12775
+ 52 30672
* 5 30608
+ 12795 30674
= 30675 1
+ 1 30672
+ 5 30674
= 30678 8
= 30674 1
* 1 12774
+ 11468 30681
* 5 30607
+ 369 30683
= 30684 2430
* 5 8
+ 369 59
= 30686 30687
spec 73 1 12806
spec 30688 11468 30689
refl 30682
law 30691
subst 30685 30681 30421 30690 30692
spec 30688 12774 30689
subst 30680 30682 30422 30693 30694
refl 30677
law 30696
subst 30679 30672 30422 30695 30697
+ 1 30674
= 30675 30699
refl 30673
law 30701
subst 30700 52 1 12799 30702
subst 30676 30677 30612 30698 30703
spec 12805 12775 12807
subst 30671 30673 30612 30704 30705
refl 30668
law 30707
subst 30670 30662 30612 30706 30708
+ 1 30665
= 30666 30710
= 30664 1
* 51 12775
+ 2414 30713
* 51 30608
+ 2414 30715
= 30716 1
+ 51 30713
+ 51 30715
= 30719 246
= 30715 1
* 51 12774
+ 55 30722
* 51 30607
+ 790 30724
= 30725 1
+ 1 30722
+ 5 30724
= 30728 8
= 30724 1
* 51 11468
+ 55 30731
* 51 369
+ 790 30733
= 30734 1
+ 1 30731
+ 5 30733
= 30737 8
spec 56 11468 3142
refl 30736
law 30740
subst 30738 30731 11468 30739 30741
+ 1 30733
= 30734 30743
refl 30732
law 30745
subst 30744 55 1 12160 30746
subst 30735 30736 12774 30742 30747
spec 11254 1 11255
spec 11253 11468 30749
subst 30730 30732 12774 30748 30750
refl 30727
law 30752
subst 30729 30722 12774 30751 30753
+ 1 30724
= 30725 30755
refl 30723
law 30757
subst 30756 55 1 12160 30758
subst 30726 30727 12775 30754 30759
spec 11253 12774 30749
subst 30721 30723 12775 30760 30761
refl 30718
law 30763
subst 30720 30713 12775 30762 30764
+ 1 30715
= 30716 30766
refl 30714
law 30768
subst 30767 2414 51 11238 30769
subst 30717 30718 12776 30765 30770
spec 11250 12775 11256
subst 30712 30714 12776 30771 30772
refl 30663
law 30774
subst 30711 30661 12776 30773 30775
subst 30667 30668 30613 30709 30776
spec 11273 12776 12836
subst 30611 30663 30613 30777 30778
subst 30611 30613 30427 30660 30779
* 246 11950
* 11220 2424
= 30782 11271
refl 30781
law 30784
subst 30783 11950 12776 12852 30785
* 1 2424
= 30431 30787
refl 30429
law 30789
subst 30788 208 246 12167 30790
subst 30605 30781 30606 30786 30791
subst 30605 30606 30427 30780 30792
refl 30430
law 30794
subst 30604 30429 30427 30793 30795
subst 30434 30586 30435 30603 30796
subst 30434 30435 30428 30585 30797
subst 30433 30430 30428 30798 30795
+ 51 12774
* 11218 30800
+ 51 11220
+ 51 30607
* 30802 30803
= 30804 1
+ 1 30612
+ 51 30806
+ 30800 30807
+ 5 30614
+ 51 30809
+ 30803 30810
= 30811 1
+ 12774 30807
+ 51 30813
+ 30607 30810
+ 51 30815
= 30816 246
= 30815 1
+ 11468 30807
+ 1 30819
+ 369 30810
+ 5 30821
= 30822 8
= 30821 1
+ 11468 30806
+ 51 30825
+ 369 30809
+ 51 30827
= 30828 246
= 30827 1
spec 12878 30612 12884
subst 30830 30630 30425 30637 30831
refl 30826
law 30833
subst 30829 30825 30425 30832 30834
spec 30481 30806 30482
subst 30824 30826 30451 30835 30836
refl 30820
law 30838
subst 30823 30819 30451 30837 30839
spec 30639 30807 30640
subst 30818 30820 30452 30840 30841
subst 30818 30452 30427 30453 30842
refl 30814
law 30844
subst 30817 30813 30427 30843 30845
+ 30803 1
+ 51 30638
= 30847 30848
spec 11224 12774 11225
spec 30849 30807 30850
subst 30812 30814 30428 30846 30851
* 51 30800
* 246 30800
+ 30853 30854
* 51 30803
* 11220 30803
+ 30856 30857
= 30858 1
+ 30800 30854
+ 30803 30857
= 30861 30847
= 30857 1
+ 1 30421
+ 30800 30864
+ 5 30436
+ 30803 30866
= 30867 1
+ 12774 30864
+ 51 30869
+ 30607 30866
+ 51 30871
= 30872 246
= 30871 1
+ 11468 30864
+ 1 30875
+ 369 30866
+ 5 30877
= 30878 8
spec 12878 30421 12884
refl 30876
law 30881
subst 30879 30875 30612 30880 30882
spec 30639 30864 30640
subst 30874 30876 30806 30883 30884
refl 30870
law 30886
subst 30873 30869 30806 30885 30887
spec 30849 30864 30850
subst 30868 30870 30807 30888 30889
* 1 30800
+ 30853 30891
* 5 30803
+ 30856 30893
= 30894 1
+ 30800 30891
+ 30803 30893
= 30897 30847
= 30893 1
+ 52 30681
+ 12795 30683
= 30901 1
+ 1 30681
+ 5 30683
= 30904 8
refl 30903
law 30906
subst 30905 30681 30421 30690 30907
+ 1 30683
= 30901 30909
refl 30900
law 30911
subst 30910 52 1 12799 30912
subst 30902 30903 30864 30908 30913
spec 12805 12774 12807
subst 30899 30900 30864 30914 30915
refl 30896
law 30917
subst 30898 30891 30864 30916 30918
+ 1 30893
= 30894 30920
= 30856 1
+ 2414 30722
+ 2414 30724
= 30924 1
+ 51 30722
+ 51 30724
= 30927 246
refl 30926
law 30929
subst 30928 30722 12774 30751 30930
= 30924 30755
refl 30923
law 30933
subst 30932 2414 51 11238 30934
subst 30925 30926 30800 30931 30935
spec 11250 12774 11256
subst 30922 30923 30800 30936 30937
refl 30892
law 30939
subst 30921 30853 30800 30938 30940
subst 30895 30896 30865 30919 30941
spec 11273 30800 12836
subst 30863 30892 30865 30942 30943
subst 30863 30865 30807 30890 30944
refl 30860
law 30946
subst 30862 30854 30807 30945 30947
+ 1 30857
= 30858 30949
refl 30855
law 30951
subst 30950 30853 30800 30938 30952
subst 30859 30860 30808 30948 30953
* 30802 1
+ 55 11271
= 30955 30956
spec 11274 246 11275
spec 30957 30800 30958
subst 30805 30855 30808 30954 30959
subst 30805 30808 30428 30852 30960
* 208 1
s 30962
* 11218 30963
* 30802 30418
= 30965 30955
= 30418 1
+ 12774 51
+ 30607 51
= 30969 1
+ 1 12854
spec 28721 11468 28723
+ 1 12899
+ 5 12901
= 30974 8
refl 30973
law 30976
subst 30975 12899 12854 12900 30977
spec 30639 51 30640
subst 30970 30973 30971 30978 30979
subst 30970 30971 30800 30972 30980
s 12774
= 1 30969
+ 12774 0
s 30984
+ 30607 0
s 30986
= 30987 208
add0 12774
law 30989
refl 30985
law 30991
subst 30988 30984 12774 30990 30992
addS 12774 0
law 30994
subst 30970 30985 30982 30993 30995
refl 30968
law 30997
subst 30983 30968 30982 30996 30998
= 30418 208
= 30417 1
* 246 1
* 11220 5
= 31003 1
+ 55 11468
+ 790 369
= 31006 12797
refl 31005
law 31008
subst 31007 55 1 12160 31009
spec 11273 1 12836
subst 31004 31005 12774 31010 31011
= 30417 64
refl 30962
law 31014
subst 31013 208 246 12167 31015
subst 31001 31002 12774 31012 31016
refl 30963
law 31018
subst 31000 30962 12774 31017 31019
subst 30967 30982 30968 30999 31020
subst 30967 30968 30800 30981 31021
refl 30964
law 31023
subst 30966 30963 30800 31022 31024
* 1 30418
= 30419 31026
s 208
= 3708 1
+ 246 51
+ 11220 51
= 31031 1
+ 51 11308
+ 51 12142
= 31034 246
refl 31033
law 31036
subst 31035 11308 246 12141 31037
spec 11223 51 12782
subst 31032 31033 11218 31038 31039
s 246
= 1 31031
+ 246 0
s 31043
+ 11220 0
s 31045
= 31046 208
add0 246
law 31048
refl 31044
law 31050
subst 31047 31043 246 31049 31051
addS 246 0
law 31053
subst 31032 31044 31041 31052 31054
refl 31030
law 31056
subst 31042 31030 31041 31055 31057
= 3708 208
refl 31028
law 31060
subst 31059 208 246 12167 31061
subst 31029 31041 31030 31058 31062
subst 31029 31030 11218 31040 31063
* 31028 30963
refl 31065
law 31066
subst 31027 31028 11218 31064 31067
subst 30420 30964 30801 31025 31068
subst 30420 30801 30428 30961 31069
subst 30420 30428 30430 30799 31070
subst 30416 208 5 23842 31071
mp 30410 30411 31072
intro 31073
mp 30407 3142 31074
intro 31075
gen 31076
mp 211 23835 31077
intro 31078
dne 31079
intro 31080
gen 31081
mp 377 30401 31082
intro 31083
mp 207 3500 22358
intro 31085
gen 31086
mp 368 31084 31087
intro 31088
imp 346 89
all 31090
= 26098 17
imp 31092 89
all 31093
imp 31094 89
imp 31095 89
imp 646 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
* 208 5
spec 330 31102 3142
spec 31101 17 31103
imp 654 89
all 31105
imp 31106 89
spec 31105 1 3142
imp 26105 654
* 411 1
+ 31110 5
= 31111 542
imp 31112 89
all 31113
imp 31114 89
imp 31115 89
imp 2065 31116
imp 31117 89
imp 31118 2074
all 31119
= 339 549
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
imp 337 31125
imp 31126 89
= 549 348
imp 31128 89
all 31129
imp 31130 89
imp 31131 89
imp 337 31132
imp 31133 89
imp 31127 31134
all 31135
all 31136
spec 359 127 3142
spec 31137 17 31138
spec 31120 5 31139
spec 31109 1 31140
mp 346 31141 3142
mp 355 31108 31142
intro 31143
mp 31107 3142 31144
intro 31145
gen 31146
mp 31091 31104 31147
intro 31148
dne 31149
gen 31150
gen 31151
gen 31152
mp 366 31089 31153
intro 31154
mp 345 3142 26232
intro 31156
dne 31157
mp 337 3142 31158
mp 343 3142 3142
intro 31160
intro 31161
mp 345 3142 31162
intro 31163
dne 31164
spec 494 1 3142
= 1 26245
subst 31167 339 142 3142 26253
subst 6502 339 348 26254 31168
mp 349 31166 31169
intro 31170
mp 496 3142 31171
intro 31172
gen 31173
mp 342 31165 31174
intro 31175
dne 31176
mp 352 31159 31177
intro 31178
intro 31179
gen 31180
gen 31181
gen 31182
gen 31183
mp 360 31155 31184
intro 31185
= 319 183
imp 31187 89
all 31188
imp 31189 89
imp 31190 89
imp 317 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 329 31196
all 31197
= 23843 0
imp 31199 89
all 31200
imp 31201 89
imp 31202 89
imp 10950 31203
imp 31204 89
imp 31205 89
all 31206
imp 31207 89
ind 329
+ 58 0
= 31210 0
imp 31211 89
all 31212
imp 31213 89
imp 31214 89
imp 250 31215
imp 31216 89
spec 31206 0 3142
mp 250 3142 29691
* 208 0
+ 31220 0
= 31221 0
spec 31212 0 3142
* 6 0
+ 31224 0
= 31225 1
mul0 208
law 31227
add0 31220
law 31229
subst 31226 31220 0 31228 31230
mp 31222 31223 31231
intro 31232
mp 31214 31219 31233
intro 31234
mp 31217 31218 31235
intro 31236
mp 31208 31209 31237
+ 601 5
= 31239 313
imp 31240 89
all 31241
imp 31242 89
imp 31243 89
imp 1848 31244
imp 31245 89
imp 31246 89
all 31247
imp 31248 89
mp 323 3142 3142
intro 31250
intro 31251
mp 325 3142 31252
intro 31253
dne 31254
+ 26283 5
= 31256 591
imp 31257 89
all 31258
imp 31259 89
imp 31260 89
imp 17780 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
= 6 313
imp 31267 89
= 3714 591
imp 31269 89
all 31270
imp 31271 89
+ 601 183
= 31273 313
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
imp 31272 31278
imp 31279 89
spec 31264 6 3142
imp 29717 89
imp 31282 12699
imp 6546 31283
spec 225 6 3142
spec 31284 313 31285
mp 16910 31286 3142
mp 31268 31287 3142
mp 31272 3142 31288
+ 318 6
= 31290 183
spec 31275 1 3142
+ 598 183
= 31293 1
s 319
s 26275
= 31296 208
refl 31295
law 31298
subst 31297 319 17 3142 31299
addS 318 5
law 31301
subst 31294 31295 183 31300 31302
mp 31291 31292 31303
intro 31304
mp 31277 31289 31305
intro 31306
mp 31280 31281 31307
intro 31308
mp 31266 3142 31309
intro 31310
+ 601 0
= 31312 313
imp 31313 89
all 31314
imp 31315 89
imp 31316 89
imp 22051 31317
imp 31318 89
spec 31264 0 3142
spec 250 127 3142
mp 22051 3142 31321
* 313 208
+ 31323 0
= 31324 183
spec 31314 208 3142
+ 26678 0
= 31327 1
+ 318 313
= 26525 1
+ 64 1
+ 64 183
= 31331 31332
= 1 591
= 1 183
refl 6
law 31336
subst 31335 6 313 3142 31337
refl 313
law 31339
subst 31334 313 6 31338 31340
+ 58 6
refl 31342
law 31343
subst 31333 6 313 31341 31344
subst 31330 31290 183 31303 31345
mulS 313 1
law 31347
add0 31323
law 31349
subst 31328 31323 31329 31348 31350
subst 31328 31329 183 31346 31351
mp 31325 31326 31352
intro 31353
mp 31316 31322 31354
intro 31355
mp 31319 31320 31356
intro 31357
mp 31266 3142 31358
intro 31359
mp 31268 31311 31360
intro 31361
dne 31362
mp 31266 3142 31363
intro 31364
gen 31365
mp 322 31255 31366
intro 31367
dne 31368
intro 31369
mp 325 3142 26417
intro 31371
dne 31372
mp 317 31370 31373
mp 31249 3142 31374
intro 31375
gen 31376
mp 328 3142 31377
intro 31378
dne 31379
intro 31380
gen 31381
mp 31198 31238 31382
gen 31383
mp 331 31186 31384
intro 31385
imp 12704 298
imp 259 31387
all 31388
imp 31389 302
imp 31390 89
imp 31391 89
imp 259 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 310 31397
all 31398
imp 1155 298
imp 259 31400
all 31401
imp 31402 215
imp 31403 89
imp 31404 89
imp 259 31405
imp 31406 89
imp 31407 89
all 31408
imp 31409 89
ind 310
imp 1155 3562
imp 259 31412
all 31413
imp 117 89
imp 31414 31415
imp 31416 89
imp 31417 89
imp 250 31418
imp 31419 89
spec 31408 208 3142
= 246 0
imp 31422 89
all 31423
imp 31424 89
spec 196 0 3142
spec 10923 1 10924
spec 10922 0 31427
mp 259 31428 3142
mp 1155 31429 3142
mp 31425 31426 31430
intro 31431
dne 31432
intro 31433
intro 31434
gen 31435
mp 31414 3142 31436
mp 117 31437 26080
intro 31438
mp 31417 31219 31439
intro 31440
mp 31420 31421 31441
intro 31442
mp 31410 31411 31443
= 8 591
imp 31445 89
all 31446
imp 31447 89
imp 31448 298
imp 259 31449
all 31450
imp 31451 11765
imp 31452 89
imp 31453 89
imp 259 31454
imp 31455 89
imp 31456 89
all 31457
imp 31458 89
* 5 183
= 246 31460
imp 31461 89
all 31462
imp 31463 89
* 17 313
= 59 31465
imp 31466 89
all 31467
imp 31468 89
imp 12704 31469
imp 259 31470
all 31471
= 128 31460
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
imp 31472 31477
imp 31478 89
imp 31479 89
imp 31464 31480
imp 31481 89
spec 31457 12846 3142
spec 266 1 3142
spec 265 6 31484
mp 259 31485 3142
spec 250 5 3142
mp 22377 31486 31487
mp 31464 3142 31488
imp 31335 89
= 70 163
imp 31491 89
all 31492
imp 31493 89
imp 9280 31494
spec 278 5 7978
spec 31495 183 31496
imp 393 446
imp 259 31498
spec 31499 1 3142
mp 259 31500 3142
spec 281 17 8651
spec 224 183 13043
mp 12704 31503 3142
mp 31490 31504 3142
mp 317 31502 31505
mp 294 31501 31506
mp 298 31497 31507
mp 31469 3142 31508
intro 31509
= 64 31460
spec 31467 5 3142
= 7854 31465
subst 1775 1 183 3142 3797
* 1 313
= 318 31515
spec 66 183 3142
spec 31516 5 31517
subst 31513 183 1 31514 31518
mp 31511 31512 31519
intro 31520
mp 31469 3142 31521
intro 31522
mp 31490 31510 31523
intro 31524
dne 31525
intro 31526
intro 31527
gen 31528
mp 31472 3142 31529
= 8 31460
imp 31531 89
all 31532
imp 31533 89
spec 4182 1 4183
spec 15496 12846 31535
mp 136 31536 3142
spec 289 1 3142
spec 288 6 31538
mp 22377 31539 31487
mp 31534 31537 31540
mp 31476 31530 31541
intro 31542
mp 31479 31489 31543
intro 31544
mp 31482 31483 31545
intro 31546
intro 31547
mp 136 3142 3142
intro 31549
intro 31550
mp 303 3142 31551
intro 31552
dne 31553
mp 136 31548 31554
intro 31555
mp 301 3142 3142
intro 31557
intro 31558
mp 303 3142 31559
intro 31560
dne 31561
mp 301 31556 31562
intro 31563
mp 304 3142 3142
intro 31565
intro 31566
mp 306 3142 31567
intro 31568
dne 31569
mp 304 31564 31570
intro 31571
mp 306 3142 10891
intro 31573
dne 31574
mp 259 31572 31575
intro 31576
mp 307 31577 3142
mp 31459 3142 31578
intro 31579
gen 31580
mp 309 3142 31581
intro 31582
dne 31583
intro 31584
gen 31585
mp 31399 31444 31586
gen 31587
mp 312 31386 31588
intro 31589
+ 6603 1
= 31591 69
imp 31592 89
all 31593
imp 31594 89
= 25 6603
imp 31596 89
all 31597
imp 31598 89
= 128 6844
imp 31600 89
all 31601
imp 31602 89
+ 6844 1
= 31604 5
imp 31605 89
all 31606
imp 31607 89
imp 31608 136
imp 31603 31609
spec 15497 12795 15498
spec 31610 59 31611
= 5 12795
spec 26765 12795 26766
= 1 6603
refl 12795
law 31616
subst 31615 12795 5 10383 31617
mp 31613 31614 31618
mp 31599 31612 31619
= 31604 163
imp 31621 89
all 31622
imp 31623 89
imp 259 31624
imp 8552 31625
= 162 1225
imp 31627 89
all 31628
imp 31629 89
imp 123 31630
imp 11832 31631
all 31632
spec 11759 5 11760
spec 31633 51 31634
spec 31626 1 31635
mp 8548 31636 8570
mp 259 31637 3142
mp 31595 31620 31638
intro 31639
gen 31640
gen 31641
mp 290 31590 31642
intro 31643
+ 20517 1
= 31645 12142
imp 31646 89
all 31647
imp 31648 89
= 10059 18
imp 31650 89
all 31651
imp 31652 89
imp 31653 15494
all 31654
spec 181 5 3142
spec 31655 1 31656
spec 179 51 31657
= 184 12142
imp 31659 89
all 31660
imp 31661 89
= 31645 183
imp 31663 89
all 31664
imp 31665 89
+ 12474 1
= 31667 313
imp 31668 89
all 31669
imp 31670 89
= 31667 5
imp 31672 89
all 31673
imp 31674 89
imp 6546 31675
imp 31671 31676
+ 12476 1
= 31678 17
imp 31679 89
all 31680
imp 31681 89
= 31678 5
imp 31683 89
all 31684
imp 31685 89
imp 123 31686
imp 31682 31687
all 31688
spec 140 12142 3142
spec 31689 6 31690
spec 31677 11308 31691
= 12142 6
imp 29720 31675
spec 125 12142 3142
spec 31694 6 31695
subst 31335 6 11220 29731 31337
subst 29720 11220 6 31697 29718
mp 31693 31696 31698
mp 31666 31692 31699
= 7 12142
imp 31701 89
all 31702
imp 31703 89
spec 11589 11308 11590
mp 188 31705 3142
= 208 11308
spec 12135 11308 12136
subst 12143 11308 246 12141 12157
subst 12134 246 11308 31709 12167
mp 31707 31708 31710
mp 31704 31706 31711
mp 31662 31700 31712
mp 31649 31658 31713
intro 31714
gen 31715
gen 31716
mp 283 31644 31717
intro 31718
= 1227 378
imp 31720 89
all 31721
imp 31722 89
= 10759 69
spec 31721 64 3142
subst 10772 268 17 3142 10774
subst 10761 10770 69 31726 10778
mp 31724 31725 31727
intro 31728
mp 31723 3142 31729
intro 31730
gen 31731
mp 271 3142 31732
intro 31733
dne 31734
intro 31735
gen 31736
gen 31737
gen 31738
mp 280 31719 31739
intro 31740
+ 2414 1
= 31742 69
imp 31743 89
all 31744
imp 31745 89
= 31742 5
imp 31747 89
all 31748
imp 31749 89
imp 31750 259
imp 2418 31751
spec 10923 2414 10924
spec 31752 59 31753
= 51 2414
imp 3756 259
spec 125 51 3142
spec 31756 2414 31757
mp 31755 31758 12954
mp 2418 31754 31759
= 31742 163
imp 31761 89
all 31762
imp 31763 89
imp 259 31764
imp 523 31765
= 26945 1225
imp 31767 89
all 31768
imp 31769 89
imp 123 31770
imp 389 31771
all 31772
spec 26960 5 26961
spec 31773 51 31774
spec 31766 1 31775
mp 255 31776 3142
mp 259 31777 3142
mp 31746 31760 31778
intro 31779
intro 31780
gen 31781
gen 31782
mp 267 31741 31783
intro 31784
gen 22383
mp 251 31785 31786
intro 31787
= 236 235
= 235 8325
imp 31790 1817
imp 1795 31791
= 8325 236
imp 31793 1323
imp 15494 31794
all 31795
spec 241 5 3142
spec 31796 17 31797
spec 31792 1 31798
mp 405 31799 11769
* 127 6
= 1 31801
refl 235
law 31803
subst 31802 235 236 3142 31804
mp 31789 31800 31805
subst 1125 5 17 31806 6513
mp 37 3142 31807
intro 31808
= 8325 235
imp 31810 3096
imp 147 31811
* 142 208
= 31813 236
imp 31814 16359
imp 4175 31815
all 31816
spec 241 17 3142
spec 31817 5 31818
spec 31812 1 31819
mp 132 31820 3142
mp 237 31821 3142
mp 37 3142 31822
intro 31823
mp 11764 31809 31824
intro 31825
dne 31826
intro 31827
gen 31828
gen 31829
gen 31830
mp 245 31788 31831
intro 31832
= 12846 0
= 142 143
= 1 9955
refl 9830
law 31837
subst 31836 9830 127 12483 31838
subst 31835 0 1 3798 31839
subst 18307 128 17 3142 31840
intro 31841
= 31331 0
= 27990 0
imp 31844 206
spec 233 64 3142
spec 31845 1 31846
+ 7823 5
= 31848 1
= 1 31460
mulS 1 5
law 31851
refl 12846
law 31853
subst 31850 12846 31331 31852 31854
subst 31849 12846 0 3142 31855
mp 31843 31847 31856
mp 206 31842 31857
intro 31858
+ 31801 12846
+ 31801 0
= 31860 31861
+ 1 31460
= 31863 10709
= 31460 0
imp 31864 31865
+ 1 31465
= 31867 13
= 31465 5
imp 31868 31869
all 31870
spec 46 12846 3142
spec 31871 0 31872
spec 31866 31801 31873
* 142 183
+ 31875 31460
= 31876 1
* 128 6
* 6508 183
= 31879 1
* 127 183
= 31881 1
+ 31875 0
= 1 31883
add0 31801
law 31885
refl 31861
law 31887
subst 31884 31861 31801 31886 31888
= 1 31875
refl 31801
law 31891
subst 31890 31801 13690 3142 31892
subst 31882 31801 31861 31889 31893
* 1 183
= 31879 31895
refl 31878
law 31897
subst 31896 128 17 3142 31898
subst 31880 13690 31861 31894 31899
+ 8066 127
+ 64 31901
+ 1 31902
= 1 31879
* 9492 11220
* 6570 20493
= 31906 1
+ 1 64
+ 31908 31901
+ 29956 1
+ 5 27990
= 31910 31911
spec 22 64 27345
spec 31912 31901 31913
* 1 11220
* 127 11220
+ 31915 31916
* 5 20493
* 142 20493
+ 31918 31919
= 31920 1
+ 31908 31916
+ 29956 31919
= 31923 31910
= 31919 1
+ 127 8066
spec 9515 8066 9516
+ 6844 163
+ 6591 161
= 31929 1
+ 127 163
+ 142 161
= 31932 143
refl 31931
law 31934
subst 31933 163 8066 8373 31935
= 31929 12459
refl 31928
law 31938
subst 31937 6844 127 7415 31939
subst 31930 31931 31926 31936 31940
* 142 246
+ 6591 1227
= 31942 31943
spec 30023 51 30024
spec 31944 5 31945
subst 31925 31928 31926 31941 31946
subst 31925 31926 31901 31927 31947
refl 31922
law 31949
subst 31924 31916 31901 31948 31950
+ 1 31919
= 31920 31952
= 31918 1
+ 52 64
+ 12795 7823
+ 1 7823
= 31956 31957
refl 31955
law 31959
subst 31958 52 1 12799 31960
spec 12805 5 12807
subst 31954 31955 31908 31961 31962
refl 31917
law 31964
subst 31953 31915 31908 31963 31965
subst 31921 31922 31909 31951 31966
* 6570 1
+ 59 1227
= 31968 31969
spec 79 127 27457
spec 31970 11220 31971
subst 31907 31917 31909 31967 31972
subst 31907 31909 31903 31914 31973
* 9492 6
* 6570 183
= 31976 31968
refl 31975
law 31978
subst 31977 6 11220 29731 31979
subst 31896 128 9492 9517 31898
subst 31880 31975 31905 31980 31981
subst 31880 31905 31903 31974 31982
subst 31904 31878 31903 31983 31898
+ 31901 31908
+ 2247 142
+ 31986 29956
= 31987 1
+ 64 127
+ 1 31989
+ 8066 31990
+ 7823 142
+ 5 31992
+ 2247 31993
= 31994 1
+ 8066 31989
+ 1 31996
+ 2247 31992
+ 5 31998
= 31999 8
+ 2247 27990
+ 7823 12303
= 32001 32002
spec 30128 64 30129
spec 32003 127 32004
refl 31997
law 32006
subst 32000 31996 31902 32005 32007
spec 30128 1 30129
spec 29188 31989 32009
subst 31995 31997 31903 32008 32010
+ 127 31908
+ 8066 32012
+ 142 29956
+ 2247 32014
= 32015 12303
= 32014 1
+ 127 64
+ 1 32018
+ 142 7823
+ 5 32020
= 32021 8
spec 9515 64 9516
refl 32019
law 32024
subst 32022 32018 31989 32023 32025
spec 10042 64 27771
subst 32017 32019 31990 32026 32027
refl 32013
law 32029
subst 32016 32012 31990 32028 32030
+ 31986 1
+ 2247 143
= 32032 32033
+ 1050 5
+ 32035 1
= 32036 30125
all 32037
spec 23 8066 3142
spec 32038 127 32039
spec 32034 31908 32040
subst 31988 32013 31991 32031 32041
subst 31988 31991 31903 32011 32042
+ 31901 12846
+ 31986 31460
= 32045 32032
= 31460 1
= 31460 59
subst 32048 6 11220 29731 31854
subst 32047 31915 31908 31963 32049
refl 32044
law 32051
subst 32046 12846 31908 32050 32052
= 31876 31863
= 31875 1
= 31875 1227
subst 32056 6 11220 29731 31892
subst 32055 31916 31901 31948 32057
refl 31860
law 32059
subst 32054 31801 31901 32058 32060
subst 31877 32044 31985 32053 32061
subst 31877 31985 31903 32043 32062
subst 31877 31903 31878 31984 32063
subst 31877 31878 31861 31900 32064
mp 31862 31874 32065
mp 31834 31859 32066
mp 3096 3142 32067
intro 32068
gen 32069
mp 131 3142 32070
intro 32071
dne 32072
intro 32073
intro 32074
gen 32075
gen 32076
gen 32077
mp 242 31833 32078
intro 32079
+ 5 208
= 32081 0
= 208 0
imp 32082 32083
imp 232 32084
all 32085
= 10709 0
imp 32087 22338
ind 232
mp 32088 32089 22353
= 9 0
nz 8
law 32092
s 18
= 32094 1
+ 17 6
= 1 32096
addS 5 1
law 32098
refl 32081
law 32100
subst 32097 32081 9 32099 32101
subst 32095 32081 0 3142 32102
mp 32091 32093 32103
intro 32104
dne 32105
intro 32106
intro 32107
gen 32108
mp 32086 32090 32109
gen 32110
mp 234 32080 32111
intro 32112
spec 6555 1 6556
spec 8660 5 32114
spec 16167 1 16168
mp 123 32116 3142
mp 202 32117 3142
mp 201 32115 32118
mp 219 32119 3142
mp 12046 12047 32120
intro 32121
dne 32122
intro 32123
intro 32124
gen 32125
gen 32126
mp 230 32113 32127
intro 32128
spec 2490 1 3142
+ 591 5
= 32131 1
= 1 148
refl 150
law 32134
subst 32133 150 17 3142 32135
subst 1105 17 150 32136 4276
= 32131 143
+ 51 9492
+ 127 208
+ 142 6
= 1 32141
= 32141 1
+ 142 11220
= 32144 1
+ 51 6508
= 32146 246
refl 20545
law 32148
subst 32147 128 9492 9517 32149
+ 142 246
+ 51 143
= 32151 32152
spec 27763 51 27764
spec 32153 1 32154
subst 32145 20545 32139 32150 32155
= 32141 143
refl 32140
law 32158
subst 32157 208 246 12167 32159
subst 32143 20544 32139 32156 32160
subst 32142 32140 32139 32161 32159
+ 12445 1
+ 12447 5
= 32164 1
+ 12447 1
= 32166 32152
spec 11224 127 11225
spec 32167 1 32168
subst 32165 20545 32139 32150 32169
= 32131 13
refl 695
law 32172
subst 32171 313 12445 12493 32173
subst 32132 32163 32139 32170 32174
subst 32132 32139 32140 32162 32175
subst 32138 208 5 23842 32176
subst 32132 150 17 32137 32177
mp 2024 32130 32178
intro 32179
mp 2492 3142 32180
intro 32181
gen 32182
mp 211 3501 32183
intro 32184
dne 32185
mp 2027 3142 32186
intro 32187
= 127 128
subst 32189 0 1 3798 20274
subst 7254 25 5 3142 32190
mp 37 3142 32191
intro 32192
dne 32193
mp 2027 3142 32194
intro 32195
mp 207 32188 32196
intro 32197
dne 32198
mp 2027 3142 32199
intro 32200
gen 32201
mp 122 3142 32202
intro 32203
dne 32204
intro 32205
intro 32206
gen 32207
gen 32208
mp 226 32129 32209
intro 32210
= 8 183
imp 32212 89
all 32213
imp 32214 89
imp 2108 32215
all 32216
imp 221 32217
all 32218
imp 112 89
imp 32220 1155
all 32221
ind 221
mp 112 3142 10974
intro 32224
dne 32225
intro 32226
gen 32227
mp 32222 32223 32228
spec 190 1 3142
spec 189 17 32230
spec 11766 1 3142
imp 665 16682
spec 190 17 3142
spec 32233 1 32234
mp 136 32235 3142
subst 4168 208 5 23842 32236
mp 2027 3142 32237
intro 32238
mp 302 32232 32239
mp 294 32231 32240
subst 31448 208 5 23842 32241
mp 8579 3142 32242
intro 32243
gen 32244
mp 211 3501 32245
intro 32246
dne 32247
mp 32215 3142 32248
intro 32249
spec 112 6 3142
subst 12704 0 1 3798 32251
mp 32215 3142 32252
intro 32253
mp 207 32250 32254
intro 32255
dne 32256
intro 32257
gen 32258
intro 32259
gen 32260
mp 32219 32229 32261
mp 222 32211 32262
intro 32263
imp 32083 89
= 6 208
imp 32266 89
all 32267
imp 32268 89
imp 32265 32269
imp 213 32270
all 32271
imp 22338 89
= 0 208
imp 32274 89
all 32275
imp 32276 89
imp 32273 32277
ind 213
mp 22338 3142 6525
intro 32280
dne 32281
intro 32282
mp 32278 32279 32283
= 208 208
spec 32267 1 3142
refl 208
law 32287
mp 32285 32286 32288
intro 32289
intro 32290
intro 32291
gen 32292
mp 32272 32284 32293
mp 214 32264 32294
intro 32295
mp 201 32115 3142
spec 125 1 3142
spec 124 5 32298
subst 1125 5 1 3142 6513
mp 1775 32299 32300
mp 219 32297 32301
mp 12046 12047 32302
intro 32303
intro 32304
gen 32305
gen 32306
mp 205 32296 32307
intro 32308
nz 1
law 32310
= 32081 9901
+ 1 6
= 32313 10709
= 6 0
imp 32314 32315
+ 1 183
= 32317 13
= 183 5
imp 32318 32319
all 32320
spec 46 208 3142
spec 32321 0 32322
spec 32316 5 32323
= 32096 1
subst 29702 5 9901 9907 3142
+ 17 11220
= 32327 1
+ 17 246
= 32329 29711
spec 27612 51 27613
spec 32330 1 32331
subst 32328 11222 29699 29709 32332
= 32096 25
subst 32334 208 246 12167 32101
subst 32325 28720 29699 32333 32335
subst 32325 29699 7 29736 32336
subst 32325 7 9901 32326 32337
mp 32312 32324 32338
mp 32083 32311 32339
mp 89 3142 32340
intro 32341
gen 32342
mp 194 3142 32343
intro 32344
dne 32345
intro 32346
gen 32347
mp 197 32309 32348
intro 32349
spec 11585 1 3142
+ 313 5
= 32352 208
subst 1125 5 25 9787 6513
= 32352 1
+ 51 42
s 25
s 150
= 1 32358
= 32358 1
+ 42 51
+ 22926 51
= 32362 1
+ 1 20493
spec 28721 17 28723
+ 1 20517
+ 5 12474
= 32367 8
refl 32366
law 32369
subst 32368 20517 20493 20520 32370
+ 22926 1
= 32372 27610
spec 22 17 27345
spec 32373 51 32374
subst 32363 32366 32364 32371 32375
subst 32363 32364 32356 32365 32376
s 42
= 1 32362
+ 42 0
s 32380
+ 22926 0
s 32382
= 32383 208
add0 42
law 32385
refl 32381
law 32387
subst 32384 32380 42 32386 32388
addS 42 0
law 32390
subst 32363 32381 32378 32389 32391
refl 32361
law 32393
subst 32379 32361 32378 32392 32394
= 32358 208
refl 32357
law 32397
subst 32396 25 42 22961 32398
subst 32360 32378 32361 32395 32399
subst 32360 32361 32356 32377 32400
subst 32359 32357 32356 32401 32398
+ 12445 5
= 32403 1
+ 51 150
= 32405 246
refl 29711
law 32407
subst 32406 25 42 22961 32408
= 32163 20545
spec 11224 17 11225
spec 32410 1 32411
subst 32404 29711 32356 32409 32412
= 32352 13
refl 184
law 32415
subst 32414 183 20493 20534 32416
subst 32355 29710 32356 32413 32417
subst 32355 32356 32357 32402 32418
subst 32353 25 5 32354 32419
mp 185 32351 32420
intro 32421
mp 11587 3142 32422
intro 32423
gen 32424
mp 122 3142 32425
intro 32426
dne 32427
intro 32428
gen 32429
gen 32430
mp 191 32350 32431
intro 32432
spec 145 1 3142
+ 128 5
= 32435 18
= 10059 128
= 6508 127
imp 32437 32438
= 25190 8
= 6509 5
imp 32440 32441
all 32442
spec 40 128 3142
spec 32443 17 32444
spec 32439 5 32445
+ 6508 17
= 32447 1
+ 1 22926
+ 148 5
= 1 32450
= 32450 1
+ 2658 5
= 32453 1
+ 5 9492
spec 32 127 27628
+ 17 6508
= 32457 25
refl 27610
law 32459
subst 32458 128 9492 9517 32460
+ 2658 1
+ 17 143
= 32462 32463
spec 27304 127 27305
spec 32464 1 32465
subst 32454 27610 32455 32461 32466
subst 32454 32455 32449 32456 32467
= 32450 13
refl 174
law 32470
subst 32469 150 22926 23243 32471
subst 32452 32372 32449 32468 32472
subst 32451 174 32449 32473 32471
+ 9492 5
+ 6570 17
= 32476 1
+ 1 150
+ 5 148
= 32479 8
refl 32478
law 32481
subst 32480 150 22926 23243 32482
+ 6570 1
= 32484 10041
spec 22 127 27345
spec 32485 5 32486
subst 32477 32478 32449 32483 32487
= 32447 42
refl 32435
law 32490
subst 32489 128 9492 9517 32491
subst 32448 32475 32449 32488 32492
subst 32448 32449 174 32474 32493
subst 32448 174 18 3142 32494
mp 32436 32446 32495
mp 129 32434 32496
intro 32497
mp 147 3142 32498
intro 32499
gen 32500
mp 177 3142 32501
intro 32502
dne 32503
intro 32504
gen 32505
gen 32506
gen 32507
mp 182 32433 32508
intro 32509
= 12386 161
imp 32511 89
all 32512
imp 32513 89
= 12398 1541
imp 32515 89
all 32516
imp 32517 89
+ 8066 1227
+ 1541 32519
= 32520 161
spec 32516 32519 3142
+ 2247 64
+ 6963 32523
= 32524 1461
subst 7309 505 142 3142 7315
subst 1708 142 505 32526 22208
* 7308 5
+ 2247 32528
+ 6963 32529
* 7308 1
= 32530 32531
= 1 6508
refl 128
law 32534
subst 32533 128 17 3142 32535
subst 1105 17 128 32536 4276
= 32530 1
+ 8066 1050
+ 8344 32539
+ 64 32540
* 505 128
* 7308 6508
= 1 32543
= 32543 1
* 7333 9492
* 7336 6570
= 32547 1
+ 64 8066
+ 8344 1050
+ 32549 32550
+ 7823 2247
+ 1361 8034
+ 32552 32553
= 32554 1
+ 8066 32550
+ 64 32556
+ 2247 32553
+ 7823 32558
= 32559 27990
+ 2247 10036
+ 1361 12303
= 32561 32562
spec 30128 8344 30129
spec 32563 1050 32564
refl 32557
law 32566
subst 32560 32556 32540 32565 32567
+ 32552 1
= 32569 32002
spec 28095 8066 28096
spec 32570 32550 32571
subst 32555 32557 32541 32568 32572
* 5 9492
* 394 9492
+ 32574 32575
* 17 6570
* 542 6570
+ 32577 32578
= 32579 1
+ 32549 32575
+ 32552 32578
= 32582 32569
= 32578 1
+ 1194 1541
+ 2127 6963
= 32586 1
+ 8344 1541
+ 1361 6963
= 32589 10036
spec 10069 127 10070
refl 32588
law 32592
subst 32590 1541 1050 32591 32593
+ 1 6963
= 32586 32595
refl 32585
law 32597
subst 32596 1194 8344 10071 32598
subst 32587 32588 32550 32594 32599
* 542 8
+ 2127 2129
= 32601 32602
spec 23688 1 23689
spec 32603 127 32604
subst 32584 32585 32550 32600 32605
refl 32581
law 32607
subst 32583 32575 32550 32606 32608
+ 1 32578
= 32579 32610
= 32577 1
+ 59 8066
+ 69 2247
= 32614 12304
refl 32613
law 32616
subst 32615 59 64 7857 32617
spec 13716 1 13717
spec 72 127 32619
subst 32612 32613 32549 32618 32620
refl 32576
law 32622
subst 32611 32574 32549 32621 32623
subst 32580 32581 32551 32609 32624
* 7336 1
+ 70 2129
= 32626 32627
* 150 1
+ 268 59
= 32629 32630
all 32631
spec 80 5 3142
spec 32632 394 32633
spec 32628 9492 32634
subst 32548 32576 32551 32625 32635
subst 32548 32551 32541 32573 32636
* 7333 128
* 7336 6508
= 32639 32626
refl 32638
law 32641
subst 32640 128 9492 9517 32642
* 1 6508
= 32543 32644
refl 32542
law 32646
subst 32645 505 7333 7341 32647
subst 32545 32638 32546 32643 32648
subst 32545 32546 32541 32637 32649
subst 32544 32542 32541 32650 32647
+ 8344 8066
+ 64 32652
+ 1050 32653
+ 1361 2247
+ 7823 32655
+ 8034 32656
= 32657 1
+ 1050 32652
+ 64 32659
+ 8034 32655
+ 7823 32661
= 32662 27990
= 32661 1
+ 1050 8066
+ 8344 32665
+ 8034 2247
+ 1361 32667
= 32668 10036
+ 1 8034
= 9647 32670
spec 15 1050 3142
spec 32671 8066 32672
refl 32666
law 32674
subst 32669 32665 32539 32673 32675
+ 8034 10036
+ 1361 9647
= 32677 32678
+ 8138 8
+ 8138 1
+ 5 32681
= 32680 32682
all 32683
spec 34 1050 3142
spec 32684 8344 32685
spec 32679 8066 32686
subst 32664 32666 32540 32676 32687
refl 32660
law 32689
subst 32663 32659 32540 32688 32690
+ 8034 27990
+ 7823 9647
= 32692 32693
spec 32684 64 32685
spec 32694 32652 32695
subst 32658 32660 32541 32691 32696
* 505 1
+ 8066 32698
+ 1050 32699
+ 8034 32529
= 32701 9647
= 32529 1
+ 64 8344
+ 8066 32704
+ 7823 1361
+ 2247 32706
= 32707 1
+ 8066 8344
+ 64 32709
+ 2247 1361
+ 7823 32711
= 32712 27990
spec 12305 8344 12306
refl 32710
law 32715
subst 32713 32709 32652 32714 32716
spec 32003 8344 32004
subst 32708 32710 32653 32717 32718
= 32529 12303
= 32528 1
* 7333 1
* 7336 5
= 32723 1
+ 59 1194
+ 69 2127
= 32726 1
+ 64 1194
+ 7823 2127
= 32729 27990
refl 32728
law 32731
subst 32730 1194 8344 10071 32732
= 32726 23657
refl 32725
law 32735
subst 32734 59 64 7857 32736
subst 32727 32728 32704 32733 32737
spec 32628 1 32634
subst 32724 32725 32704 32738 32739
= 32528 64
refl 32698
law 32742
subst 32741 505 7333 7341 32743
subst 32721 32722 32704 32740 32744
refl 32699
law 32746
subst 32720 32698 32704 32745 32747
subst 32703 32705 32653 32719 32748
refl 32700
law 32750
subst 32702 32699 32653 32749 32751
+ 1 32529
= 32530 32753
+ 1541 32699
refl 32755
law 32756
subst 32754 1541 1050 32591 32757
subst 32538 32700 32654 32752 32758
subst 32538 32654 32541 32697 32759
subst 32538 32541 32542 32651 32760
subst 32532 128 17 32537 32761
subst 32525 505 142 32527 32762
mp 32521 32522 32763
intro 32764
mp 32518 3142 32765
intro 32766
gen 32767
mp 131 3142 32768
intro 32769
dne 32770
mp 32514 3142 32771
intro 32772
gen 32773
mp 146 3142 32774
intro 32775
dne 32776
intro 32777
intro 32778
gen 32779
gen 32780
gen 32781
gen 32782
mp 173 32510 32783
intro 32784
+ 20486 1
= 32786 148
imp 32787 89
all 32788
imp 32789 89
+ 1544 1
= 32791 20486
imp 32792 89
all 32793
imp 32794 89
+ 20486 8
= 32796 148
spec 32793 8 3142
+ 1544 18
= 32799 9492
+ 7308 1
= 32799 32801
= 32799 1
+ 5 9990
+ 1 32804
+ 505 128
+ 7308 6508
= 1 32807
= 32807 1
+ 7333 9492
+ 7336 6570
= 32811 1
+ 1 9990
+ 5 32813
spec 32 9990 27628
+ 394 9492
+ 5 32816
+ 542 6570
+ 17 32818
= 32819 25
= 32818 1
+ 1 20486
+ 5 1544
= 32823 8
spec 7339 127 7340
refl 32822
law 32826
subst 32824 20486 9990 32825 32827
+ 549 8
+ 5 6815
= 32829 32830
all 32831
spec 34 394 3142
spec 32832 1 32833
spec 20509 127 32834
subst 32821 32822 32813 32828 32835
refl 32817
law 32837
subst 32820 32816 32813 32836 32838
+ 7336 1
+ 17 6698
= 32840 32841
spec 27304 394 27305
spec 32842 9492 32843
subst 32812 32817 32814 32839 32844
subst 32812 32814 32805 32815 32845
+ 7333 128
+ 7336 6508
= 32848 32840
refl 32847
law 32850
subst 32849 128 9492 9517 32851
+ 1 6508
= 32807 32853
refl 32806
law 32855
subst 32854 505 7333 7341 32856
subst 32809 32847 32810 32852 32857
subst 32809 32810 32805 32846 32858
subst 32808 32806 32805 32859 32856
+ 9990 13
+ 10001 23369
= 32862 1
+ 1 7333
+ 127 32864
+ 5 7336
+ 142 32866
= 32867 1
+ 127 7333
+ 1 32869
+ 142 7336
+ 5 32871
= 32872 8
+ 142 25
= 32874 32463
spec 27763 5 27764
spec 32875 394 32876
refl 32870
law 32878
subst 32873 32869 32804 32877 32879
spec 10042 7333 27771
subst 32868 32870 32805 32880 32881
+ 394 13
+ 127 32883
+ 542 23369
+ 142 32885
= 32886 143
= 32885 1
+ 1 505
+ 5 7308
= 32890 8
refl 32889
law 32892
subst 32891 505 7333 7341 32893
spec 20509 5 32834
subst 32888 32889 32864 32894 32895
refl 32884
law 32897
subst 32887 32883 32864 32896 32898
+ 10001 1
+ 142 6698
= 32900 32901
= 23424 27760
all 32903
spec 23 127 3142
spec 32904 394 32905
spec 32902 13 32906
subst 32863 32884 32865 32899 32907
subst 32863 32865 32805 32882 32908
+ 9990 8
+ 10001 18
= 32911 32900
refl 32910
law 32913
subst 32912 8 13 23391 32914
+ 1 18
= 32799 32916
refl 32796
law 32918
subst 32917 20486 9990 32825 32919
subst 32803 32910 32861 32915 32920
subst 32803 32861 32805 32909 32921
subst 32803 32805 32806 32860 32922
subst 32802 128 17 32537 32923
subst 32800 505 142 32527 32924
mp 32797 32798 32925
intro 32926
mp 32795 3142 32927
intro 32928
gen 32929
mp 131 3142 32930
intro 32931
dne 32932
mp 32790 3142 32933
intro 32934
gen 32935
mp 146 3142 32936
intro 32937
dne 32938
intro 32939
intro 32940
gen 32941
gen 32942
gen 32943
gen 32944
mp 160 32785 32945
intro 32946
= 10040 17
spec 11749 8 3142
+ 394 18
= 32950 1
= 32950 13
subst 6510 6508 127 3142 6519
subst 1894 127 6508 32953 16905
+ 1 6570
+ 6509 5
= 1 32956
= 32956 1
+ 6573 5
= 32959 1
+ 5 9514
spec 32 142 27628
+ 17 505
= 32963 25
refl 10041
law 32965
subst 32964 143 9514 9691 32966
+ 6573 1
+ 17 4171
= 32968 32969
spec 27304 142 27305
spec 32970 1 32971
subst 32960 10041 32961 32967 32972
subst 32960 32961 32955 32962 32973
= 32956 13
refl 10059
law 32976
subst 32975 6508 6570 6578 32977
subst 32958 32484 32955 32974 32978
subst 32957 10059 32955 32979 32977
+ 142 13
+ 394 23369
= 32982 1
+ 5 6509
= 32984 8
refl 32853
law 32986
subst 32985 6508 6570 6578 32987
spec 20510 1 20511
spec 27762 5 32989
subst 32983 32853 32955 32988 32990
= 32950 4171
refl 10040
law 32993
subst 32992 8 13 23391 32994
subst 32951 32981 32955 32991 32995
subst 32951 32955 10059 32980 32996
subst 32952 6508 127 32954 32997
subst 32951 128 17 32537 32998
mp 32948 32949 32999
intro 33000
mp 11751 3142 33001
intro 33002
gen 33003
mp 131 3142 33004
intro 33005
dne 33006
mp 15494 3142 33007
intro 33008
gen 33009
mp 131 3142 33010
intro 33011
dne 33012
intro 33013
intro 33014
gen 33015
gen 33016
gen 33017
mp 141 32947 33018
intro 33019
= 9901 1
spec 121 0 3142
= 9840 1
subst 33023 5 1 3142 9904
mp 33021 33022 33024
intro 33025
intro 33026
gen 33027
gen 33028
mp 126 33020 33029
intro 33030
= 11308 208
spec 115 51 3142
= 1 6
subst 33034 208 246 12167 32288
subst 12144 246 208 33035 12141
mp 33032 33033 33036
intro 33037
gen 33038
mp 118 33031 33039
intro 33040
spec 110 1 3142
mp 3 33042 21824
intro 33043
gen 33044
mp 113 33041 33045
intro 33046
= 10709 1
spec 105 0 3142
mp 33048 33049 12149
intro 33050
gen 33051
mp 108 33047 33052
intro 33053
= 13620 0
spec 100 0 3142
mp 33055 33056 13624
intro 33057
gen 33058
mp 103 33054 33059
intro 33060
spec 95 1 3142
mp 56 33062 12160
intro 33063
gen 33064
mp 98 33061 33065
intro 33066
spec 90 51 3142
mp 53 33068 12799
intro 33069
gen 33070
mp 93 33067 33071
intro 33072
* 69 208
* 17 236
= 33074 33075
imp 84 33076
all 33077
* 59 0
* 5 13620
= 33079 33080
ind 84
* 69 0
= 33083 1
= 14725 70
refl 13621
law 33086
subst 33085 0 13620 13627 33087
= 1 14725
mul0 5
law 33090
subst 33089 13621 0 33091 33087
subst 4269 13621 33080 33088 33092
mul0 59
law 33094
subst 33084 0 33080 33093 33095
mp 33081 33082 33096
* 378 6
= 33098 1
+ 82 69
* 378 5
+ 33101 378
= 33102 1
+ 83 69
+ 30343 378
= 33105 1
* 17 13686
* 127 13687
= 33108 268
mulS 5 1
law 33110
subst 13691 236 13686 33111 13724
refl 33107
law 33113
subst 33109 13686 236 33112 33114
= 1 33108
* 127 1090
+ 30343 268
= 33117 33118
spec 9509 59 9510
spec 33119 5 33120
subst 33116 33107 33104 33121 33114
subst 33106 33107 33075 33115 33122
= 33102 29516
refl 33100
law 33125
subst 33124 82 83 3142 33126
subst 33103 33104 33075 33123 33127
mulS 69 1
law 33129
subst 33099 33100 33075 33128 33130
intro 33131
gen 33132
mp 33078 33097 33133
gen 33134
gen 33135
mp 87 33073 33136
intro 33137
* 2679 5
= 33139 1
* 1 18
* 5 2679
= 33142 1
+ 7854 64
+ 8066 7823
= 33145 1
+ 70 64
+ 163 7823
= 33148 13143
spec 66 1 3142
spec 65 5 33150
refl 33147
law 33152
subst 33149 64 59 33151 33153
= 33145 31957
spec 65 17 33150
refl 33144
law 33157
subst 33155 7854 70 33156 33158
subst 33146 33147 77 33154 33159
* 5 128
+ 8066 59
= 33161 33162
spec 73 17 12806
spec 33163 5 33164
subst 33143 33144 77 33160 33165
* 2679 1
* 1 2679
= 33167 33168
spec 66 18 3142
spec 33169 1 33170
subst 33140 33141 77 33166 33171
gen 33172
gen 33173
gen 33174
mp 81 33138 33175
intro 33176
* 17 32081
+ 69 235
= 33178 33179
imp 72 33180
all 33181
* 5 10709
+ 59 13621
= 33183 33184
ind 72
* 17 9901
= 33187 1
= 69 1
+ 59 0
+ 69 0
= 33191 1090
refl 33190
law 33193
subst 33192 0 13621 33092 33194
= 1 33191
add0 59
law 33197
subst 33196 33190 59 33198 33194
subst 33189 33190 33184 33195 33199
= 33187 70
refl 33183
law 33202
subst 33201 10709 1 12149 33203
subst 33188 59 33184 33200 33204
mp 33185 33186 33205
* 127 32096
= 33207 1
* 17 9
* 127 32094
= 33210 1
+ 68 17
* 127 18
+ 33213 127
= 33214 1
+ 71 17
+ 378 163
+ 33217 127
= 33218 1
+ 70 17
+ 69 33220
+ 163 127
+ 378 33222
= 33223 1277
mulS 17 1
law 33225
subst 31802 235 33220 33226 31804
refl 33221
law 33228
subst 33224 33220 235 33227 33229
+ 33217 1
+ 378 13143
= 33231 33232
+ 21876 1
+ 1308 8
= 33234 33235
all 33236
spec 23 69 3142
spec 33237 70 33238
spec 33233 17 33239
subst 33219 33221 33179 33230 33240
= 33214 9492
refl 33212
law 33243
subst 33242 68 71 3142 33244
subst 33215 33216 33179 33241 33245
mulS 17 8
law 33247
subst 33211 33212 33179 33246 33248
= 33207 268
refl 33178
law 33251
subst 33250 32081 9 32099 33252
subst 33208 33209 33179 33249 33253
intro 33254
gen 33255
mp 33182 33206 33256
gen 33257
gen 33258
mp 75 33177 33259
intro 33260
= 236 31102
imp 65 33262
all 33263
= 13620 48
ind 65
= 13621 1
subst 20005 48 0 20003 20007
subst 33267 0 48 33268 13624
mp 33265 33266 33269
* 6 17
= 1 33271
spec 62 1 3142
spec 61 5 33273
refl 31102
law 33275
subst 33272 31102 13689 33274 33276
subst 13728 59 64 3142 13730
subst 13688 13689 31102 33277 33278
subst 13692 13686 31102 33279 33111
intro 33280
gen 33281
mp 33264 33270 33282
gen 33283
mp 67 33261 33284
intro 33285
* 6 208
+ 236 208
= 33287 33288
imp 61 33289
all 33290
+ 13620 0
= 31220 33292
ind 61
= 31224 1
+ 13621 0
= 1 33296
add0 13620
law 33298
refl 33292
law 33300
subst 33297 33292 13620 33299 33301
subst 4269 13620 33292 33302 13627
subst 33295 0 33292 33303 31228
mp 33293 33294 33304
* 183 6
= 33306 1
+ 22103 183
= 33308 1
+ 60 6
+ 69 5
+ 33311 183
= 33312 1
+ 60 5
s 33314
+ 33311 17
s 33316
= 33317 1
+ 13686 1
s 33319
+ 13687 5
s 33321
= 33322 1
+ 13686 208
+ 13687 6
= 33325 32313
refl 33324
law 33327
subst 33326 13686 236 33112 33328
= 1 33325
addS 13686 1
law 33331
subst 33330 33324 33320 33332 33328
subst 33323 33324 33288 33329 33333
= 33317 208
+ 33311 1
+ 1090 5
= 33336 33337
+ 475 1
+ 1277 5
= 33339 33340
all 33341
spec 29 59 3142
spec 33342 1 33343
spec 33338 5 33344
refl 33315
law 33346
subst 33335 33314 33319 33345 33347
subst 33318 33320 33288 33334 33348
addS 60 5
law 33350
subst 33313 33315 33288 33349 33351
= 33308 32317
subst 33353 58 60 3142 31344
subst 33309 33310 33288 33352 33354
mulS 6 1
law 33356
subst 33307 31342 33288 33355 33357
intro 33358
gen 33359
mp 33291 33305 33360
gen 33361
mp 63 33286 33362
intro 33363
* 51 208
= 33365 208
imp 56 33366
all 33367
* 51 0
= 33369 0
ind 56
mul0 51
law 33372
mp 33370 33371 33373
* 51 6
= 33375 1
+ 55 51
+ 790 51
= 33378 1
+ 55 0
s 33380
+ 790 0
s 33382
= 33383 1
subst 12159 55 1 3142 12162
= 33383 208
add0 55
law 33387
refl 33381
law 33389
subst 33386 33380 55 33388 33390
subst 33384 12130 208 33385 33391
addS 55 0
law 33393
subst 33379 33381 208 33392 33394
mulS 51 1
law 33396
subst 33376 33377 208 33395 33397
intro 33398
gen 33399
mp 33368 33374 33400
mp 57 33364 33401
intro 33402
= 12795 1
+ 13620 1
+ 13621 5
= 33406 1
= 33406 13
refl 33405
law 33409
subst 33408 13620 0 13624 33410
subst 33407 2 1 21824 33411
mulS 1 0
law 33413
subst 33404 33405 1 33412 33414
gen 33415
mp 54 33403 33416
intro 33417
* 0 208
= 33419 0
imp 49 33420
all 33421
= 2408 0
ind 49
mp 33423 33424 12940
* 0 6
= 33426 1
+ 48 0
+ 20004 0
= 33429 1
add0 48
law 33431
subst 33430 48 0 3142 33432
mulS 0 1
law 33434
subst 33427 33428 0 33433 33435
intro 33436
gen 33437
mp 33422 33425 33438
mp 50 33418 33439
intro 33440
= 128 25
imp 33442 3096
= 143 8
imp 33444 16359
all 33445
spec 40 17 3142
spec 33446 5 33447
spec 33443 1 33448
= 150 1
= 22926 1
spec 14 5 12140
subst 33451 13 8 33452 3142
subst 33450 42 8 33453 22961
mp 36 33449 33454
intro 33455
gen 33456
gen 33457
gen 33458
mp 47 33441 33459
intro 33460
+ 17 208
= 33462 32081
imp 33463 37
imp 38 33464
all 33465
= 9901 10709
imp 33467 119
ind 38
subst 33023 10709 1 12149 3142
subst 1324 9901 1 33470 9907
intro 33471
mp 33468 33469 33472
= 32357 9
inj 25 8
law 33475
+ 127 6
= 33477 1
subst 33478 32081 9 32099 3142
= 1 33477
addS 17 1
law 33481
refl 33462
law 33483
subst 33480 33462 32357 33482 33484
subst 32360 33462 9 33479 33485
mp 33474 33476 33486
mp 36 3142 33487
intro 33488
intro 33489
gen 33490
mp 33466 33473 33491
gen 33492
gen 33493
mp 41 33461 33494
intro 33495
+ 127 18
= 33497 1
+ 2679 5
= 33499 1
+ 23369 1
+ 2660 1
= 33502 28017
spec 27304 17 27305
spec 33503 1 33504
= 33499 13
spec 20518 5 20519
refl 19
law 33508
subst 33506 18 23369 33507 33509
subst 33500 33501 31 33505 33510
= 1 33499
+ 2679 1
= 33513 28016
spec 10061 5 10062
spec 33514 1 33515
subst 33512 19 20 33516 33509
subst 33498 19 31 33511 33517
gen 33518
gen 33519
gen 33520
mp 35 33496 33521
intro 33522
+ 17 13
+ 150 17
= 1 33525
spec 10061 1 10062
spec 27303 5 33527
refl 26
law 33529
subst 33526 26 33524 33528 33530
= 33497 128
refl 20
law 33533
subst 33532 8 13 23391 33534
subst 33498 33524 26 33531 33535
subst 33500 20 26 33536 33516
gen 33537
gen 33538
gen 33539
mp 30 33523 33540
intro 33541
+ 18 208
+ 17 32081
= 33543 33544
imp 21 33545
all 33546
+ 8 0
+ 5 10709
= 33548 33549
ind 21
+ 18 0
= 33552 1
= 18 25
= 1 9901
refl 10709
law 33556
subst 33555 10709 1 12149 33557
subst 33554 1 10709 33558 9916
add0 8
law 33560
subst 33553 8 33549 33559 33561
mp 33550 33551 33562
+ 2679 6
= 33564 1
s 19
s 33499
= 33567 1
s 20
s 33497
= 33570 1
+ 17 9
+ 127 32094
= 33573 128
refl 33572
law 33575
subst 33574 9 32081 32102 33576
= 1 33573
addS 17 8
law 33579
subst 33578 33572 33569 33580 33576
subst 33571 33572 33544 33577 33581
= 33567 208
refl 33566
law 33584
subst 33583 19 20 3142 33585
subst 33568 33569 33544 33582 33586
addS 18 1
law 33588
subst 33565 33566 33544 33587 33589
intro 33590
gen 33591
mp 33547 33563 33592
gen 33593
gen 33594
mp 24 33542 33595
intro 33596
= 32081 29694
imp 14 33598
all 33599
= 10709 2
ind 14
= 1 23418
refl 2
law 33604
subst 33603 2 1 21824 33605
subst 33021 1 2 33606 12149
mp 33601 33602 33607
s 13
= 1 29697
spec 11 1 3142
spec 10 5 33611
subst 33610 29694 33609 33612 29741
= 32094 208
refl 9
law 33615
subst 33614 8 13 3142 33616
subst 32095 33609 29694 33613 33617
subst 32325 9 29694 33618 32099
intro 33619
gen 33620
mp 33600 33608 33621
gen 33622
mp 16 33597 33623
intro 33624
+ 6 208
s 32081
= 33626 33627
imp 10 33628
all 33629
+ 208 0
= 33631 12145
ind 10
+ 6 0
= 33634 1
subst 32266 1 10709 33558 32288
add0 208
law 33637
subst 33635 208 12145 33636 33638
mp 33632 33633 33639
+ 183 6
= 33641 1
s 7
s 29700
= 33644 1
s 9
s 32094
= 33647 208
refl 33646
law 33649
subst 33648 9 32081 32102 33650
= 33644 208
refl 33643
law 33653
subst 33652 7 9 3142 33654
subst 33645 33646 33627 33651 33655
addS 6 1
law 33657
subst 33642 33643 33627 33656 33658
intro 33659
gen 33660
mp 33630 33640 33661
gen 33662
mp 12 33625 33663
intro 33664
+ 0 208
= 33666 208
imp 3 33667
all 33668
= 12935 0
ind 3
mp 33670 33671 12937
+ 0 6
= 33673 1
s 2
s 23418
= 33676 208
refl 33675
law 33678
subst 33677 2 1 3142 33679
addS 0 1
law 33681
subst 33674 33675 208 33680 33682
intro 33683
gen 33684
mp 33669 33672 33685
mp 4 33665 33686"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4)))) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n2) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)))))))) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (n3 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n4)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n4)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4))))) → ((∃ n7 : Nat, ((n4 * n7) = n2)) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n2))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → False)))))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = (n3 + (n0 * n7))))))))))))))))))) :=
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
