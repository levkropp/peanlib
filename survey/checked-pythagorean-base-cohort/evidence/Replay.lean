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
* 0 0
+ 1 1
= 2 1
v n2
* 4 4
v n1
* 6 6
+ 5 7
v n0
* 9 9
= 8 10
+ 7 5
= 12 10
imp 11 13
all 14
all 15
all 16
v n3
* 18 18
+ 19 5
= 20 7
* 9 18
* 22 22
* 9 4
* 24 24
+ 23 25
* 9 6
* 27 27
= 26 28
imp 21 29
all 30
all 31
all 32
all 33
= 9 0
bot
imp 35 36
imp 29 21
imp 37 38
all 39
all 40
all 41
all 42
= 10 0
imp 44 35
all 45
+ 7 10
= 47 1
= 6 0
imp 49 37
imp 50 36
imp 48 51
all 52
all 53
* 6 9
v n4
= 55 56
imp 57 36
all 58
imp 59 36
= 55 18
imp 61 36
all 62
imp 63 36
s 0
= 9 65
imp 64 66
imp 60 67
all 68
imp 69 37
imp 11 70
all 71
all 72
all 73
s 6
+ 75 9
s 65
= 76 77
imp 78 36
all 79
imp 80 36
imp 37 66
imp 81 82
all 83
= 77 0
= 0 9
imp 85 86
+ 65 9
= 88 77
imp 89 36
all 90
imp 91 36
* 77 9
+ 93 0
= 94 6
imp 95 36
all 96
imp 97 36
imp 98 36
imp 92 99
imp 100 36
imp 92 101
imp 102 36
imp 87 103
imp 104 36
s 77
s 106
* 107 6
+ 5 108
* 107 9
+ 0 110
= 109 111
imp 112 36
all 113
imp 114 36
imp 115 36
all 116
imp 117 36
imp 105 118
all 119
= 65 9
imp 85 121
+ 77 9
= 123 77
imp 124 36
all 125
imp 126 36
+ 93 65
= 128 6
imp 129 36
all 130
imp 131 36
imp 132 36
imp 127 133
imp 134 36
imp 92 135
imp 136 36
imp 122 137
imp 138 36
+ 65 110
= 109 140
imp 141 36
all 142
imp 143 36
imp 144 36
all 145
imp 146 36
imp 139 147
all 148
+ 77 110
= 109 150
imp 151 36
all 152
imp 153 36
imp 154 36
all 155
imp 156 36
imp 157 36
all 158
* 56 56
+ 160 19
= 161 5
v n6
= 55 163
imp 164 36
all 165
imp 166 36
v n5
= 55 168
imp 169 36
all 170
imp 171 36
imp 172 66
imp 167 173
all 174
= 6 56
imp 85 176
s 4
+ 178 9
= 179 77
imp 180 36
all 181
imp 182 36
+ 93 4
= 184 168
imp 185 36
all 186
imp 187 36
imp 188 36
imp 183 189
imp 190 36
imp 92 191
imp 192 36
imp 177 193
imp 194 36
= 9 18
imp 85 196
+ 93 6
= 198 56
imp 199 36
all 200
imp 201 36
imp 202 36
imp 81 203
imp 204 36
imp 92 205
imp 206 36
imp 197 207
imp 208 36
imp 66 36
imp 49 210
imp 211 36
imp 212 36
= 6 65
imp 214 37
imp 215 36
imp 213 216
imp 209 217
imp 195 218
imp 175 219
imp 162 220
all 221
all 222
all 223
all 224
all 225
imp 226 36
imp 159 227
imp 228 36
imp 229 36
imp 149 230
imp 231 36
imp 232 36
imp 120 233
imp 234 36
imp 235 36
imp 84 236
imp 237 36
imp 238 36
imp 74 239
imp 240 36
imp 241 36
imp 54 242
imp 243 36
imp 244 36
imp 46 245
imp 246 36
imp 247 36
imp 43 248
imp 249 36
imp 250 36
imp 34 251
imp 252 36
imp 253 36
imp 17 254
imp 255 36
imp 256 36
imp 3 257
imp 258 36"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
* 0 0
+ 241 241
= 242 241
* 17 17
* 5 5
+ 244 245
* 1 1
= 246 247
+ 245 244
= 249 247
imp 248 250
all 251
all 252
all 253
* 122 122
+ 255 244
= 256 245
* 1 122
* 258 258
* 1 17
* 260 260
+ 259 261
* 64 64
= 262 263
imp 257 264
all 265
all 266
all 267
all 268
+ 51 1
= 270 17
imp 271 89
all 272
imp 273 89
= 270 5
imp 275 89
all 276
imp 277 89
= 270 69
imp 279 89
all 280
imp 281 89
imp 278 282
imp 274 283
all 284
all 285
= 247 0
imp 287 89
imp 202 288
all 289
imp 264 257
imp 202 291
all 292
all 293
all 294
all 295
imp 287 201
all 297
+ 245 247
= 299 241
= 5 0
imp 301 202
imp 302 89
imp 300 303
all 304
all 305
= 270 6
imp 307 89
all 308
imp 309 89
all 310
= 1 51
imp 97 312
imp 97 313
all 314
imp 315 89
= 59 137
imp 317 89
all 318
imp 319 89
= 59 122
imp 321 89
all 322
imp 323 89
imp 324 312
imp 320 325
all 326
imp 327 202
imp 248 328
all 329
all 330
all 331
s 51
= 7 333
imp 334 89
all 335
imp 336 89
imp 202 312
imp 337 338
all 339
= 333 0
= 0 1
imp 341 342
= 270 333
imp 344 89
all 345
imp 346 89
* 333 1
+ 348 0
= 349 5
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
imp 347 356
imp 357 89
imp 343 358
imp 359 89
s 333
s 361
* 362 5
+ 244 363
* 362 1
+ 0 365
= 364 366
imp 367 89
all 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 360 373
all 374
= 51 1
imp 341 376
+ 333 1
= 378 333
imp 379 89
all 380
imp 381 89
+ 348 51
= 383 5
imp 384 89
all 385
imp 386 89
imp 387 89
imp 382 388
imp 389 89
imp 347 390
imp 391 89
imp 377 392
imp 393 89
+ 51 365
= 364 395
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 394 402
all 403
imp 278 207
all 405
s 122
= 7 407
imp 408 89
all 409
imp 410 89
* 407 1
+ 412 5
= 413 17
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 420 89
all 421
imp 422 89
all 423
all 424
= 7 122
imp 426 89
all 427
imp 428 89
+ 69 1
= 430 122
imp 431 89
imp 429 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 278 440
all 441
all 442
= 17 0
= 1 122
imp 444 445
= 270 122
imp 447 89
all 448
imp 449 89
* 122 1
+ 451 5
= 452 137
imp 453 89
all 454
imp 455 89
imp 456 89
imp 429 457
imp 458 89
imp 450 459
imp 460 89
imp 446 461
imp 462 89
imp 434 463
all 464
all 465
all 466
all 467
= 25 69
imp 469 89
all 470
imp 471 89
imp 278 472
all 473
all 474
= 70 5
imp 476 89
all 477
imp 478 89
imp 202 118
imp 479 480
all 481
all 482
imp 226 89
all 484
imp 485 89
imp 486 201
all 487
= 451 17
imp 489 89
all 490
imp 491 89
= 451 18
imp 493 89
all 494
imp 495 89
= 451 5
imp 497 89
all 498
imp 499 89
imp 496 500
imp 492 501
all 502
all 503
all 504
imp 496 492
imp 500 506
all 507
all 508
all 509
+ 17 158
+ 0 451
= 511 512
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 519 479
all 520
all 521
+ 17 137
v n5
* 524 5
+ 523 525
+ 17 122
* 524 1
+ 527 528
= 526 529
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
+ 137 525
+ 122 528
= 537 538
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 536 545
all 546
all 547
all 548
all 549
* 137 5
+ 122 551
* 137 1
+ 17 553
= 552 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
+ 17 551
+ 122 553
= 562 563
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 561 570
all 571
all 572
all 573
imp 545 536
all 575
all 576
all 577
all 578
imp 479 519
all 580
all 581
+ 122 17
+ 583 553
= 552 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 500
imp 500 591
imp 593 89
imp 592 594
imp 595 89
all 596
all 597
all 598
+ 527 1
= 600 5
imp 601 89
all 602
imp 603 89
imp 196 604
imp 561 605
all 606
all 607
all 608
= 7 17
imp 610 89
all 611
imp 612 89
imp 210 613
all 614
all 615
+ 5 122
= 179 617
imp 618 89
all 619
imp 620 89
imp 621 118
imp 561 622
all 623
all 624
all 625
= 179 122
imp 627 89
all 628
imp 629 89
imp 429 114
imp 630 631
imp 561 632
all 633
all 634
all 635
+ 122 525
+ 17 528
= 637 638
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
= 537 638
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 645 652
imp 545 653
all 654
all 655
all 656
all 657
+ 333 365
= 364 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
+ 143 525
+ 583 528
= 669 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 545 677
all 678
all 679
all 680
all 681
v n6
* 683 5
+ 524 684
* 683 1
+ 137 686
= 685 687
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
+ 122 684
+ 17 686
= 695 696
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
+ 524 122
+ 704 684
+ 143 686
= 705 706
imp 707 89
all 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 703 713
imp 694 714
all 715
all 716
all 717
all 718
all 719
* 137 137
+ 721 255
= 722 244
= 59 683
imp 724 89
all 725
imp 726 89
= 59 524
imp 728 89
all 729
imp 730 89
imp 731 312
imp 727 732
all 733
= 5 137
imp 341 735
= 179 333
imp 737 89
all 738
imp 739 89
+ 348 17
= 741 524
imp 742 89
all 743
imp 744 89
imp 745 89
imp 740 746
imp 747 89
imp 347 748
imp 749 89
imp 736 750
imp 751 89
imp 341 445
+ 348 5
= 754 137
imp 755 89
all 756
imp 757 89
imp 758 89
imp 337 759
imp 760 89
imp 347 761
imp 762 89
imp 753 763
imp 764 89
imp 312 89
imp 301 766
imp 767 89
imp 768 89
= 5 51
imp 770 202
imp 771 89
imp 769 772
imp 765 773
imp 752 774
imp 734 775
imp 723 776
all 777
all 778
all 779
all 780
all 781
imp 782 89
imp 668 783
imp 784 89
imp 785 89
imp 404 786
imp 787 89
imp 788 89
imp 375 789
imp 790 89
imp 791 89
imp 340 792
imp 793 89
imp 794 89
imp 332 795
imp 796 89
imp 797 89
imp 306 798
imp 799 89
imp 800 89
imp 298 801
imp 802 89
imp 803 89
imp 296 804
imp 805 89
imp 806 89
imp 269 807
imp 808 89
imp 809 89
imp 254 810
imp 811 89
hyp
mp 243 813 813
mp 254 813 813
mp 269 813 813
mp 296 813 813
mp 298 813 813
mp 306 813 813
mp 332 813 813
mp 340 813 813
mp 375 813 813
mp 404 813 813
mp 668 813 813
mp 782 824 813
intro 825
mp 785 823 826
intro 827
mp 788 822 828
intro 829
mp 791 821 830
intro 831
mp 794 820 832
intro 833
mp 797 819 834
intro 835
mp 800 818 836
intro 837
mp 803 817 838
intro 839
mp 806 816 840
intro 841
mp 809 815 842
intro 843
mp 812 814 844
intro 845
intro 846
imp 301 89
imp 848 770
= 51 137
imp 341 850
= 383 524
imp 852 89
all 853
imp 854 89
imp 855 89
imp 382 856
imp 857 89
imp 347 858
imp 859 89
imp 851 860
imp 861 89
= 51 122
imp 341 863
= 383 137
imp 865 89
all 866
imp 867 89
imp 868 89
imp 382 869
imp 870 89
imp 347 871
imp 872 89
imp 864 873
imp 874 89
+ 721 363
= 876 659
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
spec 667 17 813
+ 17 363
= 885 659
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
v n7
* 893 893
* 683 683
+ 894 895
+ 896 363
+ 17 365
= 897 898
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
+ 51 51
= 1 333
= 1 906
= 906 1
+ 51 0
s 910
= 911 203
add0 51
law 913
refl 911
law 915
subst 912 910 51 914 916
addS 51 0
law 918
subst 909 911 333 917 919
refl 906
law 921
subst 908 906 333 920 922
refl 333
law 924
subst 907 333 906 923 925
* 524 524
+ 927 363
= 928 395
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
+ 895 363
= 936 395
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
+ 894 363
= 944 395
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 936 898
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
+ 51 17
+ 959 365
= 897 960
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 958 967
imp 951 968
v n8
* 970 970
+ 971 363
= 972 395
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
+ 122 363
= 980 898
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
+ 971 122
+ 988 363
= 989 960
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 987 996
imp 979 997
all 998
v n9
* 1000 1000
+ 1001 363
+ 137 365
= 1002 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
+ 1001 122
+ 1011 363
+ 143 365
= 1012 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 987 1020
imp 1010 1021
all 1022
all 1023
+ 524 363
= 1025 1003
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
+ 704 363
= 1033 1013
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 987 1040
imp 1032 1041
all 1042
all 1043
all 1044
spec 719 362 813
spec 1045 721 1046
spec 1024 51 1047
spec 999 255 1048
spec 969 51 1049
spec 403 137 813
mp 862 1051 813
mp 943 1050 1052
spec 403 122 813
mp 875 1054 813
mp 935 1053 1055
subst 905 906 333 926 1056
subst 892 722 244 813 1057
mp 883 884 1058
intro 1059
= 1 137
imp 341 1061
= 754 524
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 337 1067
imp 1068 89
imp 347 1069
imp 1070 89
imp 1062 1071
imp 1072 89
subst 1073 1 51 813 813
mp 875 1060 1074
intro 1075
= 1 524
imp 341 1077
= 754 683
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 337 1083
imp 1084 89
imp 347 1085
imp 1086 89
imp 1078 1087
imp 1088 89
subst 1089 5 51 813 813
mp 862 1076 1090
intro 1091
dne 1092
intro 1093
mp 202 813 813
mp 312 1094 1095
mp 773 813 1096
intro 1097
mp 770 813 813
mp 201 1099 813
intro 1100
intro 1101
mp 773 813 1102
intro 1103
mp 202 1098 1104
intro 1105
dne 1106
intro 1107
mp 848 813 813
mp 770 1108 1109
mp 773 813 1110
intro 1111
mp 301 813 813
mp 312 1113 1095
intro 1114
mp 768 813 1115
intro 1116
dne 1117
intro 1118
mp 773 813 1119
intro 1120
= 0 137
imp 341 1122
= 349 524
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 347 1128
imp 1129 89
imp 347 1130
imp 1131 89
imp 1123 1132
imp 1133 89
= 0 122
imp 341 1135
= 349 137
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 347 1141
imp 1142 89
imp 347 1143
imp 1144 89
imp 1136 1145
imp 1146 89
= 51 333
= 378 5
imp 1149 89
all 1150
imp 1151 89
imp 376 89
imp 1152 1153
spec 199 51 813
spec 1154 333 1155
+ 333 0
= 1157 333
spec 380 0 813
= 1157 1
+ 906 0
add0 906
law 1162
+ 1 0
= 1157 1164
refl 1157
law 1166
subst 1165 333 906 923 1167
subst 1160 1161 906 1163 1168
subst 1160 906 333 926 1169
mp 1158 1159 1170
intro 1171
mp 382 1156 1172
= 348 137
imp 1174 89
all 1175
imp 1176 89
= 348 524
imp 1178 89
all 1179
imp 1180 89
spec 733 333 813
= 348 683
imp 1183 89
all 1184
imp 1185 89
imp 347 1125
imp 1187 89
spec 1184 1 813
* 333 5
= 1190 1
+ 1 1
+ 1190 0
= 1 1193
= 1193 1
+ 1192 0
add0 1192
law 1197
= 1193 1164
* 906 1
* 906 5
= 1201 1
+ 55 55
* 51 5
+ 1204 1204
= 1205 1
+ 1 55
+ 5 1204
= 1208 8
spec 56 1 813
refl 1207
law 1211
subst 1209 55 1 1210 1212
+ 1 1204
= 1205 1214
refl 1203
law 1216
subst 1215 55 1 1210 1217
subst 1206 1207 1192 1213 1218
= 1200 1203
+ 51 5
* 1221 1
+ 55 59
= 1222 1223
all 1224
spec 80 51 813
spec 1225 51 1226
spec 1220 1 1227
subst 1202 1203 1192 1219 1228
= 1190 64
refl 348
law 1231
subst 1230 333 906 923 1232
subst 1191 1200 1192 1229 1233
refl 349
law 1235
subst 1199 348 1192 1234 1236
subst 1195 1196 1192 1198 1237
subst 1194 349 1192 1238 1236
subst 1191 1192 349 1239 1234
subst 1191 349 524 813 1240
mp 1178 1189 1241
intro 1242
intro 1243
mp 347 813 813
mp 1124 1245 813
intro 1246
mp 1188 1244 1247
mp 1186 813 1248
intro 1249
gen 1250
mp 1126 813 1251
intro 1252
dne 1253
intro 1254
mp 1127 813 813
intro 1256
intro 1257
mp 1129 813 1258
intro 1259
dne 1260
mp 1127 1255 1261
intro 1262
intro 1245
intro 1264
mp 1129 813 1265
intro 1266
dne 1267
mp 347 1263 1268
intro 1269
mp 1131 813 813
intro 1271
intro 1272
mp 1133 813 1273
intro 1274
dne 1275
= 906 333
spec 345 51 813
mp 1277 1278 926
intro 1279
mp 347 1276 1280
mp 1130 1270 1281
mp 1181 1182 1282
imp 347 1138
imp 1284 89
spec 1179 1 813
subst 1191 349 137 813 1240
mp 1174 1286 1287
intro 1288
intro 1289
mp 1137 1245 813
intro 1291
mp 1285 1290 1292
mp 1181 813 1293
intro 1294
gen 1295
mp 1139 813 1296
intro 1297
dne 1298
intro 1299
mp 1140 813 813
intro 1301
intro 1302
mp 1142 813 1303
intro 1304
dne 1305
mp 1140 1300 1306
intro 1307
mp 1142 813 1265
intro 1309
dne 1310
mp 347 1308 1311
intro 1312
mp 1144 813 813
intro 1314
intro 1315
mp 1146 813 1316
intro 1317
dne 1318
mp 347 1319 1280
mp 1143 1313 1320
mp 1177 1283 1321
subst 907 333 51 1322 925
mp 1148 1173 1323
intro 1324
subst 1073 1 0 813 813
mp 1147 1325 1326
intro 1327
subst 1089 5 0 813 813
mp 1134 1328 1329
intro 1330
dne 1331
mp 773 813 1332
intro 1333
mp 202 1121 1334
intro 1335
dne 1336
mp 773 813 1337
intro 1338
mp 848 1112 1339
intro 1340
dne 1341
intro 1342
imp 740 756
imp 1344 89
spec 339 5 813
mp 740 1346 813
intro 1347
mp 740 813 813
mp 755 1349 813
intro 1350
mp 1345 1348 1351
mp 849 813 1352
intro 1353
gen 1354
mp 757 813 1355
intro 1356
dne 1357
intro 1358
mp 758 813 813
intro 1360
intro 1361
mp 760 813 1362
intro 1363
dne 1364
mp 758 1359 1365
intro 1366
mp 337 813 813
intro 1368
intro 1369
mp 760 813 1370
intro 1371
dne 1372
mp 337 1367 1373
intro 1374
mp 762 813 813
intro 1376
intro 1377
mp 764 813 1378
intro 1379
dne 1380
mp 347 1381 1280
mp 761 1375 1382
mp 338 1343 1383
intro 1384
imp 444 89
= 17 51
imp 1386 1387
+ 407 1
= 1389 333
imp 1390 89
all 1391
imp 1392 89
imp 1393 743
imp 1394 89
spec 339 17 813
mp 1393 1396 813
intro 1397
mp 1393 813 813
mp 742 1399 813
intro 1400
mp 1395 1398 1401
mp 1388 813 1402
intro 1403
gen 1404
mp 744 813 1405
intro 1406
dne 1407
intro 1408
mp 745 813 813
intro 1410
intro 1411
mp 747 813 1412
intro 1413
dne 1414
mp 745 1409 1415
intro 1416
intro 1349
intro 1418
mp 747 813 1419
intro 1420
dne 1421
mp 740 1417 1422
intro 1423
mp 749 813 813
intro 1425
intro 1426
mp 751 813 1427
intro 1428
dne 1429
mp 347 1430 1280
mp 748 1424 1431
mp 849 1385 1432
intro 1433
intro 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
gen 1441
mp 782 847 1442
intro 1443
+ 137 122
+ 1445 684
= 1446 706
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
+ 1445 686
= 705 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
+ 683 137
* 893 5
+ 1462 1463
+ 524 137
* 893 1
+ 1465 1466
= 1464 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
+ 1465 1463
+ 17 1466
= 1475 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 1464 1476
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1483 1490
imp 1474 1491
+ 893 524
* 970 5
+ 1493 1494
* 970 1
+ 122 1496
= 1495 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
+ 122 1494
+ 17 1496
= 1505 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 1495 1506
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1513 1520
imp 1504 1521
all 1522
* 1000 5
+ 137 1524
* 1000 1
+ 122 1526
= 1525 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
+ 122 1524
+ 17 1526
= 1535 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 1525 1536
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1543 1550
imp 1534 1551
all 1552
all 1553
spec 657 137 813
spec 1554 145 1555
spec 1523 18 1556
spec 1492 25 1557
+ 683 1463
+ 524 1466
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 683 17
+ 1568 1463
+ 524 17
+ 1570 1466
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1567 1578
+ 893 1494
= 1580 1497
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
+ 893 17
+ 1588 1494
+ 583 1496
= 1589 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1587 1597
all 1598
+ 143 1524
+ 583 1526
= 1600 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1534 1608
all 1609
all 1610
spec 681 137 813
spec 1611 122 1612
spec 1599 17 1613
spec 1579 5 1614
mp 694 1615 813
mp 1461 1558 1616
+ 137 1463
+ 122 1466
= 1618 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
+ 523 1463
+ 527 1466
= 1627 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1626 1635
+ 524 1494
= 1637 1497
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
+ 17 524
+ 1645 1494
+ 527 1496
= 1646 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1644 1654
all 1655
+ 523 1524
+ 527 1526
= 1657 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1534 1665
all 1666
all 1667
spec 578 137 813
spec 1668 5 1669
spec 1656 1 1670
spec 1636 17 1671
mp 703 1672 813
mp 1453 1617 1673
intro 1674
intro 1675
gen 1676
gen 1677
gen 1678
gen 1679
gen 1680
mp 720 1444 1681
intro 1682
* 683 17
+ 704 1684
= 1685 1454
imp 1686 89
all 1687
imp 1688 89
spec 1472 5 813
spec 1687 1 813
= 1685 1
+ 537 17
+ 524 1684
+ 1694 122
= 1695 1
+ 538 17
+ 137 684
+ 1698 122
= 1699 1
* 1 524
+ 1701 527
= 1 1446
= 1446 1
+ 527 1701
+ 122 137
* 5 683
+ 1706 1707
= 1708 1
+ 1701 122
+ 17 1710
+ 1707 1
+ 122 1712
+ 1707 123
= 1713 1714
+ 137 8
+ 5 138
= 1716 1717
all 1718
spec 34 17 813
spec 1719 1701 1720
spec 1715 122 1721
+ 122 1701
+ 17 1723
+ 137 1707
+ 122 1725
= 1726 123
+ 1 137
= 138 1728
spec 15 122 813
spec 1729 1701 1730
refl 1724
law 1732
subst 1727 1723 1710 1731 1733
+ 1706 1
+ 122 138
= 1735 1736
+ 137 5
+ 1738 1
= 1739 1716
all 1740
spec 23 17 813
spec 1741 122 1742
spec 1737 1701 1743
subst 1709 1724 1711 1734 1744
subst 1709 1711 1702 1722 1745
+ 1706 684
= 1747 1735
* 1 683
= 686 1749
spec 66 524 813
spec 1750 1 1751
refl 529
law 1753
subst 1748 528 1701 1752 1754
+ 1 684
= 1446 1756
spec 1729 17 1730
refl 670
law 1759
subst 1757 583 527 1758 1760
subst 1704 529 1705 1755 1761
subst 1704 1705 1702 1746 1762
subst 1703 670 1702 1763 1760
+ 1710 17
+ 1707 137
+ 1766 122
= 1767 1
+ 1701 583
+ 1707 1445
= 1770 1712
refl 1769
law 1772
subst 1771 583 527 1758 1773
+ 1766 1
+ 1707 138
= 1775 1776
* 17 893
+ 1778 5
+ 1779 1
+ 1778 8
= 1780 1781
all 1782
spec 23 1701 813
spec 1783 122 1784
spec 1777 17 1785
subst 1768 1769 1702 1774 1786
+ 1 122
= 1699 1788
= 1698 1
= 1698 138
refl 538
law 1792
subst 1791 528 1701 1752 1793
subst 1790 1723 1710 1731 1794
refl 1697
law 1796
subst 1789 538 1710 1795 1797
subst 1700 1765 1702 1787 1798
subst 1700 1702 670 1764 1799
= 1695 1788
refl 1693
law 1802
subst 1801 537 538 813 1803
subst 1696 1697 670 1800 1804
* 5 524
+ 1806 523
= 1 1695
+ 1806 137
+ 1809 17
* 17 683
+ 1811 524
+ 1812 122
= 1813 1
+ 1806 143
+ 1811 704
+ 1811 1
= 1816 1817
+ 524 1
+ 1 524
= 1819 1820
spec 15 137 813
spec 1821 17 1822
refl 1815
law 1824
subst 1818 143 523 1823 1825
+ 1812 1
+ 1811 1819
= 1827 1828
* 122 893
+ 1830 5
+ 1831 1
+ 1830 8
= 1832 1833
all 1834
spec 23 1806 813
spec 1835 137 1836
spec 1829 17 1837
subst 1814 1815 1807 1826 1838
= 1694 1
+ 137 1806
spec 1821 1806 1822
= 1694 1819
spec 1750 5 1751
refl 537
law 1845
subst 1843 525 1806 1844 1846
subst 1840 1841 1809 1842 1847
subst 1801 537 1809 1848 1803
subst 1696 1810 1807 1839 1849
subst 1808 1693 1807 1850 1803
+ 523 1806
+ 122 524
+ 1853 1811
= 1854 1
+ 17 1809
+ 122 1817
+ 1811 123
= 1857 1858
spec 1719 1806 1720
spec 1859 137 1860
+ 17 1841
+ 524 1811
+ 122 1863
= 1864 123
refl 1862
law 1866
subst 1865 1841 1809 1842 1867
+ 1853 1
+ 122 1819
= 1869 1870
spec 1741 137 1742
spec 1871 1806 1872
subst 1855 1862 1856 1868 1873
subst 1855 1856 1807 1861 1874
+ 1853 1684
= 1876 1869
refl 526
law 1878
subst 1877 525 1806 1844 1879
+ 1 1684
= 1685 1881
refl 669
law 1883
subst 1882 143 523 1823 1884
subst 1692 526 1852 1880 1885
subst 1692 1852 1807 1875 1886
subst 1692 1807 1693 1851 1887
subst 1692 1693 670 1805 1888
mp 671 1691 1889
intro 1890
mp 1689 1690 1891
intro 1892
mp 1474 813 1893
intro 1894
gen 1895
mp 541 813 1896
intro 1897
dne 1898
mp 1461 813 1899
intro 1900
gen 1901
mp 544 813 1902
intro 1903
dne 1904
intro 1905
gen 1906
gen 1907
gen 1908
gen 1909
mp 682 1683 1910
intro 1911
+ 1190 1
= 1913 17
imp 1914 89
imp 337 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
spec 442 1 813
spec 441 333 1923
mp 347 1924 1280
= 51 17
imp 341 1926
= 383 122
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 382 1932
imp 1933 89
imp 347 1934
imp 1935 89
imp 1927 1936
imp 1937 89
+ 361 1
= 1939 362
imp 1940 89
all 1941
imp 1942 89
= 378 362
imp 1944 89
all 1945
imp 1946 89
+ 51 363
= 1948 659
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
= 1948 898
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
= 7 362
imp 1963 89
all 1964
imp 1965 89
imp 1966 376
imp 1947 1967
imp 1962 1968
= 179 362
imp 1970 89
all 1971
imp 1972 89
imp 1966 114
imp 1973 1974
imp 987 1975
all 1976
spec 635 362 813
spec 1977 51 1978
spec 1969 333 1979
+ 721 365
= 1948 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
+ 927 365
= 1948 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
= 928 898
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 1962
imp 1996 2004
+ 122 365
= 1948 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 987 1962
imp 2013 2014
all 2015
+ 137 363
= 2017 2006
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
= 2017 898
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 987 2031
imp 2024 2032
all 2033
all 2034
spec 657 362 813
spec 2035 51 2036
spec 2016 244 2037
spec 2005 333 2038
= 876 395
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
= 885 1989
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2003 2053
= 885 2006
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 987 2061
all 2062
spec 573 362 813
spec 2063 244 2064
spec 2054 51 2065
spec 403 17 813
mp 1938 2067 813
mp 2046 2066 2068
mp 1988 2039 2069
mp 883 2070 813
mp 1955 1980 2071
+ 333 333
= 2073 362
spec 1945 333 813
= 2073 1
+ 51 906
+ 51 2077
= 1 362
= 362 1
+ 2077 51
= 2081 1
+ 906 51
+ 51 2083
= 2084 270
+ 906 1
+ 51 270
= 2086 2087
+ 1221 1
+ 51 8
= 2089 2090
all 2091
spec 23 51 813
spec 2092 51 2093
spec 2088 51 2094
refl 2084
law 2096
subst 2085 2083 2077 2095 2097
+ 2077 1
+ 51 2086
= 2099 2100
spec 2092 906 2093
spec 2101 51 2102
subst 2082 2084 2078 2098 2103
s 2077
= 1 2081
+ 2077 0
s 2107
= 2108 203
add0 2077
law 2110
refl 2108
law 2112
subst 2109 2107 2077 2111 2113
addS 2077 0
law 2115
subst 2082 2108 2105 2114 2116
refl 2081
law 2118
subst 2106 2081 2105 2117 2119
= 362 203
= 361 1
s 906
= 1 2083
= 2083 1
s 1161
= 2126 203
refl 2126
law 2128
subst 2127 1161 906 1163 2129
addS 906 0
law 2131
subst 2125 2126 2123 2130 2132
refl 2083
law 2134
subst 2124 2083 2123 2133 2135
= 361 203
refl 361
law 2138
subst 2137 333 906 923 2139
subst 2122 2123 2083 2136 2140
subst 2122 2083 2077 2095 2141
refl 362
law 2143
subst 2121 361 2077 2142 2144
subst 2080 2105 2081 2120 2145
subst 2080 2081 2078 2104 2146
subst 2079 362 2078 2147 2144
+ 906 906
spec 2088 906 2094
+ 906 333
= 2151 2086
refl 2151
law 2153
subst 2152 333 906 923 2154
+ 1 333
= 2073 2156
refl 2073
law 2158
subst 2157 333 906 923 2159
subst 2076 2151 2149 2155 2160
subst 2076 2149 2078 2150 2161
subst 2076 2078 362 2148 2162
mp 2074 2075 2163
intro 2164
mp 1947 2072 2165
+ 361 51
= 2167 362
spec 1941 51 813
= 2167 1
+ 1 51
= 2167 2171
refl 2167
law 2173
subst 2172 361 2077 2142 2174
subst 2170 2081 2078 2104 2175
subst 2170 2078 362 2148 2176
mp 2168 2169 2177
intro 2178
mp 1943 2166 2179
mp 1148 1173 2180
intro 2181
* 333 17
+ 2183 1
= 2184 122
imp 2185 89
imp 337 2186
imp 2187 89
imp 2188 765
= 1913 137
imp 2190 89
imp 337 2191
imp 2192 89
imp 2193 1073
all 2194
= 430 524
imp 2196 89
imp 429 2197
imp 2198 89
imp 444 1077
= 452 683
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 429 2205
imp 2206 89
imp 450 2207
imp 2208 89
imp 2200 2209
imp 2210 89
imp 2199 2211
all 2212
all 2213
spec 467 17 813
spec 2214 333 2215
spec 2195 5 2216
spec 2189 1 2217
mp 1917 2218 813
subst 765 1 51 813 2219
mp 1938 2182 2220
intro 2221
spec 339 1 813
mp 337 2223 813
mp 202 2224 813
mp 312 2222 2225
mp 89 813 2226
intro 2227
= 0 17
imp 341 2229
= 349 122
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 347 2235
imp 2236 89
imp 347 2237
imp 2238 89
imp 2230 2239
imp 2240 89
= 0 333
imp 342 89
imp 278 2243
spec 199 0 813
spec 2244 333 2245
mp 347 2246 1280
= 270 362
imp 2248 89
all 2249
imp 2250 89
+ 0 363
= 2252 659
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 2252 898
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1966 342
imp 2251 2267
imp 2266 2268
spec 1977 0 1978
spec 2269 333 2270
= 2252 1981
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 2252 1989
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2003 2266
imp 2285 2286
= 2252 2006
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 987 2266
imp 2294 2295
all 2296
spec 2035 0 2036
spec 2297 244 2298
spec 2287 333 2299
= 876 366
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
spec 2054 0 2065
spec 374 17 813
mp 2241 2309 813
mp 2307 2308 2310
mp 2278 2300 2311
mp 883 2312 813
mp 2259 2271 2313
+ 51 361
= 2315 362
spec 2249 361 813
= 2315 1
= 2315 270
refl 2315
law 2320
subst 2319 361 2077 2142 2321
subst 2318 2078 362 2148 2322
mp 2316 2317 2323
intro 2324
mp 2251 2314 2325
mp 1943 2326 2179
mp 2242 2247 2327
intro 2328
subst 765 1 0 813 2219
mp 2241 2329 2330
mp 89 813 2331
intro 2332
mp 202 2228 2333
intro 2334
dne 2335
intro 2336
mp 1914 813 813
intro 2338
intro 2339
mp 1916 813 2340
intro 2341
dne 2342
mp 1914 2337 2343
intro 2344
mp 1916 813 1370
intro 2346
dne 2347
mp 337 2345 2348
intro 2349
mp 1917 2350 813
mp 89 813 2351
intro 2352
gen 2353
mp 1919 813 2354
intro 2355
dne 2356
mp 89 813 2357
intro 2358
gen 2359
mp 1922 1925 2360
intro 2361
dne 2362
intro 2363
gen 2364
mp 668 1912 2365
intro 2366
+ 122 686
= 685 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
+ 137 1466
= 1559 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
+ 524 1463
= 2384 2376
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
+ 524 1496
= 1580 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
+ 970 1524
+ 683 1526
= 2399 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
* 970 143
+ 893 2408
= 2409 2391
imp 2410 89
all 2411
imp 2412 89
spec 2405 145 813
* 893 145
+ 683 2415
* 893 25
+ 137 2417
= 2416 2418
spec 2411 25 813
= 2409 1
* 893 122
+ 683 2422
+ 2423 1463
* 970 137
+ 893 2425
* 970 17
+ 2426 2427
= 2428 1
* 893 17
+ 524 2430
+ 2431 1463
* 970 122
+ 683 2433
+ 2434 2427
= 2435 1
+ 2384 2430
+ 683 2427
+ 2438 2433
= 2439 1
+ 2376 2430
+ 1637 2433
= 2442 1
* 1 893
+ 1778 137
+ 2444 2445
* 970 145
+ 524 2447
= 1 2448
= 2448 1
+ 2444 1778
+ 137 2451
* 5 970
* 122 970
+ 2453 2454
+ 524 2455
= 2456 1
+ 137 1778
+ 2444 2458
+ 524 2454
+ 2453 2460
+ 2453 1
= 2461 2462
spec 1821 1778 1822
refl 2459
law 2465
subst 2463 2458 2445 2464 2466
+ 524 2462
+ 2453 1819
= 2468 2469
+ 683 8
+ 683 1
+ 5 2472
= 2471 2473
all 2474
spec 34 137 813
spec 2475 2444 2476
spec 2470 1778 2477
subst 2457 2459 2446 2467 2478
= 2448 1819
= 2447 1
* 893 42
* 970 617
= 2483 1
+ 1466 2430
+ 1494 2433
= 2486 1
+ 2444 2430
+ 2453 2433
= 2489 2462
* 1 970
= 1496 2491
spec 66 893 813
spec 2492 17 2493
refl 2488
law 2495
subst 2490 2430 1778 2494 2496
+ 1 2433
= 2486 2498
spec 2492 1 2493
refl 2485
law 2501
subst 2499 1466 2444 2500 2502
subst 2487 2488 2451 2497 2503
* 970 8
+ 1494 1496
= 2505 2506
* 1000 8
+ 1524 1526
= 2508 2509
all 2510
spec 74 893 813
spec 2511 1 2512
spec 2507 17 2513
subst 2484 2485 2451 2504 2514
= 2447 1496
= 123 1788
spec 15 17 813
spec 2517 1 2518
refl 2417
law 2520
subst 2516 25 42 2519 2521
subst 2481 2482 2451 2515 2522
refl 2418
law 2524
subst 2480 2417 2451 2523 2525
subst 2450 2452 2446 2479 2526
subst 2449 2418 2446 2527 2525
+ 2444 137
+ 2529 1778
+ 2453 524
+ 2531 2454
= 2532 1
+ 2531 1
= 2534 2469
* 17 1000
+ 2536 5
+ 2537 1
+ 2536 8
= 2538 2539
all 2540
spec 23 2444 813
spec 2541 137 2542
spec 2535 1778 2543
subst 2533 2459 2446 2467 2544
+ 2529 2430
+ 2531 2433
= 2547 2534
refl 2546
law 2549
subst 2548 2430 1778 2494 2550
= 2442 2498
= 1637 1
+ 137 2444
spec 1821 2444 1822
= 1637 1819
refl 2376
law 2557
subst 2556 1466 2444 2500 2558
subst 2553 2554 2529 2555 2559
refl 2441
law 2561
subst 2552 2376 2529 2560 2562
subst 2443 2546 2530 2551 2563
subst 2443 2530 2446 2545 2564
subst 2443 2446 2418 2528 2565
= 2439 2498
refl 2437
law 2568
subst 2567 2384 2376 813 2569
subst 2440 2441 2418 2566 2570
* 5 893
+ 1778 524
+ 2572 2573
= 1 2439
+ 2572 524
+ 2576 1778
* 17 970
+ 2578 683
+ 2579 2454
= 2580 1
+ 524 1778
+ 2572 2582
+ 683 2454
+ 2578 2584
+ 2578 1
= 2585 2586
+ 1 683
= 2472 2588
spec 15 524 813
spec 2589 1778 2590
refl 2583
law 2592
subst 2587 2582 2573 2591 2593
+ 2579 1
+ 2578 2472
= 2595 2596
* 122 1000
+ 2598 5
+ 2599 1
+ 2598 8
= 2600 2601
all 2602
spec 23 2572 813
spec 2603 524 2604
spec 2597 1778 2605
subst 2581 2583 2574 2594 2606
+ 2576 2430
+ 2579 2433
= 2609 2595
refl 2608
law 2611
subst 2610 2430 1778 2494 2612
= 2438 1
+ 524 2572
spec 2589 2572 2590
= 2438 2472
spec 2492 5 2493
refl 2384
law 2619
subst 2617 1463 2572 2618 2620
subst 2614 2615 2576 2616 2621
subst 2567 2384 2576 2622 2569
subst 2440 2608 2577 2613 2623
subst 2440 2577 2574 2607 2624
subst 2575 2437 2574 2625 2569
+ 2573 2572
+ 2454 683
+ 2628 2578
= 2629 1
+ 1778 2576
+ 2454 2586
+ 2454 1
+ 2578 2633
= 2632 2634
* 137 1000
+ 2636 8
+ 2636 1
+ 5 2638
= 2637 2639
all 2640
spec 34 1778 813
spec 2641 2572 2642
spec 2635 524 2643
+ 1778 2615
+ 683 2578
+ 2454 2646
= 2647 2633
refl 2645
law 2649
subst 2648 2615 2576 2616 2650
+ 2628 1
+ 2454 2472
= 2652 2653
+ 2636 5
+ 2655 1
= 2656 2637
all 2657
spec 23 1778 813
spec 2658 524 2659
spec 2654 2572 2660
subst 2630 2645 2631 2651 2661
subst 2630 2631 2574 2644 2662
+ 2573 1463
+ 2628 2427
= 2665 2652
refl 2664
law 2667
subst 2666 1463 2572 2618 2668
+ 1 2427
= 2435 2670
= 2434 1
= 2434 2472
refl 2431
law 2674
subst 2673 2430 1778 2494 2675
subst 2672 2582 2573 2591 2676
refl 2432
law 2678
subst 2671 2431 2573 2677 2679
subst 2436 2664 2627 2669 2680
subst 2436 2627 2574 2663 2681
subst 2436 2574 2437 2626 2682
subst 2436 2437 2418 2571 2683
= 2428 2670
refl 2424
law 2686
subst 2685 2423 2431 813 2687
subst 2429 2432 2418 2684 2688
+ 1830 683
+ 2572 2690
= 1 2428
+ 2690 2572
* 137 970
+ 2694 893
+ 2695 2578
= 2696 1
+ 2572 683
+ 1830 2698
+ 2694 2586
+ 2694 1
+ 2578 2701
= 2700 2702
* 524 1000
+ 2704 8
+ 2704 1
+ 5 2706
= 2705 2707
all 2708
spec 34 1830 813
spec 2709 2572 2710
spec 2703 683 2711
+ 683 2572
+ 1830 2713
+ 893 2578
+ 2694 2715
= 2716 2701
+ 893 1
+ 1 893
= 2718 2719
spec 15 683 813
spec 2720 2572 2721
refl 2714
law 2723
subst 2717 2713 2698 2722 2724
+ 2695 1
+ 2694 2718
= 2726 2727
+ 2704 5
+ 2729 1
= 2730 2705
all 2731
spec 23 1830 813
spec 2732 683 2733
spec 2728 2572 2734
subst 2697 2714 2699 2725 2735
subst 2697 2699 2691 2712 2736
+ 2690 1463
+ 2695 2427
= 2739 2726
refl 2738
law 2741
subst 2740 1463 2572 2618 2742
= 2426 1
+ 683 1830
spec 2720 1830 2721
= 2426 2718
spec 2492 122 2493
refl 2423
law 2749
subst 2747 2422 1830 2748 2750
subst 2744 2745 2690 2746 2751
subst 2685 2423 2690 2752 2687
subst 2429 2738 2693 2743 2753
subst 2429 2693 2691 2737 2754
subst 2692 2424 2691 2755 2687
+ 2572 1830
+ 683 2757
+ 2578 2694
+ 893 2759
= 2760 1
+ 2572 2745
+ 893 2694
+ 2578 2763
= 2764 2586
refl 2762
law 2766
subst 2765 2745 2690 2746 2767
+ 893 2586
+ 2578 2718
= 2769 2770
+ 970 8
+ 970 1
+ 5 2773
= 2772 2774
all 2775
spec 34 683 813
spec 2776 2572 2777
spec 2771 1830 2778
subst 2761 2762 2691 2768 2779
= 2409 2718
= 2408 1
* 893 617
* 970 523
= 2784 1
+ 1463 2422
+ 2427 2425
= 2787 1
+ 2572 2422
+ 2578 2425
= 2790 2586
refl 2789
law 2792
subst 2791 2422 1830 2748 2793
+ 1 2425
= 2787 2795
refl 2786
law 2797
subst 2796 1463 2572 2618 2798
subst 2788 2789 2757 2794 2799
* 970 25
+ 2427 1496
= 2801 2802
spec 2511 5 2512
spec 2803 122 2804
subst 2785 2786 2757 2800 2805
= 2408 1496
spec 1729 5 1730
refl 2415
law 2809
subst 2807 145 617 2808 2810
subst 2782 2783 2757 2806 2811
refl 2416
law 2813
subst 2781 2415 2757 2812 2814
subst 2421 2758 2691 2780 2815
subst 2421 2691 2424 2756 2816
subst 2421 2424 2418 2689 2817
mp 2419 2420 2818
intro 2819
mp 2413 2414 2820
intro 2821
mp 2407 813 2822
intro 2823
gen 2824
mp 2387 813 2825
intro 2826
dne 2827
mp 2398 813 2828
intro 2829
gen 2830
mp 2390 813 2831
intro 2832
dne 2833
mp 2383 813 2834
intro 2835
gen 2836
mp 541 813 2837
intro 2838
dne 2839
mp 2375 813 2840
intro 2841
gen 2842
mp 544 813 2843
intro 2844
dne 2845
intro 2846
intro 2847
gen 2848
gen 2849
gen 2850
gen 2851
mp 658 2367 2852
intro 2853
= 8 122
imp 2855 89
all 2856
imp 2857 89
= 17 1
imp 2858 2859
imp 131 2860
spec 224 5 813
spec 2861 1 2862
+ 5 137
= 1389 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 131
imp 652 2869
+ 5 524
= 179 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 118
imp 703 2876
all 2877
spec 625 17 813
spec 2878 5 2879
spec 2870 1 2880
mp 561 2881 813
= 123 617
imp 2883 89
all 2884
imp 2885 89
= 1389 137
imp 2887 89
all 2888
imp 2889 89
= 138 5
imp 2891 89
all 2892
imp 2893 89
= 1389 5
imp 2895 89
all 2896
imp 2897 89
imp 2894 2898
imp 2890 2899
s 137
+ 2901 1
= 2902 17
imp 2903 89
all 2904
imp 2905 89
= 2902 5
imp 2907 89
all 2908
imp 2909 89
imp 118 2910
imp 2906 2911
all 2912
spec 135 6 813
spec 2913 17 2914
spec 2900 42 2915
mp 630 2916 813
= 25 42
spec 2884 1 813
mp 2918 2919 2519
intro 2920
mp 2886 2917 2921
mp 621 2882 2922
mp 118 2863 2923
= 7 527
imp 2925 89
all 2926
imp 2927 89
= 179 2864
imp 2929 89
all 2930
imp 2931 89
imp 2932 118
imp 645 2933
spec 2878 1 2879
spec 2934 5 2935
+ 17 525
+ 137 528
= 2937 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 652 2945
+ 17 684
= 2947 2368
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 703 2954
all 2955
spec 573 17 813
spec 2956 5 2957
spec 2946 1 2958
mp 561 2959 813
mp 570 2936 2960
= 123 527
imp 2962 89
all 2963
imp 2964 89
= 179 137
imp 2966 89
all 2967
imp 2968 89
imp 2894 196
imp 2969 2970
+ 5 17
= 1389 17
imp 2973 89
all 2974
imp 2975 89
imp 118 2898
imp 2976 2977
all 2978
spec 135 203 813
spec 2979 17 2980
spec 2971 2972 2981
mp 429 2982 813
= 18 2972
spec 2963 5 813
spec 2517 5 2518
mp 2984 2985 2986
intro 2987
mp 2965 2983 2988
mp 2928 2961 2989
mp 214 2924 2990
intro 2991
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
mp 636 2854 2997
intro 2998
= 179 17
imp 3000 89
all 3001
imp 3002 89
spec 191 5 813
+ 617 1
= 3005 17
imp 3006 89
all 3007
imp 3008 89
= 1389 523
imp 3010 89
all 3011
imp 3012 89
+ 523 1
= 3014 5
imp 3015 89
all 3016
imp 3017 89
imp 3018 2898
imp 3013 3019
spec 2913 42 2914
spec 3020 5 3021
mp 621 3022 813
imp 196 3018
imp 645 3024
+ 1645 1
= 3026 5
imp 3027 89
all 3028
imp 3029 89
imp 196 3030
imp 703 3031
all 3032
spec 608 17 813
spec 3033 1 3034
spec 3025 5 3035
mp 570 3036 2960
imp 131 89
imp 3038 429
spec 615 5 813
spec 3039 1 3040
mp 210 3041 813
mp 613 3037 3042
mp 3009 3023 3043
mp 3003 3004 3044
intro 3045
dne 3046
intro 3047
intro 3048
gen 3049
gen 3050
gen 3051
mp 626 2999 3052
intro 3053
= 1 5
imp 3055 89
spec 220 1 813
spec 219 5 3057
imp 3038 2858
spec 216 5 813
spec 3059 1 3060
mp 210 3061 813
mp 214 3058 3062
imp 2859 131
spec 120 5 813
spec 3064 1 3065
refl 1
law 3067
subst 3055 1 5 813 3068
mp 114 3066 3069
mp 118 813 3070
intro 3071
mp 3056 3063 3072
intro 3073
gen 3074
gen 3075
mp 616 3054 3076
intro 3077
= 25 178
imp 3079 89
all 3080
imp 3081 89
= 123 407
imp 3083 89
all 3084
imp 3085 89
imp 2898 131
imp 3086 3087
= 138 17
imp 3089 89
all 3090
imp 3091 89
imp 118 2894
imp 3092 3093
all 3094
spec 135 5 813
spec 3095 6 3096
spec 3088 1 3097
spec 112 5 813
mp 3082 3098 3099
mp 196 3100 813
= 1735 17
imp 3102 89
all 3103
imp 3104 89
= 169 17
imp 3106 89
all 3107
imp 3108 89
= 1735 145
imp 3110 89
all 3111
imp 3112 89
+ 137 524
+ 3114 1
= 3115 143
imp 3116 89
all 3117
imp 3118 89
= 144 5
imp 3120 89
all 3121
imp 3122 89
= 3115 5
imp 3124 89
all 3125
imp 3126 89
imp 3123 3127
imp 3119 3128
+ 524 683
+ 3130 1
= 3131 17
imp 3132 89
all 3133
imp 3134 89
= 3131 5
imp 3136 89
all 3137
imp 3138 89
imp 118 3139
imp 3135 3140
all 3141
spec 135 527 813
spec 3142 25 3143
spec 3129 5 3144
= 123 122
imp 3146 89
all 3147
imp 3148 89
= 138 137
imp 3150 89
all 3151
imp 3152 89
= 1819 5
imp 3154 89
all 3155
imp 3156 89
= 3115 1738
imp 3158 89
all 3159
imp 3160 89
imp 3157 3161
imp 3153 3162
= 1819 524
imp 3164 89
all 3165
imp 3166 89
+ 1570 1
+ 524 5
= 3168 3169
imp 3170 89
all 3171
imp 3172 89
imp 118 3173
imp 3167 3174
all 3175
= 2472 122
imp 3177 89
all 3178
imp 3179 89
+ 1568 1
= 3181 145
imp 3182 89
all 3183
imp 3184 89
imp 118 3185
imp 3180 3186
all 3187
all 3188
spec 154 17 813
spec 3189 17 3190
spec 3176 122 3191
spec 3163 1 3192
spec 102 17 813
mp 3149 3193 3194
= 553 5
imp 3196 89
all 3197
imp 3198 89
= 528 5
imp 3200 89
all 3201
imp 3202 89
imp 202 3157
imp 3203 3204
spec 482 122 813
spec 3205 1 3206
+ 143 528
= 537 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 3199
imp 3199 3215
imp 3217 89
imp 3216 3218
+ 1570 686
= 685 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 3203
imp 3203 3227
imp 3229 89
imp 3228 3230
imp 3231 89
+ 122 1463
+ 583 1466
= 3233 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
= 686 5
imp 3242 89
all 3243
imp 3244 89
imp 3241 3245
imp 3245 3241
imp 3247 89
imp 3246 3248
imp 3249 89
all 3250
spec 598 122 813
spec 3251 17 3252
spec 3232 1 3253
mp 3216 813 813
intro 3255
intro 3256
mp 3219 3254 3257
intro 3258
dne 3259
= 685 696
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
= 1 145
refl 25
law 3269
subst 3268 25 5 813 3270
subst 3267 5 25 3271 813
mp 3215 3260 3272
mp 3199 3207 3273
mp 202 3274 813
mp 2894 3195 3275
mp 3113 3145 3276
= 145 1
imp 3278 3123
spec 120 25 813
spec 3279 5 3280
mp 115 3281 813
mp 3109 3277 3282
intro 3283
= 122 1
imp 3285 89
imp 2910 3286
spec 199 17 813
spec 3287 5 3288
mp 2976 3289 813
+ 17 0
+ 122 0
= 3292 1
= 3292 123
subst 3055 1 0 813 3068
refl 3291
law 3296
subst 3294 0 1 3295 3297
subst 3293 25 5 813 3298
= 1 3292
add0 17
law 3301
subst 3300 3291 17 3302 3297
subst 3285 3291 5 3299 3303
mp 37 3290 3304
intro 3305
mp 202 3284 3306
mp 3105 813 3307
intro 3308
gen 3309
mp 117 3101 3310
intro 3311
dne 3312
intro 3313
intro 3314
gen 3315
gen 3316
gen 3317
mp 609 3078 3318
intro 3319
+ 0 553
= 562 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
+ 0 528
= 2937 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 3199
spec 521 17 813
spec 3337 1 3338
+ 583 551
+ 3292 553
= 3340 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
+ 527 525
+ 3291 528
= 3349 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
= 637 3329
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3357 3364
+ 523 684
+ 527 686
= 3366 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 1698 2368
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3374 3381
all 3382
imp 1635 1626
all 3384
all 3385
spec 549 17 813
spec 3386 1 3387
spec 3383 0 3388
spec 3365 5 3389
+ 1445 525
= 3391 638
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
+ 5 0
= 1 3291
add0 5
law 3401
refl 3399
law 3403
subst 3400 3399 5 3402 3404
refl 8
law 3406
spec 2946 8 2958
mp 591 3408 813
subst 2945 8 8 3407 3409
subst 3398 5 3399 3405 3410
mp 3348 3390 3411
mp 3328 3339 3412
intro 3413
mp 592 813 3414
= 3340 563
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
+ 1445 528
= 2937 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3398 3430
spec 2956 8 2957
spec 3431 5 3432
+ 137 0
+ 3434 528
= 2937 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3364 3357
imp 3381 3374
all 3444
all 1636
all 3446
spec 578 17 813
spec 3447 1 3448
spec 3445 0 3449
spec 3443 5 3450
imp 3199 3336
spec 581 17 813
spec 3452 1 3453
mp 500 3454 813
mp 3328 3451 3455
subst 3442 8 8 3407 3456
subst 3398 3399 5 3402 3457
mp 3422 3433 3458
intro 3459
mp 593 3415 3460
intro 3461
gen 3462
gen 3463
gen 3464
mp 599 3320 3465
intro 3466
= 552 3321
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
* 122 0
+ 17 3475
= 3476 512
imp 3477 89
all 3478
imp 3479 89
spec 3472 0 813
* 17 0
+ 5 3482
+ 0 70
= 3483 3484
spec 3478 1 813
= 3476 1
= 158 1
+ 0 158
= 1 3489
= 3489 1
+ 0 260
spec 3 260 813
= 3489 2
= 451 258
spec 66 17 813
spec 3495 1 3496
refl 3484
law 3498
subst 3494 70 260 3497 3499
subst 3491 3492 260 3493 3500
subst 3490 3484 260 3501 3499
subst 3488 260 3484 3502 3497
= 1 158
refl 70
law 3505
subst 3504 70 5 813 3506
subst 2859 70 3484 3503 3507
= 3476 25
mul0 17
law 3510
refl 3483
law 3512
subst 3509 3482 0 3511 3513
subst 3487 3399 5 3402 3514
subst 3487 5 3484 3508 3515
mp 3485 3486 3516
intro 3517
mp 3480 3481 3518
intro 3519
mp 3474 813 3520
intro 3521
gen 3522
mp 478 813 3523
intro 3524
dne 3525
intro 3526
gen 3527
gen 3528
mp 582 3467 3529
intro 3530
+ 1853 684
+ 1706 686
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
+ 137 683
+ 3541 1463
+ 3114 1466
= 3542 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 1876 3533
imp 3551 89
all 3552
imp 3553 89
spec 3548 5 813
spec 3552 1 813
= 1876 1
+ 17 537
+ 122 1694
= 3559 1
+ 17 538
+ 122 1698
= 3562 1
= 1 1747
= 1747 1
subst 3565 1705 1702 1746 1755
subst 3564 529 1702 3566 1754
= 3562 123
refl 3561
law 3569
subst 3568 538 1710 1795 3570
subst 3563 1711 1702 1722 3571
subst 3563 1702 529 3567 3572
= 3559 123
refl 3558
law 3575
subst 3574 537 538 813 3576
subst 3560 3561 529 3573 3577
= 1 3559
subst 3574 537 1809 1848 3576
subst 3560 1856 1807 1861 3580
subst 3579 3558 1807 3581 3576
subst 3557 1852 1807 1875 1880
subst 3557 1807 3558 3582 3583
subst 3557 3558 529 3578 3584
mp 530 3556 3585
intro 3586
mp 3554 3555 3587
intro 3588
mp 3550 813 3589
intro 3590
gen 3591
mp 541 813 3592
intro 3593
dne 3594
mp 3540 813 3595
intro 3596
gen 3597
mp 544 813 3598
intro 3599
dne 3600
intro 3601
gen 3602
gen 3603
gen 3604
gen 3605
mp 579 3531 3606
intro 3607
= 637 2938
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
+ 524 686
= 1698 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
spec 3621 1 813
= 554 552
spec 3610 5 813
* 524 17
+ 137 3627
= 1 3628
refl 552
law 3630
subst 3629 552 554 813 3631
mp 3625 3626 3632
intro 3633
mp 3612 3624 3634
intro 3635
mp 3623 813 3636
intro 3637
gen 3638
mp 557 813 3639
intro 3640
dne 3641
mp 3615 813 3642
intro 3643
gen 3644
mp 560 813 3645
intro 3646
dne 3647
intro 3648
gen 3649
gen 3650
gen 3651
mp 574 3608 3652
intro 3653
= 1694 687
imp 3655 89
all 3656
imp 3657 89
spec 1565 5 813
spec 3656 1 813
= 3558 3561
+ 1 1694
+ 1 1698
= 3662 3663
= 1694 1698
imp 3664 3665
+ 1 2423
= 3667 13
= 2423 5
imp 3668 3669
all 3670
spec 46 537 813
spec 3671 538 3672
spec 3666 17 3673
= 1 3562
subst 3675 3561 1702 3572 3570
subst 3565 1702 3561 3676 3566
subst 3557 529 3561 3677 813
= 1 1876
subst 3679 526 1807 3583 1879
subst 3560 1807 526 3680 3581
subst 3560 526 3561 3678 3681
mp 3661 3674 3682
mp 539 3660 3683
intro 3684
mp 3658 3659 3685
intro 3686
mp 1567 813 3687
intro 3688
gen 3689
mp 532 813 3690
intro 3691
dne 3692
mp 694 813 3693
intro 3694
gen 3695
mp 535 813 3696
intro 3697
dne 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 550 3654 3704
intro 3705
= 553 122
imp 3707 89
all 3708
imp 3709 89
+ 122 156
= 553 3711
imp 3712 89
all 3713
imp 3714 89
= 553 156
imp 3716 89
all 3717
imp 3718 89
= 528 1738
imp 3720 89
all 3721
imp 3722 89
= 528 137
imp 3724 89
all 3725
imp 3726 89
imp 3723 3727
imp 3203 3728
= 686 18
imp 3730 89
all 3731
imp 3732 89
= 686 17
imp 3734 89
all 3735
imp 3736 89
imp 3733 3737
imp 3245 3738
all 3739
spec 509 122 813
spec 3740 17 3741
spec 3729 158 3742
= 158 158
spec 3717 5 813
refl 158
law 3746
mp 3744 3745 3747
intro 3748
mp 3719 3743 3749
= 451 511
spec 3713 1 813
= 551 1
= 1 3711
refl 511
law 3755
subst 3754 511 512 813 3756
+ 0 551
= 1 3758
= 3758 1
+ 0 258
spec 3 258 813
= 3758 2
* 1 137
= 553 3764
spec 66 122 813
spec 3765 1 3766
refl 512
law 3768
subst 3763 451 258 3767 3769
subst 3760 3761 258 3762 3770
subst 3759 512 258 3771 3769
subst 3753 258 512 3772 3767
subst 3753 512 511 3757 3773
mp 3751 3752 3774
intro 3775
mp 3715 3750 3776
mp 3710 813 3777
intro 3778
gen 3779
mp 515 813 3780
intro 3781
dne 3782
mp 492 813 3783
intro 3784
gen 3785
mp 518 813 3786
intro 3787
dne 3788
intro 3789
gen 3790
gen 3791
mp 522 3706 3792
intro 3793
= 451 2972
imp 3795 89
all 3796
imp 3797 89
= 553 17
imp 3799 89
all 3800
imp 3801 89
= 553 18
imp 3803 89
all 3804
imp 3805 89
imp 3806 3199
imp 3802 3807
= 528 17
imp 3809 89
all 3810
imp 3811 89
= 528 18
imp 3813 89
all 3814
imp 3815 89
imp 3816 3203
imp 3812 3817
all 3818
spec 504 17 813
spec 3819 1 3820
spec 3808 5 3821
mp 500 3822 813
spec 15 5 813
spec 2918 1 3824
subst 3199 8 13 3825 813
mp 3798 3823 3826
intro 3827
intro 3828
gen 3829
gen 3830
gen 3831
mp 510 3794 3832
intro 3833
= 553 583
imp 3835 89
all 3836
= 528 122
imp 3838 89
all 3839
imp 3840 89
+ 1445 1
= 3842 137
imp 3843 89
all 3844
imp 3845 89
refl 17
law 3847
subst 445 17 0 813 3848
spec 97 137 813
subst 3245 0 17 3849 3850
intro 3851
= 123 0
imp 3853 89
all 3854
imp 3855 89
spec 487 17 813
+ 0 137
= 1735 3858
imp 3859 89
all 3860
imp 3861 89
+ 0 5
= 1739 3863
imp 3864 89
all 3865
imp 3866 89
= 138 0
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
+ 3169 1
= 3873 18
imp 3874 89
all 3875
imp 3876 89
= 1819 17
imp 3878 89
all 3879
imp 3880 89
imp 3877 3881
all 3882
spec 176 17 813
spec 3883 0 3884
spec 3872 122 3885
= 3842 3858
imp 3887 89
all 3888
imp 3889 89
= 1735 1445
imp 3891 89
all 3892
imp 3893 89
= 3115 1465
imp 3895 89
all 3896
imp 3897 89
+ 1465 1
= 3899 5
imp 3900 89
all 3901
imp 3902 89
imp 3903 3127
imp 3898 3904
+ 0 122
spec 3142 583 3143
spec 3905 3906 3907
= 527 583
= 1706 1
imp 3910 3127
spec 120 527 813
spec 3911 583 3912
= 1 1445
refl 583
law 3915
subst 3914 583 527 1758 3916
mp 3909 3913 3917
mp 3894 3908 3918
= 138 3858
imp 3920 89
all 3921
imp 3922 89
= 3899 524
imp 3924 89
all 3925
imp 3926 89
imp 3157 3903
imp 3927 3928
+ 683 524
+ 3930 1
= 3931 17
imp 3932 89
all 3933
imp 3934 89
= 3931 5
imp 3936 89
all 3937
imp 3938 89
imp 118 3939
imp 3935 3940
all 3941
spec 135 583 813
spec 3942 122 3943
spec 3929 3906 3944
mp 3846 3945 813
= 122 3906
= 137 1
imp 3948 3157
spec 120 122 813
spec 3949 3906 3950
= 1 3858
spec 3 122 813
refl 3906
law 3954
subst 3952 3906 122 3953 3955
mp 3947 3951 3956
mp 3923 3946 3957
mp 3890 3919 3958
mp 3862 3886 3959
mp 3856 3857 3960
mp 444 3852 3961
intro 3962
+ 525 1
= 3964 137
imp 3965 89
all 3966
imp 3967 89
= 3842 525
imp 3969 89
all 3970
imp 3971 89
= 3899 1684
imp 3973 89
all 3974
imp 3975 89
+ 1684 1
= 3977 5
imp 3978 89
all 3979
imp 3980 89
imp 3981 3903
imp 3976 3982
spec 3942 553 3943
spec 3983 122 3984
= 583 553
= 1445 1
imp 3987 3903
spec 120 583 813
spec 3988 553 3989
= 1 525
refl 553
law 3992
subst 3991 553 583 813 3993
mp 3986 3990 3994
mp 3972 3985 3995
+ 3627 1
= 3997 137
imp 3998 89
all 3999
imp 4000 89
= 3964 3627
imp 4002 89
all 4003
imp 4004 89
* 683 122
= 3977 4006
imp 4007 89
all 4008
imp 4009 89
+ 4006 1
= 4011 5
imp 4012 89
all 4013
imp 4014 89
imp 4015 3981
imp 4010 4016
+ 2422 1
= 4018 17
imp 4019 89
all 4020
imp 4021 89
= 4018 5
imp 4023 89
all 4024
imp 4025 89
imp 118 4026
imp 4022 4027
all 4028
spec 135 553 813
spec 4029 551 4030
spec 4017 122 4031
= 2472 683
imp 4033 89
all 4034
imp 4035 89
= 3977 684
imp 4037 89
all 4038
imp 4039 89
imp 118 4040
imp 4036 4041
= 2718 893
imp 4043 89
all 4044
imp 4045 89
+ 2430 1
= 4047 1463
imp 4048 89
all 4049
imp 4050 89
imp 118 4051
imp 4046 4052
all 4053
= 2773 122
imp 4055 89
all 4056
imp 4057 89
+ 2427 1
= 4059 158
imp 4060 89
all 4061
imp 4062 89
imp 118 4063
imp 4058 4064
all 4065
all 4066
spec 167 137 813
spec 4067 137 4068
spec 4054 1 4069
spec 4042 5 4070
spec 102 137 813
mp 3167 4071 4072
mp 214 4073 3062
mp 4005 4032 4074
= 551 122
= 3627 1
imp 4077 4015
spec 120 551 813
spec 4078 122 4079
mp 4076 4080 813
mp 4001 4075 4081
mp 3968 3996 4082
mp 3846 3963 4083
mp 3841 813 4084
intro 4085
= 686 137
imp 4087 89
all 4088
imp 4089 89
spec 4088 1 813
= 2938 1445
= 1756 1728
= 684 137
imp 4093 4094
+ 1 2430
= 4096 13
= 2430 5
imp 4097 4098
all 4099
spec 46 528 813
spec 4100 122 4101
spec 4095 137 4102
= 685 1
+ 3627 528
+ 4006 684
= 4106 1
* 524 25
* 683 145
= 4109 1
= 4109 686
refl 4108
law 4112
subst 4111 25 5 813 4113
subst 4110 525 1445 813 4114
= 1 4109
* 683 123
+ 4006 686
= 4117 4118
* 893 8
+ 1463 1466
= 4120 4121
all 4122
spec 74 524 813
spec 4123 17 4124
spec 4119 1 4125
subst 4116 4108 4105 4126 4113
subst 4107 4108 1445 4115 4127
= 685 1756
= 1 4006
refl 3627
law 4131
subst 4130 3627 137 813 4132
refl 2938
law 4134
subst 4129 137 3627 4133 4135
subst 4104 4105 1445 4128 4136
mp 4092 4103 4137
mp 3838 4091 4138
intro 4139
mp 4090 813 4140
intro 4141
gen 4142
mp 117 813 4143
intro 4144
dne 4145
mp 3841 813 4146
intro 4147
mp 210 4086 4148
intro 4149
dne 4150
mp 3841 813 4151
intro 4152
gen 4153
mp 3837 813 4154
intro 4155
dne 4156
mp 3802 813 4157
intro 4158
gen 4159
mp 491 813 4160
intro 4161
dne 4162
intro 4163
intro 4164
gen 4165
gen 4166
gen 4167
mp 505 3834 4168
intro 4169
spec 224 1 813
spec 223 0 4171
mp 486 4172 813
spec 107 1 813
mp 107 4173 4174
intro 4175
gen 4176
mp 488 4170 4177
intro 4178
+ 158 1
= 4180 17
imp 4181 89
all 4182
imp 4183 89
= 123 158
imp 4185 89
all 4186
imp 4187 89
= 138 156
imp 4189 89
all 4190
imp 4191 89
= 157 5
imp 4193 89
all 4194
imp 4195 89
imp 4196 2894
imp 4192 4197
imp 118 3157
imp 3881 4199
all 4200
spec 135 17 813
spec 4201 70 4202
spec 4198 5 4203
= 138 551
imp 4205 89
all 4206
imp 4207 89
imp 278 4208
spec 474 17 813
spec 4209 1 4210
imp 2243 278
imp 107 4212
spec 220 0 813
spec 4213 1 4214
mp 107 4215 4174
refl 0
law 4217
subst 201 0 1 813 4218
mp 201 813 4219
intro 4220
mp 2243 4216 4221
mp 278 4211 4222
mp 4188 4204 4223
imp 3488 4196
spec 120 70 813
spec 4225 5 4226
mp 476 4227 813
mp 4184 4224 4228
intro 4229
= 158 451
subst 4231 1 0 813 3506
subst 3488 3482 0 3511 4232
subst 2859 70 0 4233 3507
mp 301 813 4234
intro 4235
mp 202 4230 4236
mp 127 813 4237
intro 4238
gen 4239
mp 478 813 4240
intro 4241
dne 4242
intro 4243
intro 4244
gen 4245
gen 4246
mp 483 4179 4247
intro 4248
* 17 51
+ 4250 1
= 4251 69
imp 4252 89
all 4253
imp 4254 89
= 25 4250
imp 4256 89
all 4257
imp 4258 89
* 122 51
= 123 4260
imp 4261 89
all 4262
imp 4263 89
+ 4260 1
= 4265 5
imp 4266 89
all 4267
imp 4268 89
imp 4269 131
imp 4264 4270
* 5 51
spec 3095 4272 3096
spec 4271 59 4273
= 5 4272
spec 3064 4272 3065
= 1 4250
spec 53 5 813
refl 4272
law 4279
subst 4277 4272 5 4278 4280
mp 4275 4276 4281
mp 4259 4274 4282
= 25 17
imp 4284 89
all 4285
imp 4286 89
= 4265 158
imp 4288 89
all 4289
imp 4290 89
imp 278 4291
imp 3149 4292
= 157 551
imp 4294 89
all 4295
imp 4296 89
imp 118 4297
imp 3153 4298
all 4299
= 1819 122
imp 4301 89
all 4302
imp 4303 89
= 3997 158
imp 4305 89
all 4306
imp 4307 89
imp 118 4308
imp 4304 4309
all 4310
all 4311
spec 167 5 813
spec 4312 5 4313
spec 4300 51 4314
spec 4293 1 4315
spec 102 5 813
mp 4287 4316 4317
mp 278 4318 813
mp 4255 4283 4319
intro 4320
gen 4321
gen 4322
mp 475 4249 4323
intro 4324
spec 2244 17 2245
= 270 178
imp 4327 89
all 4328
imp 4329 89
imp 196 278
imp 4330 4331
imp 118 278
imp 274 4333
all 4334
spec 135 51 813
spec 4335 203 4336
spec 4332 17 4337
imp 107 310
spec 185 0 813
spec 4339 1 4340
mp 107 4341 4174
mp 310 4338 4342
mp 429 813 813
intro 4344
intro 4345
mp 433 813 4346
intro 4347
dne 4348
mp 429 4343 4349
mp 450 4326 4350
mp 2229 4351 3849
intro 4352
dne 4353
intro 4354
mp 446 813 4355
mp 429 813 4349
spec 454 5 813
mp 431 813 813
intro 4359
intro 4360
mp 433 813 4361
intro 4362
dne 4363
mp 431 4358 4364
intro 4365
mp 456 4357 4366
intro 4367
intro 4368
mp 460 4356 4369
intro 4370
intro 4371
gen 4372
gen 4373
gen 4374
gen 4375
mp 468 4325 4376
intro 4377
spec 405 1 813
mp 278 4379 813
= 7 137
imp 4381 89
all 4382
imp 4383 89
= 4180 137
imp 4385 89
imp 4384 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 2199 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
= 1 17
refl 5
law 4402
subst 4401 5 203 813 4403
= 7 178
imp 4405 89
all 4406
imp 4407 89
* 178 1
+ 4409 5
= 4410 137
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 4417 89
all 4418
spec 424 1 813
spec 423 17 4420
= 7 2901
imp 4422 89
all 4423
imp 4424 89
* 407 5
+ 4426 1
= 4427 524
imp 4428 89
imp 4425 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
s 524
= 7 4438
imp 4439 89
all 4440
imp 4441 89
* 2901 5
+ 4443 1
= 4444 683
imp 4445 89
imp 4442 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
spec 4452 1 813
= 179 407
imp 4456 89
all 4457
imp 4458 89
imp 4459 4412
imp 4460 89
spec 4432 5 813
mp 4459 813 813
mp 4411 4463 813
intro 4464
mp 4461 4462 4465
intro 4466
mp 4434 4455 4467
intro 4468
mp 4454 813 4469
intro 4470
gen 4471
mp 4413 813 4472
intro 4473
dne 4474
intro 4475
mp 4414 813 813
intro 4477
intro 4478
mp 4416 813 4479
intro 4480
dne 4481
mp 4414 4476 4482
intro 4483
mp 4408 813 813
intro 4485
intro 4486
mp 4416 813 4487
intro 4488
dne 4489
mp 4408 4484 4490
intro 4491
mp 4417 4492 813
mp 4437 813 4493
intro 4494
gen 4495
mp 4419 4421 4496
intro 4497
dne 4498
subst 4400 203 5 4404 4499
mp 4394 813 4500
intro 4501
gen 4502
mp 206 4380 4503
intro 4504
dne 4505
intro 4506
gen 4507
gen 4508
mp 443 4378 4509
intro 4510
= 413 178
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 411 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 423 4521
all 4522
= 4410 0
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4408 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
ind 423
+ 58 0
= 4535 0
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 310 4540
imp 4541 89
spec 4531 0 813
spec 310 1 813
mp 310 813 4544
* 203 0
+ 4546 0
= 4547 0
spec 4537 0 813
* 6 0
+ 4550 0
= 4551 1
mul0 203
law 4553
add0 4546
law 4555
subst 4552 4546 0 4554 4556
mp 4548 4549 4557
intro 4558
mp 4539 4545 4559
intro 4560
mp 4542 4543 4561
intro 4562
mp 4533 4534 4563
* 2901 1
+ 4565 5
= 4566 407
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4425 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
mp 417 813 813
intro 4577
intro 4578
mp 419 813 4579
intro 4580
dne 4581
* 4438 1
+ 4583 5
= 4584 2901
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4442 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 6 407
imp 4595 89
s 178
+ 4597 1
= 4598 2901
imp 4599 89
all 4600
imp 4601 89
+ 4565 178
= 4603 407
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
spec 4592 6 813
= 179 2901
imp 4612 89
all 4613
imp 4614 89
= 178 1
imp 4616 89
s 407
+ 4618 1
= 4619 5
imp 4620 89
all 4621
imp 4622 89
imp 4617 4623
imp 2898 4624
spec 220 6 813
spec 4625 407 4626
mp 4615 4627 813
mp 4596 4628 813
mp 4602 813 4629
+ 412 6
= 4631 178
spec 4605 1 813
+ 4443 178
= 4634 1
s 413
+ 4443 17
s 4637
= 4638 203
refl 4636
law 4640
subst 4639 413 17 813 4641
addS 412 5
law 4643
subst 4635 4636 178 4642 4644
mp 4632 4633 4645
intro 4646
mp 4607 4630 4647
intro 4648
mp 4610 4611 4649
intro 4650
mp 4594 813 4651
intro 4652
= 270 2901
imp 4654 89
all 4655
imp 4656 89
+ 4565 0
= 4658 407
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
spec 4592 0 813
spec 310 122 813
mp 4657 813 4667
* 407 203
+ 4669 0
= 4670 178
spec 4660 203 813
* 2901 6
+ 4673 0
= 4674 1
+ 412 407
+ 4443 2901
= 4677 1
+ 64 1
+ 64 178
= 4679 4680
= 1 2901
= 1 178
refl 6
law 4684
subst 4683 6 407 813 4685
refl 407
law 4687
subst 4682 407 6 4686 4688
+ 58 6
refl 4690
law 4691
subst 4681 6 407 4689 4692
subst 4678 4631 178 4645 4693
mulS 407 1
law 4695
add0 4669
law 4697
subst 4675 4669 4676 4696 4698
subst 4675 4676 178 4694 4699
mp 4671 4672 4700
intro 4701
mp 4662 4668 4702
intro 4703
mp 4665 4666 4704
intro 4705
mp 4594 813 4706
intro 4707
mp 4596 4653 4708
intro 4709
dne 4710
mp 4594 813 4711
intro 4712
gen 4713
mp 416 4582 4714
intro 4715
dne 4716
intro 4717
mp 411 813 813
intro 4719
intro 4720
mp 419 813 4721
intro 4722
dne 4723
mp 411 4718 4724
mp 4576 813 4725
intro 4726
gen 4727
mp 422 813 4728
intro 4729
dne 4730
intro 4731
gen 4732
mp 4523 4564 4733
gen 4734
mp 425 4511 4735
intro 4736
spec 208 1 813
spec 2244 1 2245
mp 278 4739 813
mp 342 4740 3295
intro 4741
mp 202 4738 4742
intro 4743
gen 4744
mp 406 4737 4745
intro 4746
+ 255 363
= 4748 395
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 382 385
imp 4756 89
* 362 0
+ 244 4758
= 4759 395
imp 4760 89
all 4761
imp 4762 89
spec 4753 0 813
+ 245 4758
+ 247 1
* 362 4766
+ 51 4767
= 4765 4768
spec 4761 4766 813
= 4759 1
* 383 383
+ 1190 51
* 4773 4773
= 4774 1
+ 247 247
+ 247 4776
+ 247 4777
+ 1 4778
+ 1 4779
+ 1 4780
+ 1 4781
+ 51 4782
+ 245 5
* 362 4784
+ 51 4785
= 1 4786
= 4786 270
= 4785 1
+ 1 247
* 2078 4790
+ 5 245
* 2078 4792
= 4793 1
+ 1 4777
+ 1 4795
+ 1 4796
+ 4790 4797
+ 245 245
+ 245 4799
+ 5 4800
+ 5 4801
+ 5 4802
+ 4792 4803
= 4804 1
+ 247 4797
+ 1 4806
+ 245 4803
+ 5 4808
= 4809 8
= 4808 1
+ 247 4796
+ 1 4812
+ 245 4802
+ 5 4814
= 4815 8
= 4814 1
+ 247 4795
+ 1 4818
+ 245 4801
+ 5 4820
= 4821 8
+ 245 8
+ 245 1
+ 5 4824
= 4823 4825
+ 244 8
+ 244 1
+ 5 4828
= 4827 4829
all 4830
spec 34 247 813
spec 4831 1 4832
spec 4826 4777 4833
refl 4819
law 4835
subst 4822 4818 4779 4834 4836
spec 4826 4795 4833
subst 4817 4819 4780 4837 4838
refl 4813
law 4840
subst 4816 4812 4780 4839 4841
spec 4826 4796 4833
subst 4811 4813 4781 4842 4843
refl 4807
law 4845
subst 4810 4806 4781 4844 4846
+ 4792 1
= 4848 4825
spec 23 1 813
spec 22 247 4850
spec 4849 4797 4851
subst 4805 4807 4782 4847 4852
* 51 4790
* 2077 4790
+ 4854 4855
* 51 4792
* 2077 4792
+ 4857 4858
= 4859 1
+ 4790 4855
+ 4792 4858
= 4862 4848
= 4858 1
+ 1 4776
+ 1 4865
+ 4790 4866
+ 5 4799
+ 5 4868
+ 4792 4869
= 4870 1
+ 247 4866
+ 1 4872
+ 245 4869
+ 5 4874
= 4875 8
= 4874 1
+ 247 4865
+ 1 4878
+ 245 4868
+ 5 4880
= 4881 8
spec 4826 4776 4833
refl 4879
law 4884
subst 4882 4878 4795 4883 4885
spec 4826 4865 4833
subst 4877 4879 4796 4886 4887
refl 4873
law 4889
subst 4876 4872 4796 4888 4890
spec 4849 4866 4851
subst 4871 4873 4797 4891 4892
* 906 4790
+ 4854 4894
* 906 4792
+ 4857 4896
= 4897 1
+ 4790 4894
+ 4792 4896
= 4900 4848
= 4896 1
+ 4790 4790
+ 4792 4792
= 4904 1
+ 247 4790
+ 1 4906
+ 245 4792
+ 5 4908
= 4909 8
spec 4826 247 4833
refl 4907
law 4912
subst 4910 4906 4865 4911 4913
spec 4849 4790 4851
subst 4905 4907 4866 4914 4915
+ 4854 4854
+ 4857 4857
= 4918 1
+ 4790 4854
+ 4792 4857
= 4921 4848
= 4857 1
* 51 247
+ 55 4924
* 51 245
+ 1204 4926
= 4927 1
+ 1 4924
+ 5 4926
= 4930 8
spec 56 247 813
refl 4929
law 4933
subst 4931 4924 247 4932 4934
+ 1 4926
= 4927 4936
refl 4925
law 4938
subst 4937 55 1 1210 4939
subst 4928 4929 4790 4935 4940
* 51 8
+ 1204 55
= 4942 4943
all 4944
spec 74 51 813
spec 4945 1 4946
spec 4944 247 4947
subst 4923 4925 4790 4941 4948
refl 4920
law 4950
subst 4922 4854 4790 4949 4951
+ 1 4857
= 4918 4953
refl 4917
law 4955
subst 4954 4854 4790 4949 4956
subst 4919 4920 4903 4952 4957
spec 1220 4790 1227
subst 4902 4917 4903 4958 4959
subst 4902 4903 4866 4916 4960
refl 4899
law 4962
subst 4901 4894 4866 4961 4963
+ 1 4896
= 4897 4965
refl 4895
law 4967
subst 4966 4854 4790 4949 4968
subst 4898 4899 4867 4964 4969
* 2077 1
+ 55 1200
= 4971 4972
spec 1225 906 1226
spec 4973 4790 4974
subst 4864 4895 4867 4970 4975
subst 4864 4867 4797 4893 4976
refl 4861
law 4978
subst 4863 4855 4797 4977 4979
+ 1 4858
= 4859 4981
refl 4856
law 4983
subst 4982 4854 4790 4949 4984
subst 4860 4861 4798 4980 4985
* 2078 1
+ 55 4971
= 4987 4988
spec 1225 2077 1226
spec 4989 4790 4990
subst 4794 4856 4798 4986 4991
subst 4794 4798 4782 4853 4992
* 2078 4766
* 2078 4784
= 4995 4987
+ 1 245
= 4824 4997
spec 15 247 813
spec 4998 1 4999
refl 4994
law 5001
subst 4996 4766 4790 5000 5002
* 1 4784
= 4785 5004
refl 4767
law 5006
subst 5005 362 2078 2147 5007
subst 4789 4994 4791 5003 5008
subst 4789 4791 4782 4993 5009
refl 4768
law 5011
subst 4788 4767 4782 5010 5012
subst 4787 4768 4783 5013 5012
+ 51 1192
* 5015 5015
+ 5 5
+ 51 5017
* 5018 5018
= 5019 1
+ 5015 4780
+ 245 4800
+ 5 5022
+ 5 5023
+ 5018 5024
= 5025 1
+ 1192 4780
+ 51 5027
+ 5017 5024
+ 51 5029
= 5030 270
+ 5017 1
+ 5 8
= 5032 5033
spec 22 1 4850
spec 5034 4780 5035
refl 5028
law 5037
subst 5031 5027 4782 5036 5038
+ 5018 1
+ 51 5032
= 5040 5041
spec 2092 1192 2093
spec 5042 4780 5043
subst 5026 5028 4783 5039 5044
* 51 5015
* 1192 5015
+ 5046 5047
* 51 5018
* 5017 5018
+ 5049 5050
= 5051 1
+ 5015 5047
+ 5018 5050
= 5054 5040
= 5050 1
+ 4865 4865
+ 4868 4868
= 5058 1
+ 4776 4865
+ 1 5060
+ 4799 4868
+ 5 5062
= 5063 8
= 5062 1
+ 247 4878
+ 245 4880
= 5067 4824
refl 5066
law 5069
subst 5068 4878 4795 4883 5070
+ 4799 1
+ 245 4824
= 5072 5073
+ 244 5
+ 5075 1
= 5076 4827
all 5077
spec 23 247 813
spec 5078 247 5079
spec 5074 4865 5080
subst 5065 5066 4818 5071 5081
subst 5065 4818 4779 4834 5082
refl 5061
law 5084
subst 5064 5060 4779 5083 5085
+ 4868 1
+ 5 5072
= 5087 5088
spec 22 4776 4850
spec 5089 4865 5090
subst 5059 5061 4780 5086 5091
* 1 5015
+ 5093 5093
* 5 5018
+ 5095 5095
= 5096 1
+ 4865 5093
+ 4868 5095
= 5099 5087
= 5095 1
* 1 1192
+ 52 5102
* 5 5017
+ 4272 5104
= 5105 1
+ 1 5102
+ 5 5104
= 5108 8
* 5 8
+ 245 59
= 5110 5111
spec 74 1 813
spec 73 1 5113
spec 5112 1 5114
refl 5107
law 5116
subst 5109 5102 4776 5115 5117
+ 1 5104
= 5105 5119
spec 53 1 813
refl 5103
law 5122
subst 5120 52 1 5121 5123
subst 5106 5107 4865 5118 5124
* 5 270
+ 4272 59
= 5126 5127
spec 73 51 5113
spec 5128 1192 5129
subst 5101 5103 4865 5125 5130
refl 5098
law 5132
subst 5100 5093 4865 5131 5133
+ 1 5095
= 5096 5135
refl 5094
law 5137
subst 5136 5093 4865 5131 5138
subst 5097 5098 5057 5134 5139
* 5017 1
+ 59 59
= 5141 5142
spec 80 1 813
spec 79 1 5144
spec 5143 5015 5145
subst 5056 5094 5057 5140 5146
subst 5056 5057 4780 5092 5147
refl 5053
law 5149
subst 5055 5047 4780 5148 5150
+ 1 5050
= 5051 5152
= 5049 1
* 51 51
* 51 1192
+ 5155 5156
* 51 5017
+ 5155 5158
= 5159 1
+ 51 5156
+ 51 5158
= 5162 270
= 5158 1
spec 4944 1 4947
subst 5164 1203 1192 1219 5165
refl 5161
law 5167
subst 5163 5156 1192 5166 5168
+ 1 5158
= 5159 5170
spec 56 51 813
refl 5157
law 5173
subst 5171 5155 51 5172 5174
subst 5160 5161 5015 5169 5175
* 51 270
+ 5155 55
= 5177 5178
spec 4945 51 4946
spec 5179 1192 5180
subst 5154 5157 5015 5176 5181
refl 5048
law 5183
subst 5153 5046 5015 5182 5184
subst 5052 5053 5021 5151 5185
* 5018 1
+ 55 5141
= 5187 5188
spec 1225 1192 1226
spec 5189 5015 5190
subst 5020 5048 5021 5186 5191
subst 5020 5021 4783 5045 5192
* 5015 383
* 5018 4773
= 5195 5187
= 4773 1
+ 1192 51
+ 5017 51
= 5199 1
+ 1 270
+ 5 270
= 5202 2090
spec 34 1 813
spec 33 51 5204
spec 5203 1 5205
+ 1 2171
+ 5 51
+ 5 5208
= 5209 8
spec 15 1 813
spec 14 51 5211
refl 5207
law 5213
subst 5210 2171 270 5212 5214
spec 5034 51 5035
subst 5200 5207 5201 5215 5216
subst 5200 5201 5015 5206 5217
= 4773 2171
refl 383
law 5220
subst 5219 348 1192 1234 5221
subst 5197 5198 5015 5218 5222
refl 5194
law 5224
subst 5196 383 5015 5223 5225
* 1 4773
= 4774 5227
refl 4772
law 5229
subst 5228 383 5015 5223 5230
subst 4775 5194 5016 5226 5231
subst 4775 5016 4783 5193 5232
subst 4775 4783 4768 5014 5233
+ 247 4758
= 5235 4774
= 1 4773
subst 5237 383 5 813 5221
subst 4401 5 383 5238 4403
+ 4774 4758
= 5240 1
= 1 4774
subst 5242 4772 4783 5233 5230
+ 4783 0
add0 4783
law 5245
+ 4783 4758
+ 5 5024
+ 5 5248
+ 51 5249
+ 5250 4758
+ 5250 1
= 5251 5252
= 4758 1
* 2078 0
mul0 2078
law 5256
* 1 0
= 4758 5258
refl 4758
law 5260
subst 5259 362 2078 2147 5261
subst 5254 5255 0 5257 5262
refl 5247
law 5264
subst 5253 4758 0 5263 5265
+ 1 4758
= 5240 5267
+ 4772 4758
refl 5269
law 5270
subst 5268 4772 4783 5233 5271
subst 5241 5247 5244 5266 5272
subst 5241 5244 4783 5246 5273
subst 5241 4783 4772 5243 5274
subst 5236 383 5 5239 5275
subst 4771 4772 4768 5234 5276
mp 4769 4770 5277
intro 5278
mp 4763 4764 5279
intro 5280
intro 5281
mp 382 813 813
mp 384 5283 813
intro 5284
mp 4757 5282 5285
mp 4755 813 5286
intro 5287
gen 5288
mp 386 813 5289
intro 5290
dne 5291
intro 5292
mp 387 813 813
intro 5294
intro 5295
mp 389 813 5296
intro 5297
dne 5298
mp 387 5293 5299
intro 5300
intro 5283
intro 5302
mp 389 813 5303
intro 5304
dne 5305
mp 382 5301 5306
intro 5307
mp 391 813 813
intro 5309
intro 5310
mp 393 813 5311
intro 5312
dne 5313
mp 347 5314 1280
mp 390 5308 5315
intro 5316
gen 5317
mp 404 4747 5318
intro 5319
= 4748 366
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 347 351
imp 5328 89
= 4759 366
imp 5330 89
all 5331
imp 5332 89
spec 5325 0 813
* 362 247
+ 0 5335
= 4765 5336
spec 5331 247 813
* 349 349
* 1193 1193
= 5340 1
* 362 245
+ 0 5342
= 1 5343
= 5343 1
+ 0 4778
spec 3 4778 813
= 5343 2
= 5342 1
* 2078 247
* 2078 245
= 5351 1
* 2077 247
+ 4924 5353
* 2077 245
+ 4926 5355
= 5356 1
+ 247 5353
+ 245 5355
= 5359 4824
= 5355 1
* 906 247
+ 4924 5362
* 906 245
+ 4926 5364
= 5365 1
+ 247 5362
+ 245 5364
= 5368 4824
= 5364 1
+ 4924 4924
+ 4926 4926
= 5372 1
+ 247 4924
+ 245 4926
= 5375 4824
refl 5374
law 5377
subst 5376 4924 247 4932 5378
= 5372 4936
refl 5371
law 5381
subst 5380 4924 247 4932 5382
subst 5373 5374 4776 5379 5383
spec 1220 247 1227
subst 5370 5371 4776 5384 5385
refl 5367
law 5387
subst 5369 5362 4776 5386 5388
+ 1 5364
= 5365 5390
refl 5363
law 5392
subst 5391 4924 247 4932 5393
subst 5366 5367 4777 5389 5394
spec 4973 247 4974
subst 5361 5363 4777 5395 5396
refl 5358
law 5398
subst 5360 5353 4777 5397 5399
+ 1 5355
= 5356 5401
refl 5354
law 5403
subst 5402 4924 247 4932 5404
subst 5357 5358 4778 5400 5405
spec 4989 247 4990
subst 5352 5354 4778 5406 5407
* 1 245
= 5342 5409
refl 5335
law 5411
subst 5410 362 2078 2147 5412
subst 5349 5350 4778 5408 5413
refl 5336
law 5415
subst 5348 5335 4778 5414 5416
subst 5345 5346 4778 5347 5417
subst 5344 5336 4778 5418 5416
* 1192 1192
* 5017 5017
= 5421 1
+ 4776 4776
spec 5074 4776 5080
+ 5102 5102
+ 5104 5104
= 5426 1
+ 4776 5102
+ 4799 5104
= 5429 5072
refl 5428
law 5431
subst 5430 5102 4776 5115 5432
= 5426 5119
refl 5425
law 5435
subst 5434 5102 4776 5115 5436
subst 5427 5428 5423 5433 5437
spec 5143 1192 5145
subst 5422 5425 5423 5438 5439
subst 5422 5423 4778 5424 5440
* 1192 349
* 5017 1193
= 5443 5141
refl 5442
law 5445
subst 5444 349 1192 1238 5446
* 1 1193
= 5340 5448
refl 5339
law 5450
subst 5449 349 1192 1238 5451
subst 5341 5442 5420 5447 5452
subst 5341 5420 4778 5441 5453
subst 5341 4778 5336 5419 5454
= 5235 5340
subst 1194 349 5 813 1236
subst 4401 5 349 5457 4403
+ 5340 4758
= 5459 1
= 1 5340
subst 5461 5339 4778 5454 5451
+ 4778 0
add0 4778
law 5464
+ 4778 4758
+ 5022 4758
+ 5022 1
= 5467 5468
refl 5466
law 5470
subst 5469 4758 0 5263 5471
= 5459 5267
+ 5339 4758
refl 5474
law 5475
subst 5473 5339 4778 5454 5476
subst 5460 5466 5463 5472 5477
subst 5460 5463 4778 5465 5478
subst 5460 4778 5339 5462 5479
subst 5456 349 5 5458 5480
subst 4771 5339 5336 5455 5481
mp 5337 5338 5482
intro 5483
mp 5333 5334 5484
intro 5485
intro 5486
mp 350 1245 813
intro 5488
mp 5329 5487 5489
mp 5327 813 5490
intro 5491
gen 5492
mp 352 813 5493
intro 5494
dne 5495
intro 5496
mp 353 813 813
intro 5498
intro 5499
mp 355 813 5500
intro 5501
dne 5502
mp 353 5497 5503
intro 5504
mp 355 813 1265
intro 5506
dne 5507
mp 347 5505 5508
intro 5509
mp 357 813 813
intro 5511
intro 5512
mp 359 813 5513
intro 5514
dne 5515
mp 347 5516 1280
mp 356 5510 5517
intro 5518
gen 5519
mp 375 5320 5520
intro 5521
spec 191 1 813
imp 1152 196
imp 740 5524
spec 2979 333 2980
spec 5525 1 5526
mp 337 5527 813
imp 1153 1152
imp 278 5529
spec 220 51 813
spec 5530 1 5531
mp 278 5532 4222
refl 51
law 5534
subst 312 51 1 813 5535
mp 312 813 5536
intro 5537
mp 1153 5533 5538
mp 1152 5528 5539
mp 190 5523 5540
intro 5541
dne 5542
mp 312 813 5543
intro 5544
mp 312 813 813
intro 5546
mp 766 5545 5547
intro 5548
dne 5549
intro 5550
intro 5551
gen 5552
mp 340 5522 5553
intro 5554
= 246 241
imp 444 848
imp 5557 89
= 59 17
imp 5559 89
all 5560
imp 5561 89
imp 5562 313
all 5563
mp 444 813 813
intro 5565
intro 5566
mp 5557 813 5567
intro 5568
dne 5569
imp 5562 312
imp 731 5571
all 5572
intro 1113
intro 5574
mp 5557 813 5575
intro 5576
dne 5577
subst 5573 5 0 5578 813
subst 5564 17 0 5570 5579
mp 315 813 5580
intro 5581
+ 255 247
= 5583 241
= 122 0
imp 5585 202
imp 5586 89
imp 5584 5587
spec 305 17 813
spec 5588 5 5589
mp 5556 5590 813
mp 5558 5582 5591
intro 5592
= 256 247
subst 5594 1 0 813 813
mp 5556 5593 5595
intro 5596
intro 5597
intro 5598
gen 5599
gen 5600
gen 5601
mp 332 5555 5602
intro 5603
= 0 51
= 270 51
imp 5606 89
all 5607
imp 5608 89
spec 2244 51 2245
spec 310 0 813
mp 5609 5610 5611
imp 49 89
all 5613
imp 5614 89
spec 314 0 813
spec 92 0 813
mp 5615 5616 5617
mp 5615 5618 5617
mp 5605 5612 5619
intro 5620
mp 316 5604 5621
intro 5622
gen 4342
mp 311 5623 5624
intro 5625
= 245 0
spec 297 5 813
= 2 244
imp 5629 89
all 5630
imp 5631 89
= 4828 0
imp 5633 89
all 5634
imp 5635 89
+ 255 1
= 5637 5
imp 5638 89
all 5639
imp 5640 89
= 8 255
imp 5642 89
all 5643
imp 5644 89
= 244 1
imp 5645 5646
imp 5641 5647
spec 224 245 813
spec 5648 0 5649
+ 246 1
= 5651 0
imp 5652 89
all 5653
imp 5654 89
= 4828 246
imp 5656 89
all 5657
imp 5658 89
= 5637 256
imp 5660 89
all 5661
imp 5662 89
+ 256 1
= 5664 5
imp 5665 89
all 5666
imp 5667 89
imp 5668 5641
imp 5663 5669
+ 721 1
= 5671 17
imp 5672 89
all 5673
imp 5674 89
= 5671 5
imp 5676 89
all 5677
imp 5678 89
imp 118 5679
imp 5675 5680
all 5681
spec 135 245 813
spec 5682 299 5683
spec 5670 0 5684
= 299 299
spec 5657 247 813
refl 299
law 5688
mp 5686 5687 5689
intro 5690
mp 5659 5685 5691
= 299 0
= 246 1
imp 5694 5668
spec 120 299 813
spec 5695 0 5696
mul0 0
law 5698
subst 5694 241 0 5699 813
mp 5693 5697 5700
mp 5655 5692 5701
mp 5636 5650 5702
spec 107 245 813
mp 5632 5703 5704
mp 5627 5628 5705
mp 301 813 5706
spec 297 1 813
= 2 245
imp 5709 89
all 5710
imp 5711 89
= 4824 0
imp 5713 89
all 5714
imp 5715 89
= 4828 5
imp 5717 89
all 5718
imp 5719 89
= 8 244
imp 5721 89
all 5722
imp 5723 89
= 245 1
imp 5724 5725
imp 5720 5726
spec 224 247 813
spec 5727 0 5728
= 4824 246
imp 5730 89
all 5731
imp 5732 89
= 4828 256
imp 5734 89
all 5735
imp 5736 89
imp 5668 5720
imp 5737 5738
= 5637 17
imp 5740 89
all 5741
imp 5742 89
imp 118 5641
imp 5743 5744
all 5745
spec 135 247 813
spec 5746 299 5747
spec 5739 0 5748
+ 247 245
= 5750 299
spec 5731 245 813
= 1 246
+ 1 244
= 4828 5754
spec 15 245 813
spec 5755 247 5756
subst 5753 299 5750 5757 5689
mp 5751 5752 5758
intro 5759
mp 5733 5749 5760
mp 5655 5761 5701
mp 5716 5729 5762
spec 107 247 813
mp 5712 5763 5764
mp 287 5708 5765
mp 201 5707 5766
intro 5767
intro 5768
gen 5769
gen 5770
mp 306 5626 5771
intro 5772
spec 289 1 813
mp 202 5774 813
mp 287 5775 813
intro 5776
dne 5777
mp 201 813 5778
intro 5779
mp 201 813 813
intro 5781
mp 202 5780 5782
intro 5783
dne 5784
intro 5785
gen 5786
mp 298 5773 5787
intro 5788
= 245 203
imp 5790 89
all 5791
spec 208 247 813
mp 288 5793 5775
* 722 203
* 244 203
= 5795 5796
+ 927 721
* 5798 203
* 255 203
= 5799 5800
= 5798 255
imp 5801 5802
+ 895 927
* 5804 203
= 5805 231
= 5804 5
imp 5806 5807
all 5808
spec 239 722 813
spec 5809 244 5810
spec 5803 1 5811
* 5798 1
* 255 1
= 5813 5814
* 5798 244
= 5816 1
* 5 137
* 5818 5818
* 5 122
* 5820 5820
+ 5819 5821
* 244 245
* 17 524
* 5824 5824
* 17 137
* 5826 5826
+ 5825 5827
= 5828 1
* 5 17
* 5830 5830
* 17 122
* 5832 5832
= 5833 1
* 5 244
* 5 5835
* 255 244
= 1 5837
= 5837 1
* 5 5830
* 17 5840
* 17 5832
* 122 5842
= 5843 1
* 17 5830
* 5 5845
* 122 5832
* 17 5847
= 5848 70
= 5847 1
* 5830 17
* 5832 1
* 17 451
= 5852 5853
* 158 1
* 122 59
= 5855 5856
all 5857
spec 86 5 813
spec 5858 17 5859
spec 5854 17 5860
* 69 17
* 122 17
* 5863 122
= 5864 258
spec 3495 5 3496
refl 5862
law 5867
subst 5865 69 5830 5866 5868
= 1 5864
* 5863 1
* 122 70
= 5871 5872
* 551 1
* 137 59
= 5874 5875
all 5876
spec 86 17 813
spec 5877 5 5878
spec 5873 17 5879
subst 5870 5862 5845 5880 5868
subst 5850 5862 5851 5869 5881
subst 5850 5851 5835 5861 5882
refl 5846
law 5884
subst 5849 5845 5835 5883 5885
spec 5854 5830 5860
* 69 5830
* 5863 5832
* 1 5832
= 5889 5890
refl 5888
law 5892
subst 5891 69 5830 5866 5893
= 1 5889
spec 5873 5830 5879
subst 5895 5888 5841 5896 5893
subst 5844 5888 5831 5894 5897
subst 5844 5831 5846 5887 5898
subst 5844 5846 5836 5886 5899
* 17 245
* 17 5901
* 122 244
* 122 5903
= 5904 451
= 5903 1
* 5 69
* 17 5863
= 5908 70
refl 5907
law 5910
subst 5909 69 5830 5866 5911
* 5830 5
spec 5854 5 5860
* 69 5
* 5863 17
= 5916 260
refl 5915
law 5918
subst 5917 69 5830 5866 5919
= 1 5916
spec 5873 5 5879
subst 5921 5915 5901 5922 5919
subst 5906 5915 5913 5920 5923
subst 5906 5913 5907 5914 5924
subst 5906 5907 5840 5912 5925
refl 5902
law 5927
subst 5905 5901 5840 5926 5928
* 122 451
= 5814 5930
spec 5877 17 5878
spec 5931 245 5932
subst 5839 5902 5841 5929 5933
subst 5839 5841 5836 5900 5934
refl 5823
law 5936
subst 5838 5823 5836 5935 5937
subst 5834 5846 5836 5886 5887
subst 5834 5836 5823 5938 5939
subst 5829 5831 5823 5940 813
* 5 255
* 5 5942
* 5 721
* 5 5944
+ 5943 5945
= 1 5828
+ 5945 5943
* 17 927
* 17 5949
+ 5950 1
+ 1 5950
= 5951 5952
spec 15 5945 813
spec 5953 5943 5954
+ 5945 5821
+ 5950 5827
= 5957 5951
= 5827 1
* 122 5820
* 5 5960
* 137 5826
* 17 5962
= 5963 70
= 5962 1
* 5820 122
* 5826 1
* 17 553
= 5967 5968
spec 5858 122 5859
spec 5969 122 5970
* 158 122
* 156 137
= 5973 3764
spec 3765 5 3766
refl 5972
law 5976
subst 5974 158 5820 5975 5977
= 1 5973
* 156 1
* 137 70
= 5980 5981
* 525 1
* 524 59
= 5983 5984
all 5985
spec 86 122 813
spec 5986 5 5987
spec 5982 122 5988
subst 5979 5972 5960 5989 5977
subst 5965 5972 5966 5978 5990
subst 5965 5966 5942 5971 5991
refl 5961
law 5993
subst 5964 5960 5942 5992 5994
spec 5969 5820 5970
subst 5959 5961 5943 5995 5996
refl 5956
law 5998
subst 5958 5821 5943 5997 5999
+ 1 5827
= 5828 6001
= 5825 1
* 137 5818
* 5 6004
* 524 5824
* 17 6006
= 6007 70
= 6006 1
* 5818 137
* 5824 1
* 17 528
= 6011 6012
spec 5858 137 5859
spec 6013 137 6014
* 551 137
* 3627 524
= 6017 1701
= 528 1701
spec 66 137 813
spec 6019 5 6020
refl 6016
law 6022
subst 6018 551 5818 6021 6023
= 1 6017
* 3627 1
* 524 70
= 6026 6027
* 684 1
* 683 59
= 6029 6030
all 6031
spec 86 137 813
spec 6032 5 6033
spec 6028 137 6034
subst 6025 6016 6004 6035 6023
subst 6009 6016 6010 6024 6036
subst 6009 6010 5944 6015 6037
refl 6005
law 6039
subst 6008 6004 5944 6038 6040
spec 6013 5818 6014
subst 6003 6005 5945 6041 6042
refl 5822
law 6044
subst 6002 5819 5945 6043 6045
subst 5829 5956 5948 6000 6046
subst 5829 5948 5946 5955 6047
subst 5947 5822 5946 6048 6045
+ 255 721
* 6050 245
+ 721 927
* 6052 244
= 6053 1
* 255 245
* 721 245
+ 6055 6056
* 721 244
* 927 244
+ 6058 6059
= 6060 1
+ 5943 6056
* 17 721
* 17 6063
+ 6064 6059
+ 6064 1
= 6065 6066
= 6059 1
* 5 5818
* 137 6069
* 17 5824
* 524 6071
= 6072 1
* 551 5818
* 3627 5824
* 1 5824
= 6075 6076
refl 6074
law 6078
subst 6077 551 5818 6021 6079
= 1 6075
spec 6028 5818 6034
subst 6081 6074 6070 6082 6079
subst 6073 6074 5819 6080 6083
subst 6073 5819 6005 6042 6084
subst 6073 6005 5945 6041 6085
* 137 245
* 137 6087
* 524 244
* 524 6089
= 6090 528
= 6089 1
* 5 551
* 17 3627
= 6094 70
refl 6093
law 6096
subst 6095 551 5818 6021 6097
* 5818 5
spec 6013 5 6014
* 551 5
* 3627 17
= 6102 260
refl 6101
law 6104
subst 6103 551 5818 6021 6105
= 1 6102
spec 6028 5 6034
subst 6107 6101 6087 6108 6105
subst 6092 6101 6099 6106 6109
subst 6092 6099 6093 6100 6110
subst 6092 6093 6069 6098 6111
refl 6088
law 6113
subst 6091 6087 6069 6112 6114
* 927 1
* 524 528
= 6116 6117
spec 6032 137 6033
spec 6118 245 6119
subst 6068 6088 6070 6115 6120
subst 6068 6070 5945 6086 6121
refl 6062
law 6123
subst 6067 6056 5945 6122 6124
+ 1 6059
= 6060 6126
= 6058 1
* 5 5820
* 122 6129
* 17 5826
* 137 6131
= 6132 1
* 158 5820
* 156 5826
* 1 5826
= 6135 6136
refl 6134
law 6138
subst 6137 158 5820 5975 6139
= 1 6135
spec 5982 5820 5988
subst 6141 6134 6130 6142 6139
subst 6133 6134 5821 6140 6143
subst 6133 5821 5961 5996 6144
subst 6133 5961 5943 5995 6145
* 122 245
* 122 6147
* 137 244
* 137 6149
= 6150 553
= 6149 1
* 5 158
* 17 156
= 6154 70
refl 6153
law 6156
subst 6155 158 5820 5975 6157
* 5820 5
spec 5969 5 5970
* 158 5
* 156 17
= 6162 260
refl 6161
law 6164
subst 6163 158 5820 5975 6165
= 1 6162
spec 5982 5 5988
subst 6167 6161 6147 6168 6165
subst 6152 6161 6159 6166 6169
subst 6152 6159 6153 6160 6170
subst 6152 6153 6129 6158 6171
refl 6148
law 6173
subst 6151 6147 6129 6172 6174
* 721 1
* 137 553
= 6176 6177
spec 5986 122 5987
spec 6178 245 6179
subst 6128 6148 6130 6175 6180
subst 6128 6130 5943 6146 6181
refl 6057
law 6183
subst 6127 6055 5943 6182 6184
subst 6061 6062 5946 6125 6185
* 6052 1
+ 6176 6116
= 6187 6188
+ 927 5
* 6190 1
+ 6116 59
= 6191 6192
all 6193
spec 80 255 813
spec 6194 721 6195
spec 6189 245 6196
subst 6054 6057 5946 6186 6197
* 1 244
= 5816 6199
+ 927 1
+ 1 927
= 6201 6202
spec 15 721 813
spec 6203 255 6204
* 722 245
refl 6206
law 6207
subst 6200 722 6050 6205 6208
subst 5817 6051 5946 6198 6209
subst 5817 5946 5822 6049 6210
subst 5817 5822 5823 5941 6211
subst 5815 245 203 813 6212
mp 5797 5812 6213
mp 723 813 6214
intro 6215
gen 6216
mp 5792 5794 6217
intro 6218
dne 6219
intro 6220
intro 6221
gen 6222
gen 6223
gen 6224
gen 6225
mp 296 5789 6226
intro 6227
= 0 247
= 270 245
imp 6230 89
all 6231
imp 6232 89
spec 2244 247 2245
spec 285 1 813
spec 284 1 6235
mp 278 6236 4222
mp 278 6237 4222
mp 6233 6234 6238
= 1 245
refl 247
law 6241
subst 6240 247 0 813 6242
mp 6229 6239 6243
intro 6244
intro 6245
gen 6246
mp 290 6228 6247
intro 6248
+ 5155 1
= 6250 69
imp 6251 89
all 6252
imp 6253 89
= 270 5155
imp 6255 89
all 6256
imp 6257 89
= 6250 5
imp 6259 89
all 6260
imp 6261 89
imp 6262 278
imp 6258 6263
spec 4335 5155 4336
spec 6264 59 6265
= 51 5155
imp 376 278
spec 120 51 813
spec 6268 5155 6269
= 1 5155
refl 5155
law 6272
subst 6271 5155 51 5172 6273
mp 6267 6270 6274
mp 6258 6266 6275
= 6250 158
imp 6277 89
all 6278
imp 6279 89
imp 278 6280
imp 450 6281
= 270 137
imp 6283 89
all 6284
imp 6285 89
* 51 17
+ 6287 1
= 6288 551
imp 6289 89
all 6290
imp 6291 89
imp 118 6292
imp 6286 6293
all 6294
= 6288 158
imp 6296 89
all 6297
imp 6298 89
imp 118 6299
imp 450 6300
all 6301
all 6302
spec 167 51 813
spec 6303 5 6304
spec 6295 51 6305
spec 6282 1 6306
mp 274 6307 813
mp 278 6308 813
mp 6254 6276 6309
intro 6310
intro 6311
gen 6312
gen 6313
mp 286 6249 6314
intro 6315
= 5822 1
* 247 256
* 245 722
= 6319 1
* 247 245
* 245 244
= 6322 1
* 1 5409
= 1 5831
= 5831 1
* 5 64
* 1 6327
= 5846 59
= 5845 1
* 64 5
* 5830 1
* 5 70
= 6332 6333
spec 86 1 813
spec 85 5 6335
spec 6334 5 6336
* 59 5
= 5862 260
= 70 260
spec 66 5 813
spec 6340 1 6341
refl 6338
law 6343
subst 6339 59 64 6342 6344
= 1 5862
spec 5858 1 5859
spec 84 5 6347
subst 6346 6338 6327 6348 6344
subst 6330 6338 6331 6345 6349
subst 6330 6331 5409 6337 6350
refl 6328
law 6352
subst 6329 6327 5409 6351 6353
spec 6334 64 6336
subst 6326 6328 6324 6354 6355
refl 263
law 6357
subst 6325 263 6324 6356 6358
* 245 1
* 5 59
= 6360 6361
spec 85 1 6335
spec 6362 245 6363
subst 6323 6324 263 6359 6364
= 6360 6322
= 1 722
refl 256
law 6368
subst 6367 256 245 813 6369
refl 6321
law 6371
subst 6366 245 256 6370 6372
subst 6320 6321 263 6365 6373
* 1 6199
* 1 255
* 1 6376
+ 6375 6377
= 1 6319
+ 244 255
* 247 6380
* 245 6050
= 6382 1
* 247 244
* 247 255
+ 6384 6385
* 245 255
* 245 721
+ 6387 6388
= 6389 1
+ 6375 6385
+ 5943 6388
+ 5943 1
= 6392 6393
spec 6362 255 6363
refl 6391
law 6396
subst 6394 6385 6377 6395 6397
+ 1 6388
= 6389 6399
spec 6362 244 6363
refl 6386
law 6402
subst 6400 6384 6375 6401 6403
subst 6390 6391 6378 6398 6404
* 245 5637
+ 6387 6360
= 6406 6407
* 244 8
* 244 5
* 244 1
+ 6410 6411
= 6409 6412
all 6413
spec 74 247 813
spec 6414 244 6415
spec 6408 255 6416
subst 6383 6386 6378 6405 6417
= 6319 6360
+ 1 721
= 5671 6420
spec 15 255 813
spec 6421 244 6422
refl 6318
law 6424
subst 6419 256 6380 6423 6425
subst 6320 6381 6378 6418 6426
subst 6379 6318 6378 6427 6425
+ 6377 6375
+ 5945 1
+ 1 5945
= 6430 6431
spec 15 6377 813
spec 6432 6375 6433
+ 6377 261
= 5956 6430
= 5821 1
* 17 260
* 1 6438
= 5961 59
= 5960 1
* 260 17
* 5820 1
* 5 451
= 6443 6444
spec 85 17 6335
spec 6445 17 6446
* 70 17
= 5972 258
refl 6448
law 6450
subst 6449 70 260 3497 6451
= 1 5972
spec 5877 1 5878
spec 5857 17 6454
subst 6453 6448 6438 6455 6451
subst 6441 6448 6442 6452 6456
subst 6441 6442 6199 6447 6457
refl 6439
law 6459
subst 6440 6438 6199 6458 6460
spec 6445 260 6446
subst 6437 6439 6375 6461 6462
refl 6435
law 6464
subst 6436 261 6375 6463 6465
+ 1 5821
= 5822 6467
= 5819 1
* 122 258
* 1 6470
= 6005 59
= 6004 1
* 258 122
* 5818 1
* 5 553
= 6475 6476
spec 85 122 6335
spec 6477 122 6478
* 451 122
= 6016 3764
refl 6480
law 6482
subst 6481 451 258 3767 6483
= 1 6016
spec 5986 1 5987
spec 5876 122 6486
subst 6485 6480 6470 6487 6483
subst 6473 6480 6474 6484 6488
subst 6473 6474 6376 6479 6489
refl 6471
law 6491
subst 6472 6470 6376 6490 6492
spec 6477 258 6478
subst 6469 6471 6377 6493 6494
refl 262
law 6496
subst 6468 259 6377 6495 6497
subst 6317 6435 6429 6466 6498
subst 6317 6429 6378 6434 6499
subst 6317 6378 6318 6428 6500
subst 6317 6318 263 6374 6501
intro 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 269 6316 6507
intro 6508
= 6380 1
= 1 256
+ 1 255
= 5637 6512
spec 15 244 813
spec 6513 245 6514
refl 246
law 6516
subst 6511 246 249 6515 6517
subst 6510 246 247 813 6518
intro 6519
gen 6520
gen 6521
gen 6522
mp 254 6509 6523
intro 6524
= 242 1
= 1 241
refl 241
law 6528
subst 6527 241 0 5699 6529
+ 0 0
add0 0
law 6532
+ 0 241
= 6534 2
refl 6534
law 6536
subst 6535 241 0 5699 6537
+ 1 241
= 242 6539
refl 242
law 6541
subst 6540 241 0 5699 6542
subst 6526 6534 6531 6538 6543
subst 6526 6531 0 6533 6544
subst 6526 0 241 6530 6545
mp 243 6525 6546
intro 6547
imp 127 89
= 231 230
= 25 122
imp 6551 89
all 6552
imp 6553 89
= 123 137
imp 6555 89
all 6556
imp 6557 89
* 122 203
= 230 6559
= 17 122
imp 6560 6561
imp 6558 6562
= 6559 231
= 122 5
imp 6564 6565
imp 3092 6566
all 6567
spec 236 5 813
spec 6568 17 6569
spec 6563 1 6570
imp 2894 89
= 8 137
imp 6573 89
all 6574
imp 6575 89
imp 6572 6576
spec 216 17 813
spec 6577 5 6578
mp 6549 6579 813
mp 6554 6571 6580
* 122 6
= 1 6582
refl 230
law 6584
subst 6583 230 231 813 6585
mp 6550 6581 6586
subst 4401 5 17 6587 4403
mp 37 813 6588
intro 6589
= 6559 230
= 122 17
imp 6591 6592
imp 142 6593
* 137 203
= 6595 231
= 137 5
imp 6596 6597
imp 3881 6598
all 6599
spec 236 17 813
spec 6600 5 6601
spec 6594 1 6602
mp 127 6603 813
mp 232 6604 813
mp 37 813 6605
intro 6606
mp 6549 6590 6607
intro 6608
dne 6609
intro 6610
gen 6611
gen 6612
gen 6613
mp 240 6548 6614
intro 6615
* 1 6
= 6617 0
= 137 138
= 1 3434
add0 122
law 6621
refl 3292
law 6623
subst 6620 3292 122 6622 6624
subst 6619 0 1 3295 6625
subst 3948 123 17 813 6626
intro 6627
= 4679 0
+ 5830 1
= 6630 0
imp 6631 201
spec 228 64 813
spec 6632 1 6633
+ 5830 5
= 6635 1
* 5 178
= 1 6637
mulS 1 5
law 6639
refl 6617
law 6641
subst 6638 6617 4679 6640 6642
subst 6636 6617 0 813 6643
mp 6629 6634 6644
mp 201 6628 6645
intro 6646
+ 6582 6617
+ 6582 0
= 6648 6649
+ 1 6637
= 6651 1164
= 6637 0
imp 6652 6653
* 17 407
+ 1 6655
= 6656 13
= 6655 5
imp 6657 6658
all 6659
spec 46 6617 813
spec 6660 0 6661
spec 6654 6582 6662
* 137 178
+ 6664 6637
= 6665 1
* 123 6
* 1738 178
= 6668 1
* 17 6
* 122 178
= 6671 1
+ 6664 0
= 1 6673
add0 6582
law 6675
refl 6649
law 6677
subst 6674 6649 6582 6676 6678
= 1 6664
refl 6582
law 6681
subst 6680 6582 6670 813 6682
subst 6672 6582 6649 6679 6683
* 1 178
= 6668 6685
refl 6667
law 6687
subst 6686 123 17 813 6688
subst 6669 6670 6649 6684 6689
+ 5820 122
+ 64 6691
+ 1 6692
= 1 6668
* 1788 1221
* 2864 959
= 6696 1
+ 1 64
+ 6698 6691
+ 5 5830
+ 6700 1
+ 5 6630
= 6701 6702
spec 22 64 4850
spec 6703 6691 6704
* 1 1221
* 122 1221
+ 6706 6707
* 5 959
* 137 959
+ 6709 6710
= 6711 1
+ 6698 6707
+ 6700 6710
= 6714 6701
= 6710 1
+ 122 5820
spec 1729 5820 1730
+ 4260 158
* 137 51
+ 6720 156
= 6721 1
+ 122 158
+ 137 156
= 6724 138
refl 6723
law 6726
subst 6725 158 5820 5975 6727
+ 1 156
= 6721 6729
spec 53 122 813
refl 6719
law 6732
subst 6730 4260 122 6731 6733
subst 6722 6723 6717 6728 6734
* 137 270
+ 6720 553
= 6736 6737
* 524 8
+ 525 528
= 6739 6740
all 6741
spec 74 122 813
spec 6742 51 6743
spec 6738 5 6744
subst 6716 6719 6717 6735 6745
subst 6716 6717 6691 6718 6746
refl 6713
law 6748
subst 6715 6707 6691 6747 6749
+ 1 6710
= 6711 6751
= 6709 1
+ 52 64
+ 4272 5830
+ 1 5830
= 6755 6756
refl 6754
law 6758
subst 6757 52 1 5121 6759
spec 5128 5 5129
subst 6753 6754 6698 6760 6761
refl 6708
law 6763
subst 6752 6706 6698 6762 6764
subst 6712 6713 6699 6750 6765
* 2864 1
+ 59 553
= 6767 6768
spec 79 122 5144
spec 6769 1221 6770
subst 6697 6708 6699 6766 6771
subst 6697 6699 6693 6705 6772
* 1788 6
* 2864 178
= 6775 6767
spec 2918 51 3824
+ 17 51
= 1 6778
= 6778 1
s 3399
s 3291
= 6782 203
refl 6781
law 6784
subst 6783 3399 5 3402 6785
addS 5 0
law 6787
subst 6780 6781 6 6786 6788
refl 5208
law 6790
subst 6779 5208 6 6789 6791
subst 4616 5208 1221 6777 6792
refl 6774
law 6794
subst 6776 6 1221 6793 6795
spec 1729 1 1730
subst 6686 123 1788 6797 6688
subst 6669 6774 6695 6796 6798
subst 6669 6695 6693 6773 6799
subst 6694 6667 6693 6800 6688
+ 6691 6698
+ 5826 137
+ 6803 6700
= 6804 1
+ 64 122
+ 1 6806
+ 5820 6807
+ 5830 137
+ 5 6809
+ 5826 6810
= 6811 1
+ 5820 6806
+ 1 6813
+ 5826 6809
+ 5 6815
= 6816 8
+ 5826 6630
+ 5826 1
+ 5830 6819
= 6818 6820
* 122 524
+ 6822 8
+ 6822 1
+ 5 6824
= 6823 6825
all 6826
spec 34 5820 813
spec 6827 64 6828
spec 6821 122 6829
refl 6814
law 6831
subst 6817 6813 6692 6830 6832
+ 5826 8
+ 5 6819
= 6834 6835
spec 6827 1 6828
spec 6836 6806 6837
subst 6812 6814 6693 6833 6838
+ 122 6698
+ 5820 6840
+ 137 6700
+ 5826 6842
= 6843 6819
= 6842 1
+ 122 64
+ 1 6846
+ 137 5830
+ 5 6848
= 6849 8
spec 1729 64 1730
refl 6847
law 6852
subst 6850 6846 6806 6851 6853
+ 524 8
+ 5 1819
= 6855 6856
all 6857
spec 34 122 813
spec 6858 1 6859
spec 1718 64 6860
subst 6845 6847 6807 6854 6861
refl 6841
law 6863
subst 6844 6840 6807 6862 6864
+ 6803 1
+ 5826 138
= 6866 6867
+ 6822 5
+ 6869 1
= 6870 6823
all 6871
spec 23 5820 813
spec 6872 122 6873
spec 6868 6698 6874
subst 6805 6841 6808 6865 6875
subst 6805 6808 6693 6839 6876
+ 6691 6617
+ 6803 6637
= 6879 6866
= 6637 1
= 6637 59
subst 6882 6 1221 6793 6642
subst 6881 6706 6698 6762 6883
refl 6878
law 6885
subst 6880 6617 6698 6884 6886
= 6665 6651
= 6664 1
= 6664 553
subst 6890 6 1221 6793 6682
subst 6889 6707 6691 6747 6891
refl 6648
law 6893
subst 6888 6582 6691 6892 6894
subst 6666 6878 6802 6887 6895
subst 6666 6802 6693 6877 6896
subst 6666 6693 6667 6801 6897
subst 6666 6667 6649 6690 6898
mp 6650 6663 6899
mp 6618 6647 6900
mp 6592 813 6901
intro 6902
gen 6903
mp 126 813 6904
intro 6905
dne 6906
intro 6907
intro 6908
gen 6909
gen 6910
gen 6911
mp 237 6616 6912
intro 6913
+ 5 203
= 6915 0
= 203 0
imp 6916 6917
imp 227 6918
all 6919
= 1164 0
= 0 0
imp 6921 6922
ind 227
intro 4218
mp 6923 6924 6925
= 9 0
nz 8
law 6928
s 18
= 6930 1
+ 17 6
= 1 6932
addS 5 1
law 6934
refl 6915
law 6936
subst 6933 6915 9 6935 6937
subst 6931 6915 0 813 6938
mp 6927 6929 6939
intro 6940
dne 6941
intro 6942
intro 6943
gen 6944
mp 6920 6926 6945
gen 6946
mp 229 6914 6947
intro 6948
spec 2913 1 2914
spec 2978 5 6950
imp 2859 89
imp 6952 2898
imp 131 6953
spec 220 5 813
spec 6954 1 6955
mp 118 6956 813
mp 197 6957 813
mp 196 6951 6958
mp 214 6959 813
mp 3003 3004 6960
intro 6961
dne 6962
intro 6963
intro 6964
gen 6965
gen 6966
mp 225 6949 6967
intro 6968
mp 202 4738 813
= 2902 122
imp 6971 89
all 6972
imp 6973 89
spec 6972 1 813
+ 2901 5
= 6976 1
= 1 143
refl 145
law 6979
subst 6978 145 17 813 6980
subst 445 17 145 6981 3848
= 6976 138
+ 51 1788
+ 122 203
+ 137 6
= 1 6986
= 6986 1
+ 122 270
+ 137 1221
= 6990 1
+ 51 123
+ 51 1738
= 6993 270
refl 6992
law 6995
subst 6994 123 1788 6797 6996
+ 137 270
+ 51 138
= 6998 6999
spec 6858 51 6859
spec 7000 1 7001
subst 6991 6992 6984 6997 7002
= 6986 138
= 6 1
= 1 5208
= 5208 1
s 1164
= 6781 203
add0 1
law 7010
refl 7008
law 7012
subst 7009 1164 1 7011 7013
addS 1 0
law 7015
subst 7007 7008 203 7014 7016
refl 2171
law 7018
subst 7006 2171 203 7017 7019
subst 7005 2171 270 5212 7020
refl 6985
law 7022
subst 7004 203 270 7021 7023
subst 6988 6989 6984 7003 7024
subst 6987 6985 6984 7025 7023
+ 51 122
+ 7027 1
+ 51 137
+ 7029 5
= 7030 1
+ 7029 1
= 7032 6999
spec 2092 122 2093
spec 7033 1 7034
subst 7031 6992 6984 6997 7035
= 6976 13
= 2901 1
+ 122 51
spec 1729 51 1730
+ 137 51
= 1 7041
= 7041 1
s 3292
s 3434
= 7045 203
refl 7044
law 7047
subst 7046 3292 122 6622 7048
addS 122 0
law 7050
subst 7043 7044 407 7049 7051
refl 7039
law 7053
subst 7042 7039 407 7052 7054
subst 7038 7039 7027 7040 7055
refl 1389
law 7057
subst 7037 407 7027 7056 7058
subst 6977 7028 6984 7036 7059
subst 6977 6984 6985 7026 7060
subst 6983 203 5 4404 7061
subst 6977 145 17 6982 7062
mp 2973 6975 7063
intro 7064
mp 6974 813 7065
intro 7066
gen 7067
mp 206 6970 7068
intro 7069
dne 7070
mp 2976 813 7071
intro 7072
= 122 123
subst 7074 0 1 3295 3303
subst 3285 25 5 813 7075
mp 37 813 7076
intro 7077
dne 7078
mp 2976 813 7079
intro 7080
mp 202 7073 7081
intro 7082
dne 7083
mp 2976 813 7084
intro 7085
gen 7086
mp 117 813 7087
intro 7088
dne 7089
intro 7090
intro 7091
gen 7092
gen 7093
mp 221 6969 7094
intro 7095
imp 196 89
= 8 178
imp 7098 89
all 7099
imp 7100 89
imp 7097 7101
all 7102
imp 216 7103
all 7104
imp 107 89
imp 7106 486
all 7107
ind 216
mp 107 813 4174
intro 7110
dne 7111
intro 7112
gen 7113
mp 7108 7109 7114
= 25 407
imp 7116 89
all 7117
imp 7118 89
= 8 2901
imp 7120 89
all 7121
imp 7122 89
spec 185 1 813
spec 184 17 7124
spec 6577 1 813
= 2902 6
imp 7127 89
all 7128
imp 7129 89
imp 2894 7130
spec 185 17 813
spec 7131 1 7132
mp 131 7133 813
subst 2910 203 5 4404 7134
mp 2976 813 7135
intro 7136
mp 3038 7126 7137
mp 2858 7125 7138
subst 7123 203 5 4404 7139
mp 7119 813 7140
intro 7141
gen 7142
mp 206 6970 7143
intro 7144
dne 7145
mp 7101 813 7146
intro 7147
= 8 407
imp 7149 89
all 7150
imp 7151 89
spec 107 6 813
subst 7152 0 1 3295 7153
mp 7101 813 7154
intro 7155
mp 202 7148 7156
intro 7157
dne 7158
intro 7159
gen 7160
intro 7161
gen 7162
mp 7105 7115 7163
mp 217 7096 7164
intro 7165
imp 6917 89
= 6 203
imp 7168 89
all 7169
imp 7170 89
imp 7167 7171
imp 208 7172
all 7173
imp 6922 89
= 0 203
imp 7176 89
all 7177
imp 7178 89
imp 7175 7179
ind 208
mp 6922 813 4218
intro 7182
dne 7183
intro 7184
mp 7180 7181 7185
= 203 203
spec 7169 1 813
refl 203
law 7189
mp 7187 7188 7190
intro 7191
intro 7192
intro 7193
gen 7194
mp 7174 7186 7195
mp 209 7166 7196
intro 7197
mp 196 6951 813
spec 120 1 813
spec 119 5 7200
subst 4401 5 1 813 4403
mp 3055 7201 7202
mp 214 7199 7203
mp 3003 3004 7204
intro 7205
intro 7206
gen 7207
gen 7208
mp 200 7198 7209
intro 7210
nz 1
law 7212
= 6915 3399
+ 1 6
= 7215 1164
= 6 0
imp 7216 7217
+ 1 178
= 7219 13
= 178 5
imp 7220 7221
all 7222
spec 46 203 813
spec 7223 0 7224
spec 7218 5 7225
= 6932 1
+ 178 5
= 7228 1
subst 7229 5 3399 3405 813
+ 51 13
= 1 7228
+ 959 5
= 7233 1
+ 51 18
= 7235 270
refl 2090
law 7237
subst 7236 8 13 3825 7238
+ 959 1
+ 51 25
= 7240 7241
spec 2092 5 2093
spec 7242 1 7243
subst 7234 2090 7231 7239 7244
= 7228 13
refl 7
law 7247
subst 7246 6 1221 6793 7248
subst 7229 2089 7231 7245 7249
subst 7232 7 7231 7250 7248
+ 17 1221
= 7252 1
+ 17 270
= 7254 7241
+ 122 8
+ 5 123
= 7256 7257
all 7258
spec 34 5 813
spec 7259 51 7260
spec 7255 1 7261
subst 7253 2090 7231 7239 7262
= 6932 25
subst 7264 203 270 7021 6937
subst 7227 5202 7231 7263 7265
subst 7227 7231 7 7251 7266
subst 7227 7 3399 7230 7267
mp 7214 7226 7268
mp 6917 7213 7269
mp 89 813 7270
intro 7271
gen 7272
mp 189 813 7273
intro 7274
dne 7275
intro 7276
gen 7277
mp 192 7211 7278
intro 7279
= 1389 178
imp 7281 89
all 7282
imp 7283 89
spec 7282 1 813
+ 407 5
= 7286 203
subst 4401 5 25 3271 4403
= 7286 1
+ 51 42
s 25
s 145
= 1 7292
= 7292 1
+ 42 51
+ 617 51
= 7296 1
+ 1 959
spec 5203 17 5205
+ 1 6778
+ 5 7039
= 7301 8
spec 2517 51 2518
refl 7300
law 7304
subst 7302 6778 959 7303 7305
= 3005 7257
spec 22 17 4850
spec 7307 51 7308
subst 7297 7300 7298 7306 7309
subst 7297 7298 7290 7299 7310
s 42
= 1 7296
+ 42 0
s 7314
+ 617 0
s 7316
= 7317 203
add0 42
law 7319
refl 7315
law 7321
subst 7318 7314 42 7320 7322
addS 42 0
law 7324
subst 7297 7315 7312 7323 7325
refl 7295
law 7327
subst 7313 7295 7312 7326 7328
= 7292 203
refl 7291
law 7331
subst 7330 25 42 2519 7332
subst 7294 7312 7295 7329 7333
subst 7294 7295 7290 7311 7334
subst 7293 7291 7290 7335 7332
+ 7027 5
= 7337 1
+ 51 145
= 7339 270
refl 7241
law 7341
subst 7340 25 42 2519 7342
= 7028 6992
spec 2092 17 2093
spec 7344 1 7345
subst 7338 7241 7290 7343 7346
= 7286 13
= 407 1
= 1 7039
= 7039 1
= 7044 203
refl 6782
law 7353
subst 7352 3291 17 3302 7354
addS 17 0
law 7356
subst 7351 6782 178 7355 7357
refl 6778
law 7359
subst 7350 6778 178 7358 7360
subst 7349 6778 959 7303 7361
refl 179
law 7363
subst 7348 178 959 7362 7364
subst 7289 7240 7290 7347 7365
subst 7289 7290 7291 7336 7366
subst 7287 25 5 7288 7367
mp 180 7285 7368
intro 7369
mp 7284 813 7370
intro 7371
gen 7372
mp 117 813 7373
intro 7374
dne 7375
intro 7376
gen 7377
gen 7378
mp 186 7280 7379
intro 7380
spec 140 1 813
+ 123 5
= 7383 18
= 1739 123
= 1738 122
imp 7385 7386
= 3168 8
= 1570 5
imp 7388 7389
all 7390
spec 40 123 813
spec 7391 17 7392
spec 7387 5 7393
+ 1738 17
= 7395 1
+ 1 617
+ 143 5
= 1 7398
= 7398 1
+ 523 5
= 7401 1
+ 5 1788
spec 7259 1 7260
spec 32 122 7404
+ 17 1738
= 7406 25
refl 7257
law 7408
subst 7407 123 1788 6797 7409
+ 17 138
= 3014 7411
= 169 7256
all 7413
spec 23 5 813
spec 7414 122 7415
spec 7412 1 7416
subst 7402 7257 7403 7410 7417
subst 7402 7403 7397 7405 7418
= 7398 13
refl 169
law 7421
subst 7420 145 617 2808 7422
subst 7400 3005 7397 7419 7423
subst 7399 169 7397 7424 7422
+ 1788 5
+ 2864 17
= 7427 1
+ 1 145
+ 5 143
= 7430 8
refl 7429
law 7432
subst 7431 145 617 2808 7433
+ 2864 1
= 7435 1717
spec 22 122 4850
spec 7436 5 7437
subst 7428 7429 7397 7434 7438
= 7395 42
refl 7383
law 7441
subst 7440 123 1788 6797 7442
subst 7396 7426 7397 7439 7443
subst 7396 7397 169 7425 7444
subst 7396 169 18 813 7445
mp 7384 7394 7446
mp 124 7382 7447
intro 7448
mp 142 813 7449
intro 7450
gen 7451
mp 172 813 7452
intro 7453
dne 7454
intro 7455
gen 7456
gen 7457
gen 7458
mp 177 7381 7459
intro 7460
* 524 122
+ 7462 1
= 7463 156
imp 7464 89
all 7465
imp 7466 89
* 683 137
+ 7468 1
= 7469 7462
imp 7470 89
all 7471
imp 7472 89
+ 5820 553
+ 7462 7474
= 7475 156
spec 7471 7474 813
+ 5826 64
+ 7468 7478
= 7479 258
= 1 1568
refl 3169
law 7482
subst 7481 3169 137 813 7483
refl 137
law 7485
subst 1077 137 3169 7484 7486
* 1568 5
+ 5826 7488
+ 7468 7489
* 1568 1
= 7490 7491
= 1 1738
refl 123
law 7494
subst 7493 123 17 813 7495
subst 445 17 123 7496 3848
= 7490 1
+ 5820 6822
+ 1701 7499
+ 64 7500
* 3169 123
* 1568 1738
= 1 7503
= 7503 1
* 2871 1788
+ 17 683
* 7507 2864
= 7508 1
+ 64 5820
+ 1701 6822
+ 7510 7511
+ 5830 5826
* 137 683
+ 1707 7514
+ 7513 7515
= 7516 1
+ 5820 7511
+ 64 7518
+ 5826 7515
+ 5830 7520
= 7521 6630
+ 5826 1712
+ 1707 6819
= 7523 7524
spec 6827 1701 6828
spec 7525 6822 7526
refl 7519
law 7528
subst 7522 7518 7500 7527 7529
+ 7513 1
= 7531 6820
+ 5832 5
+ 7533 1
+ 5832 8
= 7534 7535
all 7536
spec 23 64 813
spec 7537 5820 7538
spec 7532 7511 7539
subst 7517 7519 7501 7530 7540
* 5 1788
* 524 1788
+ 7542 7543
* 17 2864
* 683 2864
+ 7545 7546
= 7547 1
+ 7510 7543
+ 7513 7546
= 7550 7531
= 7546 1
+ 528 7462
+ 684 7468
= 7554 1
+ 1701 7462
+ 1707 7468
= 7557 1712
spec 1750 122 1751
refl 7556
law 7560
subst 7558 7462 6822 7559 7561
+ 1 7468
= 7554 7563
refl 7553
law 7565
subst 7564 528 1701 1752 7566
subst 7555 7556 7511 7562 7567
* 683 8
+ 684 686
= 7569 7570
spec 4123 1 4124
spec 7571 122 7572
subst 7552 7553 7511 7568 7573
refl 7549
law 7575
subst 7551 7543 7511 7574 7576
+ 1 7546
= 7547 7578
= 7545 1
+ 59 5820
+ 69 5826
+ 1 5826
= 7582 7583
refl 7581
law 7585
subst 7584 59 64 6342 7586
* 122 8
+ 158 451
= 7588 7589
all 7590
spec 74 5 813
spec 7591 1 7592
spec 72 122 7593
subst 7580 7581 7510 7587 7594
refl 7544
law 7596
subst 7579 7542 7510 7595 7597
subst 7548 7549 7512 7577 7598
* 7507 1
+ 70 686
= 7600 7601
* 145 1
+ 451 59
= 7603 7604
all 7605
spec 80 5 813
spec 7606 524 7607
spec 7602 1788 7608
subst 7509 7544 7512 7599 7609
subst 7509 7512 7501 7541 7610
* 2871 123
* 7507 1738
= 7613 7600
refl 7612
law 7615
subst 7614 123 1788 6797 7616
* 1 1738
= 7503 7618
spec 2589 5 2590
refl 7502
law 7621
subst 7619 3169 2871 7620 7622
subst 7505 7612 7506 7617 7623
subst 7505 7506 7501 7611 7624
subst 7504 7502 7501 7625 7622
+ 1701 5820
+ 64 7627
+ 6822 7628
+ 1707 5826
+ 5830 7630
+ 7514 7631
= 7632 1
+ 6822 7627
+ 64 7634
+ 7514 7630
+ 5830 7636
= 7637 6630
= 7636 1
+ 6822 5820
+ 1701 7640
+ 7514 5826
+ 1707 7642
= 7643 1712
+ 7514 1
+ 1 7514
= 7645 7646
spec 15 6822 813
spec 7647 5820 7648
refl 7641
law 7650
subst 7644 7640 7499 7649 7651
+ 7514 1712
+ 1707 7645
= 7653 7654
* 524 893
+ 7656 8
+ 7656 1
+ 5 7658
= 7657 7659
all 7660
spec 34 6822 813
spec 7661 1701 7662
spec 7655 5820 7663
subst 7639 7641 7500 7652 7664
refl 7635
law 7666
subst 7638 7634 7500 7665 7667
+ 7514 6630
+ 5830 7645
= 7669 7670
spec 7661 64 7662
spec 7671 7627 7672
subst 7633 7635 7501 7668 7673
* 3169 1
+ 5820 7675
+ 6822 7676
+ 7514 7489
= 7678 7645
= 7489 1
+ 64 1701
+ 5820 7681
+ 5830 1707
+ 5826 7683
= 7684 1
+ 5820 1701
+ 64 7686
+ 5826 1707
+ 5830 7688
= 7689 6630
= 6819 7583
spec 15 5820 813
spec 7691 1701 7692
refl 7687
law 7694
subst 7690 7686 7627 7693 7695
spec 6821 1701 6829
subst 7685 7687 7628 7696 7697
= 7489 6819
= 7488 1
* 2871 1
* 7507 5
= 7702 1
+ 59 528
+ 69 684
= 7705 1
+ 64 528
+ 5830 684
= 7708 6630
refl 7707
law 7710
subst 7709 528 1701 1752 7711
= 7705 1756
refl 7704
law 7714
subst 7713 59 64 6342 7715
subst 7706 7707 7681 7712 7716
spec 7602 1 7608
subst 7703 7704 7681 7717 7718
= 7488 64
refl 7675
law 7721
subst 7720 3169 2871 7620 7722
subst 7700 7701 7681 7719 7723
refl 7676
law 7725
subst 7699 7675 7681 7724 7726
subst 7680 7682 7628 7698 7727
refl 7677
law 7729
subst 7679 7676 7628 7728 7730
+ 1 7489
= 7490 7732
+ 7462 7676
refl 7734
law 7735
subst 7733 7462 6822 7559 7736
subst 7498 7677 7629 7731 7737
subst 7498 7629 7501 7674 7738
subst 7498 7501 7502 7626 7739
subst 7492 123 17 7497 7740
subst 7480 3169 137 7487 7741
mp 7476 7477 7742
intro 7743
mp 7473 813 7744
intro 7745
gen 7746
mp 126 813 7747
intro 7748
dne 7749
mp 7467 813 7750
intro 7751
gen 7752
mp 141 813 7753
intro 7754
dne 7755
intro 7756
intro 7757
gen 7758
gen 7759
gen 7760
gen 7761
mp 168 7461 7762
intro 7763
+ 704 1
= 7765 143
imp 7766 89
all 7767
imp 7768 89
+ 1462 1
= 7770 704
imp 7771 89
all 7772
imp 7773 89
+ 704 8
= 7775 143
spec 7772 8 813
+ 1462 18
= 7778 1788
= 7778 3181
= 7778 1
+ 5 1853
+ 1 7782
+ 3169 123
+ 1568 1738
= 1 7785
= 7785 1
+ 2871 1788
+ 7507 2864
= 7789 1
+ 1 1853
+ 5 7791
spec 32 1853 7404
+ 524 1788
+ 5 7794
+ 683 2864
+ 17 7796
= 7797 25
= 7796 1
+ 1 704
+ 5 1462
= 7801 8
spec 2589 122 2590
refl 7800
law 7804
subst 7802 704 1853 7803 7805
+ 893 8
+ 5 2718
= 7807 7808
all 7809
spec 34 524 813
spec 7810 1 7811
spec 2474 122 7812
subst 7799 7800 7791 7806 7813
refl 7795
law 7815
subst 7798 7794 7791 7814 7816
+ 7507 1
+ 17 2472
= 7818 7819
spec 7414 524 7415
spec 7820 1788 7821
subst 7790 7795 7792 7817 7822
subst 7790 7792 7783 7793 7823
+ 2871 123
+ 7507 1738
= 7826 7818
refl 7825
law 7828
subst 7827 123 1788 6797 7829
+ 1 1738
= 7785 7831
refl 7784
law 7833
subst 7832 3169 2871 7620 7834
subst 7787 7825 7788 7830 7835
subst 7787 7788 7783 7824 7836
subst 7786 7784 7783 7837 7834
+ 1853 13
+ 3541 2972
= 7840 1
+ 1 2871
+ 122 7842
+ 5 7507
+ 137 7844
= 7845 1
+ 122 2871
+ 1 7847
+ 137 7507
+ 5 7849
= 7850 8
+ 137 25
= 7852 7411
spec 6858 5 6859
spec 7853 524 7854
refl 7848
law 7856
subst 7851 7847 7782 7855 7857
spec 1718 2871 6860
subst 7846 7848 7783 7858 7859
+ 524 13
+ 122 7861
+ 683 2972
+ 137 7863
= 7864 138
= 7863 1
+ 1 3169
+ 5 1568
= 7868 8
refl 7867
law 7870
subst 7869 3169 2871 7620 7871
spec 2474 5 7812
subst 7866 7867 7842 7872 7873
refl 7862
law 7875
subst 7865 7861 7842 7874 7876
+ 3541 1
+ 137 2472
= 7878 7879
= 3873 6855
all 7881
spec 23 122 813
spec 7882 524 7883
spec 7880 13 7884
subst 7841 7862 7843 7877 7885
subst 7841 7843 7783 7860 7886
+ 1853 8
+ 3541 18
= 7889 7878
refl 7888
law 7891
subst 7890 8 13 3825 7892
+ 1 18
= 7778 7894
refl 7775
law 7896
subst 7895 704 1853 7803 7897
subst 7781 7888 7839 7893 7898
subst 7781 7839 7783 7887 7899
subst 7781 7783 7784 7838 7900
subst 7780 123 17 7497 7901
subst 7779 3169 137 7487 7902
mp 7776 7777 7903
intro 7904
mp 7774 813 7905
intro 7906
gen 7907
mp 126 813 7908
intro 7909
dne 7910
mp 7769 813 7911
intro 7912
gen 7913
mp 141 813 7914
intro 7915
dne 7916
intro 7917
intro 7918
gen 7919
gen 7920
gen 7921
gen 7922
mp 155 7764 7923
intro 7924
= 1716 17
spec 4302 8 813
+ 524 18
= 7928 1
= 7928 13
= 1 1570
refl 1738
law 7932
subst 7931 1738 122 813 7933
refl 122
law 7935
subst 1061 122 1738 7934 7936
+ 1 2864
+ 1570 5
= 1 7939
= 7939 1
+ 1645 5
= 7942 1
+ 5 1728
spec 32 137 7404
+ 17 3169
= 7946 25
spec 1821 1 1822
refl 1717
law 7949
subst 7947 138 1728 7948 7950
+ 17 1819
= 3026 7952
spec 7414 137 7415
spec 7953 1 7954
subst 7943 1717 7944 7951 7955
subst 7943 7944 7938 7945 7956
= 7939 13
spec 1821 5 1822
refl 1739
law 7960
subst 7958 1738 2864 7959 7961
subst 7941 7435 7938 7957 7962
subst 7940 1739 7938 7963 7961
+ 137 13
+ 524 2972
= 7966 1
+ 5 1570
= 7968 8
refl 7831
law 7970
subst 7969 1738 2864 7959 7971
spec 2475 1 2476
spec 6857 5 7973
subst 7967 7831 7938 7972 7974
= 7928 1819
refl 1716
law 7977
subst 7976 8 13 3825 7978
subst 7929 7965 7938 7975 7979
subst 7929 7938 1739 7964 7980
subst 7930 1738 122 7937 7981
subst 7929 123 17 7497 7982
mp 7926 7927 7983
intro 7984
mp 4304 813 7985
intro 7986
gen 7987
mp 126 813 7988
intro 7989
dne 7990
mp 3092 813 7991
intro 7992
gen 7993
mp 126 813 7994
intro 7995
dne 7996
intro 7997
intro 7998
gen 7999
gen 8000
gen 8001
mp 136 7925 8002
intro 8003
= 3399 1
spec 116 0 813
= 3291 1
subst 8007 5 1 813 3402
mp 8005 8006 8008
intro 8009
intro 8010
gen 8011
gen 8012
mp 121 8004 8013
intro 8014
= 2171 203
spec 110 51 813
= 1 6
subst 8018 203 270 7021 7190
subst 7007 270 203 8019 5212
mp 8016 8017 8020
intro 8021
gen 8022
mp 113 8015 8023
intro 8024
spec 105 1 813
spec 3 1 813
mp 3 8026 8027
intro 8028
gen 8029
mp 108 8025 8030
intro 8031
= 1164 1
spec 100 0 813
mp 8033 8034 7011
intro 8035
gen 8036
mp 103 8032 8037
intro 8038
= 5258 0
spec 95 0 813
mul0 1
law 8042
mp 8040 8041 8043
intro 8044
gen 8045
mp 98 8039 8046
intro 8047
spec 90 51 813
mp 53 8049 5121
intro 8050
gen 8051
mp 93 8048 8052
intro 8053
* 69 203
* 17 231
= 8055 8056
imp 84 8057
all 8058
* 59 0
* 5 5258
= 8060 8061
ind 84
* 69 0
= 8064 1
* 5 0
= 3482 70
= 1 8066
refl 5258
law 8069
subst 8068 5258 0 8043 8070
refl 8066
law 8072
subst 8067 0 5258 8071 8073
= 1 3482
mul0 5
law 8076
subst 8075 8066 0 8077 8073
subst 342 8066 8061 8074 8078
mul0 59
law 8080
subst 8065 0 8061 8079 8081
mp 8062 8063 8082
* 5863 6
= 8084 1
+ 82 69
* 5863 5
+ 8087 5863
= 8088 1
+ 83 69
* 122 69
+ 8091 5863
= 8092 1
+ 59 5
* 17 8094
+ 69 17
* 122 8096
= 8097 451
= 1 6670
mulS 5 1
law 8100
refl 231
law 8102
subst 8099 231 8094 8101 8103
refl 8095
law 8105
subst 8098 8094 231 8104 8106
= 1 8097
* 122 430
+ 8091 451
= 8109 8110
* 137 8
+ 551 553
= 8112 8113
all 8114
spec 74 17 813
spec 8115 59 8116
spec 8111 5 8117
subst 8108 8095 8090 8118 8106
subst 8093 8095 8056 8107 8119
+ 1 5863
= 8088 8121
refl 8086
law 8123
subst 8122 82 83 813 8124
subst 8089 8090 8056 8120 8125
mulS 69 1
law 8127
subst 8085 8086 8056 8126 8128
intro 8129
gen 8130
mp 8059 8083 8131
gen 8132
gen 8133
mp 87 8054 8134
intro 8135
* 583 5
= 8137 1
* 1 18
* 5 583
= 8140 1
+ 260 64
+ 5820 5830
= 8143 1
+ 70 64
+ 158 5830
= 8146 4180
spec 66 1 813
spec 65 5 8148
refl 8145
law 8150
subst 8147 64 59 8149 8151
= 8143 6756
spec 65 17 8148
refl 8142
law 8155
subst 8153 260 70 8154 8156
subst 8144 8145 77 8152 8157
* 5 123
+ 5820 59
= 8159 8160
spec 73 17 5113
spec 8161 5 8162
subst 8141 8142 77 8158 8163
* 583 1
* 1 583
= 8165 8166
spec 66 18 813
spec 8167 1 8168
subst 8138 8139 77 8164 8169
gen 8170
gen 8171
gen 8172
mp 81 8136 8173
intro 8174
* 17 6915
+ 69 230
= 8176 8177
imp 72 8178
all 8179
* 5 1164
+ 59 8066
= 8181 8182
ind 72
* 17 3399
= 8185 1
= 69 1
+ 59 0
+ 69 0
= 8189 430
refl 8188
law 8191
subst 8190 0 8066 8078 8192
= 1 8189
add0 59
law 8195
subst 8194 8188 59 8196 8192
subst 8187 8188 8182 8193 8197
= 8185 70
refl 8181
law 8200
subst 8199 1164 1 7011 8201
subst 8186 59 8182 8198 8202
mp 8183 8184 8203
* 122 6932
= 8205 1
* 17 9
* 122 6930
= 8208 1
+ 68 17
* 122 18
+ 8211 122
= 8212 1
+ 71 17
+ 5863 158
+ 8215 122
= 8216 1
+ 70 17
+ 69 8218
+ 158 122
+ 5863 8220
+ 5863 1
= 8221 8222
mulS 17 1
law 8224
subst 6583 230 8218 8225 6585
refl 8219
law 8227
subst 8223 8218 230 8226 8228
+ 8215 1
+ 5863 4180
= 8230 8231
* 137 122
+ 8233 5
+ 8234 1
+ 8233 8
= 8235 8236
all 8237
spec 23 69 813
spec 8238 70 8239
spec 8232 17 8240
subst 8217 8219 8177 8229 8241
= 8212 1788
refl 8210
law 8244
subst 8243 68 71 813 8245
subst 8213 8214 8177 8242 8246
mulS 17 8
law 8248
subst 8209 8210 8177 8247 8249
= 8205 451
refl 8176
law 8252
subst 8251 6915 9 6935 8253
subst 8206 8207 8177 8250 8254
intro 8255
gen 8256
mp 8180 8204 8257
gen 8258
gen 8259
mp 75 8175 8260
intro 8261
* 203 5
= 231 8263
imp 65 8264
all 8265
= 5258 48
ind 65
= 8066 1
* 0 5
= 1 8270
spec 49 1 813
refl 48
law 8273
subst 8271 48 0 8272 8274
subst 8269 0 48 8275 8043
mp 8267 8268 8276
= 6670 1
= 8096 1
+ 64 5
* 6 17
= 1 8281
spec 62 1 813
spec 61 5 8283
refl 8263
law 8285
subst 8282 8263 8280 8284 8286
= 8096 42
refl 8094
law 8289
subst 8288 59 64 813 8290
subst 8279 8280 8263 8287 8291
subst 8278 8094 8263 8292 8101
intro 8293
gen 8294
mp 8266 8277 8295
gen 8296
mp 67 8262 8297
intro 8298
* 6 203
+ 231 203
= 8300 8301
imp 61 8302
all 8303
+ 5258 0
= 4546 8305
ind 61
= 4550 1
+ 8066 0
= 1 8309
add0 5258
law 8311
refl 8305
law 8313
subst 8310 8305 5258 8312 8314
subst 342 5258 8305 8315 8071
subst 8308 0 8305 8316 4554
mp 8306 8307 8317
* 178 6
= 8319 1
* 178 5
+ 8321 178
= 8322 1
+ 60 6
+ 69 5
+ 8325 178
= 8326 1
+ 60 5
s 8328
+ 8325 17
s 8330
= 8331 1
+ 8094 1
s 8333
+ 8096 5
s 8335
= 8336 1
+ 8094 203
+ 8096 6
= 8339 7215
refl 8338
law 8341
subst 8340 8094 231 8104 8342
= 1 8339
addS 8094 1
law 8345
subst 8344 8338 8334 8346 8342
subst 8337 8338 8301 8343 8347
= 8331 203
+ 8325 1
+ 430 5
= 8350 8351
+ 5863 5
+ 8353 1
+ 8222 5
= 8354 8355
all 8356
spec 29 59 813
spec 8357 1 8358
spec 8352 5 8359
refl 8329
law 8361
subst 8349 8328 8333 8360 8362
subst 8332 8334 8301 8348 8363
addS 60 5
law 8365
subst 8327 8329 8301 8364 8366
= 8322 7219
subst 8368 58 60 813 4692
subst 8323 8324 8301 8367 8369
mulS 6 1
law 8371
subst 8320 4690 8301 8370 8372
intro 8373
gen 8374
mp 8304 8318 8375
gen 8376
mp 63 8299 8377
intro 8378
* 51 203
= 8380 203
imp 56 8381
all 8382
* 51 0
= 8384 0
ind 56
mul0 51
law 8387
mp 8385 8386 8388
* 51 6
= 8390 1
+ 55 51
+ 1204 51
= 8393 1
+ 55 0
s 8395
+ 1204 0
s 8397
= 8398 1
s 55
s 1204
= 8401 203
refl 8400
law 8403
subst 8402 55 1 813 8404
= 8398 203
add0 55
law 8407
refl 8396
law 8409
subst 8406 8395 55 8408 8410
subst 8399 8400 203 8405 8411
addS 55 0
law 8413
subst 8394 8396 203 8412 8414
mulS 51 1
law 8416
subst 8391 8392 203 8415 8417
intro 8418
gen 8419
mp 8383 8389 8420
mp 57 8379 8421
intro 8422
= 4272 1
+ 5258 1
+ 8066 5
= 8426 1
= 8426 13
refl 8425
law 8429
subst 8428 5258 0 8043 8430
subst 8427 2 1 8027 8431
mulS 1 0
law 8433
subst 8424 8425 1 8432 8434
gen 8435
mp 54 8423 8436
intro 8437
* 0 203
= 8439 0
imp 49 8440
all 8441
= 241 0
ind 49
mp 8443 8444 5699
* 0 6
= 8446 1
+ 48 0
+ 8270 0
= 8449 1
add0 48
law 8451
subst 8450 48 0 813 8452
mulS 0 1
law 8454
subst 8447 8448 0 8453 8455
intro 8456
gen 8457
mp 8442 8445 8458
mp 50 8438 8459
intro 8460
= 123 25
imp 8462 6592
= 138 8
imp 8464 6597
all 8465
spec 40 17 813
spec 8466 5 8467
spec 8463 1 8468
= 617 1
spec 14 5 5211
subst 8470 13 8 8471 813
subst 3278 42 8 8472 2519
mp 36 8469 8473
intro 8474
gen 8475
gen 8476
gen 8477
mp 47 8461 8478
intro 8479
+ 17 203
= 8481 6915
imp 8482 37
imp 38 8483
all 8484
= 3399 1164
imp 8486 114
ind 38
subst 8007 1164 1 7011 813
subst 2859 3399 1 8489 3405
intro 8490
mp 8487 8488 8491
= 7291 9
inj 25 8
law 8494
+ 122 6
= 8496 1
subst 8497 6915 9 6935 813
= 1 8496
addS 17 1
law 8500
refl 8481
law 8502
subst 8499 8481 7291 8501 8503
subst 7294 8481 9 8498 8504
mp 8493 8495 8505
mp 36 813 8506
intro 8507
intro 8508
gen 8509
mp 8485 8492 8510
gen 8511
gen 8512
mp 41 8480 8513
intro 8514
+ 122 18
= 8516 1
+ 583 5
= 8518 1
+ 2972 1
+ 17 123
= 600 8521
spec 7414 17 7415
spec 8522 1 8523
= 8518 13
refl 19
law 8526
subst 8525 18 2972 2986 8527
subst 8519 8520 31 8524 8528
= 1 8518
+ 583 1
+ 122 25
= 8531 8532
spec 1741 5 1742
spec 8533 1 8534
subst 8530 19 20 8535 8527
subst 8517 19 31 8529 8536
gen 8537
gen 8538
gen 8539
mp 35 8515 8540
intro 8541
+ 17 13
+ 145 17
= 1 8544
spec 1741 1 1742
spec 7413 5 8546
refl 26
law 8548
subst 8545 26 8543 8547 8549
= 8516 123
refl 20
law 8552
subst 8551 8 13 3825 8553
subst 8517 8543 26 8550 8554
subst 8519 20 26 8555 8535
gen 8556
gen 8557
gen 8558
mp 30 8542 8559
intro 8560
+ 18 203
+ 17 6915
= 8562 8563
imp 21 8564
all 8565
+ 8 0
+ 5 1164
= 8567 8568
ind 21
+ 18 0
= 8571 1
= 18 25
= 1 3399
refl 1164
law 8575
subst 8574 1164 1 7011 8576
subst 8573 1 1164 8577 3407
add0 8
law 8579
subst 8572 8 8568 8578 8580
mp 8569 8570 8581
+ 583 6
= 8583 1
s 19
s 8518
= 8586 1
s 20
s 8516
= 8589 1
+ 17 9
+ 122 6930
= 8592 123
refl 8591
law 8594
subst 8593 9 6915 6938 8595
= 1 8592
addS 17 8
law 8598
subst 8597 8591 8588 8599 8595
subst 8590 8591 8563 8596 8600
= 8586 203
refl 8585
law 8603
subst 8602 19 20 813 8604
subst 8587 8588 8563 8601 8605
addS 18 1
law 8607
subst 8584 8585 8563 8606 8608
intro 8609
gen 8610
mp 8566 8582 8611
gen 8612
gen 8613
mp 24 8561 8614
intro 8615
+ 203 5
= 6915 8617
imp 14 8618
all 8619
= 1164 2
ind 14
= 1 3863
refl 2
law 8624
subst 8623 2 1 8027 8625
subst 8005 1 2 8626 7011
mp 8621 8622 8627
s 13
+ 6 17
= 1 8630
spec 11 1 813
spec 10 5 8632
refl 8617
law 8634
subst 8631 8617 8629 8633 8635
= 6930 203
refl 9
law 8638
subst 8637 8 13 813 8639
subst 6931 8629 8617 8636 8640
subst 7227 9 8617 8641 6935
intro 8642
gen 8643
mp 8620 8628 8644
gen 8645
mp 16 8616 8646
intro 8647
+ 6 203
s 6915
= 8649 8650
imp 10 8651
all 8652
+ 203 0
= 8654 7008
ind 10
+ 6 0
= 8657 1
subst 7168 1 1164 8577 7190
add0 203
law 8660
subst 8658 203 7008 8659 8661
mp 8655 8656 8662
+ 178 6
= 8664 1
s 7
s 7228
= 8667 1
s 9
s 6930
= 8670 203
refl 8669
law 8672
subst 8671 9 6915 6938 8673
= 8667 203
refl 8666
law 8676
subst 8675 7 9 813 8677
subst 8668 8669 8650 8674 8678
addS 6 1
law 8680
subst 8665 8666 8650 8679 8681
intro 8682
gen 8683
mp 8653 8663 8684
gen 8685
mp 12 8648 8686
intro 8687
+ 0 203
= 8689 203
imp 3 8690
all 8691
= 6531 0
ind 3
mp 8693 8694 6533
+ 0 6
= 8696 1
s 2
s 3863
= 8699 203
refl 8698
law 8701
subst 8700 2 1 813 8702
addS 0 1
law 8704
subst 8697 8698 203 8703 8705
intro 8706
gen 8707
mp 8692 8695 8708
mp 4 8688 8709"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0))))))))))))))))))))))) :=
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
