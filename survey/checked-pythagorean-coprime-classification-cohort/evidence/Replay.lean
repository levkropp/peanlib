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
* 4 9
= 227 6
imp 228 36
all 229
imp 230 36
* 5 9
= 232 7
imp 233 36
all 234
imp 235 36
imp 231 236
all 237
all 238
imp 236 231
all 240
all 241
= 55 4
imp 243 36
all 244
imp 245 36
imp 60 246
imp 172 247
all 248
imp 249 36
imp 64 250
imp 251 36
imp 252 36
imp 60 253
imp 254 36
imp 255 246
imp 21 256
all 257
all 258
all 259
all 260
imp 246 66
imp 64 262
all 263
imp 69 264
imp 11 265
all 266
all 267
all 268
* 168 18
* 56 4
+ 270 271
* 272 6
* 56 18
* 168 4
+ 274 275
* 276 9
+ 273 277
* 18 6
+ 279 227
* 56 280
* 4 6
* 18 9
+ 282 283
* 168 284
+ 281 285
+ 278 286
* 276 6
* 272 9
+ 288 289
* 168 280
* 56 284
+ 291 292
+ 290 293
= 287 294
all 295
all 296
all 297
all 298
all 299
all 300
* 65 6
* 0 9
+ 302 303
+ 304 9
* 0 6
* 65 9
+ 306 307
+ 308 6
= 305 309
all 310
all 311
= 55 0
imp 313 36
all 314
imp 315 36
= 55 6
imp 317 36
all 318
imp 319 36
imp 246 246
imp 316 321
all 322
imp 323 36
imp 320 324
imp 325 36
imp 326 36
imp 316 327
imp 328 36
all 329
= 282 10
= 56 7
= 18 10
imp 333 36
imp 332 334
imp 335 36
imp 336 36
all 337
imp 338 36
imp 339 36
all 340
imp 341 36
imp 331 342
imp 69 343
all 344
all 345
all 346
= 9 6
imp 85 348
= 198 4
imp 350 36
all 351
imp 352 36
imp 353 36
imp 81 354
imp 355 36
imp 92 356
imp 357 36
imp 349 358
imp 359 36
* 77 6
+ 19 361
+ 4 93
= 362 363
imp 364 36
all 365
imp 366 36
imp 367 36
all 368
imp 369 36
imp 360 370
all 371
all 372
= 0 18
imp 85 374
= 94 56
imp 376 36
all 377
imp 378 36
imp 379 36
imp 92 380
imp 381 36
imp 92 382
imp 383 36
imp 375 384
imp 385 36
= 65 4
imp 85 387
= 128 18
imp 389 36
all 390
imp 391 36
imp 392 36
imp 127 393
imp 394 36
imp 92 395
imp 396 36
imp 388 397
imp 398 36
imp 360 66
imp 399 400
imp 386 401
imp 21 402
all 403
all 404
all 405
all 406
= 0 4
imp 85 408
= 94 18
imp 410 36
all 411
imp 412 36
imp 413 36
imp 92 414
imp 415 36
imp 92 416
imp 417 36
imp 409 418
imp 419 36
= 65 6
imp 85 421
= 128 4
imp 423 36
all 424
imp 425 36
imp 426 36
imp 127 427
imp 428 36
imp 92 429
imp 430 36
imp 422 431
imp 432 36
* 77 55
= 56 434
+ 18 10
= 436 7
= 4 47
imp 264 36
imp 438 439
imp 440 36
imp 441 36
imp 437 442
imp 443 36
imp 444 36
imp 435 445
imp 446 36
imp 447 36
all 448
imp 449 36
imp 450 36
all 451
imp 452 36
imp 433 453
imp 420 454
imp 69 455
imp 11 456
all 457
all 458
all 459
+ 4 19
= 461 160
imp 399 219
imp 462 463
all 464
all 465
all 466
all 467
all 468
= 283 168
imp 470 36
all 471
imp 472 36
= 283 56
imp 474 36
all 475
imp 476 36
imp 172 60
imp 167 478
all 479
imp 480 36
imp 477 481
imp 482 36
imp 483 36
imp 473 484
imp 485 36
= 4 0
imp 487 36
= 282 56
= 227 18
imp 490 264
imp 489 491
imp 488 492
imp 486 493
all 494
all 495
all 496
all 497
all 498
+ 6 9
= 500 4
* 107 282
+ 10 502
+ 4 6
* 504 504
= 503 505
imp 501 506
all 507
all 508
all 509
* 434 434
* 7 10
* 107 512
= 511 513
all 514
all 515
+ 284 280
+ 280 284
= 517 518
all 519
all 520
all 521
all 522
= 7 10
= 6 9
imp 524 525
all 526
all 527
+ 19 4
= 529 160
imp 525 36
= 93 18
imp 532 36
all 533
imp 534 36
imp 535 36
imp 531 536
imp 209 537
imp 195 538
imp 530 539
all 540
all 541
all 542
all 543
all 544
= 6 18
imp 85 546
= 184 56
imp 548 36
all 549
imp 550 36
imp 551 36
imp 183 552
imp 553 36
imp 92 554
imp 555 36
imp 547 556
imp 557 36
= 9 4
imp 85 559
= 198 18
imp 561 36
all 562
imp 563 36
imp 564 36
imp 81 565
imp 566 36
imp 92 567
imp 568 36
imp 560 569
imp 570 36
= 500 65
= 93 161
imp 573 36
all 574
imp 575 36
imp 576 36
imp 572 577
imp 571 578
imp 558 579
all 580
all 581
all 582
all 583
* 77 163
* 585 168
= 55 586
imp 587 36
all 588
imp 589 36
imp 590 66
imp 60 591
all 592
imp 531 593
imp 209 594
imp 195 595
imp 530 596
imp 175 597
all 598
all 599
all 600
all 601
all 602
* 163 163
* 168 168
+ 604 605
= 55 606
imp 607 36
all 608
imp 609 36
imp 610 66
imp 60 611
all 612
imp 572 613
imp 209 614
imp 195 615
imp 530 616
imp 175 617
all 618
all 619
all 620
all 621
all 622
imp 623 36
imp 603 624
imp 625 36
imp 626 36
imp 584 627
imp 628 36
imp 629 36
imp 545 630
imp 631 36
imp 632 36
imp 528 633
imp 634 36
imp 635 36
imp 523 636
imp 637 36
imp 638 36
imp 516 639
imp 640 36
imp 641 36
imp 510 642
imp 643 36
imp 644 36
imp 499 645
imp 646 36
imp 647 36
imp 469 648
imp 649 36
imp 650 36
imp 460 651
imp 652 36
imp 653 36
imp 407 654
imp 655 36
imp 656 36
imp 373 657
imp 658 36
imp 659 36
imp 347 660
imp 661 36
imp 662 36
imp 330 663
imp 664 36
imp 665 36
imp 312 666
imp 667 36
imp 668 36
imp 301 669
imp 670 36
imp 671 36
imp 269 672
imp 673 36
imp 674 36
imp 261 675
imp 676 36
imp 677 36
imp 242 678
imp 679 36
imp 680 36
imp 239 681
imp 682 36
imp 683 36
imp 226 684
imp 685 36
imp 686 36
imp 159 687
imp 688 36
imp 689 36
imp 149 690
imp 691 36
imp 692 36
imp 120 693
imp 694 36
imp 695 36
imp 84 696
imp 697 36
imp 698 36
imp 74 699
imp 700 36
imp 701 36
imp 54 702
imp 703 36
imp 704 36
imp 46 705
imp 706 36
imp 707 36
imp 43 708
imp 709 36
imp 710 36
imp 34 711
imp 712 36
imp 713 36
imp 17 714
imp 715 36
imp 716 36
imp 3 717
imp 718 36"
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
* 0 0
+ 246 246
= 247 246
* 17 17
* 5 5
+ 249 250
* 1 1
= 251 252
+ 250 249
= 254 252
imp 253 255
all 256
all 257
all 258
* 127 127
+ 260 249
= 261 250
* 1 127
* 263 263
* 1 17
* 265 265
+ 264 266
* 64 64
= 267 268
imp 262 269
all 270
all 271
all 272
all 273
+ 51 1
= 275 17
imp 276 89
all 277
imp 278 89
= 275 5
imp 280 89
all 281
imp 282 89
= 275 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
= 252 0
imp 292 89
imp 207 293
all 294
imp 269 262
imp 207 296
all 297
all 298
all 299
all 300
imp 292 206
all 302
+ 250 252
= 304 246
= 5 0
imp 306 207
imp 307 89
imp 305 308
all 309
all 310
= 275 6
imp 312 89
all 313
imp 314 89
all 315
= 1 51
imp 102 317
imp 102 318
all 319
imp 320 89
= 59 142
imp 322 89
all 323
imp 324 89
= 59 127
imp 326 89
all 327
imp 328 89
imp 329 317
imp 325 330
all 331
imp 332 207
imp 253 333
all 334
all 335
all 336
s 51
= 7 338
imp 339 89
all 340
imp 341 89
imp 207 317
imp 342 343
all 344
= 338 0
= 0 1
imp 346 347
= 275 338
imp 349 89
all 350
imp 351 89
* 338 1
+ 353 0
= 354 5
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
imp 352 361
imp 362 89
imp 348 363
imp 364 89
s 338
s 366
* 367 5
+ 249 368
* 367 1
+ 0 370
= 369 371
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
imp 365 378
all 379
= 51 1
imp 346 381
+ 338 1
= 383 338
imp 384 89
all 385
imp 386 89
+ 353 51
= 388 5
imp 389 89
all 390
imp 391 89
imp 392 89
imp 387 393
imp 394 89
imp 352 395
imp 396 89
imp 382 397
imp 398 89
+ 51 370
= 369 400
imp 401 89
all 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 399 407
all 408
imp 283 212
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 127
imp 431 89
all 432
imp 433 89
+ 69 1
= 435 127
imp 436 89
imp 434 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
imp 283 445
all 446
all 447
= 17 0
= 1 127
imp 449 450
= 275 127
imp 452 89
all 453
imp 454 89
* 127 1
+ 456 5
= 457 142
imp 458 89
all 459
imp 460 89
imp 461 89
imp 434 462
imp 463 89
imp 455 464
imp 465 89
imp 451 466
imp 467 89
imp 439 468
all 469
all 470
all 471
all 472
= 25 69
imp 474 89
all 475
imp 476 89
imp 283 477
all 478
all 479
= 70 5
imp 481 89
all 482
imp 483 89
imp 207 123
imp 484 485
all 486
all 487
imp 231 89
all 489
imp 490 89
imp 491 206
all 492
= 456 17
imp 494 89
all 495
imp 496 89
= 456 18
imp 498 89
all 499
imp 500 89
= 456 5
imp 502 89
all 503
imp 504 89
imp 501 505
imp 497 506
all 507
all 508
all 509
imp 501 497
imp 505 511
all 512
all 513
all 514
+ 17 163
+ 0 456
= 516 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 524 484
all 525
all 526
+ 17 142
v n5
* 529 5
+ 528 530
+ 17 127
* 529 1
+ 532 533
= 531 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
+ 142 530
+ 127 533
= 542 543
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 541 550
all 551
all 552
all 553
all 554
* 142 5
+ 127 556
* 142 1
+ 17 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
+ 17 556
+ 127 558
= 567 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 566 575
all 576
all 577
all 578
imp 550 541
all 580
all 581
all 582
all 583
imp 484 524
all 585
all 586
+ 127 17
+ 588 558
= 557 589
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 505
imp 505 596
imp 598 89
imp 597 599
imp 600 89
all 601
all 602
all 603
+ 532 1
= 605 5
imp 606 89
all 607
imp 608 89
imp 201 609
imp 566 610
all 611
all 612
all 613
= 7 17
imp 615 89
all 616
imp 617 89
imp 215 618
all 619
all 620
+ 5 127
= 184 622
imp 623 89
all 624
imp 625 89
imp 626 123
imp 566 627
all 628
all 629
all 630
= 184 127
imp 632 89
all 633
imp 634 89
imp 434 119
imp 635 636
imp 566 637
all 638
all 639
all 640
+ 127 530
+ 17 533
= 642 643
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
= 542 643
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 650 657
imp 550 658
all 659
all 660
all 661
all 662
+ 338 370
= 369 664
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
+ 148 530
+ 588 533
= 674 675
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 550 682
all 683
all 684
all 685
all 686
v n6
* 688 5
+ 529 689
* 688 1
+ 142 691
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
+ 127 689
+ 17 691
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
+ 529 127
+ 709 689
+ 148 691
= 710 711
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 708 718
imp 699 719
all 720
all 721
all 722
all 723
all 724
* 142 142
+ 726 260
= 727 249
= 59 688
imp 729 89
all 730
imp 731 89
= 59 529
imp 733 89
all 734
imp 735 89
imp 736 317
imp 732 737
all 738
= 5 142
imp 346 740
= 184 338
imp 742 89
all 743
imp 744 89
+ 353 17
= 746 529
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
imp 352 753
imp 754 89
imp 741 755
imp 756 89
imp 346 450
+ 353 5
= 759 142
imp 760 89
all 761
imp 762 89
imp 763 89
imp 342 764
imp 765 89
imp 352 766
imp 767 89
imp 758 768
imp 769 89
imp 317 89
imp 306 771
imp 772 89
imp 773 89
= 5 51
imp 775 207
imp 776 89
imp 774 777
imp 770 778
imp 757 779
imp 739 780
imp 728 781
all 782
all 783
all 784
all 785
all 786
* 249 1
= 788 250
imp 789 89
all 790
imp 791 89
imp 484 792
all 793
all 794
imp 188 123
all 796
all 797
= 383 5
imp 799 89
all 800
imp 801 89
= 59 17
imp 803 89
all 804
imp 805 89
= 1 5
imp 771 807
imp 806 808
all 809
imp 810 89
imp 802 811
imp 812 89
imp 813 89
imp 807 89
imp 815 89
imp 771 816
imp 817 89
imp 818 89
imp 806 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 814 824
imp 802 825
all 826
= 48 5
imp 828 89
all 829
imp 830 89
imp 831 206
all 832
imp 306 89
imp 207 834
imp 484 835
all 836
all 837
imp 618 89
imp 802 839
imp 840 89
imp 841 89
imp 806 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 814 847
imp 802 848
all 849
imp 484 505
imp 497 851
all 852
all 853
all 854
+ 246 1
= 856 0
imp 857 89
all 858
imp 859 89
* 51 51
= 275 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 860 866
imp 867 89
imp 201 89
imp 869 219
all 870
all 871
s 250
+ 873 1
* 6 6
= 874 875
imp 876 89
all 877
imp 878 89
all 879
+ 250 1
= 881 250
imp 882 89
all 883
imp 884 89
imp 879 89
imp 885 886
imp 887 89
all 888
= 881 17
imp 890 89
all 891
imp 892 89
= 184 875
imp 894 89
all 895
imp 896 89
imp 897 89
imp 893 898
imp 899 89
= 881 412
imp 901 89
all 902
imp 903 89
s 412
+ 905 1
= 906 875
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 900 916
all 917
all 918
imp 900 89
all 920
imp 921 89
all 922
imp 775 89
imp 202 814
imp 924 925
imp 484 926
all 927
all 928
= 383 17
imp 930 89
all 931
imp 932 89
imp 201 814
imp 933 934
imp 484 935
all 936
all 937
s 142
+ 939 1
= 940 127
imp 941 89
all 942
imp 943 89
s 161
+ 945 1
= 946 163
imp 947 89
all 948
imp 949 89
imp 123 950
imp 279 951
imp 944 952
all 953
all 954
all 955
all 956
= 7 250
imp 958 89
all 959
imp 960 89
imp 802 961
all 962
imp 900 618
imp 933 964
all 965
all 966
all 964
imp 802 968
all 969
+ 249 1
= 971 127
imp 972 89
all 973
imp 974 89
= 881 127
imp 976 89
all 977
imp 978 89
+ 412 1
= 980 875
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 987 123
imp 975 988
all 989
all 990
all 991
all 988
imp 806 89
imp 993 994
imp 802 995
all 996
imp 997 89
imp 802 998
imp 999 89
imp 813 1000
imp 1000 813
imp 1002 89
imp 1001 1003
imp 1004 89
all 1005
imp 329 89
imp 219 1007
imp 802 1008
all 1009
= 1 17
imp 771 1011
imp 329 1012
all 1013
imp 1014 89
imp 933 1015
imp 1016 89
imp 1010 1017
imp 897 1018
imp 933 1019
all 1020
all 1021
= 59 338
imp 1023 89
all 1024
imp 1025 89
= 1 338
imp 771 1027
imp 1026 1028
all 1029
imp 1030 89
imp 387 1031
imp 1032 89
imp 813 994
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 771 1038
all 1039
= 456 69
imp 1041 89
all 1042
imp 1043 89
imp 497 1044
all 1045
all 1046
all 1047
imp 806 806
imp 102 1049
all 1050
imp 1051 89
imp 92 1052
imp 1053 89
imp 1054 89
imp 102 1055
imp 1056 89
all 1057
imp 306 1011
+ 70 5
= 1060 127
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 618 1065
imp 1066 89
imp 279 1067
imp 1068 89
imp 1059 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
all 1074
all 1075
imp 329 806
imp 325 1077
all 1078
imp 1079 89
imp 806 1080
imp 1081 89
imp 1082 89
imp 329 1083
imp 1084 89
imp 325 806
imp 329 1086
all 1087
imp 1088 89
imp 329 1089
imp 1090 89
imp 1091 89
imp 806 1092
imp 1093 89
imp 1085 1094
all 1095
all 1096
all 1097
= 558 127
imp 1099 89
all 1100
imp 1101 89
imp 566 650
imp 1102 1103
all 1104
all 1105
all 1106
all 1107
imp 736 806
imp 325 1109
all 1110
imp 1111 89
imp 325 1112
imp 1113 89
imp 1114 89
imp 329 1115
imp 1116 89
imp 329 1109
all 1118
imp 1119 89
imp 325 1120
imp 1121 89
imp 1122 89
imp 806 1123
imp 1124 89
imp 1117 1125
imp 550 1126
all 1127
all 1128
all 1129
all 1130
imp 449 306
= 7 142
imp 1133 89
all 1134
imp 1135 89
* 127 17
+ 1137 1
= 1138 142
imp 1139 89
imp 1136 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 455 1145
imp 1146 89
imp 1132 1147
imp 1148 89
imp 439 1149
all 1150
all 1151
all 1152
all 1153
imp 306 206
imp 279 442
imp 1156 89
imp 1155 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
all 1162
all 1163
s 529
= 940 1165
imp 1166 89
all 1167
imp 1168 89
* 939 5
+ 1170 127
= 1171 529
* 939 1
+ 1173 17
= 1174 529
imp 1175 219
imp 1172 1176
imp 1169 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
= 980 529
imp 1185 89
all 1186
imp 1187 89
* 142 127
+ 1189 17
= 1190 529
imp 1191 89
imp 1188 1192
imp 1193 89
= 7 529
imp 1195 89
all 1196
imp 1197 89
+ 556 1
= 1199 529
imp 1200 89
imp 1198 1201
imp 1202 89
= 127 5
= 17 1
imp 1205 89
imp 1204 1206
imp 1207 89
imp 1203 1208
imp 1194 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
imp 468 439
imp 1149 1217
imp 455 1218
all 1219
all 1220
all 1221
all 1222
imp 468 436
imp 1149 1224
all 1225
all 1226
all 1227
all 1228
+ 142 456
= 516 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1071 1237
all 1238
all 1239
all 1240
= 127 0
= 5 17
imp 1242 1243
= 275 142
imp 1245 89
all 1246
imp 1247 89
= 184 142
imp 1249 89
all 1250
imp 1251 89
+ 558 17
= 1253 127
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1252 1258
imp 1259 89
imp 1248 1260
imp 1261 89
imp 1244 1262
imp 1263 89
imp 736 1086
all 1265
imp 1266 89
imp 329 1267
imp 1268 89
imp 1269 89
imp 325 1270
imp 1271 89
imp 1125 1272
imp 1264 1273
all 1274
all 1275
all 1276
all 1277
= 25 127
imp 1279 89
all 1280
imp 1281 89
imp 1085 89
all 1283
imp 1284 89
imp 1282 1285
all 1286
all 1287
all 1288
all 1285
all 1290
* 1137 1
= 1292 163
imp 1293 89
all 1294
imp 1295 89
imp 484 1296
all 1297
all 1298
all 1299
imp 449 89
imp 1296 484
imp 1301 1302
all 1303
all 1304
all 1305
= 456 529
imp 1307 89
all 1308
imp 1309 89
= 456 142
imp 1311 89
all 1312
imp 1313 89
imp 736 325
imp 732 1315
all 1316
imp 1317 89
imp 1314 1318
imp 1319 89
imp 1320 89
imp 1310 1321
imp 1322 89
* 17 529
= 59 1324
imp 1325 89
all 1326
imp 1327 89
* 17 142
= 59 1329
imp 1330 89
all 1331
imp 1332 89
* 17 127
= 59 1334
imp 1335 89
all 1336
imp 1337 89
imp 1333 1338
imp 1328 1339
imp 1323 1340
all 1341
all 1342
all 1343
all 1344
all 1345
imp 119 484
all 1347
all 1348
imp 806 317
imp 329 1350
all 1351
= 55 17
imp 1353 89
all 1354
imp 1355 89
= 59 51
imp 1357 89
all 1358
imp 1359 89
imp 806 1360
imp 329 1361
all 1362
imp 1363 89
imp 97 1364
imp 1365 89
imp 1366 89
imp 1356 1367
imp 1368 89
imp 1352 1369
all 1370
all 1371
imp 806 330
all 1373
= 59 1137
imp 1375 89
all 1376
imp 1377 89
imp 1378 329
imp 329 1378
imp 1380 89
imp 1379 1381
imp 1382 89
imp 1374 1383
all 1384
all 1385
all 1386
imp 325 317
imp 806 1388
all 1389
imp 1378 806
imp 806 1378
imp 1392 89
imp 1391 1393
imp 1394 89
imp 1390 1395
all 1396
all 1397
all 1398
imp 792 484
all 1400
all 1401
imp 505 501
imp 497 1403
all 1404
all 1405
all 1406
imp 1272 806
imp 262 1408
all 1409
all 1410
all 1411
all 1412
imp 332 1352
imp 253 1414
all 1415
all 1416
all 1417
* 529 127
+ 1419 161
* 1420 5
* 529 17
+ 1189 1422
* 1423 1
+ 1421 1424
+ 163 70
* 142 1426
+ 69 456
* 529 1428
+ 1427 1429
+ 1425 1430
* 1423 5
* 1420 1
+ 1432 1433
* 529 1426
* 142 1428
+ 1435 1436
+ 1434 1437
= 1431 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
* 51 5
+ 1446 48
+ 1447 1
* 0 5
+ 1449 55
+ 1450 5
= 1448 1451
all 1452
all 1453
imp 325 1350
all 1455
imp 1352 1456
imp 497 1457
all 1458
all 1459
all 1460
= 69 252
= 142 250
= 127 252
imp 1464 89
imp 1463 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1462 1473
imp 332 1474
all 1475
all 1476
all 1477
+ 161 530
+ 1137 533
= 1479 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 550 1487
all 1488
all 1489
all 1490
all 1491
+ 1329 530
+ 1334 533
= 1493 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 550 1501
all 1502
all 1503
all 1504
all 1505
+ 1419 689
+ 161 691
= 1507 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 708 1515
imp 699 1516
all 1517
all 1518
all 1519
all 1520
all 1521
imp 346 807
= 759 17
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 342 1528
imp 1529 89
imp 352 1530
imp 1531 89
imp 1523 1532
imp 1533 89
* 338 5
+ 260 1535
+ 17 353
= 1536 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1534 1544
all 1545
all 1546
= 0 127
imp 346 1548
= 354 142
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 352 1554
imp 1555 89
imp 352 1556
imp 1557 89
imp 1549 1558
imp 1559 89
= 51 17
imp 346 1561
= 388 127
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 387 1567
imp 1568 89
imp 352 1569
imp 1570 89
imp 1562 1571
imp 1572 89
imp 1534 317
imp 1573 1574
imp 1560 1575
imp 262 1576
all 1577
all 1578
all 1579
all 1580
s 148
+ 1582 1
= 1583 150
imp 1584 89
all 1585
imp 1586 89
imp 123 1587
imp 944 1588
all 1589
all 1590
all 1591
all 1592
* 183 183
= 980 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 975 1599
imp 1600 89
imp 987 119
imp 1601 1602
all 1603
all 1604
all 1605
= 0 17
imp 346 1607
= 354 127
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 352 1613
imp 1614 89
imp 352 1615
imp 1616 89
imp 1608 1617
imp 1618 89
= 51 5
imp 346 1620
= 388 17
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 387 1626
imp 1627 89
imp 352 1628
imp 1629 89
imp 1621 1630
imp 1631 89
* 338 59
= 142 1633
+ 127 252
= 1635 250
= 17 304
imp 1352 89
imp 1637 1638
imp 1639 89
imp 1640 89
imp 1636 1641
imp 1642 89
imp 1643 89
imp 1634 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1632 1652
imp 1619 1653
imp 332 1654
imp 253 1655
all 1656
all 1657
all 1658
imp 682 550
all 1660
all 1661
all 1662
all 1663
+ 17 260
= 1665 726
imp 1573 780
imp 1666 1667
all 1668
all 1669
all 1670
all 1671
all 1672
imp 806 119
imp 484 1674
all 1675
all 1676
imp 1360 317
all 1678
= 69 142
= 70 127
imp 1681 1352
imp 1680 1682
imp 1301 1683
imp 1323 1684
all 1685
all 1686
all 1687
all 1688
all 1689
* 367 69
+ 252 1691
* 18 18
= 1692 1693
imp 216 1694
all 1695
all 1696
all 1697
* 1633 1633
* 250 252
* 367 1700
= 1699 1701
all 1702
all 1703
+ 1428 1426
+ 1426 1428
= 1705 1706
all 1707
all 1708
all 1709
all 1710
= 250 252
imp 1712 119
all 1713
all 1714
+ 260 17
= 1716 726
= 353 127
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 202 1722
imp 770 1723
imp 757 1724
imp 1717 1725
all 1726
all 1727
all 1728
all 1729
all 1730
= 5 127
imp 346 1732
= 746 142
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 745 1738
imp 1739 89
imp 352 1740
imp 1741 89
imp 1733 1742
imp 1743 89
imp 346 1011
= 759 127
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 342 1750
imp 1751 89
imp 352 1752
imp 1753 89
imp 1745 1754
imp 1755 89
= 8 51
= 353 727
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1757 1762
imp 1756 1763
imp 1744 1764
all 1765
all 1766
all 1767
all 1768
imp 329 994
imp 813 1770
all 1771
imp 1772 1352
all 1773
all 1774
* 338 688
* 1776 529
= 59 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 317
imp 325 1782
all 1783
imp 202 1784
imp 770 1785
imp 757 1786
imp 1717 1787
imp 739 1788
all 1789
all 1790
all 1791
all 1792
all 1793
* 688 688
* 529 529
+ 1795 1796
= 59 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 317
imp 325 1802
all 1803
imp 1757 1804
imp 770 1805
imp 757 1806
imp 1717 1807
imp 739 1808
all 1809
all 1810
all 1811
all 1812
all 1813
imp 1814 89
imp 1794 1815
imp 1816 89
imp 1817 89
imp 1769 1818
imp 1819 89
imp 1820 89
imp 1731 1821
imp 1822 89
imp 1823 89
imp 1715 1824
imp 1825 89
imp 1826 89
imp 1711 1827
imp 1828 89
imp 1829 89
imp 1704 1830
imp 1831 89
imp 1832 89
imp 1698 1833
imp 1834 89
imp 1835 89
imp 1690 1836
imp 1837 89
imp 1838 89
imp 1673 1839
imp 1840 89
imp 1841 89
imp 1659 1842
imp 1843 89
imp 1844 89
imp 1581 1845
imp 1846 89
imp 1847 89
imp 1547 1848
imp 1849 89
imp 1850 89
imp 1478 1851
imp 1852 89
imp 1853 89
imp 1058 1854
imp 1855 89
imp 1856 89
imp 1454 1857
imp 1858 89
imp 1859 89
imp 1445 1860
imp 1861 89
imp 1862 89
imp 1418 1863
imp 1864 89
imp 1865 89
imp 1413 1866
imp 1867 89
imp 1868 89
imp 1402 1869
imp 1870 89
imp 1871 89
imp 795 1872
imp 1873 89
imp 1874 89
imp 787 1875
imp 1876 89
imp 1877 89
imp 673 1878
imp 1879 89
imp 1880 89
imp 409 1881
imp 1882 89
imp 1883 89
imp 380 1884
imp 1885 89
imp 1886 89
imp 345 1887
imp 1888 89
imp 1889 89
imp 337 1890
imp 1891 89
imp 1892 89
imp 311 1893
imp 1894 89
imp 1895 89
imp 303 1896
imp 1897 89
imp 1898 89
imp 301 1899
imp 1900 89
imp 1901 89
imp 274 1902
imp 1903 89
imp 1904 89
imp 259 1905
imp 1906 89
hyp
mp 248 1908 1908
mp 259 1908 1908
mp 274 1908 1908
mp 301 1908 1908
mp 303 1908 1908
mp 311 1908 1908
mp 337 1908 1908
mp 345 1908 1908
mp 380 1908 1908
mp 409 1908 1908
mp 673 1908 1908
mp 787 1908 1908
mp 795 1908 1908
mp 1402 1908 1908
mp 1413 1908 1908
mp 1418 1908 1908
mp 1445 1908 1908
mp 1454 1908 1908
mp 1058 1908 1908
mp 1478 1908 1908
mp 1547 1908 1908
mp 1581 1908 1908
mp 1659 1908 1908
mp 1673 1908 1908
mp 1690 1908 1908
mp 1698 1908 1908
mp 1704 1908 1908
mp 1711 1908 1908
mp 1715 1908 1908
mp 1731 1908 1908
mp 1769 1908 1908
mp 1794 1908 1908
mp 1814 1940 1908
intro 1941
mp 1817 1939 1942
intro 1943
mp 1820 1938 1944
intro 1945
mp 1823 1937 1946
intro 1947
mp 1826 1936 1948
intro 1949
mp 1829 1935 1950
intro 1951
mp 1832 1934 1952
intro 1953
mp 1835 1933 1954
intro 1955
mp 1838 1932 1956
intro 1957
mp 1841 1931 1958
intro 1959
mp 1844 1930 1960
intro 1961
mp 1847 1929 1962
intro 1963
mp 1850 1928 1964
intro 1965
mp 1853 1927 1966
intro 1967
mp 1856 1926 1968
intro 1969
mp 1859 1925 1970
intro 1971
mp 1862 1924 1972
intro 1973
mp 1865 1923 1974
intro 1975
mp 1868 1922 1976
intro 1977
mp 1871 1921 1978
intro 1979
mp 1874 1920 1980
intro 1981
mp 1877 1919 1982
intro 1983
mp 1880 1918 1984
intro 1985
mp 1883 1917 1986
intro 1987
mp 1886 1916 1988
intro 1989
mp 1889 1915 1990
intro 1991
mp 1892 1914 1992
intro 1993
mp 1895 1913 1994
intro 1995
mp 1898 1912 1996
intro 1997
mp 1901 1911 1998
intro 1999
mp 1904 1910 2000
intro 2001
mp 1907 1909 2002
intro 2003
intro 2004
imp 1801 89
imp 325 2006
imp 813 2007
all 2008
imp 736 994
imp 813 2010
all 2011
imp 736 1350
all 2013
imp 2012 2014
spec 1774 17 1908
spec 2015 727 2016
imp 1026 89
imp 381 89
imp 802 2019
spec 204 51 1908
spec 2020 1 2021
mp 802 1908 1908
intro 2023
intro 2024
mp 812 1908 2025
intro 2026
dne 2027
mp 802 2022 2028
refl 1
law 2030
subst 807 1 51 1908 2031
mp 381 2029 2032
intro 2033
v n7
= 59 2035
imp 2036 89
all 2037
imp 2038 89
imp 732 317
imp 2039 2040
spec 2041 1 1908
mp 732 2042 1908
mp 736 2043 1908
mp 317 2034 2044
intro 2045
imp 736 89
= 59 1796
imp 2048 89
all 2049
imp 2050 89
imp 2051 736
imp 736 2051
imp 2053 89
imp 2052 2054
imp 806 2040
all 2056
imp 2039 317
imp 806 2058
all 2059
= 59 1795
imp 2061 89
all 2062
imp 2063 89
imp 2064 732
imp 732 2064
imp 2066 89
imp 2065 2067
imp 2068 89
imp 2060 2069
v n8
= 59 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 317
imp 806 2076
all 2077
* 2035 17
= 59 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 806
imp 806 2083
imp 2085 89
imp 2084 2086
imp 2087 89
imp 2078 2088
all 2089
spec 1398 142 1908
spec 2090 142 2091
spec 2070 1 2092
= 70 688
imp 2094 89
all 2095
imp 2096 89
mp 1014 1908 1908
intro 2098
intro 2099
mp 1016 1908 2100
intro 2101
dne 2102
spec 1013 1 2103
mp 806 2104 1908
mp 771 2105 1908
subst 2039 1 5 2106 1908
mp 2097 1908 2107
intro 2108
dne 2109
intro 2110
intro 2111
gen 2112
mp 2057 2093 2113
mp 2052 1908 1908
intro 2115
intro 2116
mp 2055 2114 2117
intro 2118
dne 2119
* 338 1796
= 59 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 2051
imp 2051 2125
imp 2127 89
imp 2126 2128
imp 1026 317
imp 806 2130
all 2131
* 338 1795
= 59 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 2064
imp 2064 2137
imp 2139 89
imp 2138 2140
imp 2141 89
imp 2132 2142
* 338 17
= 59 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 806
imp 806 2148
imp 2150 89
imp 2149 2151
imp 2152 89
imp 2132 2153
all 2154
spec 1398 338 1908
spec 2155 726 2156
spec 2143 1 2157
= 70 338
imp 2159 89
all 2160
imp 2161 89
subst 1026 1 5 2106 1908
mp 2162 1908 2163
intro 2164
dne 2165
intro 2166
intro 2167
gen 2168
mp 2132 2158 2169
mp 2126 1908 1908
intro 2171
intro 2172
mp 2129 2170 2173
intro 2174
dne 2175
+ 2121 142
= 59 2177
imp 2178 89
all 2179
imp 2180 89
+ 2133 5
= 70 2182
imp 2183 89
all 2184
imp 2185 89
= 70 2133
imp 2187 89
all 2188
imp 2189 89
imp 2186 2190
imp 484 2191
* 338 726
spec 514 1 1908
spec 513 2193 2194
spec 2192 127 2195
mp 325 2196 1908
+ 1796 726
+ 2193 127
= 1 2177
= 2177 1
+ 726 127
+ 2202 726
+ 1 1796
= 2204 1797
+ 1796 142
= 1 2206
refl 2202
law 2208
subst 2207 2202 1796 1908 2209
refl 2198
law 2211
subst 2205 1796 2202 2210 2212
+ 726 726
+ 127 2214
+ 2206 1796
= 1 2216
= 2216 1
+ 127 726
+ 2219 726
+ 142 1796
+ 2221 1
+ 1796 1
+ 142 2223
= 2222 2224
+ 529 5
+ 2226 1
+ 529 8
= 2227 2228
all 2229
spec 23 127 1908
spec 2230 726 2231
spec 2225 726 2232
= 2216 2204
= 2223 2204
spec 15 726 1908
spec 2235 127 2236
refl 2203
law 2238
subst 2234 2202 2219 2237 2239
subst 2218 2220 2215 2233 2240
subst 2217 2203 2215 2241 2239
+ 2214 127
+ 1796 1796
+ 2244 142
= 2245 1
+ 726 2219
+ 1796 143
= 2248 2224
+ 1795 8
+ 1795 1
+ 5 2251
= 2250 2252
all 2253
spec 34 726 1908
spec 2254 127 2255
spec 2249 726 2256
+ 726 2202
+ 1796 2206
= 2259 2223
refl 2258
law 2261
subst 2260 2202 2219 2237 2262
+ 2244 1
+ 1796 2223
= 2264 2265
+ 1795 5
+ 2267 1
= 2268 2250
all 2269
spec 23 726 1908
spec 2270 726 2271
spec 2266 127 2272
subst 2246 2258 2247 2263 2273
subst 2246 2247 2215 2257 2274
+ 1 142
= 2177 2276
= 2121 1
+ 51 51
* 2279 726
* 2279 1796
= 2281 1
* 51 726
+ 2283 2283
* 51 1796
+ 2285 2285
= 2286 1
+ 726 2283
+ 1796 2285
= 2289 2223
spec 56 726 1908
refl 2288
law 2292
subst 2290 2283 726 2291 2293
+ 1 2285
= 2286 2295
refl 2284
law 2297
subst 2296 2283 726 2291 2298
subst 2287 2288 2214 2294 2299
* 2279 1
+ 55 55
= 2301 2302
+ 51 5
* 2304 1
+ 55 59
= 2305 2306
all 2307
spec 80 51 1908
spec 2308 51 2309
spec 2303 726 2310
subst 2282 2284 2214 2300 2311
* 1 1796
= 2121 2313
= 1 2279
= 2279 1
+ 51 0
s 2317
= 2318 208
add0 51
law 2320
refl 2318
law 2322
subst 2319 2317 51 2321 2323
addS 51 0
law 2325
subst 2316 2318 338 2324 2326
refl 2279
law 2328
subst 2315 2279 338 2327 2329
refl 2193
law 2331
subst 2314 338 2279 2330 2332
subst 2278 2280 2214 2312 2333
refl 2199
law 2335
subst 2277 2193 2214 2334 2336
subst 2201 2243 2215 2275 2337
subst 2201 2215 2203 2242 2338
subst 2201 2203 2198 2213 2339
subst 2200 2199 2198 2340 2336
subst 484 2198 2199 2341 1908
mp 2181 2197 2342
mp 2125 2176 2343
mp 2051 2120 2344
mp 736 1908 2345
intro 2346
mp 736 1908 1908
intro 2348
mp 2047 2347 2349
intro 2350
dne 2351
mp 736 2046 2352
intro 2353
imp 732 89
* 2035 2035
= 59 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 2039
imp 2039 2360
imp 2362 89
imp 2361 2363
imp 2364 89
imp 2078 2365
v n9
= 59 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 317
imp 806 2372
all 2373
* 2071 17
= 59 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 806
imp 806 2379
imp 2381 89
imp 2380 2382
imp 2383 89
imp 2374 2384
all 2385
spec 1398 529 1908
spec 2386 529 2387
spec 2366 1 2388
= 70 2035
imp 2390 89
all 2391
imp 2392 89
subst 2075 1 5 2106 1908
mp 2393 1908 2394
intro 2395
dne 2396
intro 2397
intro 2398
gen 2399
mp 2060 2389 2400
mp 2065 1908 1908
intro 2402
intro 2403
mp 2068 2401 2404
intro 2405
dne 2406
* 338 2356
= 59 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 2360
imp 2360 2412
imp 2414 89
imp 2413 2415
imp 2416 89
imp 2132 2417
spec 2155 1796 2156
spec 2418 1 2419
mp 2132 2420 2169
mp 2138 1908 1908
intro 2422
intro 2423
mp 2141 2421 2424
intro 2425
dne 2426
+ 2198 127
+ 1797 142
= 2429 1
+ 1796 2202
+ 1795 2206
= 2432 1
= 1 2133
= 2133 1
* 2279 1795
= 2436 1
* 51 1795
+ 2438 2438
= 2439 1
+ 1795 2438
= 2441 2251
spec 56 1796 1908
refl 2289
law 2444
subst 2442 2285 1796 2443 2445
+ 1 2438
= 2439 2447
refl 2286
law 2449
subst 2448 2285 1796 2443 2450
subst 2440 2289 2244 2446 2451
spec 2303 1796 2310
subst 2437 2286 2244 2452 2453
* 1 1795
= 2133 2455
refl 2121
law 2457
subst 2456 338 2279 2330 2458
subst 2435 2281 2244 2454 2459
subst 2434 2121 2244 2460 2458
+ 1795 1795
= 2251 2462
refl 2244
law 2464
subst 2463 1796 2202 2210 2465
subst 2433 2244 2121 2461 2466
+ 726 1796
+ 127 2468
= 1 2432
+ 1796 2219
+ 1795 2221
= 2472 1
+ 127 2198
+ 142 1797
= 2475 143
+ 1 1795
= 2251 2477
spec 15 1796 1908
spec 2478 726 2479
refl 2474
law 2481
subst 2476 2198 2468 2480 2482
+ 1795 143
+ 142 2251
= 2484 2485
+ 2356 8
+ 2356 1
+ 5 2488
= 2487 2489
all 2490
spec 34 1796 1908
spec 2491 127 2492
spec 2486 726 2493
subst 2473 2474 2469 2483 2494
= 2432 2251
refl 2431
law 2497
subst 2496 2202 2219 2237 2498
subst 2433 2471 2469 2495 2499
subst 2470 2431 2469 2500 2498
+ 2468 127
+ 1796 1795
+ 2503 142
= 2504 1
+ 127 1796
+ 726 2506
spec 2249 1796 2256
+ 1796 127
+ 726 2509
+ 1795 142
+ 1796 2511
= 2512 2223
spec 2478 127 2479
refl 2510
law 2515
subst 2513 2509 2506 2514 2516
+ 2503 1
+ 1796 2251
= 2518 2519
spec 2270 1796 2271
spec 2520 127 2521
subst 2505 2510 2507 2517 2522
subst 2505 2507 2469 2508 2523
= 2429 2276
refl 2428
law 2526
subst 2525 2198 2468 2480 2527
subst 2430 2502 2469 2524 2528
subst 2430 2469 2431 2501 2529
subst 2430 2431 2121 2467 2530
+ 2356 1795
= 70 2532
imp 2533 89
all 2534
imp 2535 89
+ 2532 5
= 70 2537
imp 2538 89
all 2539
imp 2540 89
imp 484 2541
imp 2536 2542
spec 1406 1 1908
spec 1405 2198 2544
spec 2543 127 2545
mp 1801 2546 1908
mp 325 2547 1908
subst 484 2428 2121 2531 2548
mp 2137 2427 2549
mp 2064 2407 2550
mp 732 1908 2551
intro 2552
mp 732 1908 1908
intro 2554
mp 2355 2553 2555
intro 2556
dne 2557
mp 732 2354 2558
intro 2559
= 353 1797
imp 2561 89
all 2562
imp 2563 89
= 18 51
= 17 529
imp 346 2566
= 980 338
imp 2568 89
all 2569
imp 2570 89
+ 353 127
= 2572 688
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 352 2579
imp 2580 89
imp 2567 2581
imp 2582 89
= 127 688
imp 346 2584
= 940 338
imp 2586 89
all 2587
imp 2588 89
+ 353 142
= 2590 2035
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 352 2597
imp 2598 89
imp 2585 2599
imp 2600 89
= 1 529
imp 346 2602
= 759 688
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 342 2608
imp 2609 89
imp 352 2610
imp 2611 89
imp 2603 2612
imp 2613 89
= 128 51
= 353 2532
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2615 2620
imp 2614 2621
imp 2601 2622
= 5 2035
imp 346 2624
= 746 2071
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 745 2630
imp 2631 89
imp 352 2632
imp 2633 89
imp 2625 2634
imp 2635 89
= 1 688
imp 346 2637
= 759 2035
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 342 2643
imp 2644 89
imp 352 2645
imp 2646 89
imp 2638 2647
imp 2648 89
* 2071 2071
+ 2650 2356
= 353 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 1757 2656
imp 2649 2657
imp 2636 2658
all 2659
= 5 2071
imp 346 2661
= 746 2367
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 745 2667
imp 2668 89
imp 352 2669
imp 2670 89
imp 2662 2671
imp 2672 89
* 2367 2367
+ 2674 260
= 353 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 1757 2680
imp 1756 2681
imp 2673 2682
all 2683
all 2684
spec 1768 529 1908
spec 2685 142 2686
spec 2660 17 2687
spec 2623 5 2688
mp 2583 2689 1908
mp 757 2690 1908
mp 2565 2691 1908
= 59 2532
imp 2693 89
all 2694
imp 2695 89
= 8 338
imp 2697 89
all 2698
imp 2699 89
spec 229 1 1908
spec 228 338 2701
imp 346 89
spec 487 1 1908
spec 486 338 2704
mp 1026 2705 1908
= 0 338
imp 347 89
imp 283 2708
spec 204 0 1908
spec 2709 338 2710
= 2279 338
spec 350 51 1908
refl 338
law 2714
subst 1027 338 2279 2330 2715
mp 2712 2713 2716
intro 2717
mp 352 2711 2718
subst 1027 338 0 1908 2715
mp 2707 2719 2720
intro 2721
mp 2703 2706 2722
mp 2700 2702 2723
mp 802 2724 2028
subst 2696 1 338 2725 1908
mp 2564 2692 2726
intro 2727
mp 2018 2560 2728
intro 2729
intro 2730
intro 2731
gen 2732
mp 2009 2017 2733
intro 2734
intro 2735
intro 2736
intro 2737
intro 2738
gen 2739
gen 2740
gen 2741
gen 2742
gen 2743
mp 1814 2005 2744
intro 2745
imp 1781 89
imp 325 2747
imp 813 2748
all 2749
* 338 142
* 2751 127
spec 2015 2752 2016
= 353 142
imp 2754 89
all 2755
imp 2756 89
imp 37 89
= 2202 1796
= 2206 1795
= 127 1
imp 2761 89
= 353 529
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2762 2767
imp 2614 2768
imp 2601 2769
imp 2760 2770
+ 1795 529
= 2772 2356
= 353 688
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 202 2778
imp 2649 2779
imp 2636 2780
imp 2773 2781
all 2782
+ 2356 17
= 2784 2650
= 1 2035
imp 346 2786
= 759 2071
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 342 2792
imp 2793 89
imp 352 2794
imp 2795 89
imp 2787 2796
imp 2797 89
imp 2798 1723
imp 2673 2799
imp 2785 2800
all 2801
all 2802
= 1716 2674
= 5 2367
imp 346 2805
v n10
= 746 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 745 2812
imp 2813 89
imp 352 2814
imp 2815 89
imp 2806 2816
imp 2817 89
imp 2818 1724
imp 2804 2819
all 2820
all 2821
all 2822
spec 1730 529 1908
spec 2823 142 2824
spec 2803 127 2825
spec 2783 17 2826
spec 2771 5 2827
mp 2759 2828 1908
mp 2583 2829 1908
mp 757 2830 1908
mp 2758 2831 1908
subst 736 1 338 2725 1908
mp 2757 2832 2833
intro 2834
* 688 338
= 59 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 1026
imp 1026 2840
imp 2842 89
imp 2841 2843
* 2035 338
= 59 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 1026
imp 1026 2849
imp 2851 89
imp 2850 2852
imp 2853 89
imp 2078 2854
spec 2386 338 2387
spec 2855 1 2856
mp 2060 2857 2400
mp 2841 1908 1908
intro 2859
intro 2860
mp 2844 2858 2861
intro 2862
dne 2863
* 338 529
* 529 338
= 1776 1
+ 529 529
= 1 2836
= 2836 1
* 529 2279
* 688 2279
= 2872 1
* 529 51
+ 2874 2874
* 688 51
+ 2876 2876
= 2877 1
+ 529 2874
+ 688 2876
+ 688 1
= 2880 2881
spec 53 529 1908
refl 2879
law 2884
subst 2882 2874 529 2883 2885
+ 1 2876
= 2877 2887
refl 2875
law 2889
subst 2888 2874 529 2883 2890
subst 2878 2879 2868 2886 2891
* 688 275
+ 2876 691
= 2893 2894
* 2035 8
* 2035 5
* 2035 1
+ 2897 2898
= 2896 2899
all 2900
spec 74 529 1908
spec 2901 51 2902
spec 2895 51 2903
subst 2873 2875 2868 2892 2904
= 2836 691
refl 2866
law 2907
subst 2906 338 2279 2330 2908
subst 2870 2871 2868 2905 2909
subst 2869 2866 2868 2910 2908
* 2279 529
* 2279 688
= 2913 1
* 51 529
+ 2915 2915
* 51 688
+ 2917 2917
= 2918 1
+ 529 2915
+ 688 2917
= 2921 2881
spec 56 529 1908
refl 2920
law 2924
subst 2922 2915 529 2923 2925
+ 1 2917
= 2918 2927
refl 2916
law 2929
subst 2928 2915 529 2923 2930
subst 2919 2920 2868 2926 2931
spec 2303 529 2310
subst 2914 2916 2868 2932 2933
* 1 688
= 1776 2935
refl 2865
law 2937
subst 2936 338 2279 2330 2938
subst 2867 2912 2868 2934 2939
subst 2867 2868 2866 2911 2940
* 529 1776
= 59 2942
imp 2943 89
all 2944
imp 2945 89
= 59 1776
imp 2947 89
all 2948
imp 2949 89
imp 2946 2950
imp 2950 2946
imp 2952 89
imp 2951 2953
* 338 2035
* 688 2955
= 59 2956
imp 2957 89
all 2958
imp 2959 89
= 59 2955
imp 2961 89
all 2962
imp 2963 89
imp 2960 2964
imp 2964 2960
imp 2966 89
imp 2965 2967
imp 2968 89
imp 2060 2969
spec 2090 2865 2091
spec 2970 1 2971
mp 2057 2972 2113
mp 2951 1908 1908
intro 2974
intro 2975
mp 2954 2973 2976
intro 2977
dne 2978
* 2865 142
* 142 2865
= 1777 1
* 142 529
+ 2983 2983
= 1 2942
= 2942 1
* 142 2868
* 529 2881
* 529 688
+ 2989 533
= 2988 2990
* 688 8
+ 689 691
= 2992 2993
all 2994
spec 74 142 1908
spec 2995 529 2996
spec 2991 529 2997
= 2942 533
refl 2981
law 3000
subst 2999 2865 2868 2940 3001
subst 2986 2987 2984 2998 3002
subst 2985 2981 2984 3003 3001
* 2868 142
+ 688 688
* 3006 529
= 3007 1
* 529 142
+ 3009 3009
* 688 529
+ 3011 3011
= 3012 1
+ 2983 3009
+ 2989 3011
+ 2989 1
= 3015 3016
= 691 2935
spec 66 529 1908
spec 3018 142 3019
refl 3014
law 3021
subst 3017 3009 2983 3020 3022
+ 1 3011
= 3012 3024
refl 3010
law 3026
subst 3025 3009 2983 3020 3027
subst 3013 3014 2984 3023 3028
* 3006 1
+ 691 691
= 3030 3031
+ 2035 5
* 3033 1
+ 2898 59
= 3034 3035
all 3036
spec 80 529 1908
spec 3037 529 3038
spec 3032 142 3039
subst 3008 3010 2984 3029 3040
* 1 529
= 1777 3042
refl 2980
law 3044
subst 3043 2865 2868 2940 3045
subst 2982 3005 2984 3041 3046
subst 2982 2984 2981 3004 3047
subst 484 2980 2981 3048 1908
mp 2946 2979 3049
subst 484 2865 2866 2941 3050
mp 2840 2864 3051
mp 1026 2835 3052
mp 89 1908 3053
intro 3054
= 70 1795
imp 3056 89
all 3057
imp 3058 89
= 70 2267
imp 3060 89
all 3061
imp 3062 89
imp 484 3063
imp 3059 3064
spec 1405 726 2544
spec 3065 127 3066
= 70 689
imp 3068 89
all 3069
imp 3070 89
imp 2097 3071
spec 1047 1 1908
spec 1046 142 3073
spec 3072 142 3074
mp 736 3075 1908
mp 2051 3067 3076
mp 325 3077 1908
subst 484 2202 1796 1908 3078
mp 2064 2407 3079
mp 732 1908 3080
intro 3081
mp 2355 3082 2555
intro 3083
dne 3084
mp 732 2046 3085
mp 89 1908 3086
intro 3087
mp 2047 3055 3088
intro 3089
dne 3090
mp 89 1908 3091
intro 3092
= 59 2206
imp 3094 89
all 3095
imp 3096 89
imp 3063 3059
imp 484 3098
spec 513 726 2194
spec 3099 127 3100
mp 325 3101 1908
= 70 2897
imp 3103 89
all 3104
imp 3105 89
imp 2393 3106
spec 1046 529 3073
spec 3107 529 3108
mp 732 3109 1908
subst 484 1796 2202 2210 3110
mp 3097 3102 3111
mp 2051 2120 3112
mp 736 1908 3113
intro 3114
mp 2047 3115 2349
intro 3116
dne 3117
mp 736 2046 3118
mp 89 1908 3119
intro 3120
mp 2355 3093 3121
intro 3122
dne 3123
intro 3124
intro 3125
intro 3126
gen 3127
mp 2750 2753 3128
intro 3129
intro 3130
intro 3131
intro 3132
intro 3133
gen 3134
gen 3135
gen 3136
gen 3137
gen 3138
mp 1794 2746 3139
intro 3140
spec 1039 1 1908
mp 771 3142 1908
imp 325 89
imp 736 3144
imp 813 3145
spec 3146 1 1908
mp 813 3147 1908
= 70 142
imp 3149 89
all 3150
imp 3151 89
imp 1681 89
all 3153
imp 3154 89
imp 505 484
imp 3155 3156
spec 854 1 1908
spec 853 5 3158
spec 3157 127 3159
mp 806 3160 1908
mp 3152 3161 1908
mp 325 3148 3162
spec 3157 17 3159
mp 806 3164 1908
mp 3155 3165 1908
mp 329 3163 3166
intro 3167
mp 806 1908 1908
intro 3169
intro 3170
mp 1034 1908 3171
intro 3172
dne 3173
mp 806 3168 3174
intro 3175
mp 813 1908 1908
intro 3177
intro 3178
mp 1034 1908 3179
intro 3180
dne 3181
mp 813 3176 3182
intro 3183
mp 1035 3184 1908
mp 89 1908 3185
intro 3186
gen 3187
mp 1037 3143 3188
intro 3189
dne 3190
intro 3191
dne 3192
intro 3193
intro 3194
gen 3195
intro 3196
gen 3197
gen 3198
mp 1775 3141 3199
intro 3200
= 0 51
= 275 51
imp 3203 89
all 3204
imp 3205 89
spec 2709 51 2710
= 2317 51
spec 3204 0 1908
mp 3208 3209 2321
intro 3210
mp 3206 3207 3211
+ 0 1535
+ 51 353
= 3213 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
= 3213 1537
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 342 347
imp 352 3229
imp 3228 3230
+ 127 1535
= 3232 1537
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 342 119
imp 745 3240
imp 3239 3241
all 3242
spec 640 338 1908
spec 3243 0 3244
spec 3231 51 3245
+ 2198 1535
= 3247 3214
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
+ 2198 353
= 3213 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
+ 1797 353
= 3213 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
+ 1797 1535
= 3271 1537
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 3228
imp 3270 3279
+ 127 353
= 3213 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3239 3228
imp 3288 3289
all 3290
+ 142 1535
= 3292 3281
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
= 3292 1537
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3239 3306
imp 3299 3307
all 3308
all 3309
spec 662 338 1908
spec 3310 0 3311
spec 3291 261 3312
spec 3280 51 3313
+ 0 353
= 3247 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
+ 17 1535
= 3323 3263
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3278 3330
= 3323 3281
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3239 3338
all 3339
spec 578 338 1908
spec 3340 261 3341
spec 3331 0 3342
= 353 5
imp 3344 89
all 3345
imp 3346 89
= 3323 3315
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3347 3354
spec 586 338 1908
spec 3355 261 3356
mp 1761 3357 1908
mp 3322 3343 3358
mp 3262 3314 3359
+ 726 1535
= 3361 1537
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
+ 1796 1535
= 3369 3281
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
+ 1795 1535
+ 142 353
= 3377 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 3369 1537
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
+ 148 353
= 3271 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3392 3400
imp 3385 3401
+ 2356 1535
+ 529 353
= 3403 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
+ 2356 127
+ 3412 1535
+ 529 17
+ 3414 353
= 3413 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3239 3422
imp 3411 3423
all 3424
+ 2650 1535
= 3426 3378
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
+ 2650 127
+ 3434 1535
= 3435 3393
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3239 3442
imp 3433 3443
all 3444
all 3445
+ 529 1535
= 3447 3378
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
+ 709 1535
= 3455 3393
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3239 3462
imp 3454 3463
all 3464
all 3465
all 3466
spec 724 338 1908
spec 3467 260 3468
spec 3446 5 3469
spec 3425 249 3470
spec 3402 1 3471
= 1 142
imp 346 3473
= 759 529
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 342 3479
imp 3480 89
imp 352 3481
imp 3482 89
imp 3474 3483
imp 3484 89
= 3377 1537
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3485 3492
spec 1546 127 1908
spec 3493 5 3494
mp 1744 3495 1908
mp 3376 3472 3496
imp 770 3392
spec 1546 17 1908
spec 3498 1 3499
mp 1756 3500 1908
mp 3368 3497 3501
subst 3278 8 51 1908 3502
mp 3254 3360 3503
mp 3221 3246 3504
mp 352 3505 2718
+ 338 0
= 3507 338
spec 385 0 1908
= 3507 1
+ 2279 0
add0 2279
law 3512
+ 1 0
= 3507 3514
refl 3507
law 3516
subst 3515 338 2279 2330 3517
subst 3510 3511 2279 3513 3518
subst 3510 2279 338 2716 3519
mp 3508 3509 3520
intro 3521
mp 387 3506 3522
mp 3202 3212 3523
intro 3524
intro 3525
intro 3526
intro 3527
gen 3528
gen 3529
gen 3530
gen 3531
mp 1769 3201 3532
intro 3533
imp 342 1205
imp 2571 3535
imp 3306 3536
spec 3243 5 3244
spec 3537 1 3538
+ 1795 353
= 3232 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
+ 2356 353
= 3292 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
= 3403 1537
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 3306
imp 3555 3563
= 3447 3281
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
= 3447 1537
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3239 3578
imp 3571 3579
all 3580
spec 3310 5 3311
spec 3581 726 3582
spec 3564 1 3583
= 3377 3281
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
= 3323 3548
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3562 3598
spec 3340 726 3341
spec 3599 5 3600
imp 2614 3562
spec 1546 142 1908
spec 3602 5 3603
mp 757 3604 1908
mp 3591 3601 3605
mp 3547 3584 3606
+ 2772 1535
= 3608 1537
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
add0 1
law 3616
= 3292 3315
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
+ 588 353
= 3608 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3578 3632
imp 3591 3633
= 3403 3378
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
= 3413 3393
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3239 3648
imp 3641 3649
all 3650
spec 3446 1 3469
spec 3651 17 3652
spec 3634 0 3653
spec 3493 1 3494
mp 770 3655 1908
mp 3392 3654 3656
spec 3355 17 3356
mp 1721 3658 1908
mp 3624 3657 3659
subst 3615 3514 1 3617 3660
subst 3338 1716 726 1908 3661
mp 3492 3607 3662
mp 3239 3539 3663
mp 754 1908 1908
intro 3665
intro 3666
mp 756 1908 3667
intro 3668
dne 3669
mp 352 3670 2718
mp 745 1908 1908
intro 3672
intro 3673
mp 752 3671 3674
intro 3675
dne 3676
mp 745 3664 3677
mp 767 1908 1908
intro 3679
intro 3680
mp 769 1908 3681
intro 3682
dne 3683
mp 352 3684 2718
mp 342 1908 1908
intro 3686
intro 3687
mp 765 3685 3688
intro 3689
dne 3690
mp 342 3678 3691
mp 119 1908 3692
intro 3693
intro 3694
intro 3695
intro 3696
intro 3697
gen 3698
gen 3699
gen 3700
gen 3701
gen 3702
mp 1731 3534 3703
intro 3704
= 881 249
imp 3706 89
all 3707
imp 3708 89
s 249
+ 3710 1
= 3711 875
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
= 971 249
imp 3719 89
all 3720
imp 3721 89
= 3711 1594
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3722 3727
imp 3728 89
+ 260 1
= 3730 260
imp 3731 89
all 3732
imp 3733 89
s 260
+ 3735 1
* 412 412
= 3736 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3734 3742
imp 3743 89
= 881 260
imp 3745 89
all 3746
imp 3747 89
= 3736 875
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3748 3753
imp 3754 89
imp 3755 1205
imp 3744 3756
= 971 726
imp 3758 89
all 3759
imp 3760 89
s 726
+ 3762 1
= 3763 1594
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
= 881 726
imp 3771 89
all 3772
imp 3773 89
= 3763 875
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3774 3779
imp 3780 89
imp 3781 119
imp 3770 3782
all 3783
spec 1605 250 1908
spec 3784 5 3785
spec 3757 1 3786
spec 888 5 1908
mp 3729 3787 3788
= 971 5
imp 3790 89
all 3791
imp 3792 89
= 7 1594
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3793 3798
imp 3799 89
= 1 249
refl 250
law 3802
subst 3801 250 252 1908 3803
spec 888 1 1908
subst 3800 252 250 3804 3805
mp 3718 3789 3806
intro 3807
gen 3808
gen 3809
mp 1715 3705 3810
intro 3811
+ 1137 556
+ 161 163
+ 3813 3814
= 3815 1
* 5 17
* 5 127
+ 3817 3818
+ 263 3819
+ 265 3820
+ 3814 3813
= 1 3822
= 3822 1
+ 265 3818
+ 263 3817
+ 3825 3826
+ 3818 1329
* 5 142
+ 3829 1334
+ 3828 3830
= 3831 1
+ 3818 3826
+ 265 3833
+ 1329 3830
+ 3818 3835
+ 3818 1
= 3836 3837
= 3835 1
+ 3818 3817
+ 263 3840
+ 1329 1334
+ 3829 3842
+ 3829 1
= 3843 3844
+ 1329 1
+ 1 1329
= 3846 3847
spec 15 3818 1908
spec 3848 3817 3849
refl 3841
law 3851
subst 3845 3840 3819 3850 3852
+ 1329 3844
+ 3829 3846
= 3854 3855
* 127 529
+ 3857 8
+ 3857 1
+ 5 3859
= 3858 3860
all 3861
spec 34 3818 1908
spec 3862 263 3863
spec 3856 3817 3864
subst 3839 3841 3820 3853 3865
refl 3834
law 3867
subst 3838 3833 3820 3866 3868
+ 3828 1
+ 3818 3846
= 3870 3871
+ 1329 5
+ 3873 1
+ 1329 8
= 3874 3875
all 3876
spec 23 265 1908
spec 3877 3818 3878
spec 3872 3826 3879
subst 3832 3834 3821 3869 3880
+ 3825 1428
+ 3828 3813
= 3883 3870
= 3813 1
+ 3817 263
+ 1334 1
+ 1 1334
= 3887 3888
spec 15 3817 1908
spec 3889 263 3890
+ 3817 456
+ 1334 556
= 3893 3887
* 1 142
= 558 3895
spec 66 127 1908
spec 3896 1 3897
refl 3892
law 3899
subst 3894 456 263 3898 3900
+ 1 556
= 3813 3902
= 456 263
spec 66 17 1908
spec 3904 5 3905
refl 1428
law 3907
subst 3903 69 3817 3906 3908
subst 3885 3892 3886 3901 3909
subst 3885 3886 3826 3891 3910
refl 3882
law 3912
subst 3884 1428 3826 3911 3913
+ 1 3813
= 3822 3915
= 3814 1
+ 3818 265
spec 3848 265 3849
+ 3818 70
+ 1329 163
= 3921 3846
spec 3904 1 3905
refl 3920
law 3924
subst 3922 70 265 3923 3925
+ 1 163
= 3814 3927
spec 3896 5 3897
refl 1426
law 3930
subst 3928 163 3818 3929 3931
subst 3917 3920 3918 3926 3932
subst 3917 3918 3825 3919 3933
refl 1706
law 3935
subst 3916 1426 3825 3934 3936
subst 3824 3882 3827 3914 3937
subst 3824 3827 3821 3881 3938
subst 3823 1706 3821 3939 3936
+ 3826 3825
+ 3830 3828
= 3942 1
+ 265 3819
+ 263 3944
+ 3829 3837
+ 3818 3844
= 3946 3947
+ 1324 8
+ 1324 1
+ 5 3950
= 3949 3951
all 3952
spec 34 263 1908
spec 3953 265 3954
spec 3948 3819 3955
+ 3817 3825
+ 263 3957
+ 1334 3828
+ 3829 3959
= 3960 3844
+ 1334 3837
+ 3818 3887
= 3962 3963
* 127 142
+ 3965 8
+ 3965 1
+ 5 3967
= 3966 3968
all 3969
spec 34 3817 1908
spec 3970 265 3971
spec 3964 3818 3972
refl 3958
law 3974
subst 3961 3957 3944 3973 3975
+ 3830 1
+ 3829 3887
= 3977 3978
+ 1324 5
+ 3980 1
= 3981 3949
all 3982
spec 23 263 1908
spec 3983 3817 3984
spec 3979 3825 3985
subst 3943 3958 3945 3976 3986
subst 3943 3945 3821 3956 3987
+ 3826 1426
+ 3830 3814
= 3990 3977
refl 3989
law 3992
subst 3991 1426 3825 3934 3993
+ 1 3814
= 3815 3995
refl 1705
law 3997
subst 3996 1428 3826 3911 3998
subst 3816 3989 3941 3994 3999
subst 3816 3941 3821 3988 4000
subst 3816 3821 1706 3940 4001
gen 4002
gen 4003
gen 4004
gen 4005
mp 1711 3812 4006
intro 4007
* 338 69
* 4009 4009
= 4010 1
* 1 250
* 1 4012
+ 4013 4013
+ 4013 4014
+ 4013 4015
* 249 250
* 367 4017
= 1 4018
= 4018 1
+ 51 2279
+ 51 4021
* 4022 4013
* 5 249
* 5 4024
* 4022 4025
= 4026 1
* 51 4013
* 4021 4013
+ 4028 4029
* 51 4025
* 4021 4025
+ 4031 4032
= 4033 1
+ 4013 4029
+ 4025 4032
+ 4025 1
= 4036 4037
= 4032 1
* 2279 4013
+ 4028 4040
* 2279 4025
+ 4031 4042
= 4043 1
+ 4013 4040
+ 4025 4042
= 4046 4037
= 4042 1
+ 4028 4028
+ 4031 4031
= 4050 1
+ 4013 4028
+ 4025 4031
= 4053 4037
spec 56 4013 1908
refl 4052
law 4056
subst 4054 4028 4013 4055 4057
+ 1 4031
= 4050 4059
refl 4049
law 4061
subst 4060 4028 4013 4055 4062
subst 4051 4052 4014 4058 4063
spec 2303 4013 2310
subst 4048 4049 4014 4064 4065
refl 4045
law 4067
subst 4047 4040 4014 4066 4068
+ 1 4042
= 4043 4070
refl 4041
law 4072
subst 4071 4028 4013 4055 4073
subst 4044 4045 4015 4069 4074
* 4021 1
+ 55 2301
= 4076 4077
spec 2308 2279 2309
spec 4078 4013 4079
subst 4039 4041 4015 4075 4080
refl 4035
law 4082
subst 4038 4029 4015 4081 4083
+ 1 4032
= 4033 4085
refl 4030
law 4087
subst 4086 4028 4013 4055 4088
subst 4034 4035 4016 4084 4089
* 4022 1
+ 55 4076
= 4091 4092
spec 2308 4021 2309
spec 4093 4013 4094
subst 4027 4030 4016 4090 4095
* 4022 1700
* 4022 4017
= 4098 4091
= 4017 1
* 1 64
* 5 4101
* 5 3817
* 17 4103
= 4104 1
* 5 64
* 1 4106
* 17 3817
* 5 4108
= 4109 59
= 4108 1
* 64 5
* 3817 1
* 5 70
= 4113 4114
spec 86 1 1908
spec 85 5 4116
spec 4115 5 4117
* 59 5
* 69 17
= 4120 265
= 70 265
spec 66 5 1908
spec 4122 1 4123
refl 4119
law 4125
subst 4121 59 64 4124 4126
= 1 4120
* 163 1
* 127 59
= 4129 4130
all 4131
spec 86 5 1908
spec 4132 1 4133
spec 84 5 4134
subst 4128 4119 4106 4135 4126
subst 4111 4119 4112 4127 4136
subst 4111 4112 4012 4118 4137
refl 4107
law 4139
subst 4110 4106 4012 4138 4140
spec 4115 64 4117
* 59 64
* 69 3817
* 1 3817
= 4144 4145
refl 4143
law 4147
subst 4146 59 64 4124 4148
= 1 4144
spec 84 64 4134
subst 4150 4143 4102 4151 4148
subst 4105 4143 268 4149 4152
subst 4105 268 4107 4142 4153
subst 4105 4107 4013 4141 4154
* 5 252
* 5 4156
* 17 250
* 17 4158
= 4159 70
= 4158 1
* 1 59
* 5 69
= 4163 59
refl 4162
law 4165
subst 4164 59 64 4124 4166
* 64 1
spec 4115 1 4117
* 59 1
* 69 5
= 4171 64
refl 4170
law 4173
subst 4172 59 64 4124 4174
= 1 4171
spec 84 1 4134
subst 4176 4170 4156 4177 4174
subst 4161 4170 4168 4175 4178
subst 4161 4168 4162 4169 4179
subst 4161 4162 4101 4167 4180
refl 4157
law 4182
subst 4160 4156 4101 4181 4183
* 17 70
= 788 4185
spec 4132 5 4133
spec 4186 252 4187
subst 4100 4157 4102 4184 4188
subst 4100 4102 4013 4155 4189
refl 4097
law 4191
subst 4099 1700 4013 4190 4192
* 1 4017
= 4018 4194
= 367 1
+ 4021 51
= 4197 1
+ 2279 51
+ 51 4199
= 4200 275
+ 2279 1
+ 51 275
= 4202 4203
+ 2304 1
+ 51 8
= 4205 4206
all 4207
spec 23 51 1908
spec 4208 51 4209
spec 4204 51 4210
refl 4200
law 4212
subst 4201 4199 4021 4211 4213
+ 4021 1
+ 51 4202
= 4215 4216
spec 4208 2279 4209
spec 4217 51 4218
subst 4198 4200 4022 4214 4219
s 4021
= 1 4197
+ 4021 0
s 4223
= 4224 208
add0 4021
law 4226
refl 4224
law 4228
subst 4225 4223 4021 4227 4229
addS 4021 0
law 4231
subst 4198 4224 4221 4230 4232
refl 4197
law 4234
subst 4222 4197 4221 4233 4235
= 367 208
= 366 1
s 2279
= 1 4199
= 4199 1
s 3511
= 4242 208
refl 4242
law 4244
subst 4243 3511 2279 3513 4245
addS 2279 0
law 4247
subst 4241 4242 4239 4246 4248
refl 4199
law 4250
subst 4240 4199 4239 4249 4251
= 366 208
refl 366
law 4254
subst 4253 338 2279 2330 4255
subst 4238 4239 4199 4252 4256
subst 4238 4199 4021 4211 4257
refl 367
law 4259
subst 4237 366 4021 4258 4260
subst 4196 4221 4197 4236 4261
subst 4196 4197 4022 4220 4262
refl 1701
law 4264
subst 4195 367 4022 4263 4265
subst 4020 4097 4023 4193 4266
subst 4020 4023 4016 4096 4267
subst 4019 1701 4016 4268 4265
+ 64 64
* 4270 4270
+ 3817 3817
* 4272 4272
= 4273 1
+ 4014 4014
+ 4025 4025
+ 4276 1
+ 4025 4037
= 4277 4278
* 17 260
* 17 4280
+ 4281 5
+ 4282 1
+ 4281 8
= 4283 4284
all 4285
spec 23 4013 1908
spec 4286 4013 4287
spec 4279 4014 4288
* 64 4270
+ 4290 4290
* 3817 4272
+ 4292 4292
= 4293 1
+ 4014 4290
+ 4276 4292
= 4296 4277
= 4292 1
+ 268 268
* 3817 3817
+ 4300 4300
= 4301 1
+ 4013 268
+ 4025 4300
= 4304 4037
= 4300 1
subst 4306 4107 4013 4141 4142
refl 4303
law 4308
subst 4305 268 4013 4307 4309
+ 1 4300
= 4301 4311
refl 4299
law 4313
subst 4312 268 4013 4307 4314
subst 4302 4303 4014 4310 4315
+ 3817 1
* 3817 4317
+ 4300 4113
= 4318 4319
* 1334 8
* 1334 5
* 1334 1
+ 4322 4323
= 4321 4324
all 4325
spec 74 64 1908
spec 4326 64 4327
spec 4320 64 4328
subst 4298 4299 4014 4316 4329
refl 4295
law 4331
subst 4297 4290 4014 4330 4332
+ 1 4292
= 4293 4334
refl 4291
law 4336
subst 4335 4290 4014 4330 4337
subst 4294 4295 4275 4333 4338
* 4272 1
+ 4113 4113
= 4340 4341
+ 1334 5
* 4343 1
+ 4323 59
= 4344 4345
all 4346
spec 80 64 1908
spec 4347 64 4348
spec 4342 4270 4349
subst 4274 4291 4275 4339 4350
subst 4274 4275 4016 4289 4351
* 4270 1633
* 4272 4009
= 4354 4340
= 4009 1
* 2279 64
* 2279 3817
= 4358 1
* 51 64
+ 4360 4360
* 51 3817
+ 4362 4362
= 4363 1
+ 64 4360
+ 3817 4362
= 4366 4317
spec 56 64 1908
refl 4365
law 4369
subst 4367 4360 64 4368 4370
+ 1 4362
= 4363 4372
refl 4361
law 4374
subst 4373 4360 64 4368 4375
subst 4364 4365 4270 4371 4376
spec 2303 64 2310
subst 4359 4361 4270 4377 4378
* 2279 59
* 2279 69
= 4381 2301
refl 4380
law 4383
subst 4382 59 64 4124 4384
* 1 69
= 4009 4386
refl 1633
law 4388
subst 4387 338 2279 2330 4389
subst 4356 4380 4357 4385 4390
subst 4356 4357 4270 4379 4391
refl 4353
law 4393
subst 4355 1633 4270 4392 4394
* 1 4009
= 4010 4396
refl 1699
law 4398
subst 4397 1633 4270 4392 4399
subst 4011 4353 4271 4395 4400
subst 4011 4271 4016 4352 4401
subst 4011 4016 1701 4269 4402
gen 4403
gen 4404
mp 1704 4008 4405
intro 4406
* 367 1137
+ 250 4408
= 4409 1
* 8 5
* 367 4411
+ 252 4412
* 18 17
* 367 4414
+ 250 4415
= 4416 1
+ 8 5
* 4418 4418
* 42 42
* 588 588
= 4420 4421
= 1 18
refl 8
law 4424
subst 4423 8 17 1908 4425
refl 1693
law 4427
subst 4422 17 8 4426 4428
+ 250 250
+ 250 4430
+ 250 4431
+ 64 4432
+ 64 4433
+ 64 4434
+ 64 4435
+ 252 4436
+ 18 17
* 4438 4438
= 1 4439
= 4439 1
+ 5 5
+ 1 4442
* 4443 4443
+ 17 17
+ 5 4445
* 4446 4446
= 4447 1
+ 252 4270
+ 4449 4434
+ 250 4272
+ 249 249
+ 249 4452
+ 249 4453
+ 3817 4454
+ 3817 4455
+ 4451 4456
= 4457 1
+ 4270 4434
+ 252 4459
+ 4272 4456
+ 250 4461
= 4462 881
+ 4272 1
+ 3817 4317
= 4464 4465
+ 4343 1
+ 1334 8
= 4467 4468
all 4469
spec 23 64 1908
spec 4470 64 4471
spec 4466 4434 4472
refl 4460
law 4474
subst 4463 4459 4436 4473 4475
+ 4451 1
+ 250 4464
= 4477 4478
+ 249 5
+ 4480 1
+ 249 8
= 4481 4482
all 4483
spec 23 252 1908
spec 4484 4270 4485
spec 4479 4434 4486
subst 4458 4460 4437 4476 4487
* 1 4443
* 4442 4443
+ 4489 4490
* 5 4446
* 4445 4446
+ 4492 4493
= 4494 1
+ 4449 4490
+ 4451 4493
= 4497 4477
= 4493 1
+ 64 4430
+ 4500 4500
+ 3817 4452
+ 4502 4502
= 4503 1
+ 4430 4500
+ 64 4505
+ 4452 4502
+ 3817 4507
= 4508 4317
= 4507 1
+ 64 4431
+ 250 4511
+ 249 4317
+ 3817 971
= 4513 4514
+ 260 8
+ 5 3730
= 4516 4517
all 4518
spec 34 250 1908
spec 4519 64 4520
spec 4515 4431 4521
+ 250 4500
+ 250 4523
+ 249 4502
+ 249 4525
= 4526 971
spec 4515 4430 4521
refl 4524
law 4529
subst 4527 4523 4511 4528 4530
+ 4452 1
+ 249 971
= 4532 4533
+ 260 5
+ 4535 1
= 4536 4516
all 4537
spec 23 250 1908
spec 4538 250 4539
spec 4534 4500 4540
subst 4510 4524 4512 4531 4541
subst 4510 4512 4433 4522 4542
refl 4506
law 4544
subst 4509 4505 4433 4543 4545
+ 4502 1
+ 3817 4532
= 4547 4548
spec 4470 4430 4471
spec 4549 4500 4550
subst 4504 4506 4434 4546 4551
* 5 4443
+ 4553 4553
* 17 4446
+ 4555 4555
= 4556 1
+ 4500 4553
+ 4502 4555
= 4559 4547
= 4555 1
* 5 4442
+ 59 4562
* 17 4445
+ 69 4564
= 4565 1
+ 64 4562
+ 3817 4564
= 4568 4317
* 17 25
+ 249 70
= 4570 4571
* 127 8
+ 163 456
= 4573 4574
all 4575
spec 74 5 1908
spec 4576 5 4577
spec 4572 5 4578
refl 4567
law 4580
subst 4569 4562 4430 4579 4581
+ 1 4564
= 4565 4583
refl 4563
law 4585
subst 4584 59 64 4124 4586
subst 4566 4567 4500 4582 4587
spec 4576 1 4577
spec 72 4442 4589
subst 4561 4563 4500 4588 4590
refl 4558
law 4592
subst 4560 4553 4500 4591 4593
+ 1 4555
= 4556 4595
refl 4554
law 4597
subst 4596 4553 4500 4591 4598
subst 4557 4558 4501 4594 4599
* 4445 1
+ 70 70
= 4601 4602
* 150 1
+ 456 59
= 4604 4605
all 4606
spec 80 5 1908
spec 4607 5 4608
spec 4603 4443 4609
subst 4499 4554 4501 4600 4610
subst 4499 4501 4434 4552 4611
refl 4496
law 4613
subst 4498 4490 4434 4612 4614
+ 1 4493
= 4494 4616
= 4492 1
* 1 4442
+ 252 4619
* 5 4445
+ 250 4621
= 4622 881
* 5 25
+ 3817 59
= 4624 4625
spec 74 1 1908
spec 73 5 4627
spec 4626 5 4628
refl 4620
law 4630
subst 4623 4619 4270 4629 4631
* 5 8
+ 250 59
= 4633 4634
spec 73 1 4627
spec 4635 4442 4636
subst 4618 4620 4449 4632 4637
refl 4491
law 4639
subst 4617 4489 4449 4638 4640
subst 4495 4496 4450 4615 4641
* 4446 1
+ 59 4601
= 4643 4644
spec 80 1 1908
spec 79 4442 4646
spec 4645 4443 4647
subst 4448 4491 4450 4642 4648
subst 4448 4450 4437 4488 4649
* 4443 4418
* 4446 4438
= 4652 4643
= 4438 1
+ 13 5
+ 5 17
+ 4656 1
= 4657 31
spec 23 1 1908
spec 22 5 4659
spec 4658 5 4660
= 4438 42
= 25 42
spec 15 5 1908
spec 4663 1 4664
refl 4418
law 4666
subst 4662 8 13 4665 4667
subst 4654 4655 4443 4661 4668
refl 4651
law 4670
subst 4653 4418 4443 4669 4671
* 1 4438
= 4439 4673
refl 4419
law 4675
subst 4674 4418 4443 4669 4676
subst 4441 4651 4444 4672 4677
subst 4441 4444 4437 4650 4678
subst 4440 4419 4437 4679 4676
= 4416 881
= 4415 1
+ 64 250
* 4022 4683
+ 3817 249
* 4022 4685
= 4686 1
+ 64 4511
+ 64 4688
+ 4683 4689
+ 3817 4453
+ 3817 4691
+ 3817 4692
+ 4685 4693
= 4694 1
+ 250 4689
+ 64 4696
+ 249 4693
+ 3817 4698
= 4699 4317
= 4698 1
+ 250 4688
+ 64 4702
+ 249 4692
+ 3817 4704
= 4705 4317
= 4704 1
+ 64 4512
+ 249 4691
+ 3817 4709
= 4710 4317
refl 4708
law 4712
subst 4711 4512 4433 4522 4713
spec 4515 4511 4521
subst 4707 4708 4434 4714 4715
refl 4703
law 4717
subst 4706 4702 4434 4716 4718
spec 4515 4688 4521
subst 4701 4703 4435 4719 4720
refl 4697
law 4722
subst 4700 4696 4435 4721 4723
+ 4685 1
= 4725 4514
spec 4470 250 4471
spec 4726 4689 4727
subst 4695 4697 4436 4724 4728
* 51 4683
* 4021 4683
+ 4730 4731
* 51 4685
* 4021 4685
+ 4733 4734
= 4735 1
+ 4683 4731
+ 4685 4734
= 4738 4725
= 4734 1
+ 64 4500
+ 4683 4741
+ 3817 4502
+ 4685 4743
= 4744 1
+ 250 4741
+ 64 4746
+ 249 4743
+ 3817 4748
= 4749 4317
= 4748 1
+ 64 4523
+ 3817 4525
= 4753 4317
refl 4752
law 4755
subst 4754 4523 4511 4528 4756
spec 4515 4500 4521
subst 4751 4752 4688 4757 4758
refl 4747
law 4760
subst 4750 4746 4688 4759 4761
spec 4726 4741 4727
subst 4745 4747 4689 4762 4763
* 2279 4683
+ 4730 4765
* 2279 4685
+ 4733 4767
= 4768 1
+ 4683 4765
+ 4685 4767
= 4771 4725
= 4767 1
+ 4683 4683
+ 4685 4685
= 4775 1
+ 250 4683
+ 64 4777
+ 249 4685
+ 3817 4779
= 4780 4317
spec 4515 250 4521
refl 4778
law 4783
subst 4781 4777 4500 4782 4784
spec 4726 4683 4727
subst 4776 4778 4741 4785 4786
+ 4730 4730
+ 4733 4733
= 4789 1
+ 4683 4730
+ 4685 4733
= 4792 4725
= 4733 1
* 51 250
+ 4360 4795
* 51 249
+ 4362 4797
= 4798 1
+ 64 4795
+ 3817 4797
= 4801 4317
spec 56 250 1908
refl 4800
law 4804
subst 4802 4795 250 4803 4805
+ 1 4797
= 4798 4807
refl 4796
law 4809
subst 4808 4360 64 4368 4810
subst 4799 4800 4683 4806 4811
* 51 4317
+ 4362 55
= 4813 4814
* 51 8
+ 1446 55
= 4816 4817
all 4818
spec 74 51 1908
spec 4819 64 4820
spec 4815 250 4821
subst 4794 4796 4683 4812 4822
refl 4791
law 4824
subst 4793 4730 4683 4823 4825
+ 1 4733
= 4789 4827
refl 4788
law 4829
subst 4828 4730 4683 4823 4830
subst 4790 4791 4774 4826 4831
spec 2303 4683 2310
subst 4773 4788 4774 4832 4833
subst 4773 4774 4741 4787 4834
refl 4770
law 4836
subst 4772 4765 4741 4835 4837
+ 1 4767
= 4768 4839
refl 4766
law 4841
subst 4840 4730 4683 4823 4842
subst 4769 4770 4742 4838 4843
spec 4078 4683 4079
subst 4740 4766 4742 4844 4845
subst 4740 4742 4689 4764 4846
refl 4737
law 4848
subst 4739 4731 4689 4847 4849
+ 1 4734
= 4735 4851
refl 4732
law 4853
subst 4852 4730 4683 4823 4854
subst 4736 4737 4690 4850 4855
spec 4093 4683 4094
subst 4687 4732 4690 4856 4857
subst 4687 4690 4436 4729 4858
* 4022 4411
* 4022 4414
= 4861 4091
= 4414 1
* 13 5
* 4656 1
+ 59 70
= 4865 4866
spec 79 5 4646
spec 4867 5 4868
= 4414 265
refl 4411
law 4871
subst 4870 8 13 4665 4872
subst 4863 4864 4683 4869 4873
refl 4860
law 4875
subst 4862 4411 4683 4874 4876
* 1 4414
= 4415 4878
refl 4412
law 4880
subst 4879 367 4022 4263 4881
subst 4682 4860 4684 4877 4882
subst 4682 4684 4436 4859 4883
refl 4413
law 4885
subst 4681 4412 4436 4884 4886
subst 4417 4437 4419 4680 4887
subst 4417 4419 1693 4429 4888
* 367 265
+ 250 4890
= 4891 4416
refl 17
law 4893
subst 450 17 8 4426 4894
subst 4892 8 17 4895 4886
subst 4410 4413 1693 4889 4896
intro 4897
gen 4898
gen 4899
gen 4900
mp 1698 4407 4901
intro 4902
spec 1678 1 1908
* 556 1
* 142 51
= 4905 4906
imp 4907 89
all 4908
imp 4909 89
imp 1242 89
= 142 0
imp 4912 89
* 1422 1
= 4914 530
imp 4915 89
all 4916
imp 4917 89
imp 4918 484
imp 4913 4919
= 529 0
imp 4921 89
* 688 17
* 4923 1
= 4924 689
imp 4925 89
all 4926
imp 4927 89
imp 4928 484
imp 4922 4929
all 4930
spec 1305 127 1908
spec 4931 1 4932
spec 4920 51 4933
mp 4911 4934 1908
= 4914 5
imp 4936 89
all 4937
imp 4938 89
* 127 51
= 1 4906
spec 53 127 1908
refl 4940
law 4943
subst 4941 4940 127 4942 4944
= 4905 529
imp 4946 89
all 4947
imp 4948 89
= 4905 688
imp 4950 89
all 4951
imp 4952 89
imp 732 736
imp 2039 4954
= 558 529
imp 4956 89
all 4957
imp 4958 89
all 4955
imp 4960 89
imp 4959 4961
= 558 688
imp 4963 89
all 4964
imp 4965 89
imp 4962 89
imp 4967 89
imp 4966 4968
mp 4967 1908 1908
intro 4970
intro 4971
mp 4969 1908 4972
intro 4973
dne 4974
mp 4960 1908 1908
intro 4976
intro 4977
mp 4962 4975 4978
intro 4979
dne 4980
spec 4955 456 4981
imp 484 4918
imp 484 4928
all 4984
spec 1299 127 1908
spec 4985 1 4986
spec 4983 17 4987
mp 329 4988 1908
subst 4939 1137 529 1908 4989
mp 4953 4982 4990
spec 4983 5 4987
mp 806 4992 1908
subst 4939 163 142 1908 4993
mp 4949 4991 4994
subst 4939 127 4940 4945 4995
mp 4910 4935 4996
mp 1360 4904 4997
intro 4998
intro 4999
gen 5000
intro 5001
intro 5002
intro 5003
intro 5004
gen 5005
gen 5006
gen 5007
gen 5008
gen 5009
mp 1690 4903 5010
intro 5011
spec 1676 1 1908
spec 1675 51 5013
mp 1360 5014 1908
spec 97 1 1908
mp 97 5015 5016
intro 5017
gen 5018
mp 1679 5012 5019
intro 5020
= 8 127
imp 5022 89
all 5023
imp 5024 89
imp 5025 1205
imp 136 5026
spec 229 5 1908
spec 5027 1 5028
imp 207 136
imp 505 5030
spec 487 5 1908
spec 5031 1 5032
mp 484 5033 1908
mp 207 5034 1908
mp 123 5029 5035
spec 486 5 2704
mp 806 5037 1908
mp 834 5038 1908
mp 219 5036 5039
mp 119 1908 5040
intro 5041
refl 5
law 5043
subst 1011 5 0 1908 5044
subst 119 0 5 5045 1908
intro 5046
= 48 17
imp 5048 89
all 5049
imp 5050 89
spec 832 5 1908
subst 329 1 0 1908 1908
mp 5051 5052 5053
mp 306 5047 5054
subst 807 1 5 5055 2031
mp 119 1908 5056
intro 5057
mp 207 5042 5058
intro 5059
dne 5060
mp 119 1908 5061
intro 5062
subst 807 1 0 1908 2031
subst 1205 0 1 5064 1908
intro 5065
spec 832 1 1908
subst 806 5 0 1908 1908
mp 831 5067 5068
mp 206 5066 5069
mp 119 1908 5070
intro 5071
mp 834 5063 5072
intro 5073
dne 5074
intro 5075
intro 5076
gen 5077
gen 5078
mp 1677 5021 5079
intro 5080
imp 834 775
= 3292 3214
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
= 3213 3378
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
= 3213 3404
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 3578 3228
imp 5103 5104
spec 3291 17 3312
spec 5105 51 5106
= 3323 3404
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 3578 5114
spec 3340 17 3341
spec 5115 0 5116
+ 2221 1535
+ 0 1796
+ 5119 353
= 5118 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
+ 3414 1535
+ 0 17
+ 5129 353
= 5128 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 3447 3315
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5137 5144
+ 688 17
+ 5146 1535
= 5147 3625
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
+ 688 1535
= 5155 3281
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5154 5162
all 5163
+ 148 1535
= 5165 3625
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 3299
all 5173
all 5174
spec 1663 338 1908
spec 5175 17 5176
spec 5164 0 5177
spec 5145 260 5178
+ 529 1795
+ 5180 1535
= 5181 1537
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
+ 0 260
+ 0 726
= 1 5190
spec 3 260 1908
refl 5189
law 5193
subst 5191 5189 260 5192 5194
= 3323 3540
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
= 1 2219
refl 1665
law 5204
subst 5203 1665 726 1908 5205
+ 51 1535
+ 1796 353
= 5207 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
= 3377 3214
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
= 3403 3214
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 5207 1537
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 3562
imp 5229 5237
= 3426 3281
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
= 3426 1537
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 3239 5252
imp 5245 5253
all 5254
spec 3310 726 3311
spec 5255 51 5256
spec 5238 260 5257
= 51 142
imp 346 5259
= 388 529
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 387 5265
imp 5266 89
imp 352 5267
imp 5268 89
imp 5260 5269
imp 5270 89
spec 3602 51 3603
subst 2614 5 51 1908 1908
mp 5271 5272 5273
mp 5222 5258 5274
= 3369 3214
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 3492 5202
spec 3340 260 3341
spec 5283 51 5284
= 51 127
imp 346 5286
= 388 142
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 387 5292
imp 5293 89
imp 352 5294
imp 5295 89
imp 5287 5296
imp 5297 89
spec 3493 51 3494
subst 3485 1 51 1908 1908
mp 5298 5299 5300
mp 5282 5285 5301
mp 5215 5275 5302
subst 5202 726 1665 5206 5303
subst 5188 260 5189 5195 5304
mp 5127 5179 5305
mp 3624 5117 5306
mp 5096 5107 5307
= 5207 3378
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
= 3323 3214
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5236 5322
spec 3340 51 3341
spec 5323 17 5324
imp 770 5114
imp 306 3473
= 1060 529
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 618 5332
imp 5333 89
imp 279 5334
imp 5335 89
imp 5327 5336
imp 5337 89
+ 688 456
= 516 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5338 5346
all 5347
spec 1240 17 1908
spec 5348 338 5349
spec 5326 51 5350
mp 1573 5351 1908
mp 5315 5325 5352
mp 5089 5308 5353
mp 3221 3246 5354
mp 352 5355 2718
mp 387 5356 3522
mp 3202 3212 5357
intro 5358
dne 5359
intro 5360
mp 207 1908 1908
mp 317 5361 5362
mp 778 1908 5363
intro 5364
mp 775 1908 1908
mp 206 5366 1908
intro 5367
intro 5368
mp 778 1908 5369
intro 5370
mp 207 5365 5371
intro 5372
dne 5373
intro 5374
mp 834 1908 1908
mp 775 5375 5376
mp 778 1908 5377
intro 5378
mp 306 1908 1908
mp 317 5380 5362
intro 5381
mp 773 1908 5382
intro 5383
dne 5384
intro 5385
mp 778 1908 5386
intro 5387
= 3213 5208
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
= 3377 3315
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
= 3403 3315
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 3228 3562
imp 5409 5410
spec 5255 0 5256
spec 5411 260 5412
= 0 142
imp 346 5414
= 354 529
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 352 5420
imp 5421 89
imp 352 5422
imp 5423 89
imp 5415 5424
imp 5425 89
spec 3602 0 3603
subst 2614 5 0 1908 1908
mp 5426 5427 5428
mp 5402 5413 5429
= 3369 3315
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
spec 5283 0 5284
spec 3493 0 3494
subst 3485 1 0 1908 1908
mp 1560 5439 5440
mp 5437 5438 5441
mp 5395 5430 5442
subst 5202 726 1665 5206 5443
subst 5188 260 5189 5195 5444
mp 5127 5179 5445
mp 3624 5117 5446
mp 5096 5107 5447
mp 5089 5448 5353
mp 3221 3246 5449
mp 352 5450 2718
mp 387 5451 3522
mp 3202 3212 5452
intro 5453
dne 5454
mp 778 1908 5455
intro 5456
mp 207 5388 5457
intro 5458
dne 5459
mp 778 1908 5460
intro 5461
mp 834 5379 5462
intro 5463
dne 5464
intro 5465
imp 745 761
imp 5467 89
spec 344 5 1908
mp 745 5469 1908
intro 5470
mp 760 3672 1908
intro 5472
mp 5468 5471 5473
mp 5082 1908 5474
intro 5475
gen 5476
mp 762 1908 5477
intro 5478
dne 5479
intro 5480
mp 763 1908 1908
intro 5482
intro 5483
mp 765 1908 5484
intro 5485
dne 5486
mp 763 5481 5487
intro 5488
mp 765 1908 3688
intro 5490
dne 5491
mp 342 5489 5492
intro 5493
mp 766 5494 3685
mp 343 5466 5495
intro 5496
= 17 51
imp 1301 5498
imp 2571 748
imp 5500 89
spec 344 17 1908
mp 2571 5502 1908
intro 5503
mp 2571 1908 1908
mp 747 5505 1908
intro 5506
mp 5501 5504 5507
mp 5499 1908 5508
intro 5509
gen 5510
mp 749 1908 5511
intro 5512
dne 5513
intro 5514
mp 750 1908 1908
intro 5516
intro 5517
mp 752 1908 5518
intro 5519
dne 5520
mp 750 5515 5521
intro 5522
mp 752 1908 3674
intro 5524
dne 5525
mp 745 5523 5526
intro 5527
mp 753 5528 3671
mp 5082 5497 5529
intro 5530
intro 5531
intro 5532
intro 5533
gen 5534
gen 5535
gen 5536
gen 5537
gen 5538
mp 1673 5081 5539
intro 5540
+ 688 2897
+ 529 2898
= 5542 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
+ 529 4923
= 5551 692
imp 5552 89
all 5553
imp 5554 89
spec 5548 5 1908
spec 5553 1 1908
+ 17 542
+ 17 543
= 5558 5559
+ 1 5551
+ 142 689
+ 1 5562
= 5561 5563
= 5551 5562
imp 5564 5565
* 2035 127
+ 688 5567
+ 1 5568
= 5569 13
= 5568 5
imp 5570 5571
all 5572
spec 46 542 1908
spec 5573 543 5574
spec 5566 17 5575
+ 127 5551
= 5577 1
+ 709 4923
= 5579 1
+ 142 127
+ 5581 689
= 5582 1
+ 3042 532
+ 127 5562
= 1 5585
= 5585 1
+ 3042 127
+ 17 5588
* 5 688
+ 5590 1
+ 127 5591
+ 5590 128
= 5592 5593
+ 142 8
+ 5 143
= 5595 5596
all 5597
spec 34 17 1908
spec 5598 3042 5599
spec 5594 127 5600
= 5585 128
= 5562 1
+ 127 3042
= 143 2276
spec 15 127 1908
spec 5605 3042 5606
= 5562 143
spec 3018 1 3019
refl 543
law 5610
subst 5608 533 3042 5609 5611
subst 5603 5604 5588 5607 5612
refl 5559
law 5614
subst 5602 543 5588 5613 5615
subst 5587 5589 5584 5601 5616
subst 5586 5559 5584 5617 5615
+ 532 3042
+ 127 142
+ 5620 5590
= 5621 1
+ 17 5604
+ 142 5590
+ 127 5624
= 5625 128
refl 5623
law 5627
subst 5626 5604 5588 5607 5628
+ 5620 1
+ 127 143
= 5630 5631
+ 142 5
+ 5633 1
= 5634 5595
all 5635
spec 23 17 1908
spec 5636 127 5637
spec 5632 3042 5638
subst 5622 5623 5589 5629 5639
subst 5622 5589 5584 5601 5640
+ 5620 689
= 5642 5630
refl 534
law 5644
subst 5643 533 3042 5609 5645
+ 1 689
= 5582 5647
spec 5605 17 5606
refl 675
law 5650
subst 5648 588 532 5649 5651
subst 5583 534 5619 5646 5652
subst 5583 5619 5584 5641 5653
subst 5583 5584 5559 5618 5654
subst 5580 675 5559 5655 1908
* 5 529
+ 5657 528
= 1 5579
+ 528 5657
+ 127 529
* 17 688
+ 5661 5662
= 5663 1
+ 5657 142
+ 17 5665
+ 5662 1
+ 127 5667
+ 5662 128
= 5668 5669
spec 5598 5657 5599
spec 5670 142 5671
+ 142 5657
+ 17 5673
+ 529 5662
+ 127 5675
= 5676 128
+ 529 1
+ 1 529
= 5678 5679
spec 15 142 1908
spec 5680 5657 5681
refl 5674
law 5683
subst 5677 5673 5665 5682 5684
+ 5661 1
+ 127 5678
= 5686 5687
spec 5636 142 5637
spec 5688 5657 5689
subst 5664 5674 5666 5685 5690
subst 5664 5666 5658 5672 5691
+ 5661 4923
= 5693 5686
spec 3018 5 3019
refl 531
law 5696
subst 5694 530 5657 5695 5697
+ 1 4923
= 5579 5699
spec 5680 17 5681
refl 674
law 5702
subst 5700 148 528 5701 5703
subst 5580 531 5660 5698 5704
subst 5580 5660 5658 5692 5705
subst 5659 674 5658 5706 5703
= 5577 128
= 5551 1
= 5551 5678
refl 542
law 5711
subst 5710 530 5657 5695 5712
subst 5709 5673 5665 5682 5713
refl 5558
law 5715
subst 5708 542 5665 5714 5716
subst 5578 5666 5658 5672 5717
subst 5578 5658 674 5707 5718
subst 5578 674 5559 5656 5719
mp 5560 5576 5720
mp 544 5557 5721
intro 5722
mp 5555 5556 5723
intro 5724
mp 5550 1908 5725
intro 5726
gen 5727
mp 678 1908 5728
intro 5729
dne 5730
mp 699 1908 5731
intro 5732
gen 5733
mp 681 1908 5734
intro 5735
dne 5736
intro 5737
gen 5738
gen 5739
gen 5740
gen 5741
mp 1664 5541 5742
intro 5743
= 529 1633
+ 142 252
= 5746 250
= 127 304
imp 5748 1638
imp 5749 89
imp 5750 89
imp 5747 5751
imp 5752 89
imp 5753 89
imp 5745 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 352 1610
imp 5763 89
= 688 1633
+ 529 252
= 5766 250
= 142 304
imp 5768 1638
imp 5769 89
imp 5770 89
imp 5767 5771
imp 5772 89
imp 5773 89
imp 5765 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 387 1564
imp 5783 89
= 2035 1633
+ 688 252
= 5786 250
= 529 304
imp 5788 1638
imp 5789 89
imp 5790 89
imp 5787 5791
imp 5792 89
imp 5793 89
imp 5785 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
= 940 142
imp 5803 89
all 5804
imp 5805 89
spec 196 127 1908
= 5678 142
imp 5808 89
all 5809
imp 5810 89
= 940 529
imp 5812 89
all 5813
imp 5814 89
+ 1165 1
= 5816 688
imp 5817 89
all 5818
imp 5819 89
= 2881 5
imp 5821 89
all 5822
imp 5823 89
= 5816 5
imp 5825 89
all 5826
imp 5827 89
imp 5824 5828
imp 5820 5829
s 688
+ 5831 1
= 5832 17
imp 5833 89
all 5834
imp 5835 89
= 5832 5
imp 5837 89
all 5838
imp 5839 89
imp 123 5840
imp 5836 5841
all 5842
spec 140 412 1908
spec 5843 142 5844
spec 5830 127 5845
= 7 688
imp 5847 89
all 5848
imp 5849 89
+ 2144 51
s 5851
+ 5852 1
= 5853 5
imp 5854 89
all 5855
imp 5856 89
+ 1535 51
s 1535
+ 5859 1
= 5860 2144
imp 5861 89
all 5862
imp 5863 89
s 2144
+ 5865 1
* 338 127
= 5866 5867
imp 5868 89
all 5869
imp 5870 89
+ 5867 5
= 5853 5872
imp 5873 89
all 5874
imp 5875 89
imp 283 5876
imp 5871 5877
s 5867
+ 5879 1
= 5880 2751
imp 5881 89
all 5882
imp 5883 89
+ 5867 17
s 5885
+ 5886 1
+ 2751 5
= 5887 5888
imp 5889 89
all 5890
imp 5891 89
imp 123 5892
imp 5884 5893
all 5894
s 2751
+ 5896 1
= 5897 127
imp 5898 89
all 5899
imp 5900 89
+ 2751 17
s 5902
+ 5903 1
= 5904 150
imp 5905 89
all 5906
imp 5907 89
imp 123 5908
imp 5901 5909
all 5910
all 5911
spec 1592 353 1908
spec 5912 1535 5913
spec 5895 51 5914
spec 5878 51 5915
= 7 5867
imp 5917 89
all 5918
imp 5919 89
* 1 338
* 5 338
= 5922 1
+ 1 1
= 1 1535
= 1535 1
* 2279 5
= 5927 1
+ 1446 1446
= 5929 1
+ 1 55
+ 5 1446
= 5932 8
spec 56 1 1908
refl 5931
law 5935
subst 5933 55 1 5934 5936
+ 1 1446
= 5929 5938
refl 2302
law 5940
subst 5939 55 1 5934 5941
subst 5930 5931 5924 5937 5942
spec 2303 1 2310
subst 5928 2302 5924 5943 5944
= 1535 64
refl 353
law 5947
subst 5946 338 2279 2330 5948
subst 5926 2301 5924 5945 5949
subst 5925 353 5924 5950 5948
* 1 2279
* 5 2279
= 5953 1
+ 52 52
* 5 51
+ 5956 5956
= 5957 1
+ 1 52
+ 5 5956
= 5960 8
spec 53 1 1908
refl 5959
law 5963
subst 5961 52 1 5962 5964
+ 1 5956
= 5957 5966
refl 5955
law 5968
subst 5967 52 1 5962 5969
subst 5958 5959 5924 5965 5970
* 5 275
+ 5956 59
= 5972 5973
spec 73 51 4627
spec 5974 51 5975
subst 5954 5955 5924 5971 5976
= 5922 59
refl 5921
law 5979
subst 5978 338 2279 2330 5980
subst 5923 5952 5924 5977 5981
subst 5923 5924 353 5951 5982
* 17 338
s 5984
+ 5985 1
= 5986 5
imp 5987 89
all 5988
imp 5989 89
= 5984 1
= 1 2144
= 2144 1
* 2279 17
= 5994 1
* 51 17
+ 5996 5996
= 5997 1
+ 17 5996
= 5999 25
spec 56 5 1908
refl 5932
law 6002
subst 6000 1446 5 6001 6003
+ 1 5996
= 5997 6005
refl 5929
law 6007
subst 6006 1446 5 6001 6008
subst 5998 5932 4442 6004 6009
spec 2303 5 2310
subst 5995 5929 4442 6010 6011
= 2144 265
refl 1535
law 6014
subst 6013 338 2279 2330 6015
subst 5993 5927 4442 6012 6016
subst 5992 1535 4442 6017 6015
* 17 2279
= 6019 1
* 17 51
+ 6021 6021
= 6022 1
+ 17 6021
= 6024 25
spec 53 5 1908
refl 5960
law 6027
subst 6025 5956 5 6026 6028
+ 1 6021
= 6022 6030
refl 5957
law 6032
subst 6031 5956 5 6026 6033
subst 6023 5960 4442 6029 6034
* 17 275
+ 6021 70
= 6036 6037
spec 4576 51 4577
spec 6038 51 6039
subst 6020 5957 4442 6035 6040
= 5984 70
refl 5922
law 6043
subst 6042 338 2279 2330 6044
subst 5991 5953 4442 6041 6045
subst 5991 4442 1535 6018 6046
= 5986 163
imp 6048 89
all 6049
imp 6050 89
imp 802 6051
imp 352 6052
imp 635 6053
= 980 142
imp 6055 89
all 6056
imp 6057 89
s 1137
+ 6059 1
= 6060 556
imp 6061 89
all 6062
imp 6063 89
imp 123 6064
imp 279 6065
imp 6058 6066
all 6067
spec 956 1 1908
spec 955 5 6069
spec 6068 338 6070
spec 6054 338 6071
imp 136 89
imp 6073 434
spec 620 5 1908
spec 6074 1 6075
mp 215 6076 1908
mp 618 6072 6077
mp 352 6078 2718
spec 107 338 1908
mp 387 6079 6080
subst 5990 5922 1535 6047 6081
subst 5920 5921 353 5983 6082
mp 5864 5916 6083
spec 107 51 1908
mp 3206 6084 6085
subst 5857 5858 142 1908 6086
subst 5850 388 127 1908 6087
mp 5815 5846 6088
+ 726 1
= 6090 726
imp 6091 89
all 6092
imp 6093 89
* 939 939
= 3763 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
= 2223 726
imp 6103 89
all 6104
imp 6105 89
= 2251 1796
imp 6107 89
all 6108
imp 6109 89
= 881 1796
imp 6111 89
all 6112
imp 6113 89
s 1796
+ 6115 1
= 6116 875
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
imp 6123 5824
imp 6110 6124
= 971 1795
imp 6126 89
all 6127
imp 6128 89
= 881 1795
imp 6130 89
all 6131
imp 6132 89
s 1795
+ 6134 1
= 6135 875
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
imp 6142 123
imp 6129 6143
all 6144
spec 991 260 1908
spec 6145 142 6146
spec 6125 127 6147
+ 1797 1
= 6149 726
imp 6150 89
all 6151
imp 6152 89
= 2223 1797
imp 6154 89
all 6155
imp 6156 89
= 2251 2532
imp 6158 89
all 6159
imp 6160 89
+ 2532 1
= 6162 5
imp 6163 89
all 6164
imp 6165 89
= 2251 5
imp 6167 89
all 6168
imp 6169 89
imp 6166 6170
imp 6161 6171
= 2488 17
imp 6173 89
all 6174
imp 6175 89
= 2488 5
imp 6177 89
all 6178
imp 6179 89
imp 123 6180
imp 6176 6181
all 6182
spec 140 726 1908
spec 6183 2198 6184
spec 6172 260 6185
= 2468 2198
spec 6155 1796 1908
= 1 1797
subst 6189 2198 2468 2480 2212
mp 6187 6188 6190
intro 6191
mp 6157 6186 6192
= 2198 260
= 1797 1
imp 6195 6166
spec 125 2198 1908
spec 6196 260 6197
mp 6194 6198 1908
mp 6153 6193 6199
mp 6106 6148 6200
spec 888 127 1908
mp 6102 6201 6202
mp 5811 6089 6203
mp 5806 5807 6204
intro 6205
dne 6206
= 2071 1633
+ 2035 252
= 6209 250
= 688 304
imp 6211 1638
imp 6212 89
imp 6213 89
imp 6210 6214
imp 6215 89
imp 6216 89
imp 6208 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
+ 5581 51
= 59 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 1350
all 6231
= 6226 250
= 17 252
imp 6234 89
imp 6233 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
+ 18 51
* 6243 1
= 6244 260
+ 529 142
+ 6246 51
= 59 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 330
all 6252
+ 588 51
* 6254 5
= 6255 252
= 6247 250
imp 6257 1465
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6256 6265
imp 6253 6266
+ 688 529
+ 6268 51
= 59 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 330
all 6274
* 6226 5
= 6276 252
= 6269 250
imp 6278 1465
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6277 6286
imp 6275 6287
all 6288
spec 1477 6243 1908
spec 6289 1 6290
spec 6267 127 6291
mp 6232 6292 1908
= 1 726
imp 4237 89
all 6295
= 367 0
imp 6297 89
spec 213 367 1908
= 0 367
= 275 367
imp 6301 89
all 6302
imp 6303 89
spec 2709 367 2710
+ 51 366
= 6306 367
spec 6302 366 1908
= 6306 1
= 1 367
subst 6310 367 4022 4263 4260
= 6306 275
refl 6306
law 6313
subst 6312 366 4021 4258 6314
subst 6309 4022 367 6311 6315
mp 6307 6308 6316
intro 6317
mp 6304 6305 6318
subst 6310 367 0 1908 4260
mp 6300 6319 6320
intro 6321
mp 6298 6299 6322
= 726 6255
* 726 208
* 6255 208
= 6325 6326
* 1796 208
* 6226 17
* 6329 208
= 6328 6330
= 1796 6329
imp 6331 6332
* 1795 208
= 6334 236
= 1795 5
imp 6335 6336
all 6337
spec 244 726 1908
spec 6338 6255 6339
spec 6333 1 6340
* 1796 1
* 6329 1
= 6342 6343
* 1796 367
= 6345 1
* 367 726
* 6255 367
* 367 1796
= 6349 1
* 367 6255
* 367 6329
= 6352 1
+ 3818 3818
+ 3818 6354
+ 3818 6355
+ 3817 6356
+ 3817 6357
+ 3817 6358
+ 3817 6359
+ 5 6360
+ 5 6361
+ 5 6362
+ 5 6363
* 6329 367
= 1 6365
= 6365 1
+ 5 3819
* 6368 4022
+ 1334 1329
+ 17 6370
* 6371 4022
= 6372 1
+ 5 4442
+ 5 6374
+ 6375 6360
+ 17 4445
+ 17 6377
+ 1329 1329
+ 1329 6379
+ 1329 6380
+ 1334 6381
+ 1334 6382
+ 1334 6383
+ 1334 6384
+ 6378 6385
= 6386 1
+ 6374 6360
+ 5 6388
+ 6377 6385
+ 17 6390
= 6391 25
= 6390 1
+ 4442 6360
+ 5 6394
+ 4445 6385
+ 17 6396
= 6397 25
+ 4445 1
+ 17 25
= 6399 6400
+ 127 8
= 174 6402
all 6403
spec 23 5 1908
spec 6404 5 6405
spec 6401 6360 6406
refl 6395
law 6408
subst 6398 6394 6362 6407 6409
+ 6377 1
+ 17 6399
= 6411 6412
spec 6404 4442 6405
spec 6413 6360 6414
subst 6393 6395 6363 6410 6415
refl 6389
law 6417
subst 6392 6388 6363 6416 6418
+ 6378 1
+ 17 6411
= 6420 6421
spec 6404 6374 6405
spec 6422 6360 6423
subst 6387 6389 6364 6419 6424
* 5 4022
* 3819 4022
+ 6426 6427
* 17 4022
* 6370 4022
+ 6429 6430
= 6431 1
+ 6375 6427
+ 6378 6430
= 6434 6420
= 6430 1
+ 3817 4272
+ 3817 6437
+ 6438 6356
+ 1334 1334
+ 1334 6440
+ 1334 6441
+ 6442 6381
= 6443 1
+ 6437 6356
+ 3817 6445
+ 6441 6381
+ 1334 6447
= 6448 3887
= 6447 1
+ 4272 6356
+ 3817 6451
+ 6440 6381
+ 1334 6453
= 6454 3887
+ 6440 1
+ 1334 3887
= 6456 6457
+ 3965 5
+ 6459 1
= 6460 3966
all 6461
spec 23 3817 1908
spec 6462 3817 6463
spec 6458 6356 6464
refl 6452
law 6466
subst 6455 6451 6358 6465 6467
+ 6441 1
+ 1334 6456
= 6469 6470
spec 6462 4272 6463
spec 6471 6356 6472
subst 6450 6452 6359 6468 6473
refl 6446
law 6475
subst 6449 6445 6359 6474 6476
+ 6442 1
+ 1334 6469
= 6478 6479
spec 6462 6437 6463
spec 6480 6356 6481
subst 6444 6446 6360 6477 6482
* 3817 4022
* 3818 4022
+ 6484 6485
* 1334 4022
* 1329 4022
+ 6487 6488
= 6489 1
+ 6438 6485
+ 6442 6488
= 6492 6478
= 6488 1
* 3818 51
* 3818 4021
+ 6495 6496
* 1329 51
* 1329 4021
+ 6498 6499
= 6500 1
+ 3818 6496
+ 1329 6499
= 6503 3846
= 6499 1
* 3818 2279
+ 6495 6506
* 1329 2279
+ 6498 6508
= 6509 1
+ 3818 6506
+ 1329 6508
= 6512 3846
= 6508 1
+ 6495 6495
+ 6498 6498
= 6516 1
+ 3818 6495
+ 1329 6498
= 6519 3846
spec 53 3818 1908
refl 6518
law 6522
subst 6520 6495 3818 6521 6523
+ 1 6498
= 6516 6525
refl 6515
law 6527
subst 6526 6495 3818 6521 6528
subst 6517 6518 6354 6524 6529
* 1329 275
* 1329 1
+ 6498 6532
= 6531 6533
* 3857 8
* 3857 5
* 3857 1
+ 6536 6537
= 6535 6538
all 6539
spec 74 3818 1908
spec 6540 51 6541
spec 6534 51 6542
subst 6514 6515 6354 6530 6543
refl 6511
law 6545
subst 6513 6506 6354 6544 6546
+ 1 6508
= 6509 6548
refl 6507
law 6550
subst 6549 6495 3818 6521 6551
subst 6510 6511 6355 6547 6552
spec 6534 2279 6542
subst 6505 6507 6355 6553 6554
refl 6502
law 6556
subst 6504 6496 6355 6555 6557
+ 1 6499
= 6500 6559
refl 6497
law 6561
subst 6560 6495 3818 6521 6562
subst 6501 6502 6356 6558 6563
spec 6534 4021 6542
subst 6494 6497 6356 6564 6565
refl 6491
law 6567
subst 6493 6485 6356 6566 6568
+ 1 6488
= 6489 6570
= 6487 1
* 3817 51
* 3817 4021
+ 6573 6574
* 1334 51
* 1334 4021
+ 6576 6577
= 6578 1
+ 3817 6574
+ 1334 6577
= 6581 3887
= 6577 1
* 3817 2279
+ 6573 6584
* 1334 2279
+ 6576 6586
= 6587 1
+ 3817 6584
+ 1334 6586
= 6590 3887
= 6586 1
+ 6573 6573
+ 6576 6576
= 6594 1
+ 3817 6573
+ 1334 6576
= 6597 3887
spec 53 3817 1908
refl 6596
law 6600
subst 6598 6573 3817 6599 6601
+ 1 6576
= 6594 6603
refl 6593
law 6605
subst 6604 6573 3817 6599 6606
subst 6595 6596 4272 6602 6607
* 1334 275
+ 6576 4323
= 6609 6610
* 3965 8
* 3965 5
* 3965 1
+ 6613 6614
= 6612 6615
all 6616
spec 74 3817 1908
spec 6617 51 6618
spec 6611 51 6619
subst 6592 6593 4272 6608 6620
refl 6589
law 6622
subst 6591 6584 4272 6621 6623
+ 1 6586
= 6587 6625
refl 6585
law 6627
subst 6626 6573 3817 6599 6628
subst 6588 6589 6437 6624 6629
spec 6611 2279 6619
subst 6583 6585 6437 6630 6631
refl 6580
law 6633
subst 6582 6574 6437 6632 6634
+ 1 6577
= 6578 6636
refl 6575
law 6638
subst 6637 6573 3817 6599 6639
subst 6579 6580 6438 6635 6640
spec 6611 4021 6619
subst 6572 6575 6438 6641 6642
refl 6486
law 6644
subst 6571 6484 6438 6643 6645
subst 6490 6491 6439 6569 6646
* 6370 1
+ 4323 6532
= 6648 6649
* 6459 1
+ 6614 59
= 6651 6652
all 6653
spec 80 3817 1908
spec 6654 3818 6655
spec 6650 4022 6656
subst 6436 6486 6439 6647 6657
subst 6436 6439 6360 6483 6658
refl 6433
law 6660
subst 6435 6427 6360 6659 6661
+ 1 6430
= 6431 6663
= 6429 1
* 5 4021
+ 5956 6666
* 17 4021
+ 6021 6668
= 6669 1
+ 5 6666
+ 17 6668
= 6672 25
= 6668 1
+ 5956 5953
+ 6021 6019
= 6676 1
+ 5 5953
+ 17 6019
= 6679 25
refl 6678
law 6681
subst 6680 5953 4442 6041 6682
+ 1 6019
= 6676 6684
refl 6675
law 6686
subst 6685 5956 5 6026 6687
subst 6677 6678 6374 6683 6688
spec 6038 2279 6039
subst 6674 6675 6374 6689 6690
refl 6671
law 6692
subst 6673 6666 6374 6691 6693
+ 1 6668
= 6669 6695
refl 6667
law 6697
subst 6696 5956 5 6026 6698
subst 6670 6671 6375 6694 6699
spec 6038 4021 6039
subst 6665 6667 6375 6700 6701
refl 6428
law 6703
subst 6664 6426 6375 6702 6704
subst 6432 6433 6376 6662 6705
* 6371 1
+ 70 6648
= 6707 6708
spec 4607 3819 4608
spec 6709 4022 6710
subst 6373 6428 6376 6706 6711
subst 6373 6376 6364 6425 6712
* 6368 367
* 6371 367
= 6715 6707
refl 6714
law 6717
subst 6716 367 4022 4263 6718
* 1 367
= 6365 6720
= 6329 1
+ 51 532
* 6723 5
+ 51 5620
* 6725 17
= 6726 1
* 532 5
+ 1446 6728
* 5620 17
+ 5996 6730
= 6731 1
+ 5 6728
+ 17 6730
= 6734 25
= 6730 1
+ 69 163
+ 1137 161
= 6738 1
+ 3817 163
+ 1334 161
= 6741 3887
refl 6740
law 6743
subst 6742 163 3818 3929 6744
+ 1 161
= 6738 6746
refl 6737
law 6748
subst 6747 69 3817 3906 6749
subst 6739 6740 3819 6745 6750
* 5620 1
+ 456 558
= 6752 6753
* 5633 1
+ 558 59
= 6755 6756
all 6757
spec 80 17 1908
spec 6758 127 6759
spec 6754 5 6760
subst 6736 6737 3819 6751 6761
refl 6733
law 6763
subst 6735 6728 3819 6762 6764
+ 1 6730
= 6731 6766
refl 6729
law 6768
subst 6767 1446 5 6001 6769
subst 6732 6733 6368 6765 6770
* 6725 1
+ 55 6752
= 6772 6773
spec 2308 532 2309
spec 6774 5 6775
subst 6727 6729 6368 6771 6776
= 6329 265
= 6226 1
+ 532 51
+ 5620 51
= 6781 1
+ 51 127
+ 17 6783
+ 127 275
+ 51 128
= 6785 6786
spec 5598 51 5599
spec 6787 127 6788
+ 127 51
+ 17 6790
+ 142 51
+ 127 6792
= 6793 128
spec 5605 51 5606
refl 6791
law 6796
subst 6794 6790 6783 6795 6797
spec 5632 51 5638
subst 6782 6791 6784 6798 6799
subst 6782 6784 6723 6789 6800
+ 1 51
= 6226 6802
refl 6254
law 6804
subst 6803 588 532 5649 6805
subst 6779 6780 6723 6801 6806
refl 6255
law 6808
subst 6778 6254 6723 6807 6809
subst 6722 6724 6368 6777 6810
refl 6348
law 6812
subst 6721 6255 6368 6811 6813
subst 6367 6714 6369 6719 6814
subst 6367 6369 6364 6713 6815
subst 6366 6348 6364 6816 6813
* 4022 6368
* 4022 6371
= 6819 1
+ 3817 6355
+ 3817 6821
+ 3817 6822
+ 5 6823
+ 5 6824
+ 5 6825
+ 6368 6826
+ 1334 6380
+ 1334 6828
+ 1334 6829
+ 17 6830
+ 17 6831
+ 17 6832
+ 6371 6833
= 6834 1
+ 3819 6826
+ 5 6836
+ 6370 6833
+ 17 6838
= 6839 25
= 6838 1
+ 5 6359
+ 5 6842
+ 5 6843
+ 3817 6844
+ 17 6384
+ 17 6846
+ 17 6847
+ 1334 6848
= 6849 1
+ 3817 6843
+ 5 6851
+ 1334 6847
+ 17 6853
= 6854 25
= 6853 1
+ 3817 6842
+ 5 6857
+ 1334 6846
+ 17 6859
= 6860 25
+ 1334 25
+ 17 3887
= 6862 6863
spec 3970 5 3971
spec 6864 6359 6865
refl 6858
law 6867
subst 6861 6857 6361 6866 6868
spec 6864 6842 6865
subst 6856 6858 6362 6869 6870
refl 6852
law 6872
subst 6855 6851 6362 6871 6873
spec 6864 6843 6865
subst 6850 6852 6363 6874 6875
+ 3818 6826
+ 3817 6877
+ 1329 6833
+ 1334 6879
= 6880 3887
= 6879 1
+ 3818 6825
+ 5 6883
+ 1329 6832
+ 17 6885
= 6886 25
= 6885 1
+ 3818 6824
+ 5 6889
+ 1329 6831
+ 17 6891
= 6892 25
= 6891 1
+ 3818 6823
+ 5 6895
+ 1329 6830
+ 17 6897
= 6898 25
= 6897 1
+ 3818 6822
+ 3817 6901
+ 1329 6829
+ 1334 6903
= 6904 3887
= 6903 1
+ 3818 6821
+ 3817 6907
+ 1329 6828
+ 1334 6909
= 6910 3887
+ 1329 3887
+ 1334 3846
= 6912 6913
spec 3862 3817 3863
spec 6914 6355 6915
refl 6908
law 6917
subst 6911 6907 6357 6916 6918
spec 6914 6821 6915
subst 6906 6908 6358 6919 6920
refl 6902
law 6922
subst 6905 6901 6358 6921 6923
spec 6914 6822 6915
subst 6900 6902 6359 6924 6925
refl 6896
law 6927
subst 6899 6895 6359 6926 6928
+ 1329 25
+ 17 3846
= 6930 6931
spec 3862 5 3863
spec 6932 6823 6933
subst 6894 6896 6842 6929 6934
refl 6890
law 6936
subst 6893 6889 6842 6935 6937
spec 6932 6824 6933
subst 6888 6890 6843 6938 6939
refl 6884
law 6941
subst 6887 6883 6843 6940 6942
spec 6932 6825 6933
subst 6882 6884 6844 6943 6944
refl 6878
law 6946
subst 6881 6877 6844 6945 6947
+ 6370 1
= 6949 6913
spec 6462 3818 6463
spec 6950 6826 6951
subst 6841 6878 6845 6948 6952
subst 6841 6845 6363 6876 6953
refl 6837
law 6955
subst 6840 6836 6363 6954 6956
+ 6371 1
+ 17 6949
= 6958 6959
spec 6404 3819 6405
spec 6960 6826 6961
subst 6835 6837 6364 6957 6962
* 51 6368
* 4021 6368
+ 6964 6965
* 51 6371
* 4021 6371
+ 6967 6968
= 6969 1
+ 6368 6965
+ 6371 6968
= 6972 6958
= 6968 1
+ 3817 6354
+ 3817 6975
+ 5 6976
+ 5 6977
+ 6368 6978
+ 1334 6379
+ 1334 6980
+ 17 6981
+ 17 6982
+ 6371 6983
= 6984 1
+ 3819 6978
+ 5 6986
+ 6370 6983
+ 17 6988
= 6989 25
= 6988 1
+ 5 6822
+ 5 6992
+ 3817 6993
+ 17 6829
+ 17 6995
+ 1334 6996
= 6997 1
+ 3817 6992
+ 5 6999
+ 1334 6995
+ 17 7001
= 7002 25
spec 6864 6822 6865
refl 7000
law 7005
subst 7003 6999 6824 7004 7006
spec 6864 6992 6865
subst 6998 7000 6825 7007 7008
+ 3818 6978
+ 3817 7010
+ 1329 6983
+ 1334 7012
= 7013 3887
= 7012 1
+ 3818 6977
+ 5 7016
+ 1329 6982
+ 17 7018
= 7019 25
= 7018 1
+ 3818 6976
+ 5 7022
+ 1329 6981
+ 17 7024
= 7025 25
= 7024 1
+ 3818 6975
+ 3817 7028
+ 1329 6980
+ 1334 7030
= 7031 3887
spec 6914 6354 6915
refl 7029
law 7034
subst 7032 7028 6821 7033 7035
spec 6914 6975 6915
subst 7027 7029 6822 7036 7037
refl 7023
law 7039
subst 7026 7022 6822 7038 7040
spec 6932 6976 6933
subst 7021 7023 6992 7041 7042
refl 7017
law 7044
subst 7020 7016 6992 7043 7045
spec 6932 6977 6933
subst 7015 7017 6993 7046 7047
refl 7011
law 7049
subst 7014 7010 6993 7048 7050
spec 6950 6978 6951
subst 6991 7011 6994 7051 7052
subst 6991 6994 6825 7009 7053
refl 6987
law 7055
subst 6990 6986 6825 7054 7056
spec 6960 6978 6961
subst 6985 6987 6826 7057 7058
* 2279 6368
+ 6964 7060
* 2279 6371
+ 6967 7062
= 7063 1
+ 6368 7060
+ 6371 7062
= 7066 6958
= 7062 1
+ 6368 6368
+ 6371 6371
= 7070 1
+ 3819 6368
+ 5 7072
+ 6370 6371
+ 17 7074
= 7075 25
= 7074 1
+ 5 6975
+ 3817 7078
spec 6864 6975 6865
+ 3818 6368
+ 3817 7081
+ 1329 6371
+ 1334 7083
= 7084 3887
= 7083 1
+ 3818 3819
+ 5 7087
+ 1329 6370
+ 17 7089
= 7090 25
spec 6914 3818 6915
refl 7088
law 7093
subst 7091 7087 6975 7092 7094
spec 6932 3819 6933
subst 7086 7088 7078 7095 7096
refl 7082
law 7098
subst 7085 7081 7078 7097 7099
spec 6950 6368 6951
subst 7077 7082 7079 7100 7101
subst 7077 7079 6977 7080 7102
refl 7073
law 7104
subst 7076 7072 6977 7103 7105
spec 6960 6368 6961
subst 7071 7073 6978 7106 7107
+ 6964 6964
+ 6967 6967
= 7110 1
+ 6368 6964
+ 6371 6967
= 7113 6958
= 6967 1
* 51 3819
+ 1446 7116
* 51 6370
+ 5996 7118
= 7119 1
+ 5 7116
+ 17 7118
= 7122 25
= 7118 1
* 51 3818
+ 4362 7125
* 51 1334
* 51 1329
+ 7127 7128
= 7129 1
+ 3817 7125
+ 1334 7128
= 7132 3887
spec 56 3818 1908
refl 7131
law 7135
subst 7133 7125 3818 7134 7136
+ 1 7128
= 7129 7138
spec 56 3817 1908
refl 7126
law 7141
subst 7139 4362 3817 7140 7142
subst 7130 7131 3819 7137 7143
* 51 3887
+ 7127 55
= 7145 7146
spec 4819 3817 4820
spec 7147 3818 7148
subst 7124 7126 3819 7144 7149
refl 7121
law 7151
subst 7123 7116 3819 7150 7152
+ 1 7118
= 7119 7154
refl 7117
law 7156
subst 7155 1446 5 6001 7157
subst 7120 7121 6368 7153 7158
* 51 25
+ 5996 55
= 7160 7161
spec 4819 5 4820
spec 7162 3819 7163
subst 7115 7117 6368 7159 7164
refl 7112
law 7166
subst 7114 6964 6368 7165 7167
+ 1 6967
= 7110 7169
refl 7109
law 7171
subst 7170 6964 6368 7165 7172
subst 7111 7112 7069 7168 7173
spec 2303 6368 2310
subst 7068 7109 7069 7174 7175
subst 7068 7069 6978 7108 7176
refl 7065
law 7178
subst 7067 7060 6978 7177 7179
+ 1 7062
= 7063 7181
refl 7061
law 7183
subst 7182 6964 6368 7165 7184
subst 7064 7065 6979 7180 7185
spec 4078 6368 4079
subst 6974 7061 6979 7186 7187
subst 6974 6979 6826 7059 7188
refl 6971
law 7190
subst 6973 6965 6826 7189 7191
+ 1 6968
= 6969 7193
refl 6966
law 7195
subst 7194 6964 6368 7165 7196
subst 6970 6971 6827 7192 7197
spec 4093 6368 4094
subst 6820 6966 6827 7198 7199
subst 6820 6827 6364 6963 7200
* 4022 6255
* 4022 6329
= 7203 4091
refl 7202
law 7205
subst 7204 6255 6368 6811 7206
* 1 6329
= 6352 7208
refl 6351
law 7210
subst 7209 367 4022 4263 7211
subst 6353 7202 6818 7207 7212
subst 6353 6818 6364 7201 7213
subst 6353 6364 6348 6817 7214
+ 1795 6347
+ 1795 6351
= 7216 7217
+ 1 6349
+ 1 6352
= 7219 7220
= 6349 6352
imp 7221 7222
* 367 1795
+ 1 7224
= 7225 13
= 7224 5
imp 7226 7227
all 7228
spec 46 6347 1908
spec 7229 6351 7230
spec 7223 1795 7231
+ 2356 6349
= 7233 1
+ 1795 2356
+ 2356 2650
= 7236 1
= 2651 1
= 1795 1
* 5851 5851
+ 5867 51
* 7241 7241
= 7242 1
* 338 150
+ 7244 51
* 7245 7245
* 338 148
+ 7247 51
* 7248 7248
= 7249 1
+ 127 150
+ 7251 51
* 7252 5
* 367 7253
+ 7242 7254
+ 142 148
+ 7256 51
* 7257 17
* 367 7258
+ 252 7259
+ 2356 6352
= 7260 7261
+ 2751 51
= 1 7263
refl 7241
law 7265
subst 7264 7241 688 1908 7266
+ 143 51
* 7268 17
* 367 7269
+ 2356 7270
= 7271 7261
= 1 148
refl 150
law 7274
subst 7273 150 17 1908 7275
refl 7217
law 7277
subst 7272 17 150 7276 7278
subst 7262 688 7241 7267 7279
+ 260 260
+ 260 7281
+ 260 7282
+ 127 7283
+ 127 7284
+ 127 7285
+ 127 7286
+ 3818 7287
+ 3818 7288
+ 3818 7289
+ 3818 7290
+ 3818 7291
+ 3818 7292
+ 3818 7293
+ 3818 7294
+ 250 7295
+ 250 7296
+ 250 7297
+ 250 7298
+ 5 7299
+ 5 7300
+ 5 7301
+ 5 7302
+ 51 7303
* 7263 7263
+ 7305 7259
= 1 7306
= 7306 1
+ 51 7287
+ 3818 6356
+ 3818 7310
+ 3818 7311
+ 3818 7312
+ 250 7313
+ 250 7314
+ 250 7315
+ 250 7316
+ 5 7317
+ 5 7318
+ 5 7319
+ 5 7320
+ 7309 7321
+ 726 2214
+ 726 7323
+ 142 7324
+ 142 7325
+ 142 7326
+ 142 7327
+ 51 7328
+ 1329 6381
+ 1329 7330
+ 1329 7331
+ 1329 7332
+ 249 7333
+ 249 7334
+ 249 7335
+ 249 7336
+ 17 7337
+ 17 7338
+ 17 7339
+ 17 7340
+ 7329 7341
= 7342 1
+ 7287 7321
+ 51 7344
+ 7328 7341
+ 51 7346
= 7347 275
= 7346 1
+ 3818 7286
+ 3818 7350
+ 3818 7351
+ 3818 7352
+ 3818 7353
+ 3818 7354
+ 3818 7355
+ 3818 7356
+ 250 7357
+ 250 7358
+ 250 7359
+ 250 7360
+ 5 7361
+ 5 7362
+ 5 7363
+ 5 7364
+ 127 7365
+ 1329 7327
+ 1329 7367
+ 1329 7368
+ 1329 7369
+ 1329 7370
+ 1329 7371
+ 1329 7372
+ 1329 7373
+ 249 7374
+ 249 7375
+ 249 7376
+ 249 7377
+ 17 7378
+ 17 7379
+ 17 7380
+ 17 7381
+ 142 7382
= 7383 1
+ 127 7364
+ 5 7385
+ 142 7381
+ 17 7387
= 7388 25
= 7387 1
+ 127 7363
+ 5 7391
+ 142 7380
+ 17 7393
= 7394 25
= 7393 1
+ 127 7362
+ 5 7397
+ 142 7379
+ 17 7399
= 7400 25
= 7399 1
+ 127 7361
+ 5 7403
+ 142 7378
+ 17 7405
= 7406 25
= 7405 1
+ 127 7360
+ 250 7409
+ 142 7377
+ 249 7411
= 7412 971
= 7411 1
+ 127 7359
+ 250 7415
+ 142 7376
+ 249 7417
= 7418 971
= 7417 1
+ 127 7358
+ 250 7421
+ 142 7375
+ 249 7423
= 7424 971
= 7423 1
+ 127 7357
+ 250 7427
+ 142 7374
+ 249 7429
= 7430 971
= 7429 1
+ 127 7356
+ 3818 7433
+ 142 7373
+ 1329 7435
= 7436 3846
= 7435 1
+ 127 7355
+ 3818 7439
+ 142 7372
+ 1329 7441
= 7442 3846
= 7441 1
+ 127 7354
+ 3818 7445
+ 142 7371
+ 1329 7447
= 7448 3846
= 7447 1
+ 127 7353
+ 3818 7451
+ 142 7370
+ 1329 7453
= 7454 3846
= 7453 1
+ 127 7352
+ 3818 7457
+ 142 7369
+ 1329 7459
= 7460 3846
= 7459 1
+ 127 7351
+ 3818 7463
+ 142 7368
+ 1329 7465
= 7466 3846
= 7465 1
+ 127 7350
+ 3818 7469
+ 142 7367
+ 1329 7471
= 7472 3846
+ 142 3846
+ 1329 143
= 7474 7475
+ 5 5678
= 2228 7477
all 7478
spec 34 127 1908
spec 7479 3818 7480
spec 7476 7286 7481
refl 7470
law 7483
subst 7473 7469 7288 7482 7484
spec 7476 7350 7481
subst 7468 7470 7289 7485 7486
refl 7464
law 7488
subst 7467 7463 7289 7487 7489
spec 7476 7351 7481
subst 7462 7464 7290 7490 7491
refl 7458
law 7493
subst 7461 7457 7290 7492 7494
spec 7476 7352 7481
subst 7456 7458 7291 7495 7496
refl 7452
law 7498
subst 7455 7451 7291 7497 7499
spec 7476 7353 7481
subst 7450 7452 7292 7500 7501
refl 7446
law 7503
subst 7449 7445 7292 7502 7504
spec 7476 7354 7481
subst 7444 7446 7293 7505 7506
refl 7440
law 7508
subst 7443 7439 7293 7507 7509
spec 7476 7355 7481
subst 7438 7440 7294 7510 7511
refl 7434
law 7513
subst 7437 7433 7294 7512 7514
spec 7476 7356 7481
subst 7432 7434 7295 7515 7516
refl 7428
law 7518
subst 7431 7427 7295 7517 7519
+ 142 971
+ 249 143
= 7521 7522
spec 7479 250 7480
spec 7523 7357 7524
subst 7426 7428 7296 7520 7525
refl 7422
law 7527
subst 7425 7421 7296 7526 7528
spec 7523 7358 7524
subst 7420 7422 7297 7529 7530
refl 7416
law 7532
subst 7419 7415 7297 7531 7533
spec 7523 7359 7524
subst 7414 7416 7298 7534 7535
refl 7410
law 7537
subst 7413 7409 7298 7536 7538
spec 7523 7360 7524
subst 7408 7410 7299 7539 7540
refl 7404
law 7542
subst 7407 7403 7299 7541 7543
+ 142 25
+ 17 143
= 7545 7546
spec 7479 5 7480
spec 7547 7361 7548
subst 7402 7404 7300 7544 7549
refl 7398
law 7551
subst 7401 7397 7300 7550 7552
spec 7547 7362 7548
subst 7396 7398 7301 7553 7554
refl 7392
law 7556
subst 7395 7391 7301 7555 7557
spec 7547 7363 7548
subst 7390 7392 7302 7558 7559
refl 7386
law 7561
subst 7389 7385 7302 7560 7562
spec 7547 7364 7548
subst 7384 7386 7303 7563 7564
+ 7286 7321
+ 127 7566
+ 7327 7341
+ 142 7568
= 7569 143
= 7568 1
+ 3818 7285
+ 3818 7572
+ 3818 7573
+ 3818 7574
+ 3818 7575
+ 3818 7576
+ 3818 7577
+ 3818 7578
+ 250 7579
+ 250 7580
+ 250 7581
+ 250 7582
+ 5 7583
+ 5 7584
+ 5 7585
+ 5 7586
+ 127 7587
+ 1329 7326
+ 1329 7589
+ 1329 7590
+ 1329 7591
+ 1329 7592
+ 1329 7593
+ 1329 7594
+ 1329 7595
+ 249 7596
+ 249 7597
+ 249 7598
+ 249 7599
+ 17 7600
+ 17 7601
+ 17 7602
+ 17 7603
+ 142 7604
= 7605 1
+ 127 7586
+ 5 7607
+ 142 7603
+ 17 7609
= 7610 25
= 7609 1
+ 127 7585
+ 5 7613
+ 142 7602
+ 17 7615
= 7616 25
= 7615 1
+ 127 7584
+ 5 7619
+ 142 7601
+ 17 7621
= 7622 25
= 7621 1
+ 127 7583
+ 5 7625
+ 142 7600
+ 17 7627
= 7628 25
= 7627 1
+ 127 7582
+ 250 7631
+ 142 7599
+ 249 7633
= 7634 971
= 7633 1
+ 127 7581
+ 250 7637
+ 142 7598
+ 249 7639
= 7640 971
= 7639 1
+ 127 7580
+ 250 7643
+ 142 7597
+ 249 7645
= 7646 971
= 7645 1
+ 127 7579
+ 250 7649
+ 142 7596
+ 249 7651
= 7652 971
= 7651 1
+ 127 7578
+ 3818 7655
+ 142 7595
+ 1329 7657
= 7658 3846
= 7657 1
+ 127 7577
+ 3818 7661
+ 142 7594
+ 1329 7663
= 7664 3846
= 7663 1
+ 127 7576
+ 3818 7667
+ 142 7593
+ 1329 7669
= 7670 3846
= 7669 1
+ 127 7575
+ 3818 7673
+ 142 7592
+ 1329 7675
= 7676 3846
= 7675 1
+ 127 7574
+ 3818 7679
+ 142 7591
+ 1329 7681
= 7682 3846
= 7681 1
+ 127 7573
+ 3818 7685
+ 142 7590
+ 1329 7687
= 7688 3846
= 7687 1
+ 127 7572
+ 3818 7691
+ 142 7589
+ 1329 7693
= 7694 3846
spec 7476 7285 7481
refl 7692
law 7697
subst 7695 7691 7350 7696 7698
spec 7476 7572 7481
subst 7690 7692 7351 7699 7700
refl 7686
law 7702
subst 7689 7685 7351 7701 7703
spec 7476 7573 7481
subst 7684 7686 7352 7704 7705
refl 7680
law 7707
subst 7683 7679 7352 7706 7708
spec 7476 7574 7481
subst 7678 7680 7353 7709 7710
refl 7674
law 7712
subst 7677 7673 7353 7711 7713
spec 7476 7575 7481
subst 7672 7674 7354 7714 7715
refl 7668
law 7717
subst 7671 7667 7354 7716 7718
spec 7476 7576 7481
subst 7666 7668 7355 7719 7720
refl 7662
law 7722
subst 7665 7661 7355 7721 7723
spec 7476 7577 7481
subst 7660 7662 7356 7724 7725
refl 7656
law 7727
subst 7659 7655 7356 7726 7728
spec 7476 7578 7481
subst 7654 7656 7357 7729 7730
refl 7650
law 7732
subst 7653 7649 7357 7731 7733
spec 7523 7579 7524
subst 7648 7650 7358 7734 7735
refl 7644
law 7737
subst 7647 7643 7358 7736 7738
spec 7523 7580 7524
subst 7642 7644 7359 7739 7740
refl 7638
law 7742
subst 7641 7637 7359 7741 7743
spec 7523 7581 7524
subst 7636 7638 7360 7744 7745
refl 7632
law 7747
subst 7635 7631 7360 7746 7748
spec 7523 7582 7524
subst 7630 7632 7361 7749 7750
refl 7626
law 7752
subst 7629 7625 7361 7751 7753
spec 7547 7583 7548
subst 7624 7626 7362 7754 7755
refl 7620
law 7757
subst 7623 7619 7362 7756 7758
spec 7547 7584 7548
subst 7618 7620 7363 7759 7760
refl 7614
law 7762
subst 7617 7613 7363 7761 7763
spec 7547 7585 7548
subst 7612 7614 7364 7764 7765
refl 7608
law 7767
subst 7611 7607 7364 7766 7768
spec 7547 7586 7548
subst 7606 7608 7365 7769 7770
+ 7285 7321
+ 127 7772
+ 7326 7341
+ 142 7774
= 7775 143
= 7774 1
+ 3818 7284
+ 3818 7778
+ 3818 7779
+ 3818 7780
+ 3818 7781
+ 3818 7782
+ 3818 7783
+ 3818 7784
+ 250 7785
+ 250 7786
+ 250 7787
+ 250 7788
+ 5 7789
+ 5 7790
+ 5 7791
+ 5 7792
+ 127 7793
+ 1329 7325
+ 1329 7795
+ 1329 7796
+ 1329 7797
+ 1329 7798
+ 1329 7799
+ 1329 7800
+ 1329 7801
+ 249 7802
+ 249 7803
+ 249 7804
+ 249 7805
+ 17 7806
+ 17 7807
+ 17 7808
+ 17 7809
+ 142 7810
= 7811 1
+ 127 7792
+ 5 7813
+ 142 7809
+ 17 7815
= 7816 25
= 7815 1
+ 127 7791
+ 5 7819
+ 142 7808
+ 17 7821
= 7822 25
= 7821 1
+ 127 7790
+ 5 7825
+ 142 7807
+ 17 7827
= 7828 25
= 7827 1
+ 127 7789
+ 5 7831
+ 142 7806
+ 17 7833
= 7834 25
= 7833 1
+ 127 7788
+ 250 7837
+ 142 7805
+ 249 7839
= 7840 971
= 7839 1
+ 127 7787
+ 250 7843
+ 142 7804
+ 249 7845
= 7846 971
= 7845 1
+ 127 7786
+ 250 7849
+ 142 7803
+ 249 7851
= 7852 971
= 7851 1
+ 127 7785
+ 250 7855
+ 142 7802
+ 249 7857
= 7858 971
= 7857 1
+ 127 7784
+ 3818 7861
+ 142 7801
+ 1329 7863
= 7864 3846
= 7863 1
+ 127 7783
+ 3818 7867
+ 142 7800
+ 1329 7869
= 7870 3846
= 7869 1
+ 127 7782
+ 3818 7873
+ 142 7799
+ 1329 7875
= 7876 3846
= 7875 1
+ 127 7781
+ 3818 7879
+ 142 7798
+ 1329 7881
= 7882 3846
= 7881 1
+ 127 7780
+ 3818 7885
+ 142 7797
+ 1329 7887
= 7888 3846
= 7887 1
+ 127 7779
+ 3818 7891
+ 142 7796
+ 1329 7893
= 7894 3846
= 7893 1
+ 127 7778
+ 3818 7897
+ 142 7795
+ 1329 7899
= 7900 3846
spec 7476 7284 7481
refl 7898
law 7903
subst 7901 7897 7572 7902 7904
spec 7476 7778 7481
subst 7896 7898 7573 7905 7906
refl 7892
law 7908
subst 7895 7891 7573 7907 7909
spec 7476 7779 7481
subst 7890 7892 7574 7910 7911
refl 7886
law 7913
subst 7889 7885 7574 7912 7914
spec 7476 7780 7481
subst 7884 7886 7575 7915 7916
refl 7880
law 7918
subst 7883 7879 7575 7917 7919
spec 7476 7781 7481
subst 7878 7880 7576 7920 7921
refl 7874
law 7923
subst 7877 7873 7576 7922 7924
spec 7476 7782 7481
subst 7872 7874 7577 7925 7926
refl 7868
law 7928
subst 7871 7867 7577 7927 7929
spec 7476 7783 7481
subst 7866 7868 7578 7930 7931
refl 7862
law 7933
subst 7865 7861 7578 7932 7934
spec 7476 7784 7481
subst 7860 7862 7579 7935 7936
refl 7856
law 7938
subst 7859 7855 7579 7937 7939
spec 7523 7785 7524
subst 7854 7856 7580 7940 7941
refl 7850
law 7943
subst 7853 7849 7580 7942 7944
spec 7523 7786 7524
subst 7848 7850 7581 7945 7946
refl 7844
law 7948
subst 7847 7843 7581 7947 7949
spec 7523 7787 7524
subst 7842 7844 7582 7950 7951
refl 7838
law 7953
subst 7841 7837 7582 7952 7954
spec 7523 7788 7524
subst 7836 7838 7583 7955 7956
refl 7832
law 7958
subst 7835 7831 7583 7957 7959
spec 7547 7789 7548
subst 7830 7832 7584 7960 7961
refl 7826
law 7963
subst 7829 7825 7584 7962 7964
spec 7547 7790 7548
subst 7824 7826 7585 7965 7966
refl 7820
law 7968
subst 7823 7819 7585 7967 7969
spec 7547 7791 7548
subst 7818 7820 7586 7970 7971
refl 7814
law 7973
subst 7817 7813 7586 7972 7974
spec 7547 7792 7548
subst 7812 7814 7587 7975 7976
+ 7284 7321
+ 127 7978
+ 7325 7341
+ 142 7980
= 7981 143
= 7980 1
+ 3818 7283
+ 3818 7984
+ 3818 7985
+ 3818 7986
+ 3818 7987
+ 3818 7988
+ 3818 7989
+ 3818 7990
+ 250 7991
+ 250 7992
+ 250 7993
+ 250 7994
+ 5 7995
+ 5 7996
+ 5 7997
+ 5 7998
+ 127 7999
+ 1329 7324
+ 1329 8001
+ 1329 8002
+ 1329 8003
+ 1329 8004
+ 1329 8005
+ 1329 8006
+ 1329 8007
+ 249 8008
+ 249 8009
+ 249 8010
+ 249 8011
+ 17 8012
+ 17 8013
+ 17 8014
+ 17 8015
+ 142 8016
= 8017 1
+ 127 7998
+ 5 8019
+ 142 8015
+ 17 8021
= 8022 25
= 8021 1
+ 127 7997
+ 5 8025
+ 142 8014
+ 17 8027
= 8028 25
= 8027 1
+ 127 7996
+ 5 8031
+ 142 8013
+ 17 8033
= 8034 25
= 8033 1
+ 127 7995
+ 5 8037
+ 142 8012
+ 17 8039
= 8040 25
= 8039 1
+ 127 7994
+ 250 8043
+ 142 8011
+ 249 8045
= 8046 971
= 8045 1
+ 127 7993
+ 250 8049
+ 142 8010
+ 249 8051
= 8052 971
= 8051 1
+ 127 7992
+ 250 8055
+ 142 8009
+ 249 8057
= 8058 971
= 8057 1
+ 127 7991
+ 250 8061
+ 142 8008
+ 249 8063
= 8064 971
= 8063 1
+ 127 7990
+ 3818 8067
+ 142 8007
+ 1329 8069
= 8070 3846
= 8069 1
+ 127 7989
+ 3818 8073
+ 142 8006
+ 1329 8075
= 8076 3846
= 8075 1
+ 127 7988
+ 3818 8079
+ 142 8005
+ 1329 8081
= 8082 3846
= 8081 1
+ 127 7987
+ 3818 8085
+ 142 8004
+ 1329 8087
= 8088 3846
= 8087 1
+ 127 7986
+ 3818 8091
+ 142 8003
+ 1329 8093
= 8094 3846
= 8093 1
+ 127 7985
+ 3818 8097
+ 142 8002
+ 1329 8099
= 8100 3846
= 8099 1
+ 127 7984
+ 3818 8103
+ 142 8001
+ 1329 8105
= 8106 3846
spec 7476 7283 7481
refl 8104
law 8109
subst 8107 8103 7778 8108 8110
spec 7476 7984 7481
subst 8102 8104 7779 8111 8112
refl 8098
law 8114
subst 8101 8097 7779 8113 8115
spec 7476 7985 7481
subst 8096 8098 7780 8116 8117
refl 8092
law 8119
subst 8095 8091 7780 8118 8120
spec 7476 7986 7481
subst 8090 8092 7781 8121 8122
refl 8086
law 8124
subst 8089 8085 7781 8123 8125
spec 7476 7987 7481
subst 8084 8086 7782 8126 8127
refl 8080
law 8129
subst 8083 8079 7782 8128 8130
spec 7476 7988 7481
subst 8078 8080 7783 8131 8132
refl 8074
law 8134
subst 8077 8073 7783 8133 8135
spec 7476 7989 7481
subst 8072 8074 7784 8136 8137
refl 8068
law 8139
subst 8071 8067 7784 8138 8140
spec 7476 7990 7481
subst 8066 8068 7785 8141 8142
refl 8062
law 8144
subst 8065 8061 7785 8143 8145
spec 7523 7991 7524
subst 8060 8062 7786 8146 8147
refl 8056
law 8149
subst 8059 8055 7786 8148 8150
spec 7523 7992 7524
subst 8054 8056 7787 8151 8152
refl 8050
law 8154
subst 8053 8049 7787 8153 8155
spec 7523 7993 7524
subst 8048 8050 7788 8156 8157
refl 8044
law 8159
subst 8047 8043 7788 8158 8160
spec 7523 7994 7524
subst 8042 8044 7789 8161 8162
refl 8038
law 8164
subst 8041 8037 7789 8163 8165
spec 7547 7995 7548
subst 8036 8038 7790 8166 8167
refl 8032
law 8169
subst 8035 8031 7790 8168 8170
spec 7547 7996 7548
subst 8030 8032 7791 8171 8172
refl 8026
law 8174
subst 8029 8025 7791 8173 8175
spec 7547 7997 7548
subst 8024 8026 7792 8176 8177
refl 8020
law 8179
subst 8023 8019 7792 8178 8180
spec 7547 7998 7548
subst 8018 8020 7793 8181 8182
+ 7283 7321
+ 127 8184
+ 7324 7341
+ 142 8186
= 8187 143
= 8186 1
+ 3818 7282
+ 3818 8190
+ 3818 8191
+ 3818 8192
+ 3818 8193
+ 3818 8194
+ 3818 8195
+ 3818 8196
+ 250 8197
+ 250 8198
+ 250 8199
+ 250 8200
+ 5 8201
+ 5 8202
+ 5 8203
+ 5 8204
+ 260 8205
+ 1329 7323
+ 1329 8207
+ 1329 8208
+ 1329 8209
+ 1329 8210
+ 1329 8211
+ 1329 8212
+ 1329 8213
+ 249 8214
+ 249 8215
+ 249 8216
+ 249 8217
+ 17 8218
+ 17 8219
+ 17 8220
+ 17 8221
+ 726 8222
= 8223 1
+ 260 8204
+ 5 8225
+ 726 8221
+ 17 8227
= 8228 25
= 8227 1
+ 260 8203
+ 5 8231
+ 726 8220
+ 17 8233
= 8234 25
= 8233 1
+ 260 8202
+ 5 8237
+ 726 8219
+ 17 8239
= 8240 25
= 8239 1
+ 260 8201
+ 5 8243
+ 726 8218
+ 17 8245
= 8246 25
= 8245 1
+ 260 8200
+ 250 8249
+ 726 8217
+ 249 8251
= 8252 971
= 8251 1
+ 260 8199
+ 250 8255
+ 726 8216
+ 249 8257
= 8258 971
= 8257 1
+ 260 8198
+ 250 8261
+ 726 8215
+ 249 8263
= 8264 971
= 8263 1
+ 260 8197
+ 250 8267
+ 726 8214
+ 249 8269
= 8270 971
= 8269 1
+ 260 8196
+ 3818 8273
+ 726 8213
+ 1329 8275
= 8276 3846
= 8275 1
+ 260 8195
+ 3818 8279
+ 726 8212
+ 1329 8281
= 8282 3846
= 8281 1
+ 260 8194
+ 3818 8285
+ 726 8211
+ 1329 8287
= 8288 3846
= 8287 1
+ 260 8193
+ 3818 8291
+ 726 8210
+ 1329 8293
= 8294 3846
= 8293 1
+ 260 8192
+ 3818 8297
+ 726 8209
+ 1329 8299
= 8300 3846
= 8299 1
+ 260 8191
+ 3818 8303
+ 726 8208
+ 1329 8305
= 8306 3846
= 8305 1
+ 260 8190
+ 3818 8309
+ 726 8207
+ 1329 8311
= 8312 3846
+ 726 3846
+ 1329 6090
= 8314 8315
+ 1796 8
+ 5 2223
= 8317 8318
all 8319
spec 34 260 1908
spec 8320 3818 8321
spec 8316 7282 8322
refl 8310
law 8324
subst 8313 8309 7984 8323 8325
spec 8316 8190 8322
subst 8308 8310 7985 8326 8327
refl 8304
law 8329
subst 8307 8303 7985 8328 8330
spec 8316 8191 8322
subst 8302 8304 7986 8331 8332
refl 8298
law 8334
subst 8301 8297 7986 8333 8335
spec 8316 8192 8322
subst 8296 8298 7987 8336 8337
refl 8292
law 8339
subst 8295 8291 7987 8338 8340
spec 8316 8193 8322
subst 8290 8292 7988 8341 8342
refl 8286
law 8344
subst 8289 8285 7988 8343 8345
spec 8316 8194 8322
subst 8284 8286 7989 8346 8347
refl 8280
law 8349
subst 8283 8279 7989 8348 8350
spec 8316 8195 8322
subst 8278 8280 7990 8351 8352
refl 8274
law 8354
subst 8277 8273 7990 8353 8355
spec 8316 8196 8322
subst 8272 8274 7991 8356 8357
refl 8268
law 8359
subst 8271 8267 7991 8358 8360
+ 726 971
+ 249 6090
= 8362 8363
spec 8320 250 8321
spec 8364 8197 8365
subst 8266 8268 7992 8361 8366
refl 8262
law 8368
subst 8265 8261 7992 8367 8369
spec 8364 8198 8365
subst 8260 8262 7993 8370 8371
refl 8256
law 8373
subst 8259 8255 7993 8372 8374
spec 8364 8199 8365
subst 8254 8256 7994 8375 8376
refl 8250
law 8378
subst 8253 8249 7994 8377 8379
spec 8364 8200 8365
subst 8248 8250 7995 8380 8381
refl 8244
law 8383
subst 8247 8243 7995 8382 8384
+ 726 25
+ 17 6090
= 8386 8387
spec 8320 5 8321
spec 8388 8201 8389
subst 8242 8244 7996 8385 8390
refl 8238
law 8392
subst 8241 8237 7996 8391 8393
spec 8388 8202 8389
subst 8236 8238 7997 8394 8395
refl 8232
law 8397
subst 8235 8231 7997 8396 8398
spec 8388 8203 8389
subst 8230 8232 7998 8399 8400
refl 8226
law 8402
subst 8229 8225 7998 8401 8403
spec 8388 8204 8389
subst 8224 8226 7999 8404 8405
+ 7282 7321
+ 260 8407
+ 7323 7341
+ 726 8409
= 8410 6090
= 8409 1
+ 3818 7281
+ 3818 8413
+ 3818 8414
+ 3818 8415
+ 3818 8416
+ 3818 8417
+ 3818 8418
+ 3818 8419
+ 250 8420
+ 250 8421
+ 250 8422
+ 250 8423
+ 5 8424
+ 5 8425
+ 5 8426
+ 5 8427
+ 260 8428
+ 1329 2214
+ 1329 8430
+ 1329 8431
+ 1329 8432
+ 1329 8433
+ 1329 8434
+ 1329 8435
+ 1329 8436
+ 249 8437
+ 249 8438
+ 249 8439
+ 249 8440
+ 17 8441
+ 17 8442
+ 17 8443
+ 17 8444
+ 726 8445
= 8446 1
+ 260 8427
+ 5 8448
+ 726 8444
+ 17 8450
= 8451 25
= 8450 1
+ 260 8426
+ 5 8454
+ 726 8443
+ 17 8456
= 8457 25
= 8456 1
+ 260 8425
+ 5 8460
+ 726 8442
+ 17 8462
= 8463 25
= 8462 1
+ 260 8424
+ 5 8466
+ 726 8441
+ 17 8468
= 8469 25
= 8468 1
+ 260 8423
+ 250 8472
+ 726 8440
+ 249 8474
= 8475 971
= 8474 1
+ 260 8422
+ 250 8478
+ 726 8439
+ 249 8480
= 8481 971
= 8480 1
+ 260 8421
+ 250 8484
+ 726 8438
+ 249 8486
= 8487 971
= 8486 1
+ 260 8420
+ 250 8490
+ 726 8437
+ 249 8492
= 8493 971
= 8492 1
+ 260 8419
+ 3818 8496
+ 726 8436
+ 1329 8498
= 8499 3846
= 8498 1
+ 260 8418
+ 3818 8502
+ 726 8435
+ 1329 8504
= 8505 3846
= 8504 1
+ 260 8417
+ 3818 8508
+ 726 8434
+ 1329 8510
= 8511 3846
= 8510 1
+ 260 8416
+ 3818 8514
+ 726 8433
+ 1329 8516
= 8517 3846
= 8516 1
+ 260 8415
+ 3818 8520
+ 726 8432
+ 1329 8522
= 8523 3846
= 8522 1
+ 260 8414
+ 3818 8526
+ 726 8431
+ 1329 8528
= 8529 3846
= 8528 1
+ 260 8413
+ 3818 8532
+ 726 8430
+ 1329 8534
= 8535 3846
spec 8316 7281 8322
refl 8533
law 8538
subst 8536 8532 8190 8537 8539
spec 8316 8413 8322
subst 8531 8533 8191 8540 8541
refl 8527
law 8543
subst 8530 8526 8191 8542 8544
spec 8316 8414 8322
subst 8525 8527 8192 8545 8546
refl 8521
law 8548
subst 8524 8520 8192 8547 8549
spec 8316 8415 8322
subst 8519 8521 8193 8550 8551
refl 8515
law 8553
subst 8518 8514 8193 8552 8554
spec 8316 8416 8322
subst 8513 8515 8194 8555 8556
refl 8509
law 8558
subst 8512 8508 8194 8557 8559
spec 8316 8417 8322
subst 8507 8509 8195 8560 8561
refl 8503
law 8563
subst 8506 8502 8195 8562 8564
spec 8316 8418 8322
subst 8501 8503 8196 8565 8566
refl 8497
law 8568
subst 8500 8496 8196 8567 8569
spec 8316 8419 8322
subst 8495 8497 8197 8570 8571
refl 8491
law 8573
subst 8494 8490 8197 8572 8574
spec 8364 8420 8365
subst 8489 8491 8198 8575 8576
refl 8485
law 8578
subst 8488 8484 8198 8577 8579
spec 8364 8421 8365
subst 8483 8485 8199 8580 8581
refl 8479
law 8583
subst 8482 8478 8199 8582 8584
spec 8364 8422 8365
subst 8477 8479 8200 8585 8586
refl 8473
law 8588
subst 8476 8472 8200 8587 8589
spec 8364 8423 8365
subst 8471 8473 8201 8590 8591
refl 8467
law 8593
subst 8470 8466 8201 8592 8594
spec 8388 8424 8389
subst 8465 8467 8202 8595 8596
refl 8461
law 8598
subst 8464 8460 8202 8597 8599
spec 8388 8425 8389
subst 8459 8461 8203 8600 8601
refl 8455
law 8603
subst 8458 8454 8203 8602 8604
spec 8388 8426 8389
subst 8453 8455 8204 8605 8606
refl 8449
law 8608
subst 8452 8448 8204 8607 8609
spec 8388 8427 8389
subst 8447 8449 8205 8610 8611
+ 7281 7321
+ 260 8613
+ 2214 7341
+ 726 8615
= 8616 6090
= 8615 1
+ 3818 260
+ 3818 8619
+ 3818 8620
+ 3818 8621
+ 3818 8622
+ 3818 8623
+ 3818 8624
+ 3818 8625
+ 250 8626
+ 250 8627
+ 250 8628
+ 250 8629
+ 5 8630
+ 5 8631
+ 5 8632
+ 5 8633
+ 260 8634
+ 1329 726
+ 1329 8636
+ 1329 8637
+ 1329 8638
+ 1329 8639
+ 1329 8640
+ 1329 8641
+ 1329 8642
+ 249 8643
+ 249 8644
+ 249 8645
+ 249 8646
+ 17 8647
+ 17 8648
+ 17 8649
+ 17 8650
+ 726 8651
= 8652 1
+ 260 8633
+ 5 8654
+ 726 8650
+ 17 8656
= 8657 25
= 8656 1
+ 260 8632
+ 5 8660
+ 726 8649
+ 17 8662
= 8663 25
= 8662 1
+ 260 8631
+ 5 8666
+ 726 8648
+ 17 8668
= 8669 25
= 8668 1
+ 260 8630
+ 5 8672
+ 726 8647
+ 17 8674
= 8675 25
= 8674 1
+ 260 8629
+ 250 8678
+ 726 8646
+ 249 8680
= 8681 971
= 8680 1
+ 260 8628
+ 250 8684
+ 726 8645
+ 249 8686
= 8687 971
= 8686 1
+ 260 8627
+ 250 8690
+ 726 8644
+ 249 8692
= 8693 971
= 8692 1
+ 260 8626
+ 250 8696
+ 726 8643
+ 249 8698
= 8699 971
= 8698 1
+ 260 8625
+ 3818 8702
+ 726 8642
+ 1329 8704
= 8705 3846
= 8704 1
+ 260 8624
+ 3818 8708
+ 726 8641
+ 1329 8710
= 8711 3846
= 8710 1
+ 260 8623
+ 3818 8714
+ 726 8640
+ 1329 8716
= 8717 3846
= 8716 1
+ 260 8622
+ 3818 8720
+ 726 8639
+ 1329 8722
= 8723 3846
= 8722 1
+ 260 8621
+ 3818 8726
+ 726 8638
+ 1329 8728
= 8729 3846
= 8728 1
+ 260 8620
+ 3818 8732
+ 726 8637
+ 1329 8734
= 8735 3846
= 8734 1
+ 260 8619
+ 3818 8738
+ 726 8636
+ 1329 8740
= 8741 3846
spec 8316 260 8322
refl 8739
law 8744
subst 8742 8738 8413 8743 8745
spec 8316 8619 8322
subst 8737 8739 8414 8746 8747
refl 8733
law 8749
subst 8736 8732 8414 8748 8750
spec 8316 8620 8322
subst 8731 8733 8415 8751 8752
refl 8727
law 8754
subst 8730 8726 8415 8753 8755
spec 8316 8621 8322
subst 8725 8727 8416 8756 8757
refl 8721
law 8759
subst 8724 8720 8416 8758 8760
spec 8316 8622 8322
subst 8719 8721 8417 8761 8762
refl 8715
law 8764
subst 8718 8714 8417 8763 8765
spec 8316 8623 8322
subst 8713 8715 8418 8766 8767
refl 8709
law 8769
subst 8712 8708 8418 8768 8770
spec 8316 8624 8322
subst 8707 8709 8419 8771 8772
refl 8703
law 8774
subst 8706 8702 8419 8773 8775
spec 8316 8625 8322
subst 8701 8703 8420 8776 8777
refl 8697
law 8779
subst 8700 8696 8420 8778 8780
spec 8364 8626 8365
subst 8695 8697 8421 8781 8782
refl 8691
law 8784
subst 8694 8690 8421 8783 8785
spec 8364 8627 8365
subst 8689 8691 8422 8786 8787
refl 8685
law 8789
subst 8688 8684 8422 8788 8790
spec 8364 8628 8365
subst 8683 8685 8423 8791 8792
refl 8679
law 8794
subst 8682 8678 8423 8793 8795
spec 8364 8629 8365
subst 8677 8679 8424 8796 8797
refl 8673
law 8799
subst 8676 8672 8424 8798 8800
spec 8388 8630 8389
subst 8671 8673 8425 8801 8802
refl 8667
law 8804
subst 8670 8666 8425 8803 8805
spec 8388 8631 8389
subst 8665 8667 8426 8806 8807
refl 8661
law 8809
subst 8664 8660 8426 8808 8810
spec 8388 8632 8389
subst 8659 8661 8427 8811 8812
refl 8655
law 8814
subst 8658 8654 8427 8813 8815
spec 8388 8633 8389
subst 8653 8655 8428 8816 8817
+ 260 7321
+ 260 8819
+ 726 7341
+ 726 8821
= 8822 6090
= 8821 1
+ 260 7320
+ 5 8825
+ 726 7340
+ 17 8827
= 8828 25
= 8827 1
+ 260 7319
+ 5 8831
+ 726 7339
+ 17 8833
= 8834 25
= 8833 1
+ 260 7318
+ 5 8837
+ 726 7338
+ 17 8839
= 8840 25
= 8839 1
+ 260 7317
+ 5 8843
+ 726 7337
+ 17 8845
= 8846 25
= 8845 1
+ 260 7316
+ 250 8849
+ 726 7336
+ 249 8851
= 8852 971
= 8851 1
+ 260 7315
+ 250 8855
+ 726 7335
+ 249 8857
= 8858 971
= 8857 1
+ 260 7314
+ 250 8861
+ 726 7334
+ 249 8863
= 8864 971
= 8863 1
+ 260 7313
+ 250 8867
+ 726 7333
+ 249 8869
= 8870 971
= 8869 1
+ 260 7312
+ 3818 8873
+ 726 7332
+ 1329 8875
= 8876 3846
= 8875 1
+ 260 7311
+ 3818 8879
+ 726 7331
+ 1329 8881
= 8882 3846
= 8881 1
+ 260 7310
+ 3818 8885
+ 726 7330
+ 1329 8887
= 8888 3846
= 8887 1
+ 260 6356
+ 3818 8891
+ 726 6381
+ 1329 8893
= 8894 3846
= 8893 1
+ 260 6355
+ 3818 8897
+ 726 6380
+ 1329 8899
= 8900 3846
= 8899 1
+ 260 6354
+ 3818 8903
+ 726 6379
+ 1329 8905
= 8906 3846
= 8905 1
+ 260 3818
+ 3818 8909
+ 726 1329
+ 1329 8911
= 8912 3846
+ 1 726
= 6090 8914
spec 15 260 1908
spec 8915 3818 8916
refl 8910
law 8918
subst 8913 8909 8619 8917 8919
spec 8316 3818 8322
subst 8908 8910 8620 8920 8921
refl 8904
law 8923
subst 8907 8903 8620 8922 8924
spec 8316 6354 8322
subst 8902 8904 8621 8925 8926
refl 8898
law 8928
subst 8901 8897 8621 8927 8929
spec 8316 6355 8322
subst 8896 8898 8622 8930 8931
refl 8892
law 8933
subst 8895 8891 8622 8932 8934
spec 8316 6356 8322
subst 8890 8892 8623 8935 8936
refl 8886
law 8938
subst 8889 8885 8623 8937 8939
spec 8316 7310 8322
subst 8884 8886 8624 8940 8941
refl 8880
law 8943
subst 8883 8879 8624 8942 8944
spec 8316 7311 8322
subst 8878 8880 8625 8945 8946
refl 8874
law 8948
subst 8877 8873 8625 8947 8949
spec 8316 7312 8322
subst 8872 8874 8626 8950 8951
refl 8868
law 8953
subst 8871 8867 8626 8952 8954
spec 8364 7313 8365
subst 8866 8868 8627 8955 8956
refl 8862
law 8958
subst 8865 8861 8627 8957 8959
spec 8364 7314 8365
subst 8860 8862 8628 8960 8961
refl 8856
law 8963
subst 8859 8855 8628 8962 8964
spec 8364 7315 8365
subst 8854 8856 8629 8965 8966
refl 8850
law 8968
subst 8853 8849 8629 8967 8969
spec 8364 7316 8365
subst 8848 8850 8630 8970 8971
refl 8844
law 8973
subst 8847 8843 8630 8972 8974
spec 8388 7317 8389
subst 8842 8844 8631 8975 8976
refl 8838
law 8978
subst 8841 8837 8631 8977 8979
spec 8388 7318 8389
subst 8836 8838 8632 8980 8981
refl 8832
law 8983
subst 8835 8831 8632 8982 8984
spec 8388 7319 8389
subst 8830 8832 8633 8985 8986
refl 8826
law 8988
subst 8829 8825 8633 8987 8989
spec 8388 7320 8389
subst 8824 8826 8634 8990 8991
refl 8820
law 8993
subst 8823 8819 8634 8992 8994
+ 2214 1
+ 726 6090
= 8996 8997
+ 1796 5
+ 8999 1
= 9000 8317
all 9001
spec 23 260 1908
spec 9002 260 9003
spec 8998 7321 9004
subst 8618 8820 8635 8995 9005
subst 8618 8635 8428 8818 9006
refl 8614
law 9008
subst 8617 8613 8428 9007 9009
+ 7323 1
+ 726 8996
= 9011 9012
spec 9002 7281 9003
spec 9013 7321 9014
subst 8412 8614 8429 9010 9015
subst 8412 8429 8205 8612 9016
refl 8408
law 9018
subst 8411 8407 8205 9017 9019
+ 7324 1
+ 726 9011
= 9021 9022
spec 9002 7282 9003
spec 9023 7321 9024
subst 8189 8408 8206 9020 9025
subst 8189 8206 7999 8406 9026
refl 8185
law 9028
subst 8188 8184 7999 9027 9029
+ 7325 1
+ 142 9021
= 9031 9032
spec 2230 7283 2231
spec 9033 7321 9034
subst 7983 8185 8000 9030 9035
subst 7983 8000 7793 8183 9036
refl 7979
law 9038
subst 7982 7978 7793 9037 9039
+ 7326 1
+ 142 9031
= 9041 9042
spec 2230 7284 2231
spec 9043 7321 9044
subst 7777 7979 7794 9040 9045
subst 7777 7794 7587 7977 9046
refl 7773
law 9048
subst 7776 7772 7587 9047 9049
+ 7327 1
+ 142 9041
= 9051 9052
spec 2230 7285 2231
spec 9053 7321 9054
subst 7571 7773 7588 9050 9055
subst 7571 7588 7365 7771 9056
refl 7567
law 9058
subst 7570 7566 7365 9057 9059
+ 7328 1
+ 142 9051
= 9061 9062
spec 2230 7286 2231
spec 9063 7321 9064
subst 7349 7567 7366 9060 9065
subst 7349 7366 7303 7565 9066
refl 7345
law 9068
subst 7348 7344 7303 9067 9069
+ 7329 1
+ 51 9061
= 9071 9072
spec 4208 7287 4209
spec 9073 7321 9074
subst 7343 7345 7304 9070 9075
+ 7309 7254
+ 7329 7259
= 9078 9071
= 7259 1
+ 250 6354
+ 5 9081
* 4022 9082
+ 249 6379
+ 17 9084
* 4022 9085
= 9086 1
+ 250 7311
+ 250 9088
+ 250 9089
+ 5 9090
+ 5 9091
+ 5 9092
+ 9082 9093
+ 249 7331
+ 249 9095
+ 249 9096
+ 17 9097
+ 17 9098
+ 17 9099
+ 9085 9100
= 9101 1
+ 9081 9093
+ 5 9103
+ 9084 9100
+ 17 9105
= 9106 25
= 9105 1
+ 5 7316
+ 5 9109
+ 5 9110
+ 250 9111
+ 17 7336
+ 17 9113
+ 17 9114
+ 249 9115
= 9116 1
+ 250 9110
+ 5 9118
+ 249 9114
+ 17 9120
= 9121 25
= 9120 1
+ 250 9109
+ 5 9124
+ 249 9113
+ 17 9126
= 9127 25
+ 249 25
+ 17 971
= 9129 9130
spec 4519 5 4520
spec 9131 7316 9132
refl 9125
law 9134
subst 9128 9124 7318 9133 9135
spec 9131 9109 9132
subst 9123 9125 7319 9136 9137
refl 9119
law 9139
subst 9122 9118 7319 9138 9140
spec 9131 9110 9132
subst 9117 9119 7320 9141 9142
+ 6354 9093
+ 250 9144
+ 6379 9100
+ 249 9146
= 9147 971
= 9146 1
+ 250 7312
+ 250 9150
+ 250 9151
+ 5 9152
+ 5 9153
+ 5 9154
+ 3818 9155
+ 249 7332
+ 249 9157
+ 249 9158
+ 17 9159
+ 17 9160
+ 17 9161
+ 1329 9162
= 9163 1
+ 3818 9154
+ 5 9165
+ 1329 9161
+ 17 9167
= 9168 25
= 9167 1
+ 3818 9153
+ 5 9171
+ 1329 9160
+ 17 9173
= 9174 25
= 9173 1
+ 3818 9152
+ 5 9177
+ 1329 9159
+ 17 9179
= 9180 25
= 9179 1
+ 3818 9151
+ 250 9183
+ 1329 9158
+ 249 9185
= 9186 971
= 9185 1
+ 3818 9150
+ 250 9189
+ 1329 9157
+ 249 9191
= 9192 971
+ 1329 971
+ 249 3846
= 9194 9195
spec 3862 250 3863
spec 9196 7312 9197
refl 9190
law 9199
subst 9193 9189 7314 9198 9200
spec 9196 9150 9197
subst 9188 9190 7315 9201 9202
refl 9184
law 9204
subst 9187 9183 7315 9203 9205
spec 9196 9151 9197
subst 9182 9184 7316 9206 9207
refl 9178
law 9209
subst 9181 9177 7316 9208 9210
spec 6932 9152 6933
subst 9176 9178 9109 9211 9212
refl 9172
law 9214
subst 9175 9171 9109 9213 9215
spec 6932 9153 6933
subst 9170 9172 9110 9216 9217
refl 9166
law 9219
subst 9169 9165 9110 9218 9220
spec 6932 9154 6933
subst 9164 9166 9111 9221 9222
+ 3818 9093
+ 3818 9224
+ 1329 9100
+ 1329 9226
= 9227 3846
= 9226 1
+ 3818 9092
+ 5 9230
+ 1329 9099
+ 17 9232
= 9233 25
= 9232 1
+ 3818 9091
+ 5 9236
+ 1329 9098
+ 17 9238
= 9239 25
= 9238 1
+ 3818 9090
+ 5 9242
+ 1329 9097
+ 17 9244
= 9245 25
= 9244 1
+ 3818 9089
+ 250 9248
+ 1329 9096
+ 249 9250
= 9251 971
= 9250 1
+ 3818 9088
+ 250 9254
+ 1329 9095
+ 249 9256
= 9257 971
spec 9196 7311 9197
refl 9255
law 9260
subst 9258 9254 9150 9259 9261
spec 9196 9088 9197
subst 9253 9255 9151 9262 9263
refl 9249
law 9265
subst 9252 9248 9151 9264 9266
spec 9196 9089 9197
subst 9247 9249 9152 9267 9268
refl 9243
law 9270
subst 9246 9242 9152 9269 9271
spec 6932 9090 6933
subst 9241 9243 9153 9272 9273
refl 9237
law 9275
subst 9240 9236 9153 9274 9276
spec 6932 9091 6933
subst 9235 9237 9154 9277 9278
refl 9231
law 9280
subst 9234 9230 9154 9279 9281
spec 6932 9092 6933
subst 9229 9231 9155 9282 9283
refl 9225
law 9285
subst 9228 9224 9155 9284 9286
+ 6379 1
+ 1329 3846
= 9288 9289
+ 3857 5
+ 9291 1
= 9292 3858
all 9293
spec 23 3818 1908
spec 9294 3818 9295
spec 9290 9093 9296
subst 9149 9225 9156 9287 9297
subst 9149 9156 9111 9223 9298
refl 9145
law 9300
subst 9148 9144 9111 9299 9301
+ 9084 1
+ 249 9288
= 9303 9304
spec 4538 6354 4539
spec 9305 9093 9306
subst 9108 9145 9112 9302 9307
subst 9108 9112 7320 9143 9308
refl 9104
law 9310
subst 9107 9103 7320 9309 9311
+ 9085 1
+ 17 9303
= 9313 9314
spec 6404 9081 6405
spec 9315 9093 9316
subst 9102 9104 7321 9312 9317
* 51 9082
* 4021 9082
+ 9319 9320
* 51 9085
* 4021 9085
+ 9322 9323
= 9324 1
+ 9082 9320
+ 9085 9323
= 9327 9313
= 9323 1
+ 250 6356
+ 250 9330
+ 5 9331
+ 5 9332
+ 9082 9333
+ 249 6381
+ 249 9335
+ 17 9336
+ 17 9337
+ 9085 9338
= 9339 1
+ 9081 9333
+ 5 9341
+ 9084 9338
+ 17 9343
= 9344 25
= 9343 1
+ 5 9089
+ 5 9347
+ 250 9348
+ 17 9096
+ 17 9350
+ 249 9351
= 9352 1
+ 250 9347
+ 5 9354
+ 249 9350
+ 17 9356
= 9357 25
spec 9131 9089 9132
refl 9355
law 9360
subst 9358 9354 9091 9359 9361
spec 9131 9347 9132
subst 9353 9355 9092 9362 9363
+ 6354 9333
+ 250 9365
+ 6379 9338
+ 249 9367
= 9368 971
= 9367 1
+ 250 7310
+ 250 9371
+ 5 9372
+ 5 9373
+ 3818 9374
+ 249 7330
+ 249 9376
+ 17 9377
+ 17 9378
+ 1329 9379
= 9380 1
+ 3818 9373
+ 5 9382
+ 1329 9378
+ 17 9384
= 9385 25
= 9384 1
+ 3818 9372
+ 5 9388
+ 1329 9377
+ 17 9390
= 9391 25
= 9390 1
+ 3818 9371
+ 250 9394
+ 1329 9376
+ 249 9396
= 9397 971
spec 9196 7310 9197
refl 9395
law 9400
subst 9398 9394 9088 9399 9401
spec 9196 9371 9197
subst 9393 9395 9089 9402 9403
refl 9389
law 9405
subst 9392 9388 9089 9404 9406
spec 6932 9372 6933
subst 9387 9389 9347 9407 9408
refl 9383
law 9410
subst 9386 9382 9347 9409 9411
spec 6932 9373 6933
subst 9381 9383 9348 9412 9413
+ 3818 9333
+ 3818 9415
+ 1329 9338
+ 1329 9417
= 9418 3846
= 9417 1
+ 3818 9332
+ 5 9421
+ 1329 9337
+ 17 9423
= 9424 25
= 9423 1
+ 3818 9331
+ 5 9427
+ 1329 9336
+ 17 9429
= 9430 25
= 9429 1
+ 3818 9330
+ 250 9433
+ 1329 9335
+ 249 9435
= 9436 971
spec 9196 6356 9197
refl 9434
law 9439
subst 9437 9433 9371 9438 9440
spec 9196 9330 9197
subst 9432 9434 9372 9441 9442
refl 9428
law 9444
subst 9431 9427 9372 9443 9445
spec 6932 9331 6933
subst 9426 9428 9373 9446 9447
refl 9422
law 9449
subst 9425 9421 9373 9448 9450
spec 6932 9332 6933
subst 9420 9422 9374 9451 9452
refl 9416
law 9454
subst 9419 9415 9374 9453 9455
spec 9290 9333 9296
subst 9370 9416 9375 9456 9457
subst 9370 9375 9348 9414 9458
refl 9366
law 9460
subst 9369 9365 9348 9459 9461
spec 9305 9333 9306
subst 9346 9366 9349 9462 9463
subst 9346 9349 9092 9364 9464
refl 9342
law 9466
subst 9345 9341 9092 9465 9467
spec 9315 9333 9316
subst 9340 9342 9093 9468 9469
* 2279 9082
+ 9319 9471
* 2279 9085
+ 9322 9473
= 9474 1
+ 9082 9471
+ 9085 9473
= 9477 9313
= 9473 1
+ 9082 9082
+ 9085 9085
= 9481 1
+ 9081 9082
+ 5 9483
+ 9084 9085
+ 17 9485
= 9486 25
= 9485 1
+ 5 9330
+ 250 9489
spec 9131 9330 9132
+ 6354 9082
+ 250 9492
+ 6379 9085
+ 249 9494
= 9495 971
= 9494 1
+ 250 6355
+ 5 9498
+ 3818 9499
+ 249 6380
+ 17 9501
+ 1329 9502
= 9503 1
+ 3818 9498
+ 5 9505
+ 1329 9501
+ 17 9507
= 9508 25
spec 9196 6355 9197
refl 9506
law 9511
subst 9509 9505 9330 9510 9512
spec 6932 9498 6933
subst 9504 9506 9489 9513 9514
+ 3818 9082
+ 3818 9516
+ 1329 9085
+ 1329 9518
= 9519 3846
= 9518 1
+ 3818 9081
+ 5 9522
+ 1329 9084
+ 17 9524
= 9525 25
spec 9196 6354 9197
refl 9523
law 9528
subst 9526 9522 9498 9527 9529
spec 6932 9081 6933
subst 9521 9523 9499 9530 9531
refl 9517
law 9533
subst 9520 9516 9499 9532 9534
spec 9290 9082 9296
subst 9497 9517 9500 9535 9536
subst 9497 9500 9489 9515 9537
refl 9493
law 9539
subst 9496 9492 9489 9538 9540
spec 9305 9082 9306
subst 9488 9493 9490 9541 9542
subst 9488 9490 9332 9491 9543
refl 9484
law 9545
subst 9487 9483 9332 9544 9546
spec 9315 9082 9316
subst 9482 9484 9333 9547 9548
+ 9319 9319
+ 9322 9322
= 9551 1
+ 9082 9319
+ 9085 9322
= 9554 9313
= 9322 1
* 51 9081
+ 1446 9557
* 51 9084
+ 5996 9559
= 9560 1
+ 5 9557
+ 17 9559
= 9563 25
= 9559 1
* 51 6354
+ 4795 9566
* 51 6379
+ 4797 9568
= 9569 1
+ 250 9566
+ 249 9568
= 9572 971
= 9568 1
+ 7125 7125
+ 7128 7128
= 9576 1
+ 3818 7125
+ 1329 7128
= 9579 3846
refl 9578
law 9581
subst 9580 7125 3818 7134 9582
= 9576 7138
refl 9575
law 9585
subst 9584 7125 3818 7134 9586
subst 9577 9578 6354 9583 9587
* 51 3846
+ 7128 55
= 9589 9590
spec 4819 3818 4820
spec 9591 3818 9592
subst 9574 9575 6354 9588 9593
refl 9571
law 9595
subst 9573 9566 6354 9594 9596
+ 1 9568
= 9569 9598
refl 9567
law 9600
subst 9599 4795 250 4803 9601
subst 9570 9571 9081 9597 9602
* 51 971
+ 4797 55
= 9604 9605
spec 4819 250 4820
spec 9606 6354 9607
subst 9565 9567 9081 9603 9608
refl 9562
law 9610
subst 9564 9557 9081 9609 9611
+ 1 9559
= 9560 9613
refl 9558
law 9615
subst 9614 1446 5 6001 9616
subst 9561 9562 9082 9612 9617
spec 7162 9081 7163
subst 9556 9558 9082 9618 9619
refl 9553
law 9621
subst 9555 9319 9082 9620 9622
+ 1 9322
= 9551 9624
refl 9550
law 9626
subst 9625 9319 9082 9620 9627
subst 9552 9553 9480 9623 9628
spec 2303 9082 2310
subst 9479 9550 9480 9629 9630
subst 9479 9480 9333 9549 9631
refl 9476
law 9633
subst 9478 9471 9333 9632 9634
+ 1 9473
= 9474 9636
refl 9472
law 9638
subst 9637 9319 9082 9620 9639
subst 9475 9476 9334 9635 9640
spec 4078 9082 4079
subst 9329 9472 9334 9641 9642
subst 9329 9334 9093 9470 9643
refl 9326
law 9645
subst 9328 9320 9093 9644 9646
+ 1 9323
= 9324 9648
refl 9321
law 9650
subst 9649 9319 9082 9620 9651
subst 9325 9326 9094 9647 9652
spec 4093 9082 4094
subst 9087 9321 9094 9653 9654
subst 9087 9094 7321 9318 9655
* 4022 7253
* 4022 7258
= 9658 4091
= 7258 1
+ 127 127
+ 5 9661
+ 51 9662
* 9663 5
+ 142 142
+ 17 9665
+ 51 9666
* 9667 17
= 9668 1
* 9662 5
+ 1446 9670
* 9666 17
+ 5996 9672
= 9673 1
+ 5 9670
+ 17 9672
= 9676 25
= 9672 1
* 9661 5
+ 250 9679
* 9665 17
+ 249 9681
= 9682 971
= 9681 1
+ 163 163
+ 161 161
= 9686 1
+ 3818 163
+ 1329 161
= 9689 3846
refl 9688
law 9691
subst 9690 163 3818 3929 9692
= 9686 6746
refl 9685
law 9695
subst 9694 163 3818 3929 9696
subst 9687 9688 6354 9693 9697
* 9665 1
+ 558 558
= 9699 9700
* 2226 1
+ 533 59
= 9702 9703
all 9704
spec 80 127 1908
spec 9705 127 9706
spec 9701 5 9707
subst 9684 9685 6354 9698 9708
refl 9680
law 9710
subst 9683 9679 6354 9709 9711
* 9666 1
+ 70 9699
= 9713 9714
spec 4607 9661 4608
spec 9715 5 9716
subst 9678 9680 9081 9712 9717
refl 9675
law 9719
subst 9677 9670 9081 9718 9720
+ 1 9672
= 9673 9722
refl 9671
law 9724
subst 9723 1446 5 6001 9725
subst 9674 9675 9082 9721 9726
* 9667 1
+ 55 9713
= 9728 9729
spec 2308 9662 2309
spec 9730 5 9731
subst 9669 9671 9082 9727 9732
= 7258 265
= 7257 1
+ 9662 51
+ 9666 51
= 9737 1
+ 51 9661
+ 5 9739
+ 17 275
+ 51 25
= 9741 9742
+ 5 128
= 6402 9744
all 9745
spec 34 5 1908
spec 9746 51 9747
spec 9743 9661 9748
+ 9661 51
+ 5 9750
+ 9665 51
+ 17 9752
= 9753 25
= 9752 1
+ 127 6783
+ 142 275
+ 51 143
= 9757 9758
spec 7479 51 7480
spec 9759 127 9760
+ 127 6790
+ 142 6792
= 9763 143
refl 9762
law 9765
subst 9764 6790 6783 6795 9766
+ 9665 1
+ 142 143
= 9768 9769
spec 2230 127 2231
spec 9770 51 9771
subst 9755 9762 9756 9767 9772
subst 9755 9756 9739 9761 9773
refl 9751
law 9775
subst 9754 9750 9739 9774 9776
+ 9666 1
+ 17 9768
= 9778 9779
spec 6404 9661 6405
spec 9780 51 9781
subst 9738 9751 9740 9777 9782
subst 9738 9740 9663 9749 9783
= 7257 6802
= 7256 1
+ 127 622
spec 7547 127 7548
= 7256 143
spec 5605 5 5606
refl 7251
law 9791
subst 9789 150 622 9790 9792
subst 9786 9787 9662 9788 9793
refl 7252
law 9795
subst 9785 7251 9662 9794 9796
subst 9735 9736 9663 9784 9797
refl 7253
law 9799
subst 9734 7252 9663 9798 9800
subst 9660 9664 9082 9733 9801
refl 9657
law 9803
subst 9659 7253 9082 9802 9804
* 1 7258
= 7259 9806
refl 7254
law 9808
subst 9807 367 4022 4263 9809
subst 9080 9657 9083 9805 9810
subst 9080 9083 7321 9656 9811
refl 9077
law 9813
subst 9079 7254 7321 9812 9814
+ 1 7259
= 7306 9816
= 7305 1
* 9739 9739
+ 51 9665
* 9820 9820
= 9821 1
+ 9739 7285
+ 9820 7326
= 9824 1
+ 9661 7285
+ 51 9826
+ 9665 7326
+ 51 9828
= 9829 275
spec 9770 7285 9771
refl 9827
law 9832
subst 9830 9826 7287 9831 9833
+ 9820 1
+ 51 9768
= 9835 9836
spec 4208 9661 4209
spec 9837 7285 9838
subst 9825 9827 7309 9834 9839
* 51 9739
* 9661 9739
+ 9841 9842
* 51 9820
* 9665 9820
+ 9844 9845
= 9846 1
+ 9739 9842
+ 9820 9845
= 9849 9835
= 9845 1
+ 127 7281
+ 9852 9852
+ 142 2214
+ 9854 9854
= 9855 1
+ 7281 9852
+ 127 9857
+ 2214 9854
+ 142 9859
= 9860 143
= 9859 1
+ 127 7282
+ 260 9863
+ 726 143
+ 142 6090
= 9865 9866
spec 8320 127 8321
spec 9867 7282 9868
+ 260 9852
+ 260 9870
+ 726 9854
+ 726 9872
= 9873 6090
spec 9867 7281 9868
refl 9871
law 9876
subst 9874 9870 9863 9875 9877
spec 8998 9852 9004
subst 9862 9871 9864 9878 9879
subst 9862 9864 7284 9869 9880
refl 9858
law 9882
subst 9861 9857 7284 9881 9883
+ 9854 1
+ 142 8996
= 9885 9886
spec 2230 7281 2231
spec 9887 9852 9888
subst 9856 9858 7285 9884 9889
* 127 9739
+ 9891 9891
* 142 9820
+ 9893 9893
= 9894 1
+ 9852 9891
+ 9854 9893
= 9897 9885
= 9893 1
* 127 9661
+ 4940 9900
* 142 9665
+ 4906 9902
= 9903 1
+ 127 9900
+ 142 9902
= 9906 143
* 142 143
+ 726 558
= 9908 9909
* 529 8
+ 530 533
= 9911 9912
all 9913
spec 74 127 1908
spec 9914 127 9915
spec 9910 127 9916
refl 9905
law 9918
subst 9907 9900 7281 9917 9919
+ 1 9902
= 9903 9921
refl 9901
law 9923
subst 9922 4940 127 4942 9924
subst 9904 9905 9852 9920 9925
* 142 275
+ 4906 558
= 9927 9928
spec 9914 51 9915
spec 9929 9661 9930
subst 9899 9901 9852 9926 9931
refl 9896
law 9933
subst 9898 9891 9852 9932 9934
+ 1 9893
= 9894 9936
refl 9892
law 9938
subst 9937 9891 9852 9932 9939
subst 9895 9896 9853 9935 9940
spec 9701 9739 9707
subst 9851 9892 9853 9941 9942
subst 9851 9853 7285 9890 9943
refl 9848
law 9945
subst 9850 9842 7285 9944 9946
+ 1 9845
= 9846 9948
= 9844 1
* 51 9661
+ 861 9951
* 51 9665
+ 861 9953
= 9954 1
+ 51 9951
+ 51 9953
= 9957 275
= 9953 1
* 51 127
+ 9960 9960
* 51 142
+ 9962 9962
= 9963 1
+ 127 9960
+ 142 9962
= 9966 143
spec 56 127 1908
refl 9965
law 9969
subst 9967 9960 127 9968 9970
+ 1 9962
= 9963 9972
refl 9961
law 9974
subst 9973 9960 127 9968 9975
subst 9964 9965 9661 9971 9976
* 51 143
+ 9962 55
= 9978 9979
spec 4819 127 4820
spec 9980 127 9981
subst 9959 9961 9661 9977 9982
refl 9956
law 9984
subst 9958 9951 9661 9983 9985
+ 1 9953
= 9954 9987
spec 56 51 1908
refl 9952
law 9990
subst 9988 861 51 9989 9991
subst 9955 9956 9739 9986 9992
* 51 275
+ 861 55
= 9994 9995
spec 4819 51 4820
spec 9996 9661 9997
subst 9950 9952 9739 9993 9998
refl 9843
law 10000
subst 9949 9841 9739 9999 10001
subst 9847 9848 9823 9947 10002
* 9820 1
+ 55 9699
= 10004 10005
spec 2308 9661 2309
spec 10006 9739 10007
subst 9822 9843 9823 10003 10008
subst 9822 9823 7309 9840 10009
* 9739 7241
* 9820 7263
= 10012 10004
= 7263 1
= 7263 6802
= 2751 1
* 2279 127
* 2279 142
= 10018 1
spec 2303 127 2310
subst 10019 9961 9661 9977 10020
= 2751 3895
refl 5867
law 10023
subst 10022 338 2279 2330 10024
subst 10016 10017 9661 10021 10025
subst 10015 5867 9661 10026 7266
subst 10014 9750 9739 9774 10027
refl 10011
law 10029
subst 10013 7241 9739 10028 10030
* 1 7263
= 7305 10032
refl 7242
law 10034
subst 10033 7241 9739 10028 10035
subst 9818 10011 9819 10031 10036
subst 9818 9819 7309 10010 10037
refl 7255
law 10039
subst 9817 7242 7309 10038 10040
subst 7308 9077 7322 9815 10041
subst 7308 7322 7304 9076 10042
subst 7307 7255 7304 10043 10040
+ 5 9662
+ 51 10045
* 10046 10046
+ 17 9666
+ 51 10048
* 10049 10049
= 10050 1
+ 10046 7585
+ 10049 7602
= 10053 1
+ 10045 7585
+ 51 10055
+ 10048 7602
+ 51 10057
= 10058 275
= 10057 1
+ 9662 7585
+ 5 10061
+ 9666 7602
+ 17 10063
= 10064 25
= 10063 1
+ 9661 7585
+ 5 10067
+ 9665 7602
+ 17 10069
= 10070 25
= 10069 1
+ 127 7613
+ 142 7615
= 10074 143
refl 10073
law 10076
subst 10075 7613 7363 7761 10077
spec 9770 7585 9771
subst 10072 10073 7391 10078 10079
subst 10072 7391 7301 7555 10080
refl 10068
law 10082
subst 10071 10067 7301 10081 10083
spec 9780 7585 9781
subst 10066 10068 7302 10084 10085
refl 10062
law 10087
subst 10065 10061 7302 10086 10088
+ 10048 1
+ 17 9778
= 10090 10091
spec 6404 9662 6405
spec 10092 7585 10093
subst 10060 10062 7303 10089 10094
refl 10056
law 10096
subst 10059 10055 7303 10095 10097
+ 10049 1
+ 51 10090
= 10099 10100
spec 4208 10045 4209
spec 10101 7585 10102
subst 10054 10056 7304 10098 10103
* 51 10046
* 10045 10046
+ 10105 10106
* 51 10049
* 10048 10049
+ 10108 10109
= 10110 1
+ 10046 10106
+ 10049 10109
= 10113 10099
= 10109 1
+ 250 9081
+ 5 10116
+ 250 7577
+ 250 10118
+ 5 10119
+ 10117 10120
+ 249 9084
+ 17 10122
+ 249 7594
+ 249 10124
+ 17 10125
+ 10123 10126
= 10127 1
+ 10116 10120
+ 5 10129
+ 10122 10126
+ 17 10131
= 10132 25
= 10131 1
+ 5 7582
+ 250 10135
spec 9131 7582 9132
+ 9081 10120
+ 250 10138
+ 9084 10126
+ 249 10140
= 10141 971
= 10140 1
+ 5 7581
+ 250 10144
spec 9131 7581 9132
+ 6354 10120
+ 250 10147
+ 6379 10126
+ 249 10149
= 10150 971
= 10149 1
+ 250 7578
+ 250 10153
+ 5 10154
+ 3818 10155
+ 249 7595
+ 249 10157
+ 17 10158
+ 1329 10159
= 10160 1
+ 3818 10154
+ 5 10162
+ 1329 10158
+ 17 10164
= 10165 25
= 10164 1
+ 3818 10153
+ 250 10168
+ 1329 10157
+ 249 10170
= 10171 971
spec 9196 7578 9197
refl 10169
law 10174
subst 10172 10168 7580 10173 10175
spec 9196 10153 9197
subst 10167 10169 7581 10176 10177
refl 10163
law 10179
subst 10166 10162 7581 10178 10180
spec 6932 10154 6933
subst 10161 10163 10144 10181 10182
+ 3818 10120
+ 3818 10184
+ 1329 10126
+ 1329 10186
= 10187 3846
= 10186 1
+ 3818 10119
+ 5 10190
+ 1329 10125
+ 17 10192
= 10193 25
= 10192 1
+ 3818 10118
+ 250 10196
+ 1329 10124
+ 249 10198
= 10199 971
spec 9196 7577 9197
refl 10197
law 10202
subst 10200 10196 10153 10201 10203
spec 9196 10118 9197
subst 10195 10197 10154 10204 10205
refl 10191
law 10207
subst 10194 10190 10154 10206 10208
spec 6932 10119 6933
subst 10189 10191 10155 10209 10210
refl 10185
law 10212
subst 10188 10184 10155 10211 10213
spec 9290 10120 9296
subst 10152 10185 10156 10214 10215
subst 10152 10156 10144 10183 10216
refl 10148
law 10218
subst 10151 10147 10144 10217 10219
spec 9305 10120 9306
subst 10143 10148 10145 10220 10221
subst 10143 10145 10135 10146 10222
refl 10139
law 10224
subst 10142 10138 10135 10223 10225
+ 10122 1
+ 249 9303
= 10227 10228
spec 4538 9081 4539
spec 10229 10120 10230
subst 10134 10139 10136 10226 10231
subst 10134 10136 7584 10137 10232
refl 10130
law 10234
subst 10133 10129 7584 10233 10235
+ 10123 1
+ 17 10227
= 10237 10238
spec 6404 10116 6405
spec 10239 10120 10240
subst 10128 10130 7585 10236 10241
* 5 10046
* 9662 10046
+ 10243 10244
* 17 10049
* 9666 10049
+ 10246 10247
= 10248 1
+ 10117 10244
+ 10123 10247
= 10251 10237
= 10247 1
+ 10117 7575
+ 10123 7592
= 10255 1
+ 10116 7575
+ 5 10257
+ 10122 7592
+ 17 10259
= 10260 25
= 10259 1
+ 9081 7575
+ 250 10263
+ 9084 7592
+ 249 10265
= 10266 971
= 10265 1
+ 6354 7575
+ 250 10269
+ 6379 7592
+ 249 10271
= 10272 971
spec 9290 7575 9296
refl 10270
law 10275
subst 10273 10269 7577 10274 10276
spec 9305 7575 9306
subst 10268 10270 10118 10277 10278
refl 10264
law 10280
subst 10267 10263 10118 10279 10281
spec 10229 7575 10230
subst 10262 10264 10119 10282 10283
refl 10258
law 10285
subst 10261 10257 10119 10284 10286
spec 10239 7575 10240
subst 10256 10258 10120 10287 10288
* 9661 10046
+ 10243 10290
* 9665 10049
+ 10246 10292
= 10293 1
+ 10117 10290
+ 10123 10292
= 10296 10237
= 10292 1
+ 3818 9852
+ 3818 10299
+ 10300 10300
+ 1329 9854
+ 1329 10302
+ 10303 10303
= 10304 1
+ 10299 10300
+ 3818 10306
+ 10302 10303
+ 1329 10308
= 10309 3846
= 10308 1
+ 9852 10300
+ 3818 10312
+ 9854 10303
+ 1329 10314
= 10315 3846
= 10314 1
+ 7281 10300
+ 127 10318
+ 2214 10303
+ 142 10320
= 10321 143
= 10320 1
+ 3818 9863
+ 3818 10324
+ 260 10325
+ 142 7323
+ 1329 10327
+ 1329 10328
+ 726 10329
= 10330 1
+ 260 10324
+ 3818 10332
+ 726 10328
+ 1329 10334
= 10335 3846
= 10334 1
+ 3818 9864
+ 726 10327
+ 1329 10339
= 10340 3846
refl 10338
law 10342
subst 10341 9864 7284 9869 10343
spec 8316 9863 8322
subst 10337 10338 7778 10344 10345
refl 10333
law 10347
subst 10336 10332 7778 10346 10348
spec 8316 10324 8322
subst 10331 10333 7779 10349 10350
+ 260 10300
+ 260 10352
+ 726 10303
+ 726 10354
= 10355 6090
= 10354 1
+ 260 10299
+ 3818 10358
+ 726 10302
+ 1329 10360
= 10361 3846
= 10360 1
+ 3818 9870
+ 1329 9872
= 10365 3846
refl 10364
law 10367
subst 10366 9870 9863 9875 10368
spec 8316 9852 8322
subst 10363 10364 10324 10369 10370
refl 10359
law 10372
subst 10362 10358 10324 10371 10373
spec 8316 10299 8322
subst 10357 10359 10325 10374 10375
refl 10353
law 10377
subst 10356 10352 10325 10376 10378
spec 8998 10300 9004
subst 10323 10353 10326 10379 10380
subst 10323 10326 7779 10351 10381
refl 10319
law 10383
subst 10322 10318 7779 10382 10384
spec 9887 10300 9888
subst 10317 10319 7891 10385 10386
subst 10317 7891 7573 7907 10387
refl 10313
law 10389
subst 10316 10312 7573 10388 10390
+ 10302 1
+ 1329 9885
= 10392 10393
spec 9294 9852 9295
spec 10394 10300 10395
subst 10311 10313 7574 10391 10396
refl 10307
law 10398
subst 10310 10306 7574 10397 10399
+ 10303 1
+ 1329 10392
= 10401 10402
spec 9294 10299 9295
spec 10403 10300 10404
subst 10305 10307 7575 10400 10405
* 127 10046
+ 10407 10407
* 142 10049
+ 10409 10409
= 10410 1
+ 10300 10407
+ 10303 10409
= 10413 10401
= 10409 1
+ 127 8414
+ 142 8431
= 10417 1
+ 127 8413
+ 3818 10419
+ 142 8430
+ 1329 10421
= 10422 3846
spec 7476 7281 7481
refl 10420
law 10425
subst 10423 10419 10299 10424 10426
spec 7476 8413 7481
subst 10418 10420 10300 10427 10428
* 127 10045
+ 4940 10430
* 142 10048
+ 4906 10432
= 10433 1
+ 127 10430
+ 142 10432
= 10436 143
= 10432 1
* 127 9662
+ 163 10439
* 142 9666
+ 161 10441
= 10442 1
+ 3818 10439
+ 1329 10441
= 10445 3846
= 10441 1
+ 163 9900
+ 161 9902
= 10449 1
+ 3818 9900
+ 1329 9902
= 10452 3846
refl 10451
law 10454
subst 10453 9900 7281 9917 10455
= 10449 9921
refl 10448
law 10458
subst 10457 163 3818 3929 10459
subst 10450 10451 8413 10456 10460
* 142 25
+ 161 558
= 10462 10463
spec 9914 5 9915
spec 10464 9661 10465
subst 10447 10448 8413 10461 10466
refl 10444
law 10468
subst 10446 10439 8413 10467 10469
+ 1 10441
= 10442 10471
refl 10440
law 10473
subst 10472 163 3818 3929 10474
subst 10443 10444 8414 10470 10475
spec 10464 9662 10465
subst 10438 10440 8414 10476 10477
refl 10435
law 10479
subst 10437 10430 8414 10478 10480
+ 1 10432
= 10433 10482
refl 10431
law 10484
subst 10483 4940 127 4942 10485
subst 10434 10435 10416 10481 10486
spec 9929 10045 9930
subst 10415 10431 10416 10487 10488
subst 10415 10416 10300 10429 10489
refl 10412
law 10491
subst 10414 10407 10300 10490 10492
+ 1 10409
= 10410 10494
refl 10408
law 10496
subst 10495 10407 10300 10490 10497
subst 10411 10412 10301 10493 10498
spec 9701 10046 9707
subst 10298 10408 10301 10499 10500
subst 10298 10301 7575 10406 10501
refl 10295
law 10503
subst 10297 10290 7575 10502 10504
+ 1 10292
= 10293 10506
= 10246 1
* 5 10045
+ 5956 10509
* 17 10048
+ 6021 10511
= 10512 1
+ 5 10509
+ 17 10511
= 10515 25
= 10511 1
* 5 9662
+ 250 10518
* 17 9666
+ 249 10520
= 10521 971
= 10520 1
* 5 9661
+ 250 10524
* 17 9665
+ 249 10526
= 10527 971
* 17 143
+ 1329 70
= 10529 10530
spec 4576 127 4577
spec 10531 127 10532
refl 10525
law 10534
subst 10528 10524 6354 10533 10535
spec 4572 9661 4578
subst 10523 10525 9081 10536 10537
refl 10519
law 10539
subst 10522 10518 9081 10538 10540
spec 4572 9662 4578
subst 10517 10519 10116 10541 10542
refl 10514
law 10544
subst 10516 10509 10116 10543 10545
+ 1 10511
= 10512 10547
refl 10510
law 10549
subst 10548 5956 5 6026 10550
subst 10513 10514 10117 10546 10551
spec 6038 10045 6039
subst 10508 10510 10117 10552 10553
refl 10291
law 10555
subst 10507 10243 10117 10554 10556
subst 10294 10295 10254 10505 10557
spec 9715 10046 9716
subst 10253 10291 10254 10558 10559
subst 10253 10254 10120 10289 10560
refl 10250
law 10562
subst 10252 10244 10120 10561 10563
+ 1 10247
= 10248 10565
refl 10245
law 10567
subst 10566 10243 10117 10554 10568
subst 10249 10250 10121 10564 10569
* 10048 1
+ 70 9713
= 10571 10572
spec 4607 9662 4608
spec 10573 10046 10574
subst 10115 10245 10121 10570 10575
subst 10115 10121 7585 10242 10576
refl 10112
law 10578
subst 10114 10106 7585 10577 10579
+ 1 10109
= 10110 10581
= 10108 1
* 51 10045
+ 861 10584
* 51 10048
+ 861 10586
= 10587 1
+ 51 10584
+ 51 10586
= 10590 275
= 10586 1
* 51 9662
+ 1446 10593
* 51 9666
+ 5996 10595
= 10596 1
+ 5 10593
+ 17 10595
= 10599 25
= 10595 1
+ 1446 9951
+ 5996 9953
= 10603 1
+ 5 9951
+ 17 9953
= 10606 25
refl 10605
law 10608
subst 10607 9951 9661 9983 10609
= 10603 9987
refl 10602
law 10612
subst 10611 1446 5 6001 10613
subst 10604 10605 9662 10610 10614
spec 7162 9661 7163
subst 10601 10602 9662 10615 10616
refl 10598
law 10618
subst 10600 10593 9662 10617 10619
+ 1 10595
= 10596 10621
refl 10594
law 10623
subst 10622 1446 5 6001 10624
subst 10597 10598 10045 10620 10625
spec 7162 9662 7163
subst 10592 10594 10045 10626 10627
refl 10589
law 10629
subst 10591 10584 10045 10628 10630
+ 1 10586
= 10587 10632
refl 10585
law 10634
subst 10633 861 51 9989 10635
subst 10588 10589 10046 10631 10636
spec 9996 10045 9997
subst 10583 10585 10046 10637 10638
refl 10107
law 10640
subst 10582 10105 10046 10639 10641
subst 10111 10112 10052 10580 10642
* 10049 1
+ 55 10571
= 10644 10645
spec 2308 10045 2309
spec 10646 10046 10647
subst 10051 10107 10052 10643 10648
subst 10051 10052 7304 10104 10649
* 10046 7245
* 10049 7248
= 10652 10644
= 7248 1
+ 10045 51
+ 10048 51
= 10656 1
+ 5 9663
spec 9743 9662 9748
+ 5 9736
+ 17 9737
= 10661 25
refl 10660
law 10663
subst 10662 9736 9663 9784 10664
spec 10092 51 10093
subst 10657 10660 10658 10665 10666
subst 10657 10658 10046 10659 10667
= 7248 6802
= 7247 1
* 2279 622
* 2279 528
= 10672 1
+ 622 622
+ 528 528
= 10675 1
+ 5 9787
+ 142 528
+ 17 10678
= 10679 25
refl 10677
law 10681
subst 10680 9787 9662 9788 10682
+ 528 1
= 10684 7546
spec 6404 127 6405
spec 10685 622 10686
subst 10676 10677 10045 10683 10687
* 51 622
+ 10689 10689
* 51 528
+ 10691 10691
= 10692 1
+ 622 10689
+ 528 10691
= 10695 10684
= 10691 1
+ 1446 9960
+ 5996 9962
= 10699 1
+ 5 9960
+ 17 9962
= 10702 25
refl 10701
law 10704
subst 10703 9960 127 9968 10705
= 10699 9972
refl 10698
law 10708
subst 10707 1446 5 6001 10709
subst 10700 10701 622 10706 10710
spec 7162 127 7163
subst 10697 10698 622 10711 10712
refl 10694
law 10714
subst 10696 10689 622 10713 10715
+ 1 10691
= 10692 10717
refl 10690
law 10719
subst 10718 10689 622 10713 10720
subst 10693 10694 10674 10716 10721
spec 2303 622 2310
subst 10673 10690 10674 10722 10723
subst 10673 10674 10045 10688 10724
* 2279 150
* 2279 148
= 10727 2301
refl 10726
law 10729
subst 10728 150 622 9790 10730
* 1 148
= 7247 10732
refl 7244
law 10734
subst 10733 338 2279 2330 10735
subst 10670 10726 10671 10731 10736
subst 10670 10671 10045 10725 10737
refl 7245
law 10739
subst 10669 7244 10045 10738 10740
subst 10654 10655 10046 10668 10741
refl 10651
law 10743
subst 10653 7245 10046 10742 10744
* 1 7248
= 7249 10746
refl 7246
law 10748
subst 10747 7245 10046 10742 10749
subst 7250 10651 10047 10745 10750
subst 7250 10047 7304 10650 10751
subst 7250 7304 7255 10044 10752
subst 7250 7255 7217 7280 10753
* 388 388
= 10755 7249
subst 450 17 150 7276 4894
subst 10756 150 17 10757 10749
subst 7243 7246 7217 10754 10758
= 252 7242
= 1 7241
refl 5851
law 10762
subst 10761 5851 529 1908 10763
refl 529
law 10765
subst 2637 529 5851 10764 10766
refl 7240
law 10768
subst 10760 5851 529 10767 10769
subst 7239 7240 7217 10759 10770
subst 7238 1796 7217 10771 1908
= 1 2651
+ 2650 1
+ 1 2650
= 10774 10775
spec 15 2356 1908
spec 10776 1795 10777
refl 2532
law 10779
subst 10773 2532 7235 10778 10780
subst 7237 2532 7217 10772 10781
= 2488 7236
= 1 6349
= 1 2650
= 2650 1
+ 2751 0
* 10787 10787
+ 2865 0
* 10789 10789
= 10790 1
* 4022 726
* 4022 1796
= 10793 1
* 4021 726
+ 2283 10795
* 4021 1796
+ 2285 10797
= 10798 1
+ 726 10795
+ 1796 10797
= 10801 2223
= 10797 1
+ 2283 2280
+ 2285 2281
= 10805 1
+ 726 2280
+ 1796 2281
= 10808 2223
refl 10807
law 10810
subst 10809 2280 2214 2312 10811
+ 1 2281
= 10805 10813
refl 10804
law 10815
subst 10814 2283 726 2291 10816
subst 10806 10807 7323 10812 10817
spec 4078 726 4079
subst 10803 10804 7323 10818 10819
refl 10800
law 10821
subst 10802 10795 7323 10820 10822
+ 1 10797
= 10798 10824
refl 10796
law 10826
subst 10825 2283 726 2291 10827
subst 10799 10800 7324 10823 10828
spec 4093 726 4094
subst 10794 10796 7324 10829 10830
= 6349 2313
refl 6347
law 10833
subst 10832 367 4022 4263 10834
subst 6350 10792 7324 10831 10835
subst 10784 6347 7324 10836 10834
* 9665 9665
* 2868 2868
= 10839 1
+ 2214 2214
spec 2266 2214 2272
+ 9902 9902
* 529 2868
+ 10844 10844
= 10845 1
+ 2214 9902
+ 2244 10844
= 10848 2264
* 529 5678
+ 1796 533
= 10850 10851
spec 2995 142 2996
spec 10852 142 10853
refl 10847
law 10855
subst 10849 9902 2214 10854 10856
+ 1 10844
= 10845 10858
refl 10843
law 10860
subst 10859 9902 2214 10854 10861
subst 10846 10847 10841 10857 10862
* 2868 1
+ 533 533
= 10864 10865
+ 688 5
* 10867 1
+ 691 59
= 10868 10869
all 10870
spec 80 142 1908
spec 10871 142 10872
spec 10866 9665 10873
subst 10840 10843 10841 10863 10874
subst 10840 10841 7324 10842 10875
* 9665 10787
* 2868 10789
= 10878 10864
= 10789 1
+ 9665 0
add0 9665
law 10882
= 10789 3514
= 2865 1
= 2912 1
= 2916 1
= 2920 5678
spec 56 142 1908
refl 9966
law 10890
subst 10888 9962 142 10889 10891
+ 1 2915
= 2916 10893
refl 9963
law 10895
subst 10894 9962 142 10889 10896
subst 10887 9966 9665 10892 10897
spec 2303 142 2310
subst 10886 9963 9665 10898 10899
= 2865 3042
refl 2751
law 10902
subst 10901 338 2279 2330 10903
subst 10885 10018 9665 10900 10904
refl 10787
law 10906
subst 10884 2751 9665 10905 10907
subst 10880 10881 9665 10883 10908
refl 10877
law 10910
subst 10879 10787 9665 10909 10911
* 1 10789
= 10790 10913
refl 10788
law 10915
subst 10914 10787 9665 10909 10916
subst 10791 10877 10838 10912 10917
subst 10791 10838 7324 10876 10918
subst 10791 7324 6347 10837 10919
= 252 10790
= 1 2071
= 1 10789
subst 10923 10787 2035 1908 10907
refl 2035
law 10925
subst 10922 2035 10787 10924 10926
subst 10921 10787 2035 10927 10916
subst 10786 10788 6347 10920 10928
refl 2356
law 10930
subst 10785 2356 6347 10929 10931
subst 10784 6347 2356 10932 10834
refl 7235
law 10934
subst 10783 2356 6347 10933 10935
subst 7234 7235 7217 10782 10936
mp 7218 7232 10937
subst 6350 6351 6348 7215 10938
* 726 4022
* 1796 4022
= 10941 1
* 726 51
* 726 4021
+ 10943 10944
* 1796 51
* 1796 4021
+ 10946 10947
= 10948 1
+ 726 10944
+ 1796 10947
= 10951 2223
= 10947 1
* 726 2279
+ 10943 10954
* 1796 2279
+ 10946 10956
= 10957 1
+ 726 10954
+ 1796 10956
= 10960 2223
= 10956 1
+ 10943 10943
+ 10946 10946
= 10964 1
+ 726 10943
+ 1796 10946
= 10967 2223
spec 53 726 1908
refl 10966
law 10970
subst 10968 10943 726 10969 10971
+ 1 10946
= 10964 10973
refl 10963
law 10975
subst 10974 10943 726 10969 10976
subst 10965 10966 2214 10972 10977
* 1796 275
+ 10946 6342
= 10979 10980
* 1795 8
* 1795 5
* 1795 1
+ 10983 10984
= 10982 10985
all 10986
spec 74 726 1908
spec 10987 51 10988
spec 10981 51 10989
subst 10962 10963 2214 10978 10990
refl 10959
law 10992
subst 10961 10954 2214 10991 10993
+ 1 10956
= 10957 10995
refl 10955
law 10997
subst 10996 10943 726 10969 10998
subst 10958 10959 7323 10994 10999
spec 10981 2279 10989
subst 10953 10955 7323 11000 11001
refl 10950
law 11003
subst 10952 10944 7323 11002 11004
+ 1 10947
= 10948 11006
refl 10945
law 11008
subst 11007 10943 726 10969 11009
subst 10949 10950 7324 11005 11010
spec 10981 4021 10989
subst 10942 10945 7324 11011 11012
= 6345 6342
* 726 367
refl 11015
law 11016
subst 11014 367 4022 4263 11017
subst 6346 10940 7324 11013 11018
subst 6346 7324 6347 10837 11019
subst 6346 6347 6348 10939 11020
subst 6344 367 208 1908 11021
mp 6327 6341 11022
mp 6324 1908 11023
intro 11024
gen 11025
mp 6296 6323 11026
intro 11027
dne 11028
refl 260
law 11030
subst 6294 260 6244 11029 11031
mp 6245 6293 11032
= 2367 1633
+ 2071 252
= 11035 250
= 2035 304
imp 11037 1638
imp 11038 89
imp 11039 89
imp 11036 11040
imp 11041 89
imp 11042 89
imp 11034 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
= 2807 1633
+ 2367 252
= 11053 250
= 2071 304
imp 11055 1638
imp 11056 89
imp 11057 89
imp 11054 11058
imp 11059 89
imp 11060 89
imp 11052 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
* 338 70
= 2367 11070
= 11035 249
+ 249 252
= 2035 11073
imp 1456 89
imp 11074 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 11071 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
spec 11067 5 1908
spec 11084 1 1908
= 2367 1
+ 1776 0
= 11090 1
= 353 4009
= 1 69
= 2251 1795
imp 11094 89
all 11095
imp 11096 89
* 5831 5831
= 6135 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
* 69 69
+ 11106 1
= 11107 1795
imp 11108 89
all 11109
imp 11110 89
s 69
* 11112 11112
= 6135 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
* 1137 1137
+ 11121 1
= 11122 2356
imp 11123 89
all 11124
imp 11125 89
s 2356
+ 11127 1
* 6059 6059
= 11128 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11126 11134
imp 11135 89
= 881 2356
imp 11137 89
all 11138
imp 11139 89
= 11128 875
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11140 11145
imp 11146 89
= 69 1
imp 11147 11148
imp 11136 11149
= 971 2650
imp 11151 89
all 11152
imp 11153 89
s 2650
+ 11155 1
= 11156 1594
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11154 11161
imp 11162 89
= 881 2650
imp 11164 89
all 11165
imp 11166 89
= 11156 875
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11167 11172
imp 11173 89
imp 11174 119
imp 11163 11175
all 11176
spec 1605 1796 1908
spec 11177 59 11178
spec 11150 529 11179
= 11122 5
imp 11181 89
all 11182
imp 11183 89
= 7 11129
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11184 11189
imp 11190 89
* 59 59
= 11106 1
* 6226 252
* 6247 250
= 11195 1
= 1 1795
* 6247 127
= 1795 11198
* 11198 208
= 6334 11200
* 2356 208
* 6269 142
* 11203 208
= 11202 11204
= 2356 11203
imp 11205 11206
* 2650 208
= 11208 236
= 2650 5
imp 11209 11210
all 11211
spec 244 1795 1908
spec 11212 11198 11213
spec 11207 1 11214
* 2356 1
* 11203 1
= 11216 11217
* 2356 367
= 11219 1
* 11198 367
* 367 2356
= 11222 1
* 367 11198
* 367 11203
= 11225 1
+ 3857 3857
+ 3857 11227
+ 3857 11228
+ 3965 11229
+ 3965 11230
+ 3965 11231
+ 3965 11232
+ 127 11233
+ 127 11234
+ 127 11235
+ 127 11236
* 11203 367
= 1 11238
= 11238 1
+ 3965 3857
+ 127 11241
* 11242 4022
* 142 688
+ 2983 11244
+ 142 11245
* 11246 4022
= 11247 1
+ 127 9661
+ 127 11249
+ 11250 11233
+ 142 9665
+ 142 11252
+ 11244 11244
+ 11244 11254
+ 11244 11255
+ 2983 11256
+ 2983 11257
+ 2983 11258
+ 2983 11259
+ 11253 11260
= 11261 1
+ 11249 11233
+ 127 11263
+ 11252 11260
+ 142 11265
= 11266 143
= 11265 1
+ 9661 11233
+ 127 11269
+ 9665 11260
+ 142 11271
= 11272 143
spec 9770 11233 9771
refl 11270
law 11275
subst 11273 11269 11235 11274 11276
+ 11252 1
+ 142 9768
= 11278 11279
spec 2230 9661 2231
spec 11280 11233 11281
subst 11268 11270 11236 11277 11282
refl 11264
law 11284
subst 11267 11263 11236 11283 11285
+ 11253 1
+ 142 11278
= 11287 11288
spec 2230 11249 2231
spec 11289 11233 11290
subst 11262 11264 11237 11286 11291
* 127 4022
* 11241 4022
+ 11293 11294
* 142 4022
* 11245 4022
+ 11296 11297
= 11298 1
+ 11250 11294
+ 11253 11297
= 11301 11287
= 11297 1
+ 3965 3965
+ 3965 11304
+ 3965 11305
+ 11306 11229
+ 2983 2984
+ 2983 11308
+ 11309 11256
= 11310 1
+ 11305 11229
+ 3965 11312
+ 11308 11256
+ 2983 11314
+ 2983 1
= 11315 11316
= 11314 1
+ 11304 11229
+ 3965 11319
+ 2984 11256
+ 2983 11321
= 11322 11316
+ 2984 1
+ 2983 11316
= 11324 11325
+ 2989 5
+ 11327 1
+ 2989 8
= 11328 11329
all 11330
spec 23 3965 1908
spec 11331 3965 11332
spec 11326 11229 11333
refl 11320
law 11335
subst 11323 11319 11231 11334 11336
+ 11308 1
+ 2983 11324
= 11338 11339
spec 11331 11304 11332
spec 11340 11229 11341
subst 11318 11320 11232 11337 11342
refl 11313
law 11344
subst 11317 11312 11232 11343 11345
+ 11309 1
+ 2983 11338
= 11347 11348
spec 11331 11305 11332
spec 11349 11229 11350
subst 11311 11313 11233 11346 11351
* 3965 4022
* 3857 4022
+ 11353 11354
* 2983 4022
* 11244 4022
+ 11356 11357
= 11358 1
+ 11306 11354
+ 11309 11357
= 11361 11347
= 11357 1
* 3857 51
* 3857 4021
+ 11364 11365
* 11244 51
* 11244 4021
+ 11367 11368
= 11369 1
+ 3857 11365
+ 11244 11368
+ 11244 1
= 11372 11373
= 11368 1
* 3857 2279
+ 11364 11376
* 11244 2279
+ 11367 11378
= 11379 1
+ 3857 11376
+ 11244 11378
= 11382 11373
= 11378 1
+ 11364 11364
+ 11367 11367
= 11386 1
+ 3857 11364
+ 11244 11367
= 11389 11373
spec 53 3857 1908
refl 11388
law 11392
subst 11390 11364 3857 11391 11393
+ 1 11367
= 11386 11395
refl 11385
law 11397
subst 11396 11364 3857 11391 11398
subst 11387 11388 11227 11394 11399
* 11244 275
* 11244 1
+ 11367 11402
= 11401 11403
* 529 2035
* 11405 8
* 11405 5
* 11405 1
+ 11407 11408
= 11406 11409
all 11410
spec 74 3857 1908
spec 11411 51 11412
spec 11404 51 11413
subst 11384 11385 11227 11400 11414
refl 11381
law 11416
subst 11383 11376 11227 11415 11417
+ 1 11378
= 11379 11419
refl 11377
law 11421
subst 11420 11364 3857 11391 11422
subst 11380 11381 11228 11418 11423
spec 11404 2279 11413
subst 11375 11377 11228 11424 11425
refl 11371
law 11427
subst 11374 11365 11228 11426 11428
+ 1 11368
= 11369 11430
refl 11366
law 11432
subst 11431 11364 3857 11391 11433
subst 11370 11371 11229 11429 11434
spec 11404 4021 11413
subst 11363 11366 11229 11435 11436
refl 11360
law 11438
subst 11362 11354 11229 11437 11439
+ 1 11357
= 11358 11441
= 11356 1
* 3965 51
* 3965 4021
+ 11444 11445
* 2983 51
* 2983 4021
+ 11447 11448
= 11449 1
+ 3965 11445
+ 2983 11448
= 11452 11316
= 11448 1
* 3965 2279
+ 11444 11455
* 2983 2279
+ 11447 11457
= 11458 1
+ 3965 11455
+ 2983 11457
= 11461 11316
= 11457 1
+ 11444 11444
+ 11447 11447
= 11465 1
+ 3965 11444
+ 2983 11447
= 11468 11316
spec 53 3965 1908
refl 11467
law 11471
subst 11469 11444 3965 11470 11472
+ 1 11447
= 11465 11474
refl 11464
law 11476
subst 11475 11444 3965 11470 11477
subst 11466 11467 11304 11473 11478
* 2983 275
* 2983 1
+ 11447 11481
= 11480 11482
* 2989 8
* 2989 5
* 2989 1
+ 11485 11486
= 11484 11487
all 11488
spec 74 3965 1908
spec 11489 51 11490
spec 11483 51 11491
subst 11463 11464 11304 11479 11492
refl 11460
law 11494
subst 11462 11455 11304 11493 11495
+ 1 11457
= 11458 11497
refl 11456
law 11499
subst 11498 11444 3965 11470 11500
subst 11459 11460 11305 11496 11501
spec 11483 2279 11491
subst 11454 11456 11305 11502 11503
refl 11451
law 11505
subst 11453 11445 11305 11504 11506
+ 1 11448
= 11449 11508
refl 11446
law 11510
subst 11509 11444 3965 11470 11511
subst 11450 11451 11306 11507 11512
spec 11483 4021 11491
subst 11443 11446 11306 11513 11514
refl 11355
law 11516
subst 11442 11353 11306 11515 11517
subst 11359 11360 11307 11440 11518
* 11245 1
+ 11481 11402
= 11520 11521
* 11327 1
+ 11486 59
= 11523 11524
all 11525
spec 80 3965 1908
spec 11526 3857 11527
spec 11522 4022 11528
subst 11303 11355 11307 11519 11529
subst 11303 11307 11233 11352 11530
refl 11300
law 11532
subst 11302 11294 11233 11531 11533
+ 1 11297
= 11298 11535
= 11296 1
* 127 4021
+ 4940 11538
* 142 4021
+ 4906 11540
= 11541 1
+ 127 11538
+ 142 11540
= 11544 143
= 11540 1
* 127 2279
+ 4940 11547
* 142 2279
+ 4906 11549
= 11550 1
+ 127 11547
+ 142 11549
= 11553 143
= 11549 1
+ 4940 4940
+ 4906 4906
= 11557 1
+ 127 4940
+ 142 4906
= 11560 143
refl 11559
law 11562
subst 11561 4940 127 4942 11563
+ 1 4906
= 11557 11565
refl 11556
law 11567
subst 11566 4940 127 4942 11568
subst 11558 11559 9661 11564 11569
spec 9929 51 9930
subst 11555 11556 9661 11570 11571
refl 11552
law 11573
subst 11554 11547 9661 11572 11574
+ 1 11549
= 11550 11576
refl 11548
law 11578
subst 11577 4940 127 4942 11579
subst 11551 11552 11249 11575 11580
spec 9929 2279 9930
subst 11546 11548 11249 11581 11582
refl 11543
law 11584
subst 11545 11538 11249 11583 11585
+ 1 11540
= 11541 11587
refl 11539
law 11589
subst 11588 4940 127 4942 11590
subst 11542 11543 11250 11586 11591
spec 9929 4021 9930
subst 11537 11539 11250 11592 11593
refl 11295
law 11595
subst 11536 11293 11250 11594 11596
subst 11299 11300 11251 11534 11597
* 11246 1
+ 558 11520
= 11599 11600
spec 9705 11241 9706
spec 11601 4022 11602
subst 11248 11295 11251 11598 11603
subst 11248 11251 11237 11292 11604
* 11242 367
* 11246 367
= 11607 11599
refl 11606
law 11609
subst 11608 367 4022 4263 11610
= 11238 6720
= 11203 1
+ 142 529
+ 51 11614
* 11615 127
+ 529 688
+ 51 11617
* 11618 142
= 11619 1
* 11614 127
+ 9960 11621
* 11617 142
+ 9962 11623
= 11624 1
+ 127 11621
+ 142 11623
= 11627 143
= 11623 1
+ 1189 1419
* 688 142
+ 3009 11631
= 11632 1
+ 3965 1419
+ 2983 11631
= 11635 11316
spec 3018 127 3019
refl 11634
law 11638
subst 11636 1419 3857 11637 11639
+ 1 11631
= 11632 11641
= 533 3042
spec 66 142 1908
spec 11643 127 11644
refl 11630
law 11646
subst 11642 1189 3965 11645 11647
subst 11633 11634 11241 11640 11648
* 11617 1
+ 533 691
= 11650 11651
spec 10871 529 10872
spec 11652 127 11653
subst 11629 11630 11241 11649 11654
refl 11626
law 11656
subst 11628 11621 11241 11655 11657
+ 1 11623
= 11624 11659
refl 11622
law 11661
subst 11660 9960 127 9968 11662
subst 11625 11626 11242 11658 11663
* 11618 1
+ 55 11650
= 11665 11666
spec 2308 11614 2309
spec 11667 127 11668
subst 11620 11622 11242 11664 11669
= 11203 3895
= 6269 1
+ 11614 51
+ 11617 51
= 11674 1
+ 51 529
+ 142 11676
+ 529 275
+ 51 5678
= 11678 11679
+ 688 8
+ 5 2881
= 11681 11682
all 11683
spec 34 142 1908
spec 11684 51 11685
spec 11680 529 11686
+ 529 51
+ 142 11688
+ 688 51
+ 529 11690
= 11691 5678
+ 1 688
= 2881 11693
spec 15 529 1908
spec 11694 51 11695
refl 11689
law 11697
subst 11692 11688 11676 11696 11698
+ 11617 1
+ 529 2881
= 11700 11701
+ 10867 1
= 11703 11681
all 11704
spec 23 142 1908
spec 11705 529 11706
spec 11702 51 11707
subst 11675 11689 11677 11699 11708
subst 11675 11677 11615 11687 11709
= 6269 6802
spec 11694 142 11695
refl 6247
law 11713
subst 11711 6246 11614 11712 11714
subst 11672 11673 11615 11710 11715
refl 11198
law 11717
subst 11671 6247 11615 11716 11718
subst 11613 11616 11242 11670 11719
refl 11221
law 11721
subst 11612 11198 11242 11720 11722
subst 11240 11606 11243 11611 11723
subst 11240 11243 11237 11605 11724
subst 11239 11221 11237 11725 11722
* 4022 11242
* 4022 11246
= 11728 1
+ 3965 11228
+ 3965 11730
+ 3965 11731
+ 127 11732
+ 127 11733
+ 127 11734
+ 11242 11735
+ 2983 11255
+ 2983 11737
+ 2983 11738
+ 142 11739
+ 142 11740
+ 142 11741
+ 11246 11742
= 11743 1
+ 11241 11735
+ 127 11745
+ 11245 11742
+ 142 11747
= 11748 143
= 11747 1
+ 127 11232
+ 127 11751
+ 127 11752
+ 3965 11753
+ 142 11259
+ 142 11755
+ 142 11756
+ 2983 11757
= 11758 1
+ 3965 11752
+ 127 11760
+ 2983 11756
+ 142 11762
= 11763 143
= 11762 1
+ 3965 11751
+ 127 11766
+ 2983 11755
+ 142 11768
= 11769 143
+ 2983 143
+ 142 11316
= 11771 11772
+ 5 3016
= 11329 11774
all 11775
spec 34 3965 1908
spec 11776 127 11777
spec 11773 11232 11778
refl 11767
law 11780
subst 11770 11766 11234 11779 11781
spec 11773 11751 11778
subst 11765 11767 11235 11782 11783
refl 11761
law 11785
subst 11764 11760 11235 11784 11786
spec 11773 11752 11778
subst 11759 11761 11236 11787 11788
+ 3857 11735
+ 3965 11790
+ 11244 11742
+ 2983 11792
= 11793 11316
= 11792 1
+ 3857 11734
+ 127 11796
+ 11244 11741
+ 142 11798
= 11799 143
= 11798 1
+ 3857 11733
+ 127 11802
+ 11244 11740
+ 142 11804
= 11805 143
= 11804 1
+ 3857 11732
+ 127 11808
+ 11244 11739
+ 142 11810
= 11811 143
= 11810 1
+ 3857 11731
+ 3965 11814
+ 11244 11738
+ 2983 11816
= 11817 11316
= 11816 1
+ 3857 11730
+ 3965 11820
+ 11244 11737
+ 2983 11822
= 11823 11316
+ 11244 11316
+ 2983 11373
= 11825 11826
+ 11405 8
+ 11405 1
+ 5 11829
= 11828 11830
all 11831
spec 34 3857 1908
spec 11832 3965 11833
spec 11827 11228 11834
refl 11821
law 11836
subst 11824 11820 11230 11835 11837
spec 11827 11730 11834
subst 11819 11821 11231 11838 11839
refl 11815
law 11841
subst 11818 11814 11231 11840 11842
spec 11827 11731 11834
subst 11813 11815 11232 11843 11844
refl 11809
law 11846
subst 11812 11808 11232 11845 11847
+ 11244 143
+ 142 11373
= 11849 11850
spec 11832 127 11833
spec 11851 11732 11852
subst 11807 11809 11751 11848 11853
refl 11803
law 11855
subst 11806 11802 11751 11854 11856
spec 11851 11733 11852
subst 11801 11803 11752 11857 11858
refl 11797
law 11860
subst 11800 11796 11752 11859 11861
spec 11851 11734 11852
subst 11795 11797 11753 11862 11863
refl 11791
law 11865
subst 11794 11790 11753 11864 11866
+ 11245 1
= 11868 11826
spec 11331 3857 11332
spec 11869 11735 11870
subst 11750 11791 11754 11867 11871
subst 11750 11754 11236 11789 11872
refl 11746
law 11874
subst 11749 11745 11236 11873 11875
+ 11246 1
+ 142 11868
= 11877 11878
spec 2230 11241 2231
spec 11879 11735 11880
subst 11744 11746 11237 11876 11881
* 51 11242
* 4021 11242
+ 11883 11884
* 51 11246
* 4021 11246
+ 11886 11887
= 11888 1
+ 11242 11884
+ 11246 11887
= 11891 11877
= 11887 1
+ 3965 11227
+ 3965 11894
+ 127 11895
+ 127 11896
+ 11242 11897
+ 2983 11254
+ 2983 11899
+ 142 11900
+ 142 11901
+ 11246 11902
= 11903 1
+ 11241 11897
+ 127 11905
+ 11245 11902
+ 142 11907
= 11908 143
= 11907 1
+ 127 11731
+ 127 11911
+ 3965 11912
+ 142 11738
+ 142 11914
+ 2983 11915
= 11916 1
+ 3965 11911
+ 127 11918
+ 2983 11914
+ 142 11920
= 11921 143
spec 11773 11731 11778
refl 11919
law 11924
subst 11922 11918 11733 11923 11925
spec 11773 11911 11778
subst 11917 11919 11734 11926 11927
+ 3857 11897
+ 3965 11929
+ 11244 11902
+ 2983 11931
= 11932 11316
= 11931 1
+ 3857 11896
+ 127 11935
+ 11244 11901
+ 142 11937
= 11938 143
= 11937 1
+ 3857 11895
+ 127 11941
+ 11244 11900
+ 142 11943
= 11944 143
= 11943 1
+ 3857 11894
+ 3965 11947
+ 11244 11899
+ 2983 11949
= 11950 11316
spec 11827 11227 11834
refl 11948
law 11953
subst 11951 11947 11730 11952 11954
spec 11827 11894 11834
subst 11946 11948 11731 11955 11956
refl 11942
law 11958
subst 11945 11941 11731 11957 11959
spec 11851 11895 11852
subst 11940 11942 11911 11960 11961
refl 11936
law 11963
subst 11939 11935 11911 11962 11964
spec 11851 11896 11852
subst 11934 11936 11912 11965 11966
refl 11930
law 11968
subst 11933 11929 11912 11967 11969
spec 11869 11897 11870
subst 11910 11930 11913 11970 11971
subst 11910 11913 11734 11928 11972
refl 11906
law 11974
subst 11909 11905 11734 11973 11975
spec 11879 11897 11880
subst 11904 11906 11735 11976 11977
* 2279 11242
+ 11883 11979
* 2279 11246
+ 11886 11981
= 11982 1
+ 11242 11979
+ 11246 11981
= 11985 11877
= 11981 1
+ 11242 11242
+ 11246 11246
= 11989 1
+ 11241 11242
+ 127 11991
+ 11245 11246
+ 142 11993
= 11994 143
= 11993 1
+ 127 11894
+ 3965 11997
spec 11773 11894 11778
+ 3857 11242
+ 3965 12000
+ 11244 11246
+ 2983 12002
= 12003 11316
= 12002 1
+ 3857 11241
+ 127 12006
+ 11244 11245
+ 142 12008
= 12009 143
spec 11827 3857 11834
refl 12007
law 12012
subst 12010 12006 11894 12011 12013
spec 11851 11241 11852
subst 12005 12007 11997 12014 12015
refl 12001
law 12017
subst 12004 12000 11997 12016 12018
spec 11869 11242 11870
subst 11996 12001 11998 12019 12020
subst 11996 11998 11896 11999 12021
refl 11992
law 12023
subst 11995 11991 11896 12022 12024
spec 11879 11242 11880
subst 11990 11992 11897 12025 12026
+ 11883 11883
+ 11886 11886
= 12029 1
+ 11242 11883
+ 11246 11886
= 12032 11877
= 11886 1
* 51 11241
+ 9960 12035
* 51 11245
+ 9962 12037
= 12038 1
+ 127 12035
+ 142 12037
= 12041 143
= 12037 1
* 51 3965
* 51 3857
+ 12044 12045
* 51 2983
* 51 11244
+ 12047 12048
= 12049 1
+ 3965 12045
+ 2983 12048
= 12052 11316
spec 56 3857 1908
refl 12051
law 12055
subst 12053 12045 3857 12054 12056
+ 1 12048
= 12049 12058
spec 56 3965 1908
refl 12046
law 12061
subst 12059 12044 3965 12060 12062
subst 12050 12051 11241 12057 12063
* 51 11316
+ 12047 55
= 12065 12066
spec 4819 3965 4820
spec 12067 3857 12068
subst 12043 12046 11241 12064 12069
refl 12040
law 12071
subst 12042 12035 11241 12070 12072
+ 1 12037
= 12038 12074
refl 12036
law 12076
subst 12075 9960 127 9968 12077
subst 12039 12040 11242 12073 12078
spec 9980 11241 9981
subst 12034 12036 11242 12079 12080
refl 12031
law 12082
subst 12033 11883 11242 12081 12083
+ 1 11886
= 12029 12085
refl 12028
law 12087
subst 12086 11883 11242 12081 12088
subst 12030 12031 11988 12084 12089
spec 2303 11242 2310
subst 11987 12028 11988 12090 12091
subst 11987 11988 11897 12027 12092
refl 11984
law 12094
subst 11986 11979 11897 12093 12095
+ 1 11981
= 11982 12097
refl 11980
law 12099
subst 12098 11883 11242 12081 12100
subst 11983 11984 11898 12096 12101
spec 4078 11242 4079
subst 11893 11980 11898 12102 12103
subst 11893 11898 11735 11978 12104
refl 11890
law 12106
subst 11892 11884 11735 12105 12107
+ 1 11887
= 11888 12109
refl 11885
law 12111
subst 12110 11883 11242 12081 12112
subst 11889 11890 11736 12108 12113
spec 4093 11242 4094
subst 11729 11885 11736 12114 12115
subst 11729 11736 11237 11882 12116
* 4022 11198
* 4022 11203
= 12119 4091
refl 12118
law 12121
subst 12120 11198 11242 11720 12122
* 1 11203
= 11225 12124
refl 11224
law 12126
subst 12125 367 4022 4263 12127
subst 11226 12118 11727 12123 12128
subst 11226 11727 11237 12117 12129
subst 11226 11237 11221 11726 12130
+ 2650 7224
+ 2650 11224
= 12132 12133
+ 1 11222
+ 1 11225
= 12135 12136
= 11222 11225
imp 12137 12138
* 367 2650
+ 1 12140
= 12141 13
= 12140 5
imp 12142 12143
all 12144
spec 46 7224 1908
spec 12145 11224 12146
spec 12139 2650 12147
+ 2674 11222
= 12149 1
+ 2650 2674
* 2807 2807
+ 2674 12152
= 12153 1
+ 2674 2650
+ 12152 2674
= 12156 1
+ 2865 51
* 12158 12158
= 12159 1
* 338 709
+ 12161 51
* 12162 12162
+ 688 142
* 338 12164
+ 12165 51
* 12166 12166
= 12167 1
+ 529 709
+ 12169 51
* 12170 127
* 367 12171
+ 12159 12172
+ 688 12164
+ 12174 51
* 12175 142
* 367 12176
+ 252 12177
+ 2674 11225
= 12178 12179
+ 1776 51
= 1 12181
refl 12158
law 12183
subst 12182 12158 2071 1908 12184
+ 2881 51
* 12186 142
* 367 12187
+ 2674 12188
= 12189 12179
= 1 12164
refl 709
law 12192
subst 12191 709 142 1908 12193
refl 12133
law 12195
subst 12190 142 709 12194 12196
subst 12180 2071 12158 12185 12197
+ 1796 2244
+ 1796 12199
+ 529 12200
+ 529 12201
+ 529 12202
+ 529 12203
+ 3857 12204
+ 3857 12205
+ 3857 12206
+ 3857 12207
+ 3857 12208
+ 3857 12209
+ 3857 12210
+ 3857 12211
+ 260 12212
+ 260 12213
+ 260 12214
+ 260 12215
+ 127 12216
+ 127 12217
+ 127 12218
+ 127 12219
+ 51 12220
* 12181 12181
+ 12222 12177
= 1 12223
= 12223 1
+ 51 12204
+ 3857 11229
+ 3857 12227
+ 3857 12228
+ 3857 12229
+ 260 12230
+ 260 12231
+ 260 12232
+ 260 12233
+ 127 12234
+ 127 12235
+ 127 12236
+ 127 12237
+ 12226 12238
+ 1795 2462
+ 1795 12240
+ 688 12241
+ 688 12242
+ 688 12243
+ 688 12244
+ 51 12245
+ 11244 11256
+ 11244 12247
+ 11244 12248
+ 11244 12249
+ 726 12250
+ 726 12251
+ 726 12252
+ 726 12253
+ 142 12254
+ 142 12255
+ 142 12256
+ 142 12257
+ 12246 12258
= 12259 1
+ 12204 12238
+ 51 12261
+ 12245 12258
+ 51 12263
= 12264 275
= 12263 1
+ 3857 12203
+ 3857 12267
+ 3857 12268
+ 3857 12269
+ 3857 12270
+ 3857 12271
+ 3857 12272
+ 3857 12273
+ 260 12274
+ 260 12275
+ 260 12276
+ 260 12277
+ 127 12278
+ 127 12279
+ 127 12280
+ 127 12281
+ 529 12282
+ 11244 12244
+ 11244 12284
+ 11244 12285
+ 11244 12286
+ 11244 12287
+ 11244 12288
+ 11244 12289
+ 11244 12290
+ 726 12291
+ 726 12292
+ 726 12293
+ 726 12294
+ 142 12295
+ 142 12296
+ 142 12297
+ 142 12298
+ 688 12299
= 12300 1
+ 529 12281
+ 127 12302
+ 688 12298
+ 142 12304
= 12305 143
= 12304 1
+ 529 12280
+ 127 12308
+ 688 12297
+ 142 12310
= 12311 143
= 12310 1
+ 529 12279
+ 127 12314
+ 688 12296
+ 142 12316
= 12317 143
= 12316 1
+ 529 12278
+ 127 12320
+ 688 12295
+ 142 12322
= 12323 143
= 12322 1
+ 529 12277
+ 260 12326
+ 688 12294
+ 726 12328
= 12329 6090
= 12328 1
+ 529 12276
+ 260 12332
+ 688 12293
+ 726 12334
= 12335 6090
= 12334 1
+ 529 12275
+ 260 12338
+ 688 12292
+ 726 12340
= 12341 6090
= 12340 1
+ 529 12274
+ 260 12344
+ 688 12291
+ 726 12346
= 12347 6090
= 12346 1
+ 529 12273
+ 3857 12350
+ 688 12290
+ 11244 12352
= 12353 11373
= 12352 1
+ 529 12272
+ 3857 12356
+ 688 12289
+ 11244 12358
= 12359 11373
= 12358 1
+ 529 12271
+ 3857 12362
+ 688 12288
+ 11244 12364
= 12365 11373
= 12364 1
+ 529 12270
+ 3857 12368
+ 688 12287
+ 11244 12370
= 12371 11373
= 12370 1
+ 529 12269
+ 3857 12374
+ 688 12286
+ 11244 12376
= 12377 11373
= 12376 1
+ 529 12268
+ 3857 12380
+ 688 12285
+ 11244 12382
= 12383 11373
= 12382 1
+ 529 12267
+ 3857 12386
+ 688 12284
+ 11244 12388
= 12389 11373
+ 688 11373
+ 11244 2881
= 12391 12392
+ 2035 8
+ 2035 1
+ 5 12395
= 12394 12396
all 12397
spec 34 529 1908
spec 12398 3857 12399
spec 12393 12203 12400
refl 12387
law 12402
subst 12390 12386 12205 12401 12403
spec 12393 12267 12400
subst 12385 12387 12206 12404 12405
refl 12381
law 12407
subst 12384 12380 12206 12406 12408
spec 12393 12268 12400
subst 12379 12381 12207 12409 12410
refl 12375
law 12412
subst 12378 12374 12207 12411 12413
spec 12393 12269 12400
subst 12373 12375 12208 12414 12415
refl 12369
law 12417
subst 12372 12368 12208 12416 12418
spec 12393 12270 12400
subst 12367 12369 12209 12419 12420
refl 12363
law 12422
subst 12366 12362 12209 12421 12423
spec 12393 12271 12400
subst 12361 12363 12210 12424 12425
refl 12357
law 12427
subst 12360 12356 12210 12426 12428
spec 12393 12272 12400
subst 12355 12357 12211 12429 12430
refl 12351
law 12432
subst 12354 12350 12211 12431 12433
spec 12393 12273 12400
subst 12349 12351 12212 12434 12435
refl 12345
law 12437
subst 12348 12344 12212 12436 12438
+ 688 6090
+ 726 2881
= 12440 12441
spec 12398 260 12399
spec 12442 12274 12443
subst 12343 12345 12213 12439 12444
refl 12339
law 12446
subst 12342 12338 12213 12445 12447
spec 12442 12275 12443
subst 12337 12339 12214 12448 12449
refl 12333
law 12451
subst 12336 12332 12214 12450 12452
spec 12442 12276 12443
subst 12331 12333 12215 12453 12454
refl 12327
law 12456
subst 12330 12326 12215 12455 12457
spec 12442 12277 12443
subst 12325 12327 12216 12458 12459
refl 12321
law 12461
subst 12324 12320 12216 12460 12462
+ 688 143
+ 142 2881
= 12464 12465
spec 12398 127 12399
spec 12466 12278 12467
subst 12319 12321 12217 12463 12468
refl 12315
law 12470
subst 12318 12314 12217 12469 12471
spec 12466 12279 12467
subst 12313 12315 12218 12472 12473
refl 12309
law 12475
subst 12312 12308 12218 12474 12476
spec 12466 12280 12467
subst 12307 12309 12219 12477 12478
refl 12303
law 12480
subst 12306 12302 12219 12479 12481
spec 12466 12281 12467
subst 12301 12303 12220 12482 12483
+ 12203 12238
+ 529 12485
+ 12244 12258
+ 688 12487
= 12488 2881
= 12487 1
+ 3857 12202
+ 3857 12491
+ 3857 12492
+ 3857 12493
+ 3857 12494
+ 3857 12495
+ 3857 12496
+ 3857 12497
+ 260 12498
+ 260 12499
+ 260 12500
+ 260 12501
+ 127 12502
+ 127 12503
+ 127 12504
+ 127 12505
+ 529 12506
+ 11244 12243
+ 11244 12508
+ 11244 12509
+ 11244 12510
+ 11244 12511
+ 11244 12512
+ 11244 12513
+ 11244 12514
+ 726 12515
+ 726 12516
+ 726 12517
+ 726 12518
+ 142 12519
+ 142 12520
+ 142 12521
+ 142 12522
+ 688 12523
= 12524 1
+ 529 12505
+ 127 12526
+ 688 12522
+ 142 12528
= 12529 143
= 12528 1
+ 529 12504
+ 127 12532
+ 688 12521
+ 142 12534
= 12535 143
= 12534 1
+ 529 12503
+ 127 12538
+ 688 12520
+ 142 12540
= 12541 143
= 12540 1
+ 529 12502
+ 127 12544
+ 688 12519
+ 142 12546
= 12547 143
= 12546 1
+ 529 12501
+ 260 12550
+ 688 12518
+ 726 12552
= 12553 6090
= 12552 1
+ 529 12500
+ 260 12556
+ 688 12517
+ 726 12558
= 12559 6090
= 12558 1
+ 529 12499
+ 260 12562
+ 688 12516
+ 726 12564
= 12565 6090
= 12564 1
+ 529 12498
+ 260 12568
+ 688 12515
+ 726 12570
= 12571 6090
= 12570 1
+ 529 12497
+ 3857 12574
+ 688 12514
+ 11244 12576
= 12577 11373
= 12576 1
+ 529 12496
+ 3857 12580
+ 688 12513
+ 11244 12582
= 12583 11373
= 12582 1
+ 529 12495
+ 3857 12586
+ 688 12512
+ 11244 12588
= 12589 11373
= 12588 1
+ 529 12494
+ 3857 12592
+ 688 12511
+ 11244 12594
= 12595 11373
= 12594 1
+ 529 12493
+ 3857 12598
+ 688 12510
+ 11244 12600
= 12601 11373
= 12600 1
+ 529 12492
+ 3857 12604
+ 688 12509
+ 11244 12606
= 12607 11373
= 12606 1
+ 529 12491
+ 3857 12610
+ 688 12508
+ 11244 12612
= 12613 11373
spec 12393 12202 12400
refl 12611
law 12616
subst 12614 12610 12267 12615 12617
spec 12393 12491 12400
subst 12609 12611 12268 12618 12619
refl 12605
law 12621
subst 12608 12604 12268 12620 12622
spec 12393 12492 12400
subst 12603 12605 12269 12623 12624
refl 12599
law 12626
subst 12602 12598 12269 12625 12627
spec 12393 12493 12400
subst 12597 12599 12270 12628 12629
refl 12593
law 12631
subst 12596 12592 12270 12630 12632
spec 12393 12494 12400
subst 12591 12593 12271 12633 12634
refl 12587
law 12636
subst 12590 12586 12271 12635 12637
spec 12393 12495 12400
subst 12585 12587 12272 12638 12639
refl 12581
law 12641
subst 12584 12580 12272 12640 12642
spec 12393 12496 12400
subst 12579 12581 12273 12643 12644
refl 12575
law 12646
subst 12578 12574 12273 12645 12647
spec 12393 12497 12400
subst 12573 12575 12274 12648 12649
refl 12569
law 12651
subst 12572 12568 12274 12650 12652
spec 12442 12498 12443
subst 12567 12569 12275 12653 12654
refl 12563
law 12656
subst 12566 12562 12275 12655 12657
spec 12442 12499 12443
subst 12561 12563 12276 12658 12659
refl 12557
law 12661
subst 12560 12556 12276 12660 12662
spec 12442 12500 12443
subst 12555 12557 12277 12663 12664
refl 12551
law 12666
subst 12554 12550 12277 12665 12667
spec 12442 12501 12443
subst 12549 12551 12278 12668 12669
refl 12545
law 12671
subst 12548 12544 12278 12670 12672
spec 12466 12502 12467
subst 12543 12545 12279 12673 12674
refl 12539
law 12676
subst 12542 12538 12279 12675 12677
spec 12466 12503 12467
subst 12537 12539 12280 12678 12679
refl 12533
law 12681
subst 12536 12532 12280 12680 12682
spec 12466 12504 12467
subst 12531 12533 12281 12683 12684
refl 12527
law 12686
subst 12530 12526 12281 12685 12687
spec 12466 12505 12467
subst 12525 12527 12282 12688 12689
+ 12202 12238
+ 529 12691
+ 12243 12258
+ 688 12693
= 12694 2881
= 12693 1
+ 3857 12201
+ 3857 12697
+ 3857 12698
+ 3857 12699
+ 3857 12700
+ 3857 12701
+ 3857 12702
+ 3857 12703
+ 260 12704
+ 260 12705
+ 260 12706
+ 260 12707
+ 127 12708
+ 127 12709
+ 127 12710
+ 127 12711
+ 529 12712
+ 11244 12242
+ 11244 12714
+ 11244 12715
+ 11244 12716
+ 11244 12717
+ 11244 12718
+ 11244 12719
+ 11244 12720
+ 726 12721
+ 726 12722
+ 726 12723
+ 726 12724
+ 142 12725
+ 142 12726
+ 142 12727
+ 142 12728
+ 688 12729
= 12730 1
+ 529 12711
+ 127 12732
+ 688 12728
+ 142 12734
= 12735 143
= 12734 1
+ 529 12710
+ 127 12738
+ 688 12727
+ 142 12740
= 12741 143
= 12740 1
+ 529 12709
+ 127 12744
+ 688 12726
+ 142 12746
= 12747 143
= 12746 1
+ 529 12708
+ 127 12750
+ 688 12725
+ 142 12752
= 12753 143
= 12752 1
+ 529 12707
+ 260 12756
+ 688 12724
+ 726 12758
= 12759 6090
= 12758 1
+ 529 12706
+ 260 12762
+ 688 12723
+ 726 12764
= 12765 6090
= 12764 1
+ 529 12705
+ 260 12768
+ 688 12722
+ 726 12770
= 12771 6090
= 12770 1
+ 529 12704
+ 260 12774
+ 688 12721
+ 726 12776
= 12777 6090
= 12776 1
+ 529 12703
+ 3857 12780
+ 688 12720
+ 11244 12782
= 12783 11373
= 12782 1
+ 529 12702
+ 3857 12786
+ 688 12719
+ 11244 12788
= 12789 11373
= 12788 1
+ 529 12701
+ 3857 12792
+ 688 12718
+ 11244 12794
= 12795 11373
= 12794 1
+ 529 12700
+ 3857 12798
+ 688 12717
+ 11244 12800
= 12801 11373
= 12800 1
+ 529 12699
+ 3857 12804
+ 688 12716
+ 11244 12806
= 12807 11373
= 12806 1
+ 529 12698
+ 3857 12810
+ 688 12715
+ 11244 12812
= 12813 11373
= 12812 1
+ 529 12697
+ 3857 12816
+ 688 12714
+ 11244 12818
= 12819 11373
spec 12393 12201 12400
refl 12817
law 12822
subst 12820 12816 12491 12821 12823
spec 12393 12697 12400
subst 12815 12817 12492 12824 12825
refl 12811
law 12827
subst 12814 12810 12492 12826 12828
spec 12393 12698 12400
subst 12809 12811 12493 12829 12830
refl 12805
law 12832
subst 12808 12804 12493 12831 12833
spec 12393 12699 12400
subst 12803 12805 12494 12834 12835
refl 12799
law 12837
subst 12802 12798 12494 12836 12838
spec 12393 12700 12400
subst 12797 12799 12495 12839 12840
refl 12793
law 12842
subst 12796 12792 12495 12841 12843
spec 12393 12701 12400
subst 12791 12793 12496 12844 12845
refl 12787
law 12847
subst 12790 12786 12496 12846 12848
spec 12393 12702 12400
subst 12785 12787 12497 12849 12850
refl 12781
law 12852
subst 12784 12780 12497 12851 12853
spec 12393 12703 12400
subst 12779 12781 12498 12854 12855
refl 12775
law 12857
subst 12778 12774 12498 12856 12858
spec 12442 12704 12443
subst 12773 12775 12499 12859 12860
refl 12769
law 12862
subst 12772 12768 12499 12861 12863
spec 12442 12705 12443
subst 12767 12769 12500 12864 12865
refl 12763
law 12867
subst 12766 12762 12500 12866 12868
spec 12442 12706 12443
subst 12761 12763 12501 12869 12870
refl 12757
law 12872
subst 12760 12756 12501 12871 12873
spec 12442 12707 12443
subst 12755 12757 12502 12874 12875
refl 12751
law 12877
subst 12754 12750 12502 12876 12878
spec 12466 12708 12467
subst 12749 12751 12503 12879 12880
refl 12745
law 12882
subst 12748 12744 12503 12881 12883
spec 12466 12709 12467
subst 12743 12745 12504 12884 12885
refl 12739
law 12887
subst 12742 12738 12504 12886 12888
spec 12466 12710 12467
subst 12737 12739 12505 12889 12890
refl 12733
law 12892
subst 12736 12732 12505 12891 12893
spec 12466 12711 12467
subst 12731 12733 12506 12894 12895
+ 12201 12238
+ 529 12897
+ 12242 12258
+ 688 12899
= 12900 2881
= 12899 1
+ 3857 12200
+ 3857 12903
+ 3857 12904
+ 3857 12905
+ 3857 12906
+ 3857 12907
+ 3857 12908
+ 3857 12909
+ 260 12910
+ 260 12911
+ 260 12912
+ 260 12913
+ 127 12914
+ 127 12915
+ 127 12916
+ 127 12917
+ 529 12918
+ 11244 12241
+ 11244 12920
+ 11244 12921
+ 11244 12922
+ 11244 12923
+ 11244 12924
+ 11244 12925
+ 11244 12926
+ 726 12927
+ 726 12928
+ 726 12929
+ 726 12930
+ 142 12931
+ 142 12932
+ 142 12933
+ 142 12934
+ 688 12935
= 12936 1
+ 529 12917
+ 127 12938
+ 688 12934
+ 142 12940
= 12941 143
= 12940 1
+ 529 12916
+ 127 12944
+ 688 12933
+ 142 12946
= 12947 143
= 12946 1
+ 529 12915
+ 127 12950
+ 688 12932
+ 142 12952
= 12953 143
= 12952 1
+ 529 12914
+ 127 12956
+ 688 12931
+ 142 12958
= 12959 143
= 12958 1
+ 529 12913
+ 260 12962
+ 688 12930
+ 726 12964
= 12965 6090
= 12964 1
+ 529 12912
+ 260 12968
+ 688 12929
+ 726 12970
= 12971 6090
= 12970 1
+ 529 12911
+ 260 12974
+ 688 12928
+ 726 12976
= 12977 6090
= 12976 1
+ 529 12910
+ 260 12980
+ 688 12927
+ 726 12982
= 12983 6090
= 12982 1
+ 529 12909
+ 3857 12986
+ 688 12926
+ 11244 12988
= 12989 11373
= 12988 1
+ 529 12908
+ 3857 12992
+ 688 12925
+ 11244 12994
= 12995 11373
= 12994 1
+ 529 12907
+ 3857 12998
+ 688 12924
+ 11244 13000
= 13001 11373
= 13000 1
+ 529 12906
+ 3857 13004
+ 688 12923
+ 11244 13006
= 13007 11373
= 13006 1
+ 529 12905
+ 3857 13010
+ 688 12922
+ 11244 13012
= 13013 11373
= 13012 1
+ 529 12904
+ 3857 13016
+ 688 12921
+ 11244 13018
= 13019 11373
= 13018 1
+ 529 12903
+ 3857 13022
+ 688 12920
+ 11244 13024
= 13025 11373
spec 12393 12200 12400
refl 13023
law 13028
subst 13026 13022 12697 13027 13029
spec 12393 12903 12400
subst 13021 13023 12698 13030 13031
refl 13017
law 13033
subst 13020 13016 12698 13032 13034
spec 12393 12904 12400
subst 13015 13017 12699 13035 13036
refl 13011
law 13038
subst 13014 13010 12699 13037 13039
spec 12393 12905 12400
subst 13009 13011 12700 13040 13041
refl 13005
law 13043
subst 13008 13004 12700 13042 13044
spec 12393 12906 12400
subst 13003 13005 12701 13045 13046
refl 12999
law 13048
subst 13002 12998 12701 13047 13049
spec 12393 12907 12400
subst 12997 12999 12702 13050 13051
refl 12993
law 13053
subst 12996 12992 12702 13052 13054
spec 12393 12908 12400
subst 12991 12993 12703 13055 13056
refl 12987
law 13058
subst 12990 12986 12703 13057 13059
spec 12393 12909 12400
subst 12985 12987 12704 13060 13061
refl 12981
law 13063
subst 12984 12980 12704 13062 13064
spec 12442 12910 12443
subst 12979 12981 12705 13065 13066
refl 12975
law 13068
subst 12978 12974 12705 13067 13069
spec 12442 12911 12443
subst 12973 12975 12706 13070 13071
refl 12969
law 13073
subst 12972 12968 12706 13072 13074
spec 12442 12912 12443
subst 12967 12969 12707 13075 13076
refl 12963
law 13078
subst 12966 12962 12707 13077 13079
spec 12442 12913 12443
subst 12961 12963 12708 13080 13081
refl 12957
law 13083
subst 12960 12956 12708 13082 13084
spec 12466 12914 12467
subst 12955 12957 12709 13085 13086
refl 12951
law 13088
subst 12954 12950 12709 13087 13089
spec 12466 12915 12467
subst 12949 12951 12710 13090 13091
refl 12945
law 13093
subst 12948 12944 12710 13092 13094
spec 12466 12916 12467
subst 12943 12945 12711 13095 13096
refl 12939
law 13098
subst 12942 12938 12711 13097 13099
spec 12466 12917 12467
subst 12937 12939 12712 13100 13101
+ 12200 12238
+ 529 13103
+ 12241 12258
+ 688 13105
= 13106 2881
= 13105 1
+ 3857 12199
+ 3857 13109
+ 3857 13110
+ 3857 13111
+ 3857 13112
+ 3857 13113
+ 3857 13114
+ 3857 13115
+ 260 13116
+ 260 13117
+ 260 13118
+ 260 13119
+ 127 13120
+ 127 13121
+ 127 13122
+ 127 13123
+ 1796 13124
+ 11244 12240
+ 11244 13126
+ 11244 13127
+ 11244 13128
+ 11244 13129
+ 11244 13130
+ 11244 13131
+ 11244 13132
+ 726 13133
+ 726 13134
+ 726 13135
+ 726 13136
+ 142 13137
+ 142 13138
+ 142 13139
+ 142 13140
+ 1795 13141
= 13142 1
+ 1796 13123
+ 127 13144
+ 1795 13140
+ 142 13146
= 13147 143
= 13146 1
+ 1796 13122
+ 127 13150
+ 1795 13139
+ 142 13152
= 13153 143
= 13152 1
+ 1796 13121
+ 127 13156
+ 1795 13138
+ 142 13158
= 13159 143
= 13158 1
+ 1796 13120
+ 127 13162
+ 1795 13137
+ 142 13164
= 13165 143
= 13164 1
+ 1796 13119
+ 260 13168
+ 1795 13136
+ 726 13170
= 13171 6090
= 13170 1
+ 1796 13118
+ 260 13174
+ 1795 13135
+ 726 13176
= 13177 6090
= 13176 1
+ 1796 13117
+ 260 13180
+ 1795 13134
+ 726 13182
= 13183 6090
= 13182 1
+ 1796 13116
+ 260 13186
+ 1795 13133
+ 726 13188
= 13189 6090
= 13188 1
+ 1796 13115
+ 3857 13192
+ 1795 13132
+ 11244 13194
= 13195 11373
= 13194 1
+ 1796 13114
+ 3857 13198
+ 1795 13131
+ 11244 13200
= 13201 11373
= 13200 1
+ 1796 13113
+ 3857 13204
+ 1795 13130
+ 11244 13206
= 13207 11373
= 13206 1
+ 1796 13112
+ 3857 13210
+ 1795 13129
+ 11244 13212
= 13213 11373
= 13212 1
+ 1796 13111
+ 3857 13216
+ 1795 13128
+ 11244 13218
= 13219 11373
= 13218 1
+ 1796 13110
+ 3857 13222
+ 1795 13127
+ 11244 13224
= 13225 11373
= 13224 1
+ 1796 13109
+ 3857 13228
+ 1795 13126
+ 11244 13230
= 13231 11373
+ 1795 11373
+ 11244 2251
= 13233 13234
spec 2491 3857 2492
spec 13235 12199 13236
refl 13229
law 13238
subst 13232 13228 12903 13237 13239
spec 13235 13109 13236
subst 13227 13229 12904 13240 13241
refl 13223
law 13243
subst 13226 13222 12904 13242 13244
spec 13235 13110 13236
subst 13221 13223 12905 13245 13246
refl 13217
law 13248
subst 13220 13216 12905 13247 13249
spec 13235 13111 13236
subst 13215 13217 12906 13250 13251
refl 13211
law 13253
subst 13214 13210 12906 13252 13254
spec 13235 13112 13236
subst 13209 13211 12907 13255 13256
refl 13205
law 13258
subst 13208 13204 12907 13257 13259
spec 13235 13113 13236
subst 13203 13205 12908 13260 13261
refl 13199
law 13263
subst 13202 13198 12908 13262 13264
spec 13235 13114 13236
subst 13197 13199 12909 13265 13266
refl 13193
law 13268
subst 13196 13192 12909 13267 13269
spec 13235 13115 13236
subst 13191 13193 12910 13270 13271
refl 13187
law 13273
subst 13190 13186 12910 13272 13274
+ 1795 6090
+ 726 2251
= 13276 13277
spec 2491 260 2492
spec 13278 13116 13279
subst 13185 13187 12911 13275 13280
refl 13181
law 13282
subst 13184 13180 12911 13281 13283
spec 13278 13117 13279
subst 13179 13181 12912 13284 13285
refl 13175
law 13287
subst 13178 13174 12912 13286 13288
spec 13278 13118 13279
subst 13173 13175 12913 13289 13290
refl 13169
law 13292
subst 13172 13168 12913 13291 13293
spec 13278 13119 13279
subst 13167 13169 12914 13294 13295
refl 13163
law 13297
subst 13166 13162 12914 13296 13298
spec 2486 13120 2493
subst 13161 13163 12915 13299 13300
refl 13157
law 13302
subst 13160 13156 12915 13301 13303
spec 2486 13121 2493
subst 13155 13157 12916 13304 13305
refl 13151
law 13307
subst 13154 13150 12916 13306 13308
spec 2486 13122 2493
subst 13149 13151 12917 13309 13310
refl 13145
law 13312
subst 13148 13144 12917 13311 13313
spec 2486 13123 2493
subst 13143 13145 12918 13314 13315
+ 12199 12238
+ 1796 13317
+ 12240 12258
+ 1795 13319
= 13320 2251
= 13319 1
+ 3857 2244
+ 3857 13323
+ 3857 13324
+ 3857 13325
+ 3857 13326
+ 3857 13327
+ 3857 13328
+ 3857 13329
+ 260 13330
+ 260 13331
+ 260 13332
+ 260 13333
+ 127 13334
+ 127 13335
+ 127 13336
+ 127 13337
+ 1796 13338
+ 11244 2462
+ 11244 13340
+ 11244 13341
+ 11244 13342
+ 11244 13343
+ 11244 13344
+ 11244 13345
+ 11244 13346
+ 726 13347
+ 726 13348
+ 726 13349
+ 726 13350
+ 142 13351
+ 142 13352
+ 142 13353
+ 142 13354
+ 1795 13355
= 13356 1
+ 1796 13337
+ 127 13358
+ 1795 13354
+ 142 13360
= 13361 143
= 13360 1
+ 1796 13336
+ 127 13364
+ 1795 13353
+ 142 13366
= 13367 143
= 13366 1
+ 1796 13335
+ 127 13370
+ 1795 13352
+ 142 13372
= 13373 143
= 13372 1
+ 1796 13334
+ 127 13376
+ 1795 13351
+ 142 13378
= 13379 143
= 13378 1
+ 1796 13333
+ 260 13382
+ 1795 13350
+ 726 13384
= 13385 6090
= 13384 1
+ 1796 13332
+ 260 13388
+ 1795 13349
+ 726 13390
= 13391 6090
= 13390 1
+ 1796 13331
+ 260 13394
+ 1795 13348
+ 726 13396
= 13397 6090
= 13396 1
+ 1796 13330
+ 260 13400
+ 1795 13347
+ 726 13402
= 13403 6090
= 13402 1
+ 1796 13329
+ 3857 13406
+ 1795 13346
+ 11244 13408
= 13409 11373
= 13408 1
+ 1796 13328
+ 3857 13412
+ 1795 13345
+ 11244 13414
= 13415 11373
= 13414 1
+ 1796 13327
+ 3857 13418
+ 1795 13344
+ 11244 13420
= 13421 11373
= 13420 1
+ 1796 13326
+ 3857 13424
+ 1795 13343
+ 11244 13426
= 13427 11373
= 13426 1
+ 1796 13325
+ 3857 13430
+ 1795 13342
+ 11244 13432
= 13433 11373
= 13432 1
+ 1796 13324
+ 3857 13436
+ 1795 13341
+ 11244 13438
= 13439 11373
= 13438 1
+ 1796 13323
+ 3857 13442
+ 1795 13340
+ 11244 13444
= 13445 11373
spec 13235 2244 13236
refl 13443
law 13448
subst 13446 13442 13109 13447 13449
spec 13235 13323 13236
subst 13441 13443 13110 13450 13451
refl 13437
law 13453
subst 13440 13436 13110 13452 13454
spec 13235 13324 13236
subst 13435 13437 13111 13455 13456
refl 13431
law 13458
subst 13434 13430 13111 13457 13459
spec 13235 13325 13236
subst 13429 13431 13112 13460 13461
refl 13425
law 13463
subst 13428 13424 13112 13462 13464
spec 13235 13326 13236
subst 13423 13425 13113 13465 13466
refl 13419
law 13468
subst 13422 13418 13113 13467 13469
spec 13235 13327 13236
subst 13417 13419 13114 13470 13471
refl 13413
law 13473
subst 13416 13412 13114 13472 13474
spec 13235 13328 13236
subst 13411 13413 13115 13475 13476
refl 13407
law 13478
subst 13410 13406 13115 13477 13479
spec 13235 13329 13236
subst 13405 13407 13116 13480 13481
refl 13401
law 13483
subst 13404 13400 13116 13482 13484
spec 13278 13330 13279
subst 13399 13401 13117 13485 13486
refl 13395
law 13488
subst 13398 13394 13117 13487 13489
spec 13278 13331 13279
subst 13393 13395 13118 13490 13491
refl 13389
law 13493
subst 13392 13388 13118 13492 13494
spec 13278 13332 13279
subst 13387 13389 13119 13495 13496
refl 13383
law 13498
subst 13386 13382 13119 13497 13499
spec 13278 13333 13279
subst 13381 13383 13120 13500 13501
refl 13377
law 13503
subst 13380 13376 13120 13502 13504
spec 2486 13334 2493
subst 13375 13377 13121 13505 13506
refl 13371
law 13508
subst 13374 13370 13121 13507 13509
spec 2486 13335 2493
subst 13369 13371 13122 13510 13511
refl 13365
law 13513
subst 13368 13364 13122 13512 13514
spec 2486 13336 2493
subst 13363 13365 13123 13515 13516
refl 13359
law 13518
subst 13362 13358 13123 13517 13519
spec 2486 13337 2493
subst 13357 13359 13124 13520 13521
+ 2244 12238
+ 1796 13523
+ 2462 12258
+ 1795 13525
= 13526 2251
= 13525 1
+ 3857 1796
+ 3857 13529
+ 3857 13530
+ 3857 13531
+ 3857 13532
+ 3857 13533
+ 3857 13534
+ 3857 13535
+ 260 13536
+ 260 13537
+ 260 13538
+ 260 13539
+ 127 13540
+ 127 13541
+ 127 13542
+ 127 13543
+ 1796 13544
+ 11244 1795
+ 11244 13546
+ 11244 13547
+ 11244 13548
+ 11244 13549
+ 11244 13550
+ 11244 13551
+ 11244 13552
+ 726 13553
+ 726 13554
+ 726 13555
+ 726 13556
+ 142 13557
+ 142 13558
+ 142 13559
+ 142 13560
+ 1795 13561
= 13562 1
+ 1796 13543
+ 127 13564
+ 1795 13560
+ 142 13566
= 13567 143
= 13566 1
+ 1796 13542
+ 127 13570
+ 1795 13559
+ 142 13572
= 13573 143
= 13572 1
+ 1796 13541
+ 127 13576
+ 1795 13558
+ 142 13578
= 13579 143
= 13578 1
+ 1796 13540
+ 127 13582
+ 1795 13557
+ 142 13584
= 13585 143
= 13584 1
+ 1796 13539
+ 260 13588
+ 1795 13556
+ 726 13590
= 13591 6090
= 13590 1
+ 1796 13538
+ 260 13594
+ 1795 13555
+ 726 13596
= 13597 6090
= 13596 1
+ 1796 13537
+ 260 13600
+ 1795 13554
+ 726 13602
= 13603 6090
= 13602 1
+ 1796 13536
+ 260 13606
+ 1795 13553
+ 726 13608
= 13609 6090
= 13608 1
+ 1796 13535
+ 3857 13612
+ 1795 13552
+ 11244 13614
= 13615 11373
= 13614 1
+ 1796 13534
+ 3857 13618
+ 1795 13551
+ 11244 13620
= 13621 11373
= 13620 1
+ 1796 13533
+ 3857 13624
+ 1795 13550
+ 11244 13626
= 13627 11373
= 13626 1
+ 1796 13532
+ 3857 13630
+ 1795 13549
+ 11244 13632
= 13633 11373
= 13632 1
+ 1796 13531
+ 3857 13636
+ 1795 13548
+ 11244 13638
= 13639 11373
= 13638 1
+ 1796 13530
+ 3857 13642
+ 1795 13547
+ 11244 13644
= 13645 11373
= 13644 1
+ 1796 13529
+ 3857 13648
+ 1795 13546
+ 11244 13650
= 13651 11373
spec 13235 1796 13236
refl 13649
law 13654
subst 13652 13648 13323 13653 13655
spec 13235 13529 13236
subst 13647 13649 13324 13656 13657
refl 13643
law 13659
subst 13646 13642 13324 13658 13660
spec 13235 13530 13236
subst 13641 13643 13325 13661 13662
refl 13637
law 13664
subst 13640 13636 13325 13663 13665
spec 13235 13531 13236
subst 13635 13637 13326 13666 13667
refl 13631
law 13669
subst 13634 13630 13326 13668 13670
spec 13235 13532 13236
subst 13629 13631 13327 13671 13672
refl 13625
law 13674
subst 13628 13624 13327 13673 13675
spec 13235 13533 13236
subst 13623 13625 13328 13676 13677
refl 13619
law 13679
subst 13622 13618 13328 13678 13680
spec 13235 13534 13236
subst 13617 13619 13329 13681 13682
refl 13613
law 13684
subst 13616 13612 13329 13683 13685
spec 13235 13535 13236
subst 13611 13613 13330 13686 13687
refl 13607
law 13689
subst 13610 13606 13330 13688 13690
spec 13278 13536 13279
subst 13605 13607 13331 13691 13692
refl 13601
law 13694
subst 13604 13600 13331 13693 13695
spec 13278 13537 13279
subst 13599 13601 13332 13696 13697
refl 13595
law 13699
subst 13598 13594 13332 13698 13700
spec 13278 13538 13279
subst 13593 13595 13333 13701 13702
refl 13589
law 13704
subst 13592 13588 13333 13703 13705
spec 13278 13539 13279
subst 13587 13589 13334 13706 13707
refl 13583
law 13709
subst 13586 13582 13334 13708 13710
spec 2486 13540 2493
subst 13581 13583 13335 13711 13712
refl 13577
law 13714
subst 13580 13576 13335 13713 13715
spec 2486 13541 2493
subst 13575 13577 13336 13716 13717
refl 13571
law 13719
subst 13574 13570 13336 13718 13720
spec 2486 13542 2493
subst 13569 13571 13337 13721 13722
refl 13565
law 13724
subst 13568 13564 13337 13723 13725
spec 2486 13543 2493
subst 13563 13565 13338 13726 13727
+ 1796 12238
+ 1796 13729
+ 1795 12258
+ 1795 13731
= 13732 2251
= 13731 1
+ 1796 12237
+ 127 13735
+ 1795 12257
+ 142 13737
= 13738 143
= 13737 1
+ 1796 12236
+ 127 13741
+ 1795 12256
+ 142 13743
= 13744 143
= 13743 1
+ 1796 12235
+ 127 13747
+ 1795 12255
+ 142 13749
= 13750 143
= 13749 1
+ 1796 12234
+ 127 13753
+ 1795 12254
+ 142 13755
= 13756 143
= 13755 1
+ 1796 12233
+ 260 13759
+ 1795 12253
+ 726 13761
= 13762 6090
= 13761 1
+ 1796 12232
+ 260 13765
+ 1795 12252
+ 726 13767
= 13768 6090
= 13767 1
+ 1796 12231
+ 260 13771
+ 1795 12251
+ 726 13773
= 13774 6090
= 13773 1
+ 1796 12230
+ 260 13777
+ 1795 12250
+ 726 13779
= 13780 6090
= 13779 1
+ 1796 12229
+ 3857 13783
+ 1795 12249
+ 11244 13785
= 13786 11373
= 13785 1
+ 1796 12228
+ 3857 13789
+ 1795 12248
+ 11244 13791
= 13792 11373
= 13791 1
+ 1796 12227
+ 3857 13795
+ 1795 12247
+ 11244 13797
= 13798 11373
= 13797 1
+ 1796 11229
+ 3857 13801
+ 1795 11256
+ 11244 13803
= 13804 11373
= 13803 1
+ 1796 11228
+ 3857 13807
+ 1795 11255
+ 11244 13809
= 13810 11373
= 13809 1
+ 1796 11227
+ 3857 13813
+ 1795 11254
+ 11244 13815
= 13816 11373
= 13815 1
+ 1796 3857
+ 3857 13819
+ 1795 11244
+ 11244 13821
= 13822 11373
spec 2478 3857 2479
refl 13820
law 13825
subst 13823 13819 13529 13824 13826
spec 13235 3857 13236
subst 13818 13820 13530 13827 13828
refl 13814
law 13830
subst 13817 13813 13530 13829 13831
spec 13235 11227 13236
subst 13812 13814 13531 13832 13833
refl 13808
law 13835
subst 13811 13807 13531 13834 13836
spec 13235 11228 13236
subst 13806 13808 13532 13837 13838
refl 13802
law 13840
subst 13805 13801 13532 13839 13841
spec 13235 11229 13236
subst 13800 13802 13533 13842 13843
refl 13796
law 13845
subst 13799 13795 13533 13844 13846
spec 13235 12227 13236
subst 13794 13796 13534 13847 13848
refl 13790
law 13850
subst 13793 13789 13534 13849 13851
spec 13235 12228 13236
subst 13788 13790 13535 13852 13853
refl 13784
law 13855
subst 13787 13783 13535 13854 13856
spec 13235 12229 13236
subst 13782 13784 13536 13857 13858
refl 13778
law 13860
subst 13781 13777 13536 13859 13861
spec 13278 12230 13279
subst 13776 13778 13537 13862 13863
refl 13772
law 13865
subst 13775 13771 13537 13864 13866
spec 13278 12231 13279
subst 13770 13772 13538 13867 13868
refl 13766
law 13870
subst 13769 13765 13538 13869 13871
spec 13278 12232 13279
subst 13764 13766 13539 13872 13873
refl 13760
law 13875
subst 13763 13759 13539 13874 13876
spec 13278 12233 13279
subst 13758 13760 13540 13877 13878
refl 13754
law 13880
subst 13757 13753 13540 13879 13881
spec 2486 12234 2493
subst 13752 13754 13541 13882 13883
refl 13748
law 13885
subst 13751 13747 13541 13884 13886
spec 2486 12235 2493
subst 13746 13748 13542 13887 13888
refl 13742
law 13890
subst 13745 13741 13542 13889 13891
spec 2486 12236 2493
subst 13740 13742 13543 13892 13893
refl 13736
law 13895
subst 13739 13735 13543 13894 13896
spec 2486 12237 2493
subst 13734 13736 13544 13897 13898
refl 13730
law 13900
subst 13733 13729 13544 13899 13901
+ 2462 1
+ 1795 2251
= 13903 13904
+ 2356 5
+ 13906 1
= 13907 2487
all 13908
spec 23 1796 1908
spec 13909 1796 13910
spec 13905 12238 13911
subst 13528 13730 13545 13902 13912
subst 13528 13545 13338 13728 13913
refl 13524
law 13915
subst 13527 13523 13338 13914 13916
+ 12240 1
+ 1795 13903
= 13918 13919
spec 13909 2244 13910
spec 13920 12238 13921
subst 13322 13524 13339 13917 13922
subst 13322 13339 13124 13522 13923
refl 13318
law 13925
subst 13321 13317 13124 13924 13926
+ 12241 1
+ 1795 13918
= 13928 13929
spec 13909 12199 13910
spec 13930 12238 13931
subst 13108 13318 13125 13927 13932
subst 13108 13125 12918 13316 13933
refl 13104
law 13935
subst 13107 13103 12918 13934 13936
+ 12242 1
+ 688 13928
= 13938 13939
+ 3033 1
= 13941 12394
all 13942
spec 23 529 1908
spec 13943 12200 13944
spec 13940 12238 13945
subst 12902 13104 12919 13937 13946
subst 12902 12919 12712 13102 13947
refl 12898
law 13949
subst 12901 12897 12712 13948 13950
+ 12243 1
+ 688 13938
= 13952 13953
spec 13943 12201 13944
spec 13954 12238 13955
subst 12696 12898 12713 13951 13956
subst 12696 12713 12506 12896 13957
refl 12692
law 13959
subst 12695 12691 12506 13958 13960
+ 12244 1
+ 688 13952
= 13962 13963
spec 13943 12202 13944
spec 13964 12238 13965
subst 12490 12692 12507 13961 13966
subst 12490 12507 12282 12690 13967
refl 12486
law 13969
subst 12489 12485 12282 13968 13970
+ 12245 1
+ 688 13962
= 13972 13973
spec 13943 12203 13944
spec 13974 12238 13975
subst 12266 12486 12283 13971 13976
subst 12266 12283 12220 12484 13977
refl 12262
law 13979
subst 12265 12261 12220 13978 13980
+ 12246 1
+ 51 13972
= 13982 13983
spec 4208 12204 4209
spec 13984 12238 13985
subst 12260 12262 12221 13981 13986
+ 12226 12172
+ 12246 12177
= 13989 13982
= 12177 1
+ 260 11227
+ 127 13992
* 4022 13993
+ 726 11254
+ 142 13995
* 4022 13996
= 13997 1
+ 260 12228
+ 260 13999
+ 260 14000
+ 127 14001
+ 127 14002
+ 127 14003
+ 13993 14004
+ 726 12248
+ 726 14006
+ 726 14007
+ 142 14008
+ 142 14009
+ 142 14010
+ 13996 14011
= 14012 1
+ 13992 14004
+ 127 14014
+ 13995 14011
+ 142 14016
= 14017 143
= 14016 1
+ 127 12233
+ 127 14020
+ 127 14021
+ 260 14022
+ 142 12253
+ 142 14024
+ 142 14025
+ 726 14026
= 14027 1
+ 260 14021
+ 127 14029
+ 726 14025
+ 142 14031
= 14032 143
= 14031 1
+ 260 14020
+ 127 14035
+ 726 14024
+ 142 14037
= 14038 143
spec 9867 12233 9868
refl 14036
law 14041
subst 14039 14035 12235 14040 14042
spec 9867 14020 9868
subst 14034 14036 12236 14043 14044
refl 14030
law 14046
subst 14033 14029 12236 14045 14047
spec 9867 14021 9868
subst 14028 14030 12237 14048 14049
+ 11227 14004
+ 260 14051
+ 11254 14011
+ 726 14053
= 14054 6090
= 14053 1
+ 260 12229
+ 260 14057
+ 260 14058
+ 127 14059
+ 127 14060
+ 127 14061
+ 3857 14062
+ 726 12249
+ 726 14064
+ 726 14065
+ 142 14066
+ 142 14067
+ 142 14068
+ 11244 14069
= 14070 1
+ 3857 14061
+ 127 14072
+ 11244 14068
+ 142 14074
= 14075 143
= 14074 1
+ 3857 14060
+ 127 14078
+ 11244 14067
+ 142 14080
= 14081 143
= 14080 1
+ 3857 14059
+ 127 14084
+ 11244 14066
+ 142 14086
= 14087 143
= 14086 1
+ 3857 14058
+ 260 14090
+ 11244 14065
+ 726 14092
= 14093 6090
= 14092 1
+ 3857 14057
+ 260 14096
+ 11244 14064
+ 726 14098
= 14099 6090
+ 11244 6090
+ 726 11373
= 14101 14102
spec 11832 260 11833
spec 14103 12229 14104
refl 14097
law 14106
subst 14100 14096 12231 14105 14107
spec 14103 14057 14104
subst 14095 14097 12232 14108 14109
refl 14091
law 14111
subst 14094 14090 12232 14110 14112
spec 14103 14058 14104
subst 14089 14091 12233 14113 14114
refl 14085
law 14116
subst 14088 14084 12233 14115 14117
spec 11851 14059 11852
subst 14083 14085 14020 14118 14119
refl 14079
law 14121
subst 14082 14078 14020 14120 14122
spec 11851 14060 11852
subst 14077 14079 14021 14123 14124
refl 14073
law 14126
subst 14076 14072 14021 14125 14127
spec 11851 14061 11852
subst 14071 14073 14022 14128 14129
+ 3857 14004
+ 3857 14131
+ 11244 14011
+ 11244 14133
= 14134 11373
= 14133 1
+ 3857 14003
+ 127 14137
+ 11244 14010
+ 142 14139
= 14140 143
= 14139 1
+ 3857 14002
+ 127 14143
+ 11244 14009
+ 142 14145
= 14146 143
= 14145 1
+ 3857 14001
+ 127 14149
+ 11244 14008
+ 142 14151
= 14152 143
= 14151 1
+ 3857 14000
+ 260 14155
+ 11244 14007
+ 726 14157
= 14158 6090
= 14157 1
+ 3857 13999
+ 260 14161
+ 11244 14006
+ 726 14163
= 14164 6090
spec 14103 12228 14104
refl 14162
law 14167
subst 14165 14161 14057 14166 14168
spec 14103 13999 14104
subst 14160 14162 14058 14169 14170
refl 14156
law 14172
subst 14159 14155 14058 14171 14173
spec 14103 14000 14104
subst 14154 14156 14059 14174 14175
refl 14150
law 14177
subst 14153 14149 14059 14176 14178
spec 11851 14001 11852
subst 14148 14150 14060 14179 14180
refl 14144
law 14182
subst 14147 14143 14060 14181 14183
spec 11851 14002 11852
subst 14142 14144 14061 14184 14185
refl 14138
law 14187
subst 14141 14137 14061 14186 14188
spec 11851 14003 11852
subst 14136 14138 14062 14189 14190
refl 14132
law 14192
subst 14135 14131 14062 14191 14193
+ 11254 1
+ 11244 11373
= 14195 14196
+ 11405 5
+ 14198 1
= 14199 11828
all 14200
spec 23 3857 1908
spec 14201 3857 14202
spec 14197 14004 14203
subst 14056 14132 14063 14194 14204
subst 14056 14063 14022 14130 14205
refl 14052
law 14207
subst 14055 14051 14022 14206 14208
+ 13995 1
+ 726 14195
= 14210 14211
spec 9002 11227 9003
spec 14212 14004 14213
subst 14019 14052 14023 14209 14214
subst 14019 14023 12237 14050 14215
refl 14015
law 14217
subst 14018 14014 12237 14216 14218
+ 13996 1
+ 142 14210
= 14220 14221
spec 2230 13992 2231
spec 14222 14004 14223
subst 14013 14015 12238 14219 14224
* 51 13993
* 4021 13993
+ 14226 14227
* 51 13996
* 4021 13996
+ 14229 14230
= 14231 1
+ 13993 14227
+ 13996 14230
= 14234 14220
= 14230 1
+ 260 11229
+ 260 14237
+ 127 14238
+ 127 14239
+ 13993 14240
+ 726 11256
+ 726 14242
+ 142 14243
+ 142 14244
+ 13996 14245
= 14246 1
+ 13992 14240
+ 127 14248
+ 13995 14245
+ 142 14250
= 14251 143
= 14250 1
+ 127 14000
+ 127 14254
+ 260 14255
+ 142 14007
+ 142 14257
+ 726 14258
= 14259 1
+ 260 14254
+ 127 14261
+ 726 14257
+ 142 14263
= 14264 143
spec 9867 14000 9868
refl 14262
law 14267
subst 14265 14261 14002 14266 14268
spec 9867 14254 9868
subst 14260 14262 14003 14269 14270
+ 11227 14240
+ 260 14272
+ 11254 14245
+ 726 14274
= 14275 6090
= 14274 1
+ 260 12227
+ 260 14278
+ 127 14279
+ 127 14280
+ 3857 14281
+ 726 12247
+ 726 14283
+ 142 14284
+ 142 14285
+ 11244 14286
= 14287 1
+ 3857 14280
+ 127 14289
+ 11244 14285
+ 142 14291
= 14292 143
= 14291 1
+ 3857 14279
+ 127 14295
+ 11244 14284
+ 142 14297
= 14298 143
= 14297 1
+ 3857 14278
+ 260 14301
+ 11244 14283
+ 726 14303
= 14304 6090
spec 14103 12227 14104
refl 14302
law 14307
subst 14305 14301 13999 14306 14308
spec 14103 14278 14104
subst 14300 14302 14000 14309 14310
refl 14296
law 14312
subst 14299 14295 14000 14311 14313
spec 11851 14279 11852
subst 14294 14296 14254 14314 14315
refl 14290
law 14317
subst 14293 14289 14254 14316 14318
spec 11851 14280 11852
subst 14288 14290 14255 14319 14320
+ 3857 14240
+ 3857 14322
+ 11244 14245
+ 11244 14324
= 14325 11373
= 14324 1
+ 3857 14239
+ 127 14328
+ 11244 14244
+ 142 14330
= 14331 143
= 14330 1
+ 3857 14238
+ 127 14334
+ 11244 14243
+ 142 14336
= 14337 143
= 14336 1
+ 3857 14237
+ 260 14340
+ 11244 14242
+ 726 14342
= 14343 6090
spec 14103 11229 14104
refl 14341
law 14346
subst 14344 14340 14278 14345 14347
spec 14103 14237 14104
subst 14339 14341 14279 14348 14349
refl 14335
law 14351
subst 14338 14334 14279 14350 14352
spec 11851 14238 11852
subst 14333 14335 14280 14353 14354
refl 14329
law 14356
subst 14332 14328 14280 14355 14357
spec 11851 14239 11852
subst 14327 14329 14281 14358 14359
refl 14323
law 14361
subst 14326 14322 14281 14360 14362
spec 14197 14240 14203
subst 14277 14323 14282 14363 14364
subst 14277 14282 14255 14321 14365
refl 14273
law 14367
subst 14276 14272 14255 14366 14368
spec 14212 14240 14213
subst 14253 14273 14256 14369 14370
subst 14253 14256 14003 14271 14371
refl 14249
law 14373
subst 14252 14248 14003 14372 14374
spec 14222 14240 14223
subst 14247 14249 14004 14375 14376
* 2279 13993
+ 14226 14378
* 2279 13996
+ 14229 14380
= 14381 1
+ 13993 14378
+ 13996 14380
= 14384 14220
= 14380 1
+ 13993 13993
+ 13996 13996
= 14388 1
+ 13992 13993
+ 127 14390
+ 13995 13996
+ 142 14392
= 14393 143
= 14392 1
+ 127 14237
+ 260 14396
spec 9867 14237 9868
+ 11227 13993
+ 260 14399
+ 11254 13996
+ 726 14401
= 14402 6090
= 14401 1
+ 260 11228
+ 127 14405
+ 3857 14406
+ 726 11255
+ 142 14408
+ 11244 14409
= 14410 1
+ 3857 14405
+ 127 14412
+ 11244 14408
+ 142 14414
= 14415 143
spec 14103 11228 14104
refl 14413
law 14418
subst 14416 14412 14237 14417 14419
spec 11851 14405 11852
subst 14411 14413 14396 14420 14421
+ 3857 13993
+ 3857 14423
+ 11244 13996
+ 11244 14425
= 14426 11373
= 14425 1
+ 3857 13992
+ 127 14429
+ 11244 13995
+ 142 14431
= 14432 143
spec 14103 11227 14104
refl 14430
law 14435
subst 14433 14429 14405 14434 14436
spec 11851 13992 11852
subst 14428 14430 14406 14437 14438
refl 14424
law 14440
subst 14427 14423 14406 14439 14441
spec 14197 13993 14203
subst 14404 14424 14407 14442 14443
subst 14404 14407 14396 14422 14444
refl 14400
law 14446
subst 14403 14399 14396 14445 14447
spec 14212 13993 14213
subst 14395 14400 14397 14448 14449
subst 14395 14397 14239 14398 14450
refl 14391
law 14452
subst 14394 14390 14239 14451 14453
spec 14222 13993 14223
subst 14389 14391 14240 14454 14455
+ 14226 14226
+ 14229 14229
= 14458 1
+ 13993 14226
+ 13996 14229
= 14461 14220
= 14229 1
* 51 13992
+ 9960 14464
* 51 13995
+ 9962 14466
= 14467 1
+ 127 14464
+ 142 14466
= 14470 143
= 14466 1
* 51 260
* 51 11227
+ 14473 14474
* 51 11254
+ 2283 14476
= 14477 1
+ 260 14474
+ 726 14476
= 14480 6090
= 14476 1
+ 12045 12045
+ 12048 12048
= 14484 1
+ 3857 12045
+ 11244 12048
= 14487 11373
refl 14486
law 14489
subst 14488 12045 3857 12054 14490
= 14484 12058
refl 14483
law 14493
subst 14492 12045 3857 12054 14494
subst 14485 14486 11227 14491 14495
* 51 11373
+ 12048 55
= 14497 14498
spec 4819 3857 4820
spec 14499 3857 14500
subst 14482 14483 11227 14496 14501
refl 14479
law 14503
subst 14481 14474 11227 14502 14504
+ 1 14476
= 14477 14506
spec 56 260 1908
refl 14475
law 14509
subst 14507 14473 260 14508 14510
subst 14478 14479 13992 14505 14511
* 51 6090
+ 2283 55
= 14513 14514
spec 4819 260 4820
spec 14515 11227 14516
subst 14472 14475 13992 14512 14517
refl 14469
law 14519
subst 14471 14464 13992 14518 14520
+ 1 14466
= 14467 14522
refl 14465
law 14524
subst 14523 9960 127 9968 14525
subst 14468 14469 13993 14521 14526
spec 9980 13992 9981
subst 14463 14465 13993 14527 14528
refl 14460
law 14530
subst 14462 14226 13993 14529 14531
+ 1 14229
= 14458 14533
refl 14457
law 14535
subst 14534 14226 13993 14529 14536
subst 14459 14460 14387 14532 14537
spec 2303 13993 2310
subst 14386 14457 14387 14538 14539
subst 14386 14387 14240 14456 14540
refl 14383
law 14542
subst 14385 14378 14240 14541 14543
+ 1 14380
= 14381 14545
refl 14379
law 14547
subst 14546 14226 13993 14529 14548
subst 14382 14383 14241 14544 14549
spec 4078 13993 4079
subst 14236 14379 14241 14550 14551
subst 14236 14241 14004 14377 14552
refl 14233
law 14554
subst 14235 14227 14004 14553 14555
+ 1 14230
= 14231 14557
refl 14228
law 14559
subst 14558 14226 13993 14529 14560
subst 14232 14233 14005 14556 14561
spec 4093 13993 4094
subst 13998 14228 14005 14562 14563
subst 13998 14005 12238 14225 14564
* 4022 12171
* 4022 12176
= 14567 4091
= 12176 1
+ 127 2868
+ 51 14570
* 14571 127
+ 142 3006
+ 51 14573
* 14574 142
= 14575 1
* 14570 127
+ 9960 14577
* 14573 142
+ 9962 14579
= 14580 1
+ 127 14577
+ 142 14579
= 14583 143
= 14579 1
* 2868 127
+ 260 14586
* 3006 142
+ 726 14588
= 14589 6090
= 14588 1
+ 1419 1419
+ 11631 11631
= 14593 1
+ 3857 1419
+ 11244 11631
= 14596 11373
refl 14595
law 14598
subst 14597 1419 3857 11637 14599
= 14593 11641
refl 14592
law 14602
subst 14601 1419 3857 11637 14603
subst 14594 14595 11227 14600 14604
spec 3032 127 3039
subst 14591 14592 11227 14605 14606
refl 14587
law 14608
subst 14590 14586 11227 14607 14609
* 14573 1
+ 558 3030
= 14611 14612
spec 9705 2868 9706
spec 14613 127 14614
subst 14585 14587 13992 14610 14615
refl 14582
law 14617
subst 14584 14577 13992 14616 14618
+ 1 14579
= 14580 14620
refl 14578
law 14622
subst 14621 9960 127 9968 14623
subst 14581 14582 13993 14619 14624
* 14574 1
+ 55 14611
= 14626 14627
spec 2308 14570 2309
spec 14628 127 14629
subst 14576 14578 13993 14625 14630
= 12176 3895
= 12175 1
+ 14570 51
+ 14573 51
= 14635 1
+ 51 2868
+ 127 14637
spec 9759 2868 9760
+ 2868 51
+ 127 14640
+ 3006 51
+ 142 14642
= 14643 143
= 14642 1
+ 529 11676
+ 688 275
+ 51 2881
= 14647 14648
spec 12398 51 12399
spec 14649 529 14650
+ 529 11688
+ 688 11690
= 14653 2881
refl 14652
law 14655
subst 14654 11688 11676 11696 14656
+ 3006 1
+ 688 2881
= 14658 14659
spec 13943 529 13944
spec 14660 51 14661
subst 14645 14652 14646 14657 14662
subst 14645 14646 14637 14651 14663
refl 14641
law 14665
subst 14644 14640 14637 14664 14666
+ 14573 1
+ 142 14658
= 14668 14669
spec 2230 2868 2231
spec 14670 51 14671
subst 14636 14641 14638 14667 14672
subst 14636 14638 14571 14639 14673
= 12175 6802
= 12174 1
+ 529 5661
spec 12466 529 12467
= 12174 2881
spec 11694 127 11695
refl 12169
law 14681
subst 14679 709 5661 14680 14682
subst 14676 14677 14570 14678 14683
refl 12170
law 14685
subst 14675 12169 14570 14684 14686
subst 14633 14634 14571 14674 14687
refl 12171
law 14689
subst 14632 12170 14571 14688 14690
subst 14569 14572 13993 14631 14691
refl 14566
law 14693
subst 14568 12171 13993 14692 14694
* 1 12176
= 12177 14696
refl 12172
law 14698
subst 14697 367 4022 4263 14699
subst 13991 14566 13994 14695 14700
subst 13991 13994 12238 14565 14701
refl 13988
law 14703
subst 13990 12172 12238 14702 14704
+ 1 12177
= 12223 14706
= 12222 1
* 14637 14637
+ 51 3006
* 14710 14710
= 14711 1
+ 14637 12202
+ 14710 12243
= 14714 1
+ 2868 12202
+ 51 14716
+ 3006 12243
+ 51 14718
= 14719 275
spec 14660 12202 14661
refl 14717
law 14722
subst 14720 14716 12204 14721 14723
+ 14710 1
+ 51 14658
= 14725 14726
spec 4208 2868 4209
spec 14727 12202 14728
subst 14715 14717 12226 14724 14729
* 51 14637
* 2868 14637
+ 14731 14732
* 51 14710
* 3006 14710
+ 14734 14735
= 14736 1
+ 14637 14732
+ 14710 14735
= 14739 14725
= 14735 1
+ 529 2244
+ 14742 14742
+ 688 2462
+ 14744 14744
= 14745 1
+ 2244 14742
+ 529 14747
+ 2462 14744
+ 688 14749
= 14750 2881
= 14749 1
+ 529 12199
+ 1796 14753
+ 1795 2881
+ 688 2251
= 14755 14756
spec 2491 529 2492
spec 14757 12199 14758
+ 1796 14742
+ 1796 14760
+ 1795 14744
+ 1795 14762
= 14763 2251
spec 14757 2244 14758
refl 14761
law 14766
subst 14764 14760 14753 14765 14767
spec 13905 14742 13911
subst 14752 14761 14754 14768 14769
subst 14752 14754 12201 14759 14770
refl 14748
law 14772
subst 14751 14747 12201 14771 14773
+ 14744 1
+ 688 13903
= 14775 14776
spec 13943 2244 13944
spec 14777 14742 14778
subst 14746 14748 12202 14774 14779
* 529 14637
+ 14781 14781
* 688 14710
+ 14783 14783
= 14784 1
+ 14742 14781
+ 14744 14783
= 14787 14775
= 14783 1
+ 2874 10844
* 688 3006
+ 2876 14791
= 14792 1
+ 529 10844
+ 688 14791
= 14795 2881
* 688 2881
+ 1795 691
= 14797 14798
spec 2901 529 2902
spec 14799 529 14800
refl 14794
law 14802
subst 14796 10844 2244 14801 14803
+ 1 14791
= 14792 14805
refl 14790
law 14807
subst 14806 2874 529 2883 14808
subst 14793 14794 14742 14804 14809
spec 2895 2868 2903
subst 14789 14790 14742 14810 14811
refl 14786
law 14813
subst 14788 14781 14742 14812 14814
+ 1 14783
= 14784 14816
refl 14782
law 14818
subst 14817 14781 14742 14812 14819
subst 14785 14786 14743 14815 14820
spec 3032 14637 3039
subst 14741 14782 14743 14821 14822
subst 14741 14743 12202 14780 14823
refl 14738
law 14825
subst 14740 14732 12202 14824 14826
+ 1 14735
= 14736 14828
= 14734 1
* 51 2868
+ 861 14831
* 51 3006
+ 861 14833
= 14834 1
+ 51 14831
+ 51 14833
= 14837 275
= 14833 1
* 51 2881
+ 2917 55
= 14840 14841
spec 4819 529 4820
spec 14842 529 14843
subst 14839 2916 2868 2932 14844
refl 14836
law 14846
subst 14838 14831 2868 14845 14847
+ 1 14833
= 14834 14849
refl 14832
law 14851
subst 14850 861 51 9989 14852
subst 14835 14836 14637 14848 14853
spec 9996 2868 9997
subst 14830 14832 14637 14854 14855
refl 14733
law 14857
subst 14829 14731 14637 14856 14858
subst 14737 14738 14713 14827 14859
* 14710 1
+ 55 3030
= 14861 14862
spec 2308 2868 2309
spec 14863 14637 14864
subst 14712 14733 14713 14860 14865
subst 14712 14713 12226 14730 14866
* 14637 12158
* 14710 12181
= 14869 14861
= 12181 1
= 12181 6802
subst 14872 2865 2868 2940 12184
subst 14871 14640 14637 14664 14873
refl 14868
law 14875
subst 14870 12158 14637 14874 14876
* 1 12181
= 12222 14878
refl 12159
law 14880
subst 14879 12158 14637 14874 14881
subst 14708 14868 14709 14877 14882
subst 14708 14709 12226 14867 14883
refl 12173
law 14885
subst 14707 12159 12226 14884 14886
subst 12225 13988 12239 14705 14887
subst 12225 12239 12221 13987 14888
subst 12224 12173 12221 14889 14886
+ 127 14570
+ 51 14891
* 14892 14892
+ 142 14573
+ 51 14894
* 14895 14895
= 14896 1
+ 14892 12504
+ 14895 12521
= 14899 1
+ 14891 12504
+ 51 14901
+ 14894 12521
+ 51 14903
= 14904 275
= 14903 1
+ 14570 12504
+ 127 14907
+ 14573 12521
+ 142 14909
= 14910 143
= 14909 1
+ 2868 12504
+ 127 14913
+ 3006 12521
+ 142 14915
= 14916 143
= 14915 1
+ 529 12532
+ 688 12534
= 14920 2881
refl 14919
law 14922
subst 14921 12532 12280 12680 14923
spec 14660 12504 14661
subst 14918 14919 12308 14924 14925
subst 14918 12308 12218 12474 14926
refl 14914
law 14928
subst 14917 14913 12218 14927 14929
spec 14670 12504 14671
subst 14912 14914 12219 14930 14931
refl 14908
law 14933
subst 14911 14907 12219 14932 14934
+ 14894 1
+ 142 14668
= 14936 14937
spec 2230 14570 2231
spec 14938 12504 14939
subst 14906 14908 12220 14935 14940
refl 14902
law 14942
subst 14905 14901 12220 14941 14943
+ 14895 1
+ 51 14936
= 14945 14946
spec 4208 14891 4209
spec 14947 12504 14948
subst 14900 14902 12221 14944 14949
* 51 14892
* 14891 14892
+ 14951 14952
* 51 14895
* 14894 14895
+ 14954 14955
= 14956 1
+ 14892 14952
+ 14895 14955
= 14959 14945
= 14955 1
+ 260 13992
+ 127 14962
+ 260 12496
+ 260 14964
+ 127 14965
+ 14963 14966
+ 726 13995
+ 142 14968
+ 726 12513
+ 726 14970
+ 142 14971
+ 14969 14972
= 14973 1
+ 14962 14966
+ 127 14975
+ 14968 14972
+ 142 14977
= 14978 143
= 14977 1
+ 127 12501
+ 260 14981
spec 9867 12501 9868
+ 13992 14966
+ 260 14984
+ 13995 14972
+ 726 14986
= 14987 6090
= 14986 1
+ 127 12500
+ 260 14990
spec 9867 12500 9868
+ 11227 14966
+ 260 14993
+ 11254 14972
+ 726 14995
= 14996 6090
= 14995 1
+ 260 12497
+ 260 14999
+ 127 15000
+ 3857 15001
+ 726 12514
+ 726 15003
+ 142 15004
+ 11244 15005
= 15006 1
+ 3857 15000
+ 127 15008
+ 11244 15004
+ 142 15010
= 15011 143
= 15010 1
+ 3857 14999
+ 260 15014
+ 11244 15003
+ 726 15016
= 15017 6090
spec 14103 12497 14104
refl 15015
law 15020
subst 15018 15014 12499 15019 15021
spec 14103 14999 14104
subst 15013 15015 12500 15022 15023
refl 15009
law 15025
subst 15012 15008 12500 15024 15026
spec 11851 15000 11852
subst 15007 15009 14990 15027 15028
+ 3857 14966
+ 3857 15030
+ 11244 14972
+ 11244 15032
= 15033 11373
= 15032 1
+ 3857 14965
+ 127 15036
+ 11244 14971
+ 142 15038
= 15039 143
= 15038 1
+ 3857 14964
+ 260 15042
+ 11244 14970
+ 726 15044
= 15045 6090
spec 14103 12496 14104
refl 15043
law 15048
subst 15046 15042 14999 15047 15049
spec 14103 14964 14104
subst 15041 15043 15000 15050 15051
refl 15037
law 15053
subst 15040 15036 15000 15052 15054
spec 11851 14965 11852
subst 15035 15037 15001 15055 15056
refl 15031
law 15058
subst 15034 15030 15001 15057 15059
spec 14197 14966 14203
subst 14998 15031 15002 15060 15061
subst 14998 15002 14990 15029 15062
refl 14994
law 15064
subst 14997 14993 14990 15063 15065
spec 14212 14966 14213
subst 14989 14994 14991 15066 15067
subst 14989 14991 14981 14992 15068
refl 14985
law 15070
subst 14988 14984 14981 15069 15071
+ 14968 1
+ 726 14210
= 15073 15074
spec 9002 13992 9003
spec 15075 14966 15076
subst 14980 14985 14982 15072 15077
subst 14980 14982 12503 14983 15078
refl 14976
law 15080
subst 14979 14975 12503 15079 15081
+ 14969 1
+ 142 15073
= 15083 15084
spec 2230 14962 2231
spec 15085 14966 15086
subst 14974 14976 12504 15082 15087
* 127 14892
* 14570 14892
+ 15089 15090
* 142 14895
* 14573 14895
+ 15092 15093
= 15094 1
+ 14963 15090
+ 14969 15093
= 15097 15083
= 15093 1
+ 14963 12494
+ 14969 12511
= 15101 1
+ 14962 12494
+ 127 15103
+ 14968 12511
+ 142 15105
= 15106 143
= 15105 1
+ 13992 12494
+ 260 15109
+ 13995 12511
+ 726 15111
= 15112 6090
= 15111 1
+ 11227 12494
+ 260 15115
+ 11254 12511
+ 726 15117
= 15118 6090
spec 14197 12494 14203
refl 15116
law 15121
subst 15119 15115 12496 15120 15122
spec 14212 12494 14213
subst 15114 15116 14964 15123 15124
refl 15110
law 15126
subst 15113 15109 14964 15125 15127
spec 15075 12494 15076
subst 15108 15110 14965 15128 15129
refl 15104
law 15131
subst 15107 15103 14965 15130 15132
spec 15085 12494 15086
subst 15102 15104 14966 15133 15134
* 2868 14892
+ 15089 15136
* 3006 14895
+ 15092 15138
= 15139 1
+ 14963 15136
+ 14969 15138
= 15142 15083
= 15138 1
+ 3857 14742
+ 3857 15145
+ 15146 15146
+ 11244 14744
+ 11244 15148
+ 15149 15149
= 15150 1
+ 15145 15146
+ 3857 15152
+ 15148 15149
+ 11244 15154
= 15155 11373
= 15154 1
+ 14742 15146
+ 3857 15158
+ 14744 15149
+ 11244 15160
= 15161 11373
= 15160 1
+ 2244 15146
+ 529 15164
+ 2462 15149
+ 688 15166
= 15167 2881
= 15166 1
+ 3857 14753
+ 3857 15170
+ 1796 15171
+ 688 12240
+ 11244 15173
+ 11244 15174
+ 1795 15175
= 15176 1
+ 1796 15170
+ 3857 15178
+ 1795 15174
+ 11244 15180
= 15181 11373
= 15180 1
+ 3857 14754
+ 1795 15173
+ 11244 15185
= 15186 11373
refl 15184
law 15188
subst 15187 14754 12201 14759 15189
spec 13235 14753 13236
subst 15183 15184 12697 15190 15191
refl 15179
law 15193
subst 15182 15178 12697 15192 15194
spec 13235 15170 13236
subst 15177 15179 12698 15195 15196
+ 1796 15146
+ 1796 15198
+ 1795 15149
+ 1795 15200
= 15201 2251
= 15200 1
+ 1796 15145
+ 3857 15204
+ 1795 15148
+ 11244 15206
= 15207 11373
= 15206 1
+ 3857 14760
+ 11244 14762
= 15211 11373
refl 15210
law 15213
subst 15212 14760 14753 14765 15214
spec 13235 14742 13236
subst 15209 15210 15170 15215 15216
refl 15205
law 15218
subst 15208 15204 15170 15217 15219
spec 13235 15145 13236
subst 15203 15205 15171 15220 15221
refl 15199
law 15223
subst 15202 15198 15171 15222 15224
spec 13905 15146 13911
subst 15169 15199 15172 15225 15226
subst 15169 15172 12698 15197 15227
refl 15165
law 15229
subst 15168 15164 12698 15228 15230
spec 14777 15146 14778
subst 15163 15165 12810 15231 15232
subst 15163 12810 12492 12826 15233
refl 15159
law 15235
subst 15162 15158 12492 15234 15236
+ 15148 1
+ 11244 14775
= 15238 15239
spec 14201 14742 14202
spec 15240 15146 15241
subst 15157 15159 12493 15237 15242
refl 15153
law 15244
subst 15156 15152 12493 15243 15245
+ 15149 1
+ 11244 15238
= 15247 15248
spec 14201 15145 14202
spec 15249 15146 15250
subst 15151 15153 12494 15246 15251
* 529 14892
+ 15253 15253
* 688 14895
+ 15255 15255
= 15256 1
+ 15146 15253
+ 15149 15255
= 15259 15247
= 15255 1
+ 529 13324
+ 688 13341
= 15263 1
+ 529 13323
+ 3857 15265
+ 688 13340
+ 11244 15267
= 15268 11373
spec 12393 2244 12400
refl 15266
law 15271
subst 15269 15265 15145 15270 15272
spec 12393 13323 12400
subst 15264 15266 15146 15273 15274
* 529 14891
+ 2874 15276
* 688 14894
+ 2876 15278
= 15279 1
+ 529 15276
+ 688 15278
= 15282 2881
= 15278 1
* 529 14570
+ 1419 15285
* 688 14573
+ 11631 15287
= 15288 1
+ 3857 15285
+ 11244 15287
= 15291 11373
= 15287 1
+ 1419 10844
+ 11631 14791
= 15295 1
+ 3857 10844
+ 11244 14791
= 15298 11373
refl 15297
law 15300
subst 15299 10844 2244 14801 15301
= 15295 14805
refl 15294
law 15304
subst 15303 1419 3857 11637 15305
subst 15296 15297 13323 15302 15306
* 688 143
+ 11631 691
= 15308 15309
spec 2901 127 2902
spec 15310 2868 15311
subst 15293 15294 13323 15307 15312
refl 15290
law 15314
subst 15292 15285 13323 15313 15315
+ 1 15287
= 15288 15317
refl 15286
law 15319
subst 15318 1419 3857 11637 15320
subst 15289 15290 13324 15316 15321
spec 15310 14570 15311
subst 15284 15286 13324 15322 15323
refl 15281
law 15325
subst 15283 15276 13324 15324 15326
+ 1 15278
= 15279 15328
refl 15277
law 15330
subst 15329 2874 529 2883 15331
subst 15280 15281 15262 15327 15332
spec 2895 14891 2903
subst 15261 15277 15262 15333 15334
subst 15261 15262 15146 15275 15335
refl 15258
law 15337
subst 15260 15253 15146 15336 15338
+ 1 15255
= 15256 15340
refl 15254
law 15342
subst 15341 15253 15146 15336 15343
subst 15257 15258 15147 15339 15344
spec 3032 14892 3039
subst 15144 15254 15147 15345 15346
subst 15144 15147 12494 15252 15347
refl 15141
law 15349
subst 15143 15136 12494 15348 15350
+ 1 15138
= 15139 15352
= 15092 1
* 127 14891
+ 4940 15355
* 142 14894
+ 4906 15357
= 15358 1
+ 127 15355
+ 142 15357
= 15361 143
= 15357 1
* 127 14570
+ 260 15364
* 142 14573
+ 726 15366
= 15367 6090
= 15366 1
* 127 2868
+ 260 15370
* 142 3006
+ 726 15372
= 15373 6090
* 142 2881
+ 11244 558
= 15375 15376
spec 9914 529 9915
spec 15377 529 15378
refl 15371
law 15380
subst 15374 15370 11227 15379 15381
spec 9910 2868 9916
subst 15369 15371 13992 15382 15383
refl 15365
law 15385
subst 15368 15364 13992 15384 15386
spec 9910 14570 9916
subst 15363 15365 14962 15387 15388
refl 15360
law 15390
subst 15362 15355 14962 15389 15391
+ 1 15357
= 15358 15393
refl 15356
law 15395
subst 15394 4940 127 4942 15396
subst 15359 15360 14963 15392 15397
spec 9929 14891 9930
subst 15354 15356 14963 15398 15399
refl 15137
law 15401
subst 15353 15089 14963 15400 15402
subst 15140 15141 15100 15351 15403
spec 14613 14892 14614
subst 15099 15137 15100 15404 15405
subst 15099 15100 14966 15135 15406
refl 15096
law 15408
subst 15098 15090 14966 15407 15409
+ 1 15093
= 15094 15411
refl 15091
law 15413
subst 15412 15089 14963 15400 15414
subst 15095 15096 14967 15410 15415
* 14894 1
+ 558 14611
= 15417 15418
spec 9705 14570 9706
spec 15419 14892 15420
subst 14961 15091 14967 15416 15421
subst 14961 14967 12504 15088 15422
refl 14958
law 15424
subst 14960 14952 12504 15423 15425
+ 1 14955
= 14956 15427
= 14954 1
* 51 14891
+ 861 15430
* 51 14894
+ 861 15432
= 15433 1
+ 51 15430
+ 51 15432
= 15436 275
= 15432 1
* 51 14570
+ 9960 15439
* 51 14573
+ 9962 15441
= 15442 1
+ 127 15439
+ 142 15441
= 15445 143
= 15441 1
+ 9960 14831
+ 9962 14833
= 15449 1
+ 127 14831
+ 142 14833
= 15452 143
refl 15451
law 15454
subst 15453 14831 2868 14845 15455
= 15449 14849
refl 15448
law 15458
subst 15457 9960 127 9968 15459
subst 15450 15451 14570 15456 15460
spec 9980 2868 9981
subst 15447 15448 14570 15461 15462
refl 15444
law 15464
subst 15446 15439 14570 15463 15465
+ 1 15441
= 15442 15467
refl 15440
law 15469
subst 15468 9960 127 9968 15470
subst 15443 15444 14891 15466 15471
spec 9980 14570 9981
subst 15438 15440 14891 15472 15473
refl 15435
law 15475
subst 15437 15430 14891 15474 15476
+ 1 15432
= 15433 15478
refl 15431
law 15480
subst 15479 861 51 9989 15481
subst 15434 15435 14892 15477 15482
spec 9996 14891 9997
subst 15429 15431 14892 15483 15484
refl 14953
law 15486
subst 15428 14951 14892 15485 15487
subst 14957 14958 14898 15426 15488
* 14895 1
+ 55 15417
= 15490 15491
spec 2308 14891 2309
spec 15492 14892 15493
subst 14897 14953 14898 15489 15494
subst 14897 14898 12221 14950 15495
* 14892 12162
* 14895 12166
= 15498 15490
= 12166 1
+ 14891 51
+ 14894 51
= 15502 1
+ 127 14571
spec 9759 14570 9760
+ 127 14634
+ 142 14635
= 15507 143
refl 15506
law 15509
subst 15508 14634 14571 14674 15510
spec 14938 51 14939
subst 15503 15506 15504 15511 15512
subst 15503 15504 14892 15505 15513
= 12166 6802
= 12165 1
* 2279 5661
+ 142 688
* 2279 15518
= 15519 1
+ 5661 5661
+ 15518 15518
= 15522 1
+ 127 14677
+ 688 15518
+ 142 15525
= 15526 143
refl 15524
law 15528
subst 15527 14677 14570 14678 15529
+ 15518 1
= 15531 12465
spec 2230 529 2231
spec 15532 5661 15533
subst 15523 15524 14891 15530 15534
* 51 5661
+ 15536 15536
* 51 15518
+ 15538 15538
= 15539 1
+ 5661 15536
+ 15518 15538
= 15542 15531
= 15538 1
+ 9960 2915
+ 9962 2917
= 15546 1
+ 127 2915
+ 142 2917
= 15549 143
refl 15548
law 15551
subst 15550 2915 529 2923 15552
= 15546 2927
refl 15545
law 15555
subst 15554 9960 127 9968 15556
subst 15547 15548 5661 15553 15557
spec 9980 529 9981
subst 15544 15545 5661 15558 15559
refl 15541
law 15561
subst 15543 15536 5661 15560 15562
+ 1 15538
= 15539 15564
refl 15537
law 15566
subst 15565 15536 5661 15560 15567
subst 15540 15541 15521 15563 15568
spec 2303 5661 2310
subst 15520 15537 15521 15569 15570
subst 15520 15521 14891 15535 15571
* 2279 709
* 2279 12164
= 15574 2301
refl 15573
law 15576
subst 15575 709 5661 14680 15577
* 1 12164
= 12165 15579
refl 12161
law 15581
subst 15580 338 2279 2330 15582
subst 15516 15573 15517 15578 15583
subst 15516 15517 14891 15572 15584
refl 12162
law 15586
subst 15515 12161 14891 15585 15587
subst 15500 15501 14892 15514 15588
refl 15497
law 15590
subst 15499 12162 14892 15589 15591
* 1 12166
= 12167 15593
refl 12163
law 15595
subst 15594 12162 14892 15589 15596
subst 12168 15497 14893 15592 15597
subst 12168 14893 12221 15496 15598
subst 12168 12221 12173 14890 15599
subst 12168 12173 12133 12198 15600
= 10755 12167
refl 142
law 15603
subst 2602 142 709 12194 15604
subst 15602 709 142 15605 15596
subst 12160 12163 12133 15601 15606
= 252 12159
= 1 12158
refl 7263
law 15610
subst 15609 7263 2035 1908 15611
subst 10922 2035 7263 15612 10926
refl 7305
law 15614
subst 15608 7263 2035 15613 15615
subst 10786 7305 12133 15607 15616
subst 12157 2356 12133 15617 1908
= 1 12156
+ 12152 1
+ 1 12152
= 15620 15621
spec 15 2674 1908
spec 15622 2650 15623
refl 12155
law 15625
subst 15619 12155 12151 15624 15626
subst 12154 12155 12133 15618 15627
+ 2674 1
= 15629 12153
= 1 11222
= 1 12152
= 12152 1
* 11090 11090
+ 2955 0
* 15635 15635
= 15636 1
* 4022 1795
* 4022 2356
= 15639 1
* 4021 1795
+ 2438 15641
* 51 2356
* 4021 2356
+ 15643 15644
= 15645 1
+ 1795 15641
+ 2356 15644
= 15648 2488
= 15644 1
+ 2438 2436
* 2279 2356
+ 15643 15652
= 15653 1
+ 1795 2436
+ 2356 15652
= 15656 2488
= 15652 1
+ 15643 15643
= 15659 1
+ 2356 15643
= 15661 2488
spec 56 1795 1908
refl 2441
law 15664
subst 15662 2438 1795 15663 15665
+ 1 15643
= 15659 15667
refl 2439
law 15669
subst 15668 2438 1795 15663 15670
subst 15660 2441 2462 15666 15671
spec 2303 1795 2310
subst 15658 2439 2462 15672 15673
refl 15655
law 15675
subst 15657 2436 2462 15674 15676
+ 1 15652
= 15653 15678
refl 15651
law 15680
subst 15679 2438 1795 15663 15681
subst 15654 15655 12240 15677 15682
spec 4078 1795 4079
subst 15650 15651 12240 15683 15684
refl 15647
law 15686
subst 15649 15641 12240 15685 15687
+ 1 15644
= 15645 15689
refl 15642
law 15691
subst 15690 2438 1795 15663 15692
subst 15646 15647 12241 15688 15693
spec 4093 1795 4094
subst 15640 15642 12241 15694 15695
* 1 2356
= 11222 15697
refl 7224
law 15699
subst 15698 367 4022 4263 15700
subst 11223 15638 12241 15696 15701
subst 15631 7224 12241 15702 15700
* 3006 3006
+ 2035 2035
* 15705 15705
= 15706 1
+ 2462 2462
+ 2356 2356
+ 15709 1
+ 2356 2488
= 15710 15711
+ 2650 5
+ 15713 1
+ 2650 8
= 15714 15715
all 15716
spec 23 1795 1908
spec 15717 1795 15718
spec 15712 2462 15719
+ 14791 14791
* 2035 15705
+ 15722 15722
= 15723 1
+ 2462 14791
+ 15709 15722
= 15726 15710
* 2035 12395
+ 2356 2898
= 15728 15729
* 2071 8
* 2071 5
* 2071 1
+ 15732 15733
= 15731 15734
all 15735
spec 74 688 1908
spec 15736 688 15737
spec 15730 688 15738
refl 15725
law 15740
subst 15727 14791 2462 15739 15741
+ 1 15722
= 15723 15743
refl 15721
law 15745
subst 15744 14791 2462 15739 15746
subst 15724 15725 15708 15742 15747
* 15705 1
+ 2898 2898
= 15749 15750
+ 2071 5
* 15752 1
+ 15733 59
= 15753 15754
all 15755
spec 80 688 1908
spec 15756 688 15757
spec 15751 3006 15758
subst 15707 15721 15708 15748 15759
subst 15707 15708 12241 15720 15760
* 3006 11090
* 15705 15635
= 15763 15749
= 15635 1
+ 3006 0
add0 3006
law 15767
= 15635 3514
= 2955 1
* 2279 2035
= 15771 1
* 51 2035
+ 15773 15773
= 15774 1
+ 2035 15773
= 15776 12395
spec 56 688 1908
refl 2921
law 15779
subst 15777 2917 688 15778 15780
+ 1 15773
= 15774 15782
refl 2918
law 15784
subst 15783 2917 688 15778 15785
subst 15775 2921 3006 15781 15786
spec 2303 688 2310
subst 15772 2918 3006 15787 15788
* 1 2035
= 2955 15790
refl 1776
law 15792
subst 15791 338 2279 2330 15793
subst 15770 2913 3006 15789 15794
refl 11090
law 15796
subst 15769 1776 3006 15795 15797
subst 15765 15766 3006 15768 15798
refl 15762
law 15800
subst 15764 11090 3006 15799 15801
* 1 15635
= 15636 15803
refl 15634
law 15805
subst 15804 11090 3006 15799 15806
subst 15637 15762 15704 15802 15807
subst 15637 15704 12241 15761 15808
subst 15637 12241 7224 15703 15809
= 252 15636
= 1 2807
= 1 15635
subst 15813 11090 2367 1908 15797
refl 2367
law 15815
subst 15812 2367 11090 15814 15816
subst 15811 11090 2367 15817 15806
subst 15633 15634 7224 15810 15818
refl 2674
law 15820
subst 15632 2674 7224 15819 15821
subst 15631 7224 2674 15822 15700
refl 12151
law 15824
subst 15630 2674 7224 15823 15825
subst 12150 12151 12133 15628 15826
mp 12134 12148 15827
subst 11223 11224 11221 12131 15828
* 1795 4022
* 2356 4022
= 15831 1
* 1795 51
* 1795 4021
+ 15833 15834
* 2356 51
* 2356 4021
+ 15836 15837
= 15838 1
+ 1795 15834
+ 2356 15837
= 15841 2488
= 15837 1
* 1795 2279
+ 15833 15844
* 2356 2279
+ 15836 15846
= 15847 1
+ 1795 15844
+ 2356 15846
= 15850 2488
= 15846 1
+ 15833 15833
+ 15836 15836
= 15854 1
+ 1795 15833
+ 2356 15836
= 15857 2488
spec 53 1795 1908
refl 15856
law 15860
subst 15858 15833 1795 15859 15861
+ 1 15836
= 15854 15863
refl 15853
law 15865
subst 15864 15833 1795 15859 15866
subst 15855 15856 2462 15862 15867
* 2356 275
+ 15836 11216
= 15869 15870
* 2650 8
* 2650 5
* 2650 1
+ 15873 15874
= 15872 15875
all 15876
spec 74 1795 1908
spec 15877 51 15878
spec 15871 51 15879
subst 15852 15853 2462 15868 15880
refl 15849
law 15882
subst 15851 15844 2462 15881 15883
+ 1 15846
= 15847 15885
refl 15845
law 15887
subst 15886 15833 1795 15859 15888
subst 15848 15849 12240 15884 15889
spec 15871 2279 15879
subst 15843 15845 12240 15890 15891
refl 15840
law 15893
subst 15842 15834 12240 15892 15894
+ 1 15837
= 15838 15896
refl 15835
law 15898
subst 15897 15833 1795 15859 15899
subst 15839 15840 12241 15895 15900
spec 15871 4021 15879
subst 15832 15835 12241 15901 15902
= 11219 11216
* 1795 367
refl 15905
law 15906
subst 15904 367 4022 4263 15907
subst 11220 15830 12241 15903 15908
subst 11220 12241 7224 15703 15909
subst 11220 7224 11221 15829 15910
subst 11218 367 208 1908 15911
mp 11201 11215 15912
mp 11199 1908 15913
intro 15914
gen 15915
mp 6296 6323 15916
intro 15917
dne 15918
refl 1796
law 15920
subst 11197 1796 6329 15919 15921
* 6247 1
= 15923 11198
= 1 250
subst 450 17 252 1908 4894
refl 252
law 15927
subst 15925 252 17 15926 15928
refl 6329
law 15930
subst 15924 17 252 15929 15931
subst 11196 6329 1796 15922 15932
= 4012 11195
= 1 6247
refl 6226
law 15936
subst 15935 6226 250 1908 15937
subst 3801 250 6226 15938 3803
refl 11194
law 15940
subst 15934 6226 250 15939 15941
subst 4100 11194 1796 15933 15942
= 1 4017
refl 1700
law 15945
subst 15944 1700 4013 4190 15946
* 64 59
* 3817 69
= 15949 4113
refl 15948
law 15951
subst 15950 59 64 4124 15952
= 11106 4386
refl 11192
law 15955
subst 15954 59 64 4124 15956
subst 11193 15948 268 15953 15957
subst 11193 268 4013 4307 15958
subst 11193 4013 1700 15947 15959
subst 11193 1700 1796 15943 15960
spec 888 59 1908
subst 11191 11192 1796 15961 15962
mp 11120 11180 15963
spec 888 529 1908
mp 11105 15964 15965
refl 59
law 15967
subst 11093 59 529 15966 15968
subst 2637 529 59 15969 10766
subst 11092 59 529 15970 4389
= 1 1776
subst 15972 2865 2868 2940 2938
+ 2868 0
add0 2868
law 15975
= 11090 3514
refl 10789
law 15978
subst 15977 2865 2868 2940 15979
subst 11091 15974 2868 15976 15980
subst 11091 2868 2865 15973 15981
subst 11091 2865 1633 15971 15982
= 1 11090
subst 15984 10789 2071 1908 15979
subst 11089 10789 1633 15983 15985
mp 6208 1908 15986
+ 2071 250
= 15988 1
+ 2035 17
+ 2071 127
= 15991 1
+ 17 2035
+ 127 2071
= 15994 1
+ 17 7263
+ 127 12158
= 15997 1
+ 5678 51
= 15999 6247
= 1 709
refl 148
law 16002
subst 16001 148 127 1908 16003
subst 16000 127 148 16004 15937
= 1 12170
= 12170 1
= 14634 1
+ 17 9820
spec 6787 9665 6788
= 14641 128
= 14640 1
+ 51 142
+ 142 16013
spec 11680 142 11686
= 14652 5678
spec 5680 51 5681
refl 9763
law 16018
subst 16016 6792 16013 16017 16019
+ 2868 1
+ 529 5678
= 16021 16022
spec 11705 142 11706
spec 16023 51 16024
subst 16012 9763 16014 16020 16025
subst 16012 16014 9820 16015 16026
refl 9753
law 16028
subst 16011 9752 9820 16027 16029
+ 14570 1
+ 127 16021
= 16031 16032
spec 5636 9665 5637
spec 16033 51 16034
subst 16008 9753 16009 16030 16035
subst 16008 16009 9667 16010 16036
= 12170 6802
= 12169 1
+ 529 128
= 16040 5687
spec 11684 17 11685
spec 16041 142 16042
= 12169 5678
refl 7256
law 16045
subst 16044 148 528 5701 16046
subst 16039 10678 9666 16043 16047
refl 7257
law 16049
subst 16038 7256 9666 16048 16050
subst 16007 9737 9667 16037 16051
subst 16006 7257 9667 16052 16050
= 15997 128
= 12158 1
= 12158 6802
subst 16056 2751 9665 10905 15611
subst 16055 9752 9820 16027 16057
refl 15996
law 16059
subst 16054 7263 9820 16058 16060
subst 15998 16009 9667 16010 16061
subst 15998 9667 7257 16053 16062
subst 15998 7257 6226 16005 16063
= 128 15997
subst 16065 7263 2035 15613 16060
subst 15995 15996 6226 16064 16066
subst 15995 6226 250 1908 16067
+ 2071 1
+ 1 2071
= 16069 16070
spec 15 2035 1908
spec 16071 17 16072
subst 15992 15993 250 16068 16073
= 16069 15991
refl 15990
law 16076
subst 16075 17 252 15929 16077
subst 15989 15990 250 16074 16078
mp 6210 1908 16079
= 2035 1
+ 6226 17
+ 1 127
= 16083 251
= 971 251
refl 304
law 16086
subst 16085 252 17 15926 16087
subst 16084 250 6226 15938 16088
+ 6247 127
= 1 16090
= 16090 1
+ 7257 17
+ 12170 127
= 16094 1
= 12162 1
= 388 7263
subst 16097 127 148 16004 7266
subst 16096 7241 688 1908 16098
= 1 12162
= 15501 1
+ 17 9667
spec 6787 9666 6788
= 15506 128
refl 10661
law 16105
subst 16104 9737 9667 16037 16106
+ 14891 1
+ 127 16031
= 16108 16109
spec 5636 9666 5637
spec 16110 51 16111
subst 16101 10661 16102 16107 16112
subst 16101 16102 10049 16103 16113
= 12162 6802
= 12161 1
= 15517 1
= 15521 1
= 15524 128
refl 10679
law 16120
subst 16119 10678 9666 16043 16121
spec 5688 528 5689
subst 16118 10679 10048 16122 16123
= 15537 1
= 15541 5686
= 15536 1
= 15545 1
= 15548 128
refl 10702
law 16130
subst 16129 9962 142 10889 16131
= 15545 10893
spec 56 17 1908
refl 10699
law 16135
subst 16133 5996 17 16134 16136
subst 16128 10702 528 16132 16137
* 51 128
+ 9960 55
= 16139 16140
spec 4819 17 4820
spec 16141 142 16142
subst 16127 10699 528 16138 16143
refl 10695
law 16145
subst 16126 10691 528 16144 16146
+ 1 15536
= 15537 16148
refl 10692
law 16150
subst 16149 10691 528 16144 16151
subst 16125 10695 10675 16147 16152
spec 2303 528 2310
subst 16117 10692 10675 16153 16154
subst 16117 10675 10048 16124 16155
= 15573 2301
refl 10727
law 16158
subst 16157 148 528 5701 16159
* 1 709
= 12161 16161
refl 7247
law 16163
subst 16162 338 2279 2330 16164
subst 16116 10727 10672 16160 16165
subst 16116 10672 10048 16156 16166
refl 7248
law 16168
subst 16115 7247 10048 16167 16169
subst 16096 10656 10049 16114 16170
subst 16100 7248 10049 16171 16169
+ 9667 17
+ 14571 127
= 16174 1
+ 9666 17
+ 51 16176
+ 14570 127
+ 51 16178
= 16179 275
= 16178 1
+ 9665 17
+ 17 16182
+ 2868 127
+ 127 16184
= 16185 128
= 16184 1
spec 16023 17 16024
subst 16187 7256 10678 16047 16188
subst 16187 10678 9666 16043 16189
refl 16183
law 16191
subst 16186 16182 9666 16190 16192
spec 16033 17 16034
subst 16181 16183 10048 16193 16194
refl 16177
law 16196
subst 16180 16176 10048 16195 16197
+ 14571 1
+ 51 16031
= 16199 16200
spec 4208 9666 4209
spec 16201 17 16202
subst 16175 16177 10049 16198 16203
= 16094 16083
refl 16093
law 16206
subst 16205 7257 9667 16052 16207
subst 16095 16173 10049 16204 16208
subst 16095 10049 7248 16172 16209
subst 16095 7248 688 16099 16210
+ 15999 127
= 16212 16094
refl 127
law 16214
subst 3473 127 148 16004 16215
subst 16213 148 127 16216 16207
subst 16092 16093 688 16211 16217
refl 16082
law 16219
subst 16091 16082 688 16218 16220
subst 16081 16082 304 16089 16221
mp 6211 1908 16222
+ 2035 688
+ 16224 51
= 59 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 737
spec 16230 1 1908
= 1 6269
subst 16232 6247 249 1908 11714
= 70 556
imp 16234 89
all 16235
imp 16236 89
imp 3152 16237
spec 1046 17 3073
spec 16238 17 16239
mp 329 16240 1908
subst 484 249 6247 16233 16241
mp 6273 16231 16242
subst 3473 127 250 1908 16215
= 70 163
imp 16245 89
all 16246
imp 16247 89
imp 3155 16248
spec 1046 5 3073
spec 16249 5 16250
mp 806 16251 1908
subst 484 250 127 16244 16252
mp 325 16243 16253
intro 16254
intro 16255
gen 16256
mp 1352 16223 16257
intro 16258
mp 6213 16080 16259
intro 16260
mp 6216 15987 16261
intro 16262
mp 6219 11088 16263
intro 16264
mp 11086 11087 16265
intro 16266
intro 16267
mp 6234 1908 1908
intro 16269
intro 16270
mp 6236 1908 16271
intro 16272
dne 16273
mp 6234 16268 16274
intro 16275
mp 6233 1908 1908
intro 16277
intro 16278
mp 6236 1908 16279
intro 16280
dne 16281
mp 6233 16276 16282
intro 16283
mp 6237 16284 1908
mp 11069 1908 16285
intro 16286
gen 16287
mp 6239 1908 16288
intro 16289
dne 16290
mp 11051 1908 16291
intro 16292
gen 16293
mp 6242 11033 16294
intro 16295
dne 16296
intro 16297
imp 2075 2058
spec 16299 1 1908
= 59 15993
imp 16301 89
all 16302
imp 16303 89
= 70 150
imp 16305 89
all 16306
imp 16307 89
imp 16308 484
imp 3155 16309
spec 509 1 1908
spec 508 5 16311
spec 16310 688 16312
mp 806 16313 1908
+ 5 688
= 1 15993
= 15993 1
+ 5 7241
= 15996 1
= 7268 6226
subst 16320 17 150 7276 6805
= 1 7257
subst 16322 7252 9663 9798 9796
= 15996 25
refl 16318
law 16325
subst 16324 7241 9739 10028 16326
subst 16319 9740 9663 9749 16327
subst 16319 9663 7252 16323 16328
subst 16319 7252 6254 16321 16329
= 25 15996
refl 688
law 16332
subst 2786 688 7241 7267 16333
subst 16331 7241 688 16334 16326
subst 16317 16318 6254 16330 16335
refl 16315
law 16337
subst 16316 16315 6254 16336 16338
subst 484 6254 16315 16339 1908
mp 16304 16314 16340
mp 2039 16300 16341
+ 6254 5
= 16082 1
+ 7252 5
= 16093 1
= 388 7241
subst 16347 17 150 7276 10763
subst 10654 5851 529 1908 16348
= 1 7248
subst 16350 7245 10046 10742 10740
+ 9663 5
= 16173 1
+ 9662 5
+ 51 16354
= 16177 275
= 16176 1
+ 9661 5
+ 5 16358
= 16183 25
= 16182 1
spec 9770 5 9771
subst 16361 7251 9787 9793 16362
subst 16361 9787 9662 9788 16363
refl 16359
law 16365
subst 16360 16358 9662 16364 16366
spec 9780 5 9781
subst 16357 16359 10045 16367 16368
refl 16355
law 16370
subst 16356 16354 10045 16369 16371
+ 9667 1
+ 51 9778
= 16373 16374
spec 4208 9662 4209
spec 16375 5 16376
subst 16353 16355 10046 16372 16377
= 16093 42
refl 16345
law 16380
subst 16379 7252 9663 9798 16381
subst 16346 16352 10046 16378 16382
subst 16346 10046 7245 16351 16383
subst 16346 7245 529 16349 16384
+ 7268 17
= 16386 16093
subst 16387 150 17 10757 16381
subst 16344 16345 529 16385 16388
= 70 6247
imp 16390 89
all 16391
imp 16392 89
+ 6247 5
= 70 16394
imp 16395 89
all 16396
imp 16397 89
imp 484 16398
imp 16393 16399
spec 1405 6254 2544
spec 16400 5 16401
mp 6230 16402 1908
mp 806 16403 1908
subst 484 16343 529 16389 16404
mp 732 16342 16405
intro 16406
intro 16407
gen 16408
mp 6232 16298 16409
mp 6225 1908 16410
intro 16411
gen 16412
mp 122 6207 16413
intro 16414
dne 16415
intro 16416
all 2041
= 1797 252
all 16299
imp 2039 1350
all 16421
imp 16420 16422
imp 16419 16423
+ 2356 250
= 16425 252
imp 2371 330
all 16427
imp 16428 1352
imp 16426 16429
all 16430
spec 1417 529 1908
spec 16431 142 16432
spec 16424 127 16433
mp 6194 16434 1908
mp 16418 16435 1908
mp 739 16417 16436
intro 16437
mp 387 1908 1908
mp 1563 16439 1908
intro 16440
mp 5784 16438 16441
mp 5802 1908 16442
intro 16443
gen 16444
mp 1565 1908 16445
intro 16446
dne 16447
intro 16448
mp 1566 1908 1908
intro 16450
intro 16451
mp 1568 1908 16452
intro 16453
dne 16454
mp 1566 16449 16455
intro 16456
intro 16439
intro 16458
mp 1568 1908 16459
intro 16460
dne 16461
mp 387 16457 16462
intro 16463
mp 1570 1908 1908
intro 16465
intro 16466
mp 1572 1908 16467
intro 16468
dne 16469
mp 352 16470 2718
mp 1569 16464 16471
intro 16472
mp 5784 16473 16441
mp 5782 1908 16474
intro 16475
gen 16476
mp 1565 1908 16477
intro 16478
dne 16479
intro 16480
mp 1566 16481 16455
intro 16482
mp 387 16483 16462
intro 16484
mp 1569 16485 16471
intro 16486
mp 352 1908 1908
mp 1609 16488 1908
intro 16489
mp 5764 16487 16490
mp 5762 1908 16491
intro 16492
gen 16493
mp 1611 1908 16494
intro 16495
dne 16496
intro 16497
mp 1612 1908 1908
intro 16499
intro 16500
mp 1614 1908 16501
intro 16502
dne 16503
mp 1612 16498 16504
intro 16505
intro 16488
intro 16507
mp 1614 1908 16508
intro 16509
dne 16510
mp 352 16506 16511
intro 16512
mp 1616 1908 1908
intro 16514
intro 16515
mp 1618 1908 16516
intro 16517
dne 16518
mp 352 16519 2718
mp 1615 16513 16520
intro 16521
imp 1534 89
all 16523
spec 1075 1 1908
spec 1074 338 16525
imp 1756 317
imp 5298 16527
imp 5426 16528
imp 728 16529
= 2198 250
= 0 529
imp 346 16532
= 354 688
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 352 16538
imp 16539 89
imp 352 16540
imp 16541 89
imp 16533 16542
imp 16543 89
imp 5271 1574
imp 16544 16545
imp 16531 16546
all 16547
+ 1795 249
= 16549 250
= 0 688
imp 346 16551
= 354 2035
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 352 16557
imp 16558 89
imp 352 16559
imp 16560 89
imp 16552 16561
imp 16562 89
imp 16563 1575
imp 16550 16564
all 16565
all 16566
spec 1580 127 1908
spec 16567 17 16568
spec 16548 5 16569
spec 16530 1 16570
mp 262 16571 1908
mp 1560 16572 1908
mp 1573 16573 1908
mp 1534 16574 1908
subst 1756 1 51 16575 1908
mp 1632 1908 16576
intro 16577
gen 16578
mp 16524 16526 16579
intro 16580
dne 16581
mp 399 16522 16582
intro 16583
intro 16584
intro 16585
intro 16586
gen 16587
gen 16588
gen 16589
mp 1659 5744 16590
intro 16591
= 3730 142
imp 16593 89
all 16594
imp 16595 89
= 881 142
imp 16597 89
all 16598
imp 16599 89
= 940 875
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16600 16605
imp 16606 89
imp 16607 136
imp 16596 16608
= 971 529
imp 16610 89
all 16611
imp 16612 89
= 881 529
imp 16614 89
all 16615
imp 16616 89
= 5816 875
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16617 16622
imp 16623 89
imp 16624 123
imp 16613 16625
all 16626
spec 991 17 1908
spec 16627 5 16628
spec 16609 1 16629
mp 975 1908 1908
intro 16631
intro 16632
mp 1600 1908 16633
intro 16634
dne 16635
mp 975 16630 16636
mp 987 16637 1908
mp 123 5029 16638
= 971 142
imp 16640 89
all 16641
imp 16642 89
imp 16607 123
imp 16643 16644
spec 16627 1 16628
spec 16645 5 16646
mp 979 1908 1908
intro 16648
intro 16649
mp 986 1908 16650
intro 16651
dne 16652
mp 979 16647 16653
mp 1601 16654 1908
mp 219 16639 16655
intro 16656
intro 16657
gen 16658
gen 16659
gen 16660
mp 1606 16592 16661
intro 16662
+ 939 17
+ 16664 1
= 16665 150
imp 16666 89
all 16667
imp 16668 89
= 1583 16664
imp 16670 89
all 16671
imp 16672 89
s 709
+ 16674 1
+ 1165 127
= 16675 16676
imp 16677 89
all 16678
imp 16679 89
+ 16676 1
= 16681 5
imp 16682 89
all 16683
imp 16684 89
= 16675 5
imp 16686 89
all 16687
imp 16688 89
imp 16685 16689
imp 16680 16690
s 12164
+ 16692 1
= 16693 17
imp 16694 89
all 16695
imp 16696 89
= 16693 5
imp 16698 89
all 16699
imp 16700 89
imp 123 16701
imp 16697 16702
all 16703
+ 412 5
s 150
spec 140 16706 1908
spec 16704 16705 16707
spec 16691 25 16708
= 16706 16705
= 1582 1
imp 16711 16689
spec 125 16706 1908
spec 16712 16705 16713
= 1 16664
s 143
= 940 16716
spec 11 127 1908
spec 16717 5 16718
refl 16705
law 16720
subst 16715 16705 16706 16719 16721
mp 16710 16714 16722
mp 16673 16709 16723
= 5816 142
imp 16725 89
all 16726
imp 16727 89
= 16681 5633
imp 16729 89
all 16730
imp 16731 89
imp 136 16732
imp 16728 16733
= 5832 529
imp 16735 89
all 16736
imp 16737 89
+ 5831 17
+ 16739 1
= 16740 2226
imp 16741 89
all 16742
imp 16743 89
imp 123 16744
imp 16738 16745
all 16746
s 2035
+ 16748 1
= 16749 127
imp 16750 89
all 16751
imp 16752 89
+ 16748 17
+ 16754 1
= 16755 150
imp 16756 89
all 16757
imp 16758 89
imp 123 16759
imp 16753 16760
all 16761
all 16762
spec 159 412 1908
spec 16763 17 16764
spec 16747 5 16765
spec 16734 1 16766
mp 944 16767 1908
mp 123 16768 1908
mp 16669 16724 16769
intro 16770
intro 16771
gen 16772
gen 16773
gen 16774
gen 16775
mp 1593 16663 16776
intro 16777
spec 3243 1 3244
spec 3242 51 16779
= 1536 3214
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
+ 260 353
= 3323 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
+ 726 353
= 3232 16796
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 3368 3239
imp 16803 16804
spec 3310 1 3311
spec 3309 250 16806
spec 16805 51 16807
= 3323 16796
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 3368 16815
spec 3340 250 3341
spec 16816 1 16817
imp 1756 3368
spec 1546 5 1908
spec 16819 1 16820
mp 1534 16821 1908
mp 1544 16818 16822
mp 16795 16808 16823
+ 0 51
spec 3 51 1908
= 3361 3214
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
= 3271 5130
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 3392 16840
imp 5402 16841
= 3413 5130
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 3239 16849
imp 5409 16850
all 16851
spec 3446 0 3469
spec 16852 249 16853
spec 16842 51 16854
mp 1560 5439 1908
mp 5437 16855 16856
spec 3498 51 3499
mp 1573 16858 1908
mp 16833 16857 16859
subst 3278 16825 51 16826 16860
subst 5322 261 250 1908 16861
mp 16787 16824 16862
mp 5322 16780 16863
mp 1531 1908 1908
intro 16865
intro 16866
mp 1533 1908 16867
intro 16868
dne 16869
mp 352 16870 2718
mp 1529 16871 3688
intro 16872
dne 16873
mp 342 16864 16874
mp 387 16875 3522
intro 16876
intro 16877
intro 16878
intro 16879
gen 16880
gen 16881
gen 16882
gen 16883
mp 1581 16778 16884
intro 16885
= 861 1
subst 16887 51 1 2032 9989
+ 249 353
= 3361 16889
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
+ 1137 353
= 3361 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 3306 16904
imp 3299 16905
+ 1419 1535
+ 161 353
= 16907 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 3239 16915
imp 3454 16916
all 16917
= 5155 3378
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
* 688 127
+ 16926 1535
= 16927 16908
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 3239 16934
imp 16925 16935
all 16936
all 16937
all 16918
all 16939
spec 1521 338 1908
spec 16940 5 16941
spec 16938 1 16942
spec 16918 5 16943
spec 16906 1 16944
spec 3340 1 3341
spec 3339 5 16946
= 3323 3378
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 1756 16954
imp 306 450
= 1060 142
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 618 16961
imp 16962 89
imp 279 16963
imp 16964 89
imp 16956 16965
imp 16966 89
+ 529 456
= 516 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16967 16975
all 16976
spec 1240 5 1908
spec 16977 338 16978
spec 16955 1 16979
mp 1534 16980 1908
mp 3338 16947 16981
mp 3239 16945 16982
mp 3239 16983 16982
subst 16896 1 51 1908 16984
subst 3368 861 1 16888 16985
intro 16986
spec 344 1 1908
mp 342 16988 16874
mp 207 16989 1908
mp 317 16987 16990
mp 1544 1908 16991
intro 16992
= 246 1
mul0 0
law 16995
subst 16994 0 1 5064 16996
subst 16896 1 0 1908 16984
subst 3368 246 1 16997 16998
mp 1544 1908 16999
intro 17000
mp 207 16993 17001
intro 17002
dne 17003
intro 17004
gen 17005
gen 17006
mp 1547 16886 17007
intro 17008
+ 1189 689
= 17010 1508
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
+ 1189 691
= 1507 17018
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
+ 11631 2897
+ 3009 2898
= 17026 17027
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
+ 3009 2897
+ 17 2898
= 17035 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
= 17026 17036
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17043 17050
imp 17034 17051
* 2035 529
+ 17053 15732
+ 127 15733
= 17054 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
+ 127 15732
+ 17 15733
= 17063 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
= 17054 17064
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17071 17078
imp 17062 17079
all 17080
* 2367 5
+ 142 17082
* 2367 1
+ 127 17084
= 17083 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
+ 127 17082
+ 17 17084
= 17093 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
= 17083 17094
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17101 17108
imp 17092 17109
all 17110
all 17111
spec 662 142 1908
spec 17112 163 17113
spec 17081 69 17114
spec 17052 70 17115
+ 4923 2897
+ 1422 2898
= 17117 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 5550 17125
+ 2035 15732
= 17127 17055
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
+ 2079 15732
+ 1137 15733
= 17135 17136
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17134 17143
all 17144
+ 161 17082
+ 1137 17084
= 17146 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17092 17154
all 17155
all 17156
spec 1491 142 1908
spec 17157 127 17158
spec 17145 17 17159
spec 17126 5 17160
mp 699 17161 1908
mp 17025 17116 17162
+ 142 2897
+ 127 2898
= 17164 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
+ 1329 2897
+ 1334 2898
= 17173 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17172 17181
+ 529 15732
= 17183 17055
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
+ 1324 15732
+ 1334 15733
= 17191 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17190 17199
all 17200
+ 1329 17082
+ 1334 17084
= 17202 17203
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17092 17210
all 17211
all 17212
spec 1505 142 1908
spec 17213 5 17214
spec 17201 1 17215
spec 17182 17 17216
mp 708 17217 1908
mp 17017 17163 17218
intro 17219
intro 17220
gen 17221
gen 17222
gen 17223
gen 17224
gen 17225
mp 1522 17009 17226
intro 17227
+ 3857 689
+ 3965 691
= 17229 17230
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
+ 11244 2897
+ 2983 2898
= 17238 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
* 688 1137
+ 3857 17247
= 17248 17230
imp 17249 89
all 17250
imp 17251 89
spec 17244 69 1908
* 529 69
+ 1329 17254
* 529 70
+ 1334 17256
= 17255 17257
spec 17250 70 1908
= 17248 1
* 17 542
* 127 5551
= 17262 1
* 17 543
* 127 5562
= 17265 1
* 1 1324
+ 17267 1334
* 688 163
+ 3965 17269
= 1 17270
= 17270 1
+ 1334 17267
+ 1 3965
= 3967 17274
spec 15 1334 1908
spec 17275 17267 17276
= 17270 3967
= 17269 1
* 529 265
* 688 3818
= 17281 1
* 1 1422
* 5 16926
= 17284 59
spec 3018 17 3019
refl 17283
law 17287
subst 17285 1422 1324 17286 17288
* 3042 17
* 5590 1
* 5 691
= 17291 17292
spec 85 529 4116
spec 17293 17 17294
* 533 17
* 689 127
= 17297 263
refl 17296
law 17299
subst 17298 533 3042 5609 17300
= 1 17297
* 689 1
* 688 59
= 17303 17304
* 2897 1
* 2035 59
= 17306 17307
all 17308
spec 86 529 1908
spec 17309 1 17310
spec 17305 17 17311
subst 17302 17296 17280 17312 17300
subst 17282 17296 17290 17301 17313
subst 17282 17290 17283 17295 17314
subst 17282 17283 17267 17289 17315
= 17269 691
refl 17256
law 17318
subst 17317 70 265 3923 17319
subst 17279 17280 17267 17316 17320
refl 17257
law 17322
subst 17278 17256 17267 17321 17323
subst 17272 17273 17268 17277 17324
subst 17271 17257 17268 17325 17323
* 17 5588
+ 5590 142
* 127 17328
= 17329 1
* 17 3042
+ 17331 1334
* 127 5590
+ 17333 3965
= 17334 17274
= 17333 1
* 265 529
* 3818 1
* 5 456
= 17338 17339
spec 85 17 4116
spec 17340 529 17341
* 70 529
* 163 688
= 17344 2935
refl 17343
law 17346
subst 17345 70 265 3923 17347
= 1 17344
* 142 59
= 4905 17350
all 17351
spec 86 17 1908
spec 17352 1 17353
spec 4131 529 17354
subst 17349 17343 17331 17355 17347
subst 17336 17343 17337 17348 17356
subst 17336 17337 17267 17342 17357
refl 17332
law 17359
subst 17335 17331 17267 17358 17360
* 127 5591
+ 17333 456
= 17362 17363
* 142 8
+ 556 558
= 17365 17366
all 17367
spec 74 17 1908
spec 17368 3042 17369
spec 17364 127 17370
subst 17330 17332 17268 17361 17371
= 17265 456
refl 17264
law 17374
subst 17373 543 5588 5613 17375
subst 17266 17327 17268 17372 17376
subst 17266 17268 17257 17326 17377
= 17262 456
refl 17261
law 17380
subst 17379 542 543 1908 17381
subst 17263 17264 17257 17378 17382
* 5 1324
+ 17384 1329
= 1 17262
* 17 5665
+ 5662 529
* 127 17388
= 17389 1
* 17 5657
+ 17391 1329
* 127 5662
+ 17393 3857
+ 1 3857
= 17394 17395
= 17393 1
* 3817 529
* 17 456
= 4323 17399
spec 4132 17 4133
spec 17400 529 17401
* 69 529
* 1137 688
= 17404 2935
refl 17403
law 17406
subst 17405 69 3817 3906 17407
= 1 17404
* 127 70
= 1292 17410
spec 17352 5 17353
spec 17411 529 17412
subst 17409 17403 17391 17413 17407
subst 17397 17403 17398 17408 17414
subst 17397 17398 17384 17402 17415
refl 17392
law 17417
subst 17396 17391 17384 17416 17418
* 127 5667
+ 17393 456
= 17420 17421
spec 17368 5657 17369
spec 17422 142 17423
subst 17390 17392 17385 17419 17424
subst 17379 542 5665 5714 17381
subst 17263 17387 17385 17425 17426
subst 17386 17261 17385 17427 17381
+ 1329 17384
= 3859 17395
spec 15 1329 1908
spec 17430 17384 17431
= 17248 3859
= 17247 1
* 529 3817
* 688 1334
= 17436 1
* 5 1422
* 17 16926
= 17439 70
refl 17438
law 17441
subst 17440 1422 1324 17286 17442
* 5657 17
* 5662 1
* 17 691
= 17445 17446
spec 4132 529 4133
spec 17447 17 17448
* 530 17
* 4923 127
= 17451 263
refl 17450
law 17453
subst 17452 530 5657 5695 17454
= 1 17451
* 688 70
= 4924 17457
spec 17309 5 17310
spec 17458 17 17459
subst 17456 17450 17435 17460 17454
subst 17437 17450 17444 17455 17461
subst 17437 17444 17438 17449 17462
subst 17437 17438 17384 17443 17463
= 17247 691
refl 17254
law 17466
subst 17465 69 3817 3906 17467
subst 17434 17435 17384 17464 17468
refl 17255
law 17470
subst 17433 17254 17384 17469 17471
subst 17260 17429 17385 17432 17472
subst 17260 17385 17261 17428 17473
subst 17260 17261 17257 17383 17474
mp 17258 17259 17475
intro 17476
mp 17252 17253 17477
intro 17478
mp 17246 1908 17479
intro 17480
gen 17481
mp 546 1908 17482
intro 17483
dne 17484
mp 17237 1908 17485
intro 17486
gen 17487
mp 549 1908 17488
intro 17489
dne 17490
intro 17491
gen 17492
gen 17493
gen 17494
gen 17495
mp 1506 17228 17496
intro 17497
+ 1419 17247
= 17499 17018
imp 17500 89
all 17501
imp 17502 89
spec 17032 69 1908
+ 161 17254
+ 1137 17256
= 17505 17506
spec 17501 70 1908
= 17499 1
* 542 17
* 5551 127
= 17511 1
* 543 17
* 5562 127
= 17514 1
+ 1189 17269
= 1 17516
= 17516 1
+ 1 17269
= 17516 17519
spec 3896 17 3897
refl 17506
law 17522
subst 17520 1137 1334 17521 17523
subst 17518 17257 17273 17324 17524
subst 17518 17273 17268 17277 17525
subst 17517 17506 17268 17526 17523
* 5588 17
* 17328 127
= 17529 1
+ 17290 1137
* 5590 127
+ 17532 1189
= 17533 1
+ 17267 1137
* 127 688
* 5 17536
+ 17537 1189
+ 17537 1
= 17538 17539
refl 17535
law 17541
subst 17540 1137 1334 17521 17542
+ 1 1189
= 17533 17544
= 17532 1
subst 17546 17283 17267 17289 17295
refl 17531
law 17548
subst 17545 17290 17267 17547 17549
subst 17534 17535 17268 17543 17550
* 17328 1
+ 17291 558
= 17552 17553
* 17 2035
+ 17555 5
* 17556 1
* 17555 1
+ 17558 59
= 17557 17559
all 17560
spec 80 3042 1908
spec 17561 127 17562
spec 17554 17 17563
subst 17530 17531 17268 17551 17564
= 17514 263
refl 17513
law 17567
subst 17566 543 5588 5613 17568
subst 17515 17528 17268 17565 17569
subst 17515 17268 17506 17527 17570
= 17511 263
refl 17510
law 17573
subst 17572 542 543 1908 17574
subst 17512 17513 17506 17571 17575
= 1 17511
* 5665 17
* 17388 127
= 17579 1
+ 17444 161
* 5662 127
+ 17582 1419
= 17583 1
+ 17384 161
* 17 17536
+ 17586 1419
+ 17586 1
= 17587 17588
spec 11643 17 11644
refl 17585
law 17591
subst 17589 161 1329 17590 17592
+ 1 1419
= 17583 17594
= 17582 1
subst 17596 17438 17384 17443 17449
refl 17581
law 17598
subst 17595 17444 17384 17597 17599
subst 17584 17585 17385 17593 17600
* 17388 1
+ 17445 533
= 17602 17603
* 127 2035
+ 17605 5
* 17606 1
* 17605 1
+ 17608 59
= 17607 17609
all 17610
spec 80 5657 1908
spec 17611 142 17612
spec 17604 17 17613
subst 17580 17581 17385 17601 17614
subst 17572 542 5665 5714 17574
subst 17512 17578 17385 17615 17616
subst 17577 17510 17385 17617 17574
+ 1 17247
= 17499 17619
refl 17505
law 17621
subst 17620 161 1329 17590 17622
subst 17509 17255 17429 17472 17623
subst 17509 17429 17385 17432 17624
subst 17509 17385 17510 17618 17625
subst 17509 17510 17506 17576 17626
mp 17507 17508 17627
intro 17628
mp 17503 17504 17629
intro 17630
mp 17034 1908 17631
intro 17632
gen 17633
mp 546 1908 17634
intro 17635
dne 17636
mp 17025 1908 17637
intro 17638
gen 17639
mp 549 1908 17640
intro 17641
dne 17642
intro 17643
gen 17644
gen 17645
gen 17646
gen 17647
mp 1492 17498 17648
intro 17649
imp 618 1477
all 17651
all 17652
= 7 6
imp 17654 89
all 17655
imp 17656 89
= 7 183
imp 17658 89
all 17659
imp 17660 89
imp 17661 1477
spec 17652 208 1908
spec 17662 1 17663
spec 107 208 1908
mp 17657 17664 17665
gen 17666
intro 17667
all 17662
imp 17652 17669
all 17670
= 7 0
imp 17672 89
all 17673
imp 17674 89
imp 17675 1477
all 17676
ind 17652
spec 196 1 1908
= 184 0
imp 17680 89
all 17681
imp 17682 89
imp 112 201
imp 17683 17684
= 980 17
imp 17686 89
all 17687
imp 17688 89
= 980 5
imp 17690 89
all 17691
imp 17692 89
imp 123 17693
imp 17689 17694
all 17695
spec 140 208 1908
spec 17696 0 17697
spec 17685 1 17698
mp 17675 17699 1908
spec 112 1 1908
mp 112 17700 17701
mp 195 17679 17702
intro 17703
dne 17704
intro 17705
gen 17706
mp 17677 17678 17707
imp 5498 89
imp 813 3144
imp 17710 89
imp 17711 89
all 17712
spec 1039 17 1908
mp 17709 17714 1908
= 529 250
= 142 252
imp 17717 89
imp 17716 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
= 688 250
= 529 252
imp 17728 89
imp 17727 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
= 2035 250
= 688 252
imp 17739 89
imp 17738 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
= 2071 250
= 2035 252
imp 17750 89
imp 17749 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
= 17 250
imp 17760 17751
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
= 3042 250
imp 329 2076
all 17769
= 5590 252
= 127 250
= 2071 252
imp 17773 89
imp 17772 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17771 17782
imp 17770 17783
= 7 2035
imp 17785 89
all 17786
imp 17787 89
= 7 2071
imp 17789 89
all 17790
imp 17791 89
imp 17792 1477
spec 17793 1 1908
= 128 2035
imp 17795 89
all 17796
imp 17797 89
= 143 5
imp 17799 89
all 17800
imp 17801 89
imp 17802 201
imp 1252 17803
spec 17696 17 17697
spec 17804 688 17805
= 7 1422
imp 17807 89
all 17808
imp 17809 89
= 383 142
imp 17811 89
all 17812
imp 17813 89
= 383 529
imp 17815 89
all 17816
imp 17817 89
s 5996
+ 17819 1
= 17820 530
imp 17821 89
all 17822
imp 17823 89
imp 123 17824
imp 279 17825
imp 17818 17826
= 383 688
imp 17828 89
all 17829
imp 17830 89
= 17820 689
imp 17832 89
all 17833
imp 17834 89
imp 123 17835
imp 279 17836
imp 17831 17837
all 17838
= 383 127
imp 17840 89
all 17841
imp 17842 89
= 17820 163
imp 17844 89
all 17845
imp 17846 89
imp 123 17847
imp 279 17848
imp 17843 17849
all 17850
all 17851
spec 956 51 1908
spec 17852 127 17853
spec 17839 1 17854
spec 17827 1 17855
imp 771 3473
imp 736 17857
all 17858
imp 17859 89
imp 17814 17860
mp 17814 1908 1908
intro 17862
intro 17863
mp 17861 1908 17864
intro 17865
dne 17866
mp 17814 17856 17867
imp 2708 283
imp 112 17869
spec 225 0 1908
spec 17870 1 17871
mp 112 17872 17701
= 688 0
= 1189 1
* 127 456
* 142 556
= 17877 1
* 127 0
* 127 17879
* 142 0
* 142 17881
= 17882 1
mul0 127
law 17884
= 17882 558
refl 17880
law 17887
subst 17886 17879 0 17885 17888
subst 17883 17879 0 17885 17889
* 142 558
= 17891 17882
subst 17892 0 1 5064 17888
subst 17878 17880 0 17890 17893
= 558 17877
= 1 556
refl 456
law 17897
subst 17896 456 17 1908 17898
subst 450 17 456 17899 4894
refl 17876
law 17901
subst 17895 456 17 17900 17902
subst 17875 17876 0 17894 17903
= 1 1189
refl 1137
law 17906
subst 17905 1137 688 1908 17907
subst 16081 1137 0 17904 17908
mp 17874 1908 17909
intro 17910
refl 0
law 17912
subst 206 0 1 1908 17913
mp 206 17911 17914
intro 17915
mp 2708 17873 17916
mp 283 17868 17917
spec 107 1 1908
mp 107 17918 17919
subst 17810 55 1 5934 17920
subst 201 456 17 1908 17921
mp 434 17806 17922
+ 9960 1
= 17924 1189
imp 17925 89
all 17926
imp 17927 89
= 128 9960
imp 17929 89
all 17930
imp 17931 89
= 143 9962
imp 17933 89
all 17934
imp 17935 89
+ 9962 1
= 17937 5
imp 17938 89
all 17939
imp 17940 89
imp 17941 17802
imp 17936 17942
= 5678 17
imp 17944 89
all 17945
imp 17946 89
= 5678 5
imp 17948 89
all 17949
imp 17950 89
imp 123 17951
imp 17947 17952
all 17953
spec 140 17 1908
spec 17954 5996 17955
spec 17943 1137 17956
= 17 5996
imp 2761 17802
spec 125 17 1908
spec 17959 5996 17960
= 1 9960
refl 5996
law 17963
subst 17962 5996 17 16134 17964
mp 17958 17961 17965
mp 17932 17957 17966
+ 1189 1
= 17968 1189
imp 17969 89
all 17970
imp 17971 89
= 17937 3009
imp 17973 89
all 17974
imp 17975 89
+ 3009 1
= 17977 5
imp 17978 89
all 17979
imp 17980 89
imp 17981 17941
imp 17976 17982
+ 2915 1
= 17984 17
imp 17985 89
all 17986
imp 17987 89
= 17984 5
imp 17989 89
all 17990
imp 17991 89
imp 123 17992
imp 17988 17993
all 17994
spec 140 5996 1908
spec 17995 1137 17996
spec 17983 1137 17997
= 128 127
imp 17999 89
all 18000
imp 18001 89
= 275 529
imp 18003 89
all 18004
imp 18005 89
= 17937 530
imp 18007 89
all 18008
imp 18009 89
imp 17802 18010
imp 18006 18011
= 275 688
imp 18013 89
all 18014
imp 18015 89
+ 5996 1
= 18017 689
imp 18018 89
all 18019
imp 18020 89
imp 123 18021
imp 18016 18022
all 18023
= 18017 163
imp 18025 89
all 18026
imp 18027 89
imp 123 18028
imp 455 18029
all 18030
all 18031
spec 172 51 1908
spec 18032 127 18033
spec 18024 17 18034
spec 18012 17 18035
imp 802 283
imp 352 18037
imp 123 283
imp 279 18039
all 18040
spec 140 51 1908
spec 18041 338 18042
spec 18038 127 18043
spec 117 51 1908
mp 352 18044 18045
mp 17814 18046 17867
mp 1248 18036 18047
spec 107 17 1908
mp 18002 18048 18049
mp 17928 17998 18050
= 1137 1137
imp 17875 17981
spec 125 1137 1908
spec 18053 1137 18054
mp 18052 18055 17907
mp 17972 18051 18056
mp 17928 17967 18057
subst 17802 1137 688 1908 18058
mp 17798 17923 18059
mp 17788 17794 18060
spec 1476 529 18061
spec 17784 5 18062
= 70 2071
imp 18064 89
all 18065
imp 18066 89
imp 2371 1350
all 18068
imp 18069 1352
imp 18067 18070
spec 1460 1 1908
spec 1459 688 18072
spec 18071 529 18073
* 1 260
= 18075 688
spec 2037 260 1908
* 5 726
= 18078 1
= 558 1189
subst 18080 17 456 17899 17907
subst 17878 1137 688 1908 18081
= 1 17877
* 127 263
* 142 3829
= 18085 1
* 263 127
* 3829 1
* 5 558
= 18088 18089
spec 85 127 4116
spec 18090 127 18091
* 456 127
* 556 142
= 18094 3895
refl 18093
law 18096
subst 18095 456 263 3898 18097
= 1 18094
* 530 1
* 529 59
= 18100 18101
all 18102
spec 86 127 1908
spec 18103 1 18104
spec 17351 127 18105
subst 18099 18093 18084 18106 18097
subst 18086 18093 18087 18098 18107
subst 18086 18087 18075 18092 18108
= 17877 558
subst 18110 456 263 3898 17902
subst 17878 18084 18075 18109 18111
subst 18083 17876 18075 18112 17902
subst 18079 17876 688 18082 18113
mp 18076 18077 18114
intro 18115
mp 2039 18074 18116
mp 16420 18117 1908
mp 2060 18063 18118
= 142 208
imp 18120 89
all 18121
spec 213 127 1908
spec 2709 127 2710
imp 283 283
imp 3206 18125
spec 18041 51 18042
spec 18126 127 18127
mp 3206 18128 3211
mp 1248 18129 18047
mp 1248 18124 18130
subst 3473 127 0 1908 16215
mp 1548 18131 18132
intro 18133
mp 4911 18123 18134
= 5590 249
* 5590 208
* 249 208
= 18137 18138
* 17555 208
* 260 208
= 18140 18141
= 17555 260
imp 18142 18143
* 127 2071
* 18145 208
= 18146 236
= 18145 5
imp 18147 18148
all 18149
spec 244 5590 1908
spec 18150 249 18151
spec 18144 1 18152
* 260 1
= 17558 18154
* 17555 529
= 18156 1
* 556 688
* 249 142
* 1422 2035
= 18160 1
* 142 2035
= 18162 1
* 142 249
* 529 260
= 18165 1
* 17 1329
* 260 529
= 1 18168
= 18154 17876
spec 17352 17 17353
spec 18170 142 18171
refl 18159
law 18173
subst 18169 18159 18167 18172 18174
* 17 161
* 127 1419
= 18177 456
refl 18176
law 18179
subst 18178 161 1329 17590 18180
* 1329 17
* 127 533
= 6537 18183
spec 17352 142 17353
spec 18184 17 18185
* 161 17
* 1419 127
= 18188 263
refl 18187
law 18190
subst 18189 161 1329 17590 18191
= 1 18188
* 1419 1
* 529 456
= 18194 18195
all 17305
spec 86 142 1908
spec 18197 17 18198
spec 18196 17 18199
subst 18193 18187 18164 18200 18191
subst 18166 18187 18182 18192 18201
subst 18166 18182 18176 18186 18202
subst 18166 18176 18167 18181 18203
subst 18166 18167 18159 18175 18204
= 529 208
imp 18206 89
all 18207
spec 213 142 1908
spec 2709 142 2710
spec 18126 142 18127
mp 3206 18211 3211
spec 18038 142 18043
mp 352 18213 18045
imp 771 2602
imp 732 18215
all 18216
imp 18217 89
imp 17818 18218
mp 17818 1908 1908
intro 18220
intro 18221
mp 18219 1908 18222
intro 18223
dne 18224
mp 17818 18214 18225
mp 18006 18212 18226
mp 18006 18210 18227
subst 2602 142 0 1908 15604
mp 5414 18228 18229
intro 18230
mp 4913 18209 18231
= 18162 18165
* 18162 208
* 18165 208
= 18234 18235
* 529 2071
* 18237 208
* 688 726
* 18239 208
= 18238 18240
= 18237 18239
imp 18241 18242
* 688 2367
* 18244 208
= 18245 236
= 18244 5
imp 18246 18247
all 18248
spec 244 18162 1908
spec 18249 18165 18250
spec 18243 1 18251
* 18237 1
* 18239 1
= 18253 18254
* 18237 688
= 18256 1
* 3009 2035
* 18165 529
* 3011 2071
= 18260 1
* 2071 2035
* 2367 2071
= 18263 1
= 2356 1
* 1419 1419
* 11631 11631
= 18267 1
* 127 1796
* 127 18269
* 18239 688
= 1 18271
= 18271 1
* 127 3857
* 18274 529
* 142 11244
* 18276 688
= 18277 1
* 3857 529
* 127 18279
* 11244 688
* 142 18281
= 18282 558
* 142 691
= 11402 18284
spec 18103 529 18104
spec 18285 529 18286
refl 18280
law 18288
subst 18283 18279 18269 18287 18289
* 18276 1
* 142 11402
= 18291 18292
spec 18103 3857 18104
spec 18293 529 18294
subst 18278 18280 18270 18290 18295
= 18271 2935
= 18239 1
* 142 11631
= 18299 558
refl 18177
law 18301
subst 18300 1419 3857 11637 18302
* 3857 127
spec 18285 127 18286
* 11631 142
= 18306 3895
refl 18188
law 18308
subst 18307 1419 3857 11637 18309
= 1 18306
* 11631 1
* 688 558
= 18312 18313
spec 17309 127 17310
spec 18314 127 18315
subst 18311 18188 18165 18316 18309
subst 18298 18188 18304 18310 18317
subst 18298 18304 18177 18305 18318
subst 18298 18177 18274 18303 18319
refl 18259
law 18321
subst 18297 18165 18274 18320 18322
subst 18273 18275 18270 18296 18323
subst 18272 18259 18270 18324 18322
* 3857 3857
* 11244 11244
= 18327 1
* 529 3857
* 127 18329
* 688 11244
* 142 18331
= 18332 558
= 18331 1
* 1419 529
* 11631 688
= 18336 2935
refl 18335
law 18338
subst 18337 1419 3857 11637 18339
= 1 18336
spec 18314 529 18315
subst 18341 18335 18329 18342 18339
subst 18334 18335 18279 18340 18343
subst 18334 18279 18269 18287 18344
refl 18330
law 18346
subst 18333 18329 18269 18345 18347
spec 18285 3857 18286
subst 18328 18330 18270 18348 18349
* 3857 1419
* 11244 11631
= 18352 11402
refl 18351
law 18354
subst 18353 1419 3857 11637 18355
* 1 11631
= 18267 18357
refl 18266
law 18359
subst 18358 1419 3857 11637 18360
subst 18268 18351 18326 18356 18361
subst 18268 18326 18270 18350 18362
subst 18268 18270 18259 18325 18363
= 252 18267
= 1 11631
refl 1419
law 18367
subst 18366 1419 688 1908 18368
subst 2786 688 1419 18369 16333
subst 18365 1419 688 18370 18360
subst 18265 18266 18259 18364 18371
subst 18264 1795 18259 18372 1908
* 1 2071
= 18374 18263
= 1 3011
refl 3009
law 18377
subst 18376 3009 2071 1908 18378
refl 18262
law 18380
subst 18375 2071 3009 18379 18381
subst 18261 18262 18259 18373 18382
* 142 11405
= 1 18260
* 2983 2035
* 529 691
= 11486 18387
spec 18197 529 18198
spec 18388 2035 18389
= 18260 18374
refl 18258
law 18392
subst 18391 3009 2983 3020 18393
subst 18261 18386 18384 18390 18394
subst 18385 18258 18384 18395 18393
* 142 17053
* 2071 688
* 529 18398
= 18399 533
= 15733 18374
spec 66 2035 1908
spec 18401 529 18402
refl 18397
law 18404
subst 18400 17053 11405 18403 18405
* 529 15733
= 18253 18407
spec 18197 2035 18198
spec 18408 529 18409
subst 18257 18397 18384 18406 18410
subst 18257 18384 18258 18396 18411
subst 18257 18258 18259 18383 18412
subst 18255 529 208 1908 18413
mp 18236 18252 18414
mp 18233 1908 18415
intro 18416
gen 18417
mp 18208 18232 18418
intro 18419
dne 18420
subst 18163 18164 18159 18205 18421
= 15790 18162
= 1 1422
refl 556
law 18425
subst 18424 556 127 1908 18426
refl 17536
law 18428
subst 18423 127 556 18427 18429
subst 18161 17536 18159 18422 18430
* 5 11244
= 1 18160
* 3829 688
* 1324 1
* 17 533
= 18435 18436
spec 4132 142 4133
spec 18437 688 18438
= 18160 15790
spec 11643 5 11644
refl 18158
law 18442
subst 18440 556 3829 18441 18443
subst 18161 18434 18432 18439 18444
subst 18433 18158 18432 18445 18443
* 5 11631
* 17 17053
= 18448 70
= 2898 15790
spec 66 688 1908
spec 18450 142 18451
refl 18447
law 18453
subst 18449 11631 11244 18452 18454
* 17 2898
= 17558 18456
spec 4132 688 4133
spec 18457 142 18458
subst 18157 18447 18432 18455 18459
subst 18157 18432 18158 18446 18460
subst 18157 18158 18159 18431 18461
subst 18155 142 208 1908 18462
mp 18139 18153 18463
mp 18136 1908 18464
intro 18465
gen 18466
mp 18122 18135 18467
intro 18468
dne 18469
mp 17768 18119 18470
= 2367 250
imp 18472 17774
imp 18473 89
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
= 2807 250
= 2367 252
imp 18482 89
imp 18481 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
* 4923 4923
= 2367 18492
imp 18493 17774
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
spec 18489 530 1908
* 530 530
= 2071 18500
imp 18501 17751
imp 18502 89
spec 18496 1 1908
= 3011 1
* 529 1422
* 688 16926
= 18507 1
* 529 250
* 529 18509
* 688 249
* 688 18511
= 18512 1
* 5 1796
* 5 18514
= 1 18492
= 18492 1
* 5657 5657
* 5662 5662
= 18519 1
* 529 5657
* 5 18521
* 688 5662
* 17 18523
= 18524 70
= 18523 1
* 5657 529
spec 17447 529 17448
* 530 529
* 4923 688
= 18530 2935
refl 18529
law 18532
subst 18531 530 5657 5695 18533
= 1 18530
spec 17458 529 17459
subst 18535 18529 18521 18536 18533
subst 18526 18529 18527 18534 18537
subst 18526 18527 18514 18528 18538
refl 18522
law 18540
subst 18525 18521 18514 18539 18541
spec 17447 5657 17448
subst 18520 18522 18515 18542 18543
* 5657 530
* 5662 4923
= 18546 17445
refl 18545
law 18548
subst 18547 530 5657 5695 18549
* 1 4923
= 18492 18551
refl 18500
law 18553
subst 18552 530 5657 5695 18554
subst 18517 18545 18518 18550 18555
subst 18517 18518 18515 18544 18556
subst 18516 18500 18515 18557 18554
* 5 5657
* 529 18559
* 17 5662
* 688 18561
= 18562 1
* 530 5657
* 4923 5662
* 1 5662
= 18565 18566
refl 18564
law 18568
subst 18567 530 5657 5695 18569
= 1 18565
spec 17458 5657 17459
subst 18571 18564 18560 18572 18569
subst 18563 18564 18518 18570 18573
subst 18563 18518 18522 18543 18574
subst 18563 18522 18515 18542 18575
= 18512 691
= 18511 1
* 5 530
* 17 4923
= 18580 70
refl 18579
law 18582
subst 18581 530 5657 5695 18583
* 5657 5
spec 17447 5 17448
* 530 5
* 4923 17
= 18588 265
refl 18587
law 18590
subst 18589 530 5657 5695 18591
= 1 18588
spec 17458 5 17459
subst 18593 18587 18509 18594 18591
subst 18578 18587 18585 18592 18595
subst 18578 18585 18579 18586 18596
subst 18578 18579 18559 18584 18597
refl 18510
law 18599
subst 18577 18509 18559 18598 18600
subst 18513 18560 18515 18576 18601
subst 18513 18515 18500 18558 18602
* 688 691
= 18604 18512
subst 450 17 250 1908 4894
subst 18605 250 17 18606 18600
subst 18508 18510 18500 18603 18607
= 691 18507
= 1 16926
refl 1422
law 18611
subst 18610 1422 142 1908 18612
subst 2602 142 1422 18613 15604
refl 18506
law 18615
subst 18609 1422 142 18614 18616
subst 18505 18506 18500 18608 18617
subst 11089 3009 18500 18618 18379
mp 18501 1908 18619
mp 17750 18620 1908
intro 18621
mp 18503 18504 18622
intro 18623
mp 18498 18499 18624
intro 18625
intro 18626
mp 17750 1908 1908
intro 18628
intro 18629
mp 17761 1908 18630
intro 18631
dne 18632
mp 17750 18627 18633
intro 18634
mp 17760 1908 1908
intro 18636
intro 18637
mp 17761 1908 18638
intro 18639
dne 18640
mp 17760 18635 18641
intro 18642
mp 17762 18643 1908
mp 18491 1908 18644
intro 18645
gen 18646
mp 17764 1908 18647
intro 18648
dne 18649
mp 18480 1908 18650
intro 18651
gen 18652
mp 17767 18471 18653
intro 18654
dne 18655
mp 17759 1908 18656
intro 18657
gen 18658
mp 496 1908 18659
intro 18660
dne 18661
intro 18662
= 456 1324
imp 18664 89
all 18665
imp 18666 89
imp 497 89
spec 2020 17 2021
imp 771 450
imp 325 18670
all 18671
imp 18672 89
imp 17843 18673
mp 17843 1908 1908
intro 18675
intro 18676
mp 18674 1908 18677
intro 18678
dne 18679
mp 17843 18669 18680
subst 450 17 51 1908 4894
mp 1561 18681 18682
intro 18683
= 456 688
imp 18685 89
all 18686
imp 18687 89
spec 2041 17 1908
mp 18688 18689 1908
mp 1310 18690 1908
mp 5498 18684 18691
intro 18692
imp 18667 1310
imp 1310 18667
imp 18695 89
imp 18694 18696
= 59 17536
imp 18698 89
all 18699
imp 18700 89
imp 18701 732
imp 732 18701
imp 18703 89
imp 18702 18704
imp 18705 89
imp 1390 18706
imp 806 737
all 18708
= 59 161
imp 18710 89
all 18711
imp 18712 89
imp 18713 806
imp 806 18713
imp 18715 89
imp 18714 18716
imp 18717 89
imp 18709 18718
all 18719
spec 1398 5 1908
spec 18720 142 18721
spec 18707 17 18722
mp 17859 1908 1908
intro 18724
intro 18725
mp 17861 1908 18726
intro 18727
dne 18728
spec 17858 1 18729
mp 325 18730 1908
mp 771 18731 1908
subst 325 1 127 18732 1908
mp 1102 1908 18733
intro 18734
dne 18735
intro 18736
intro 18737
gen 18738
mp 332 18723 18739
mp 18694 1908 1908
intro 18741
intro 18742
mp 18697 18740 18743
intro 18744
dne 18745
mp 18667 18746 1908
mp 1310 18693 18747
intro 18748
dne 18749
mp 497 1908 18750
intro 18751
mp 497 1908 1908
intro 18753
mp 18668 18752 18754
intro 18755
dne 18756
intro 18757
* 17 252
= 18759 3829
spec 18665 252 1908
= 1 1324
= 127 208
imp 18763 89
all 18764
spec 213 17 1908
spec 2709 17 2710
spec 18126 17 18127
mp 3206 18768 3211
spec 18038 17 18043
mp 352 18770 18045
mp 17843 18771 18680
mp 455 18769 18772
mp 455 18767 18773
subst 450 17 0 1908 4894
mp 1607 18774 18775
intro 18776
mp 1301 18766 18777
* 127 250
= 1324 18779
* 1324 208
* 18779 208
= 18781 18782
* 17536 208
* 18164 208
= 18784 18785
= 17536 18164
imp 18786 18787
= 18234 236
= 18162 5
imp 18789 18790
all 18791
spec 244 1324 1908
spec 18792 18779 18793
spec 18788 1 18794
* 17536 1
* 18164 1
= 18796 18797
* 17536 142
= 18799 1
* 1137 529
* 18779 127
* 1189 688
= 18803 1
* 2035 688
= 18805 1
= 1796 1
* 163 163
* 161 161
= 18809 1
* 5 260
* 5 18811
* 18164 142
= 1 18813
= 18813 1
* 5 3818
* 18816 127
* 18167 142
= 18818 1
* 3818 127
* 5 18820
* 1329 142
* 17 18822
= 18823 70
* 17 558
= 6532 18825
spec 4132 127 4133
spec 18826 127 18827
refl 18821
law 18829
subst 18824 18820 18811 18828 18830
* 18167 1
* 17 6532
= 18832 18833
spec 4132 3818 4133
spec 18834 127 18835
subst 18819 18821 18812 18831 18836
= 18813 3895
= 18164 1
* 5 163
= 18176 70
refl 18840
law 18842
subst 18841 163 3818 3929 18843
* 3818 5
spec 18826 5 18827
* 163 5
= 18187 265
refl 18847
law 18849
subst 18848 163 3818 3929 18850
= 1 18187
* 161 1
* 142 70
= 18853 18854
spec 18103 5 18104
spec 18855 5 18856
subst 18852 18847 18779 18857 18850
subst 18839 18847 18845 18851 18858
subst 18839 18845 18840 18846 18859
subst 18839 18840 18816 18844 18860
refl 18802
law 18862
subst 18838 18779 18816 18861 18863
subst 18815 18817 18812 18837 18864
subst 18814 18802 18812 18865 18863
* 3818 3818
* 1329 1329
= 18868 1
* 127 3818
* 5 18870
* 142 1329
* 17 18872
= 18873 70
= 18872 1
* 163 127
* 161 142
= 18877 3895
refl 18876
law 18879
subst 18878 163 3818 3929 18880
= 1 18877
spec 18855 127 18856
subst 18882 18876 18870 18883 18880
subst 18875 18876 18820 18881 18884
subst 18875 18820 18811 18828 18885
refl 18871
law 18887
subst 18874 18870 18811 18886 18888
spec 18826 3818 18827
subst 18869 18871 18812 18889 18890
* 3818 163
* 1329 161
= 18893 6532
refl 18892
law 18895
subst 18894 163 3818 3929 18896
* 1 161
= 18809 18898
refl 18808
law 18900
subst 18899 163 3818 3929 18901
subst 18810 18892 18867 18897 18902
subst 18810 18867 18812 18891 18903
subst 18810 18812 18802 18866 18904
= 252 18809
= 1 161
refl 163
law 18908
subst 18907 163 142 1908 18909
subst 2602 142 163 18910 15604
subst 18906 163 142 18911 18901
subst 18807 18808 18802 18905 18912
subst 18806 726 18802 18913 1908
= 2935 18805
refl 3011
law 18916
subst 18915 688 1137 17908 18917
subst 18804 3011 18802 18914 18918
* 17 3857
= 1 18803
* 1334 529
* 127 558
= 6614 18923
spec 17352 127 17353
spec 18924 529 18925
= 18803 2935
refl 18801
law 18928
subst 18927 1137 1334 17521 18929
subst 18804 18922 18920 18926 18930
subst 18921 18801 18920 18931 18929
* 17 1419
* 127 11631
= 18934 456
refl 18933
law 18936
subst 18935 1419 3857 11637 18937
* 127 691
= 18796 18939
spec 17352 529 17353
spec 18940 127 18941
subst 18800 18933 18920 18938 18942
subst 18800 18920 18801 18932 18943
subst 18800 18801 18802 18919 18944
subst 18798 127 208 1908 18945
mp 18783 18795 18946
mp 18780 1908 18947
intro 18948
gen 18949
mp 18765 18778 18950
intro 18951
dne 18952
refl 3829
law 18954
subst 18762 3829 18759 18953 18955
mp 18760 18761 18956
intro 18957
mp 18667 18758 18958
mp 497 18663 18959
mp 17748 1908 18960
intro 18961
gen 18962
mp 3154 1908 18963
intro 18964
dne 18965
intro 18966
= 70 260
imp 18968 89
all 18969
imp 18970 89
imp 3155 89
imp 18971 3155
imp 3155 18971
imp 18974 89
imp 18973 18975
imp 329 1388
all 18977
= 59 726
imp 18979 89
all 18980
imp 18981 89
imp 18982 325
imp 325 18982
imp 18984 89
imp 18983 18985
imp 18986 89
imp 18709 18987
= 59 1422
imp 18989 89
all 18990
imp 18991 89
imp 18992 806
imp 806 18992
imp 18994 89
imp 18993 18995
imp 18996 89
imp 2057 18997
all 18998
spec 1398 17 1908
spec 18999 17 19000
spec 18988 5 19001
mp 18672 1908 1908
intro 19003
intro 19004
mp 18674 1908 19005
intro 19006
dne 19007
spec 18671 1 19008
mp 329 19009 1908
mp 771 19010 1908
subst 736 1 17 19011 1908
mp 1314 1908 19012
intro 19013
dne 19014
intro 19015
intro 19016
gen 19017
mp 18978 19002 19018
mp 18973 1908 1908
intro 19020
intro 19021
mp 18976 19019 19022
intro 19023
dne 19024
mp 18971 19025 1908
mp 3155 1908 19026
intro 19027
mp 3155 1908 1908
intro 19029
mp 18972 19028 19030
intro 19031
dne 19032
intro 19033
= 70 529
imp 19035 89
all 19036
imp 19037 89
= 456 689
imp 19039 89
all 19040
imp 19041 89
imp 18688 19042
= 558 17
imp 19044 89
all 19045
imp 19046 89
= 558 69
imp 19048 89
all 19049
imp 19050 89
imp 19047 19051
all 19052
spec 1047 5 1908
spec 19053 142 19054
spec 19043 127 19055
mp 19038 19056 1908
subst 505 1189 249 1908 19057
mp 18971 19034 19058
mp 3155 18967 19059
mp 17737 1908 19060
intro 19061
gen 19062
mp 324 1908 19063
intro 19064
dne 19065
intro 19066
mp 325 1908 1908
intro 19068
intro 19069
mp 17710 1908 19070
intro 19071
dne 19072
mp 325 19067 19073
intro 19074
mp 17710 1908 3179
intro 19076
dne 19077
mp 813 19075 19078
intro 19079
mp 17711 19080 1908
mp 17726 1908 19081
intro 19082
gen 19083
mp 17713 17715 19084
intro 19085
dne 19086
mp 1473 1908 19087
intro 19088
= 127 861
imp 19090 6235
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
spec 1471 51 1908
= 17 861
= 5 252
imp 19098 89
imp 19097 19099
imp 19100 89
spec 19093 1 1908
= 1 861
refl 861
law 19104
subst 19103 861 51 9989 19105
subst 2761 51 861 19106 1908
mp 19097 1908 19107
= 17 265
= 1 5996
refl 1446
law 19111
subst 19110 1446 5 6001 19112
subst 19109 51 17 18682 19113
subst 1205 69 252 1908 19114
mp 19098 19108 19115
intro 19116
mp 19101 19102 19117
intro 19118
mp 19095 19096 19119
intro 19120
mp 1473 1908 19121
intro 19122
mp 17709 19089 19123
intro 19124
dne 19125
mp 1473 1908 19126
intro 19127
= 127 246
imp 19129 6235
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
spec 1471 0 1908
= 17 246
= 5 861
imp 19137 89
imp 19136 19138
imp 19139 89
spec 19132 51 1908
= 1 246
refl 246
law 19143
subst 19142 246 0 16996 19144
subst 2761 0 246 19145 1908
mp 19136 1908 19146
= 70 17
imp 19148 89
all 19149
imp 19150 89
spec 331 5 1908
spec 102 5 1908
subst 505 0 17 18775 19153
mp 3155 19152 19154
spec 92 5 1908
mp 19151 19155 19156
subst 1205 51 861 19106 19157
mp 19137 19147 19158
intro 19159
mp 19140 19141 19160
intro 19161
mp 19134 19135 19162
intro 19163
mp 1473 1908 19164
intro 19165
mp 1301 19128 19166
intro 19167
dne 19168
intro 19169
intro 19170
gen 19171
gen 19172
intro 19173
imp 1136 1477
spec 19175 1 1908
imp 136 201
imp 635 19177
spec 17696 5 17697
spec 19178 17 19179
mp 618 19180 1908
= 184 412
imp 19182 89
all 19183
imp 19184 89
= 980 6
imp 19186 89
all 19187
imp 19188 89
imp 19189 136
spec 797 5 1908
spec 19190 17 19191
mp 19185 19192 1908
mp 1282 19181 19193
mp 434 19176 19194
intro 19195
gen 19196
mp 17652 19174 19197
intro 19198
gen 19199
intro 19200
gen 19201
mp 17671 17708 19202
mp 17653 17668 19203
mp 1478 17650 19204
intro 19205
spec 331 1 1908
= 533 5
imp 19208 89
all 19209
imp 19210 89
imp 19211 484
imp 19038 19212
spec 853 127 3158
spec 19213 17 19214
mp 325 19215 1908
mp 1102 19216 1908
mp 329 19207 19217
mp 806 19218 1908
intro 19219
intro 19220
gen 19221
intro 19222
intro 19223
gen 19224
gen 19225
gen 19226
mp 1461 19206 19227
intro 19228
+ 5996 1449
+ 19230 5
= 19231 1
* 0 17
+ 19233 1446
+ 19234 17
= 1 19235
= 19235 42
= 19234 1
spec 3 1 1908
+ 0 55
+ 0 1446
= 19241 2
refl 19240
law 19243
subst 19242 55 1 5934 19244
= 19234 5938
spec 49 5 1908
refl 1450
law 19248
subst 19246 1449 0 19247 19249
subst 19238 19240 2 19245 19250
subst 19238 2 1 19239 19251
refl 1451
law 19253
subst 19237 1450 1 19252 19254
subst 19236 1451 13 19255 19254
= 19231 13
= 19230 1
+ 5 0
add0 5
law 19260
+ 5 48
+ 17 1449
= 19263 25
spec 49 1 1908
refl 19262
law 19266
subst 19264 48 0 19265 19267
+ 1 1449
= 19230 19269
refl 1447
law 19271
subst 19270 1446 5 6001 19272
subst 19258 19262 19259 19268 19273
subst 19258 19259 5 19261 19274
refl 1448
law 19276
subst 19257 1447 5 19275 19277
subst 19232 8 13 4665 19278
subst 19232 13 1451 19256 19279
gen 19280
gen 19281
mp 1454 19229 19282
intro 19283
+ 11631 1419
* 19285 17
+ 3009 16926
* 19287 5
+ 19286 19288
* 529 3814
* 688 3813
+ 19290 19291
+ 19289 19292
= 19293 1
* 1 1329
* 1 3965
* 1 3857
* 5 1329
* 5 3965
* 5 3857
+ 19299 19300
+ 17384 19301
+ 19298 19302
+ 19297 19303
+ 19296 19304
+ 17267 19305
+ 19295 19306
* 19287 17
* 19285 5
+ 19308 19309
* 688 3814
* 529 3813
+ 19311 19312
+ 19310 19313
= 1 19314
= 19314 1
+ 17384 19299
+ 19297 19317
+ 19295 19318
+ 19298 19300
+ 19296 19320
+ 17267 19321
+ 19319 19322
* 17 2983
+ 17586 19324
+ 18432 19325
+ 19300 19326
* 5 2983
* 17 11244
+ 18920 19329
+ 19328 19330
+ 17537 19331
+ 19327 19332
= 19333 1
+ 19318 19322
+ 19295 19335
+ 19326 19332
+ 19300 19337
+ 19300 1
= 19338 19339
= 19337 1
+ 19296 19303
+ 17267 19342
+ 19297 19343
+ 19324 19329
+ 17586 19345
+ 18920 19346
+ 19328 19347
+ 17537 19348
+ 18432 19349
= 19350 1
+ 19297 19342
+ 17267 19352
+ 18432 19348
+ 17537 19354
= 19355 17539
+ 19328 1
+ 18432 19357
+ 18432 1
+ 19328 19359
= 19358 19360
* 17 11405
+ 19362 8
+ 19362 1
+ 5 19364
= 19363 19365
all 19366
spec 34 19297 1908
spec 19367 19296 19368
spec 19361 19303 19369
refl 19353
law 19371
subst 19356 19352 19305 19370 19372
+ 18432 17539
+ 17537 19359
= 19374 19375
spec 19367 17267 19368
spec 19376 19342 19377
subst 19351 19353 19306 19373 19378
+ 19317 19322
+ 19297 19380
+ 19325 19332
+ 18432 19382
= 19383 19359
= 19382 1
+ 19298 19301
+ 19296 19386
+ 17267 19387
+ 17384 19388
+ 18920 19345
+ 19328 19390
+ 17537 19391
+ 17586 19392
= 19393 1
+ 17384 19387
+ 17267 19395
+ 17586 19391
+ 17537 19397
= 19398 17539
= 19397 1
+ 17384 19386
+ 19296 19401
+ 17586 19390
+ 19328 19403
= 19404 19357
+ 18920 1
+ 17586 19406
+ 18920 17588
= 19407 19408
* 127 18162
+ 19410 8
+ 19410 1
+ 5 19412
= 19411 19413
all 19414
spec 34 17384 1908
spec 19415 19298 19416
spec 19409 19301 19417
refl 19402
law 19419
subst 19405 19401 19303 19418 19420
+ 17586 19357
+ 19328 17588
= 19422 19423
spec 19415 19296 19416
spec 19424 19386 19425
subst 19400 19402 19342 19421 19426
refl 19396
law 19428
subst 19399 19395 19342 19427 19429
+ 17586 17539
+ 17537 17588
= 19431 19432
spec 19415 17267 19416
spec 19433 19387 19434
subst 19394 19396 19343 19430 19435
+ 19299 19322
+ 17384 19437
+ 19324 19332
+ 17586 19439
= 19440 17588
= 19439 1
+ 19299 19321
+ 17267 19443
+ 19324 19331
+ 17537 19445
= 19446 17539
= 19445 1
+ 19299 19320
+ 19296 19449
+ 19324 19330
+ 19328 19451
= 19452 19357
+ 19324 19406
+ 19324 1
+ 18920 19455
= 19454 19456
* 127 2989
+ 19458 8
+ 19458 1
+ 5 19460
= 19459 19461
all 19462
spec 34 19299 1908
spec 19463 19298 19464
spec 19457 19300 19465
refl 19450
law 19467
subst 19453 19449 19386 19466 19468
+ 19324 19357
+ 19328 19455
= 19470 19471
spec 19463 19296 19464
spec 19472 19320 19473
subst 19448 19450 19387 19469 19474
refl 19444
law 19476
subst 19447 19443 19387 19475 19477
+ 19324 17539
+ 17537 19455
= 19479 19480
spec 19463 17267 19464
spec 19481 19321 19482
subst 19442 19444 19388 19478 19483
refl 19438
law 19485
subst 19441 19437 19388 19484 19486
+ 19325 1
+ 17586 19455
= 19488 19489
+ 19410 5
+ 19491 1
= 19492 19411
all 19493
spec 23 17384 1908
spec 19494 19299 19495
spec 19490 19322 19496
subst 19385 19438 19389 19487 19497
subst 19385 19389 19343 19436 19498
refl 19381
law 19500
subst 19384 19380 19343 19499 19501
+ 19326 1
+ 18432 19488
= 19503 19504
+ 19362 5
+ 19506 1
= 19507 19363
all 19508
spec 23 19297 1908
spec 19509 19317 19510
spec 19505 19322 19511
subst 19341 19381 19344 19502 19512
subst 19341 19344 19306 19379 19513
refl 19336
law 19515
subst 19340 19335 19306 19514 19516
+ 19327 1
+ 19300 19503
= 19518 19519
+ 19329 5
+ 19521 1
+ 19329 8
= 19522 19523
all 19524
spec 23 19295 1908
spec 19525 19318 19526
spec 19520 19322 19527
subst 19334 19336 19307 19517 19528
+ 19319 1437
+ 19327 19313
= 19531 19518
= 19313 1
+ 17267 19300
+ 19296 19298
+ 19534 19535
+ 17537 19329
+ 19328 18920
+ 19537 19538
= 19539 1
+ 19300 19535
+ 17267 19541
+ 19329 19538
+ 17537 19543
= 19544 17539
= 19543 1
+ 19300 19298
+ 19296 19547
+ 19329 18920
+ 19328 19549
= 19550 19357
+ 19329 1
+ 1 19329
= 19552 19553
spec 15 19300 1908
spec 19554 19298 19555
refl 19548
law 19557
subst 19551 19547 19320 19556 19558
+ 19329 19357
+ 19328 19552
= 19560 19561
* 127 11405
+ 19563 8
+ 19563 1
+ 5 19565
= 19564 19566
all 19567
spec 34 19300 1908
spec 19568 19296 19569
spec 19562 19298 19570
subst 19546 19548 19321 19559 19571
refl 19542
law 19573
subst 19545 19541 19321 19572 19574
+ 19537 1
+ 17537 19552
= 19576 19577
* 17 18162
+ 19579 5
+ 19580 1
+ 19579 8
= 19581 19582
all 19583
spec 23 17267 1908
spec 19584 19300 19585
spec 19578 19535 19586
subst 19540 19542 19322 19575 19587
+ 19534 1436
+ 19537 19312
= 19590 19576
= 19312 1
* 142 3826
* 529 3830
= 19594 1
* 142 263
* 142 3817
+ 19596 19597
* 529 3829
* 529 1334
+ 19599 19600
= 19601 1
+ 19296 19597
+ 19328 19600
= 19604 19357
= 19600 1
* 5 161
= 18933 70
refl 19607
law 19609
subst 19608 161 1329 17590 19610
* 3829 17
spec 18437 17 18438
* 556 17
* 1422 127
= 19615 263
refl 19614
law 19617
subst 19616 556 3829 18441 19618
= 1 19615
= 4914 17256
spec 18197 5 18198
spec 19621 17 19622
subst 19620 19614 19597 19623 19618
subst 19606 19614 19612 19619 19624
subst 19606 19612 19607 19613 19625
subst 19606 19607 19298 19611 19626
refl 19603
law 19628
subst 19605 19597 19298 19627 19629
+ 1 19600
= 19601 19631
= 19599 1
* 1 1189
* 5 3009
= 19635 59
refl 19634
law 19637
subst 19636 1189 3965 11645 19638
* 3895 127
* 5657 1
* 5 533
= 19641 19642
spec 85 142 4116
spec 19643 127 19644
* 558 127
* 530 142
= 19647 3895
spec 11643 1 11644
refl 19646
law 19650
subst 19648 558 3895 19649 19651
= 1 19647
spec 18197 1 18198
spec 18102 127 19654
subst 19653 19646 19596 19655 19651
subst 19633 19646 19640 19652 19656
subst 19633 19640 19634 19645 19657
subst 19633 19634 19296 19639 19658
refl 19598
law 19660
subst 19632 19596 19296 19659 19661
subst 19602 19603 19535 19630 19662
* 529 3844
+ 19599 533
= 19664 19665
spec 2995 263 2996
spec 19666 3817 19667
subst 19595 19598 19535 19663 19668
= 19312 533
refl 1436
law 19671
subst 19670 1428 3826 3911 19672
subst 19592 19593 19535 19669 19673
refl 19589
law 19675
subst 19591 1436 19535 19674 19676
+ 1 19312
= 19313 19678
= 19311 1
* 529 3825
* 688 3828
= 19682 1
* 529 3818
+ 17280 19684
* 688 1329
+ 17281 19686
= 19687 1
+ 17267 19684
+ 17537 19686
= 19690 17539
= 19686 1
* 5 1419
* 17 11631
= 19694 70
refl 19693
law 19696
subst 19695 1419 3857 11637 19697
* 5657 127
spec 17447 127 17448
* 530 127
* 4923 142
= 19702 3895
refl 19701
law 19704
subst 19703 530 5657 5695 19705
= 1 19702
spec 17458 127 17459
subst 19707 19701 19684 19708 19705
subst 19692 19701 19699 19706 19709
subst 19692 19699 19693 19700 19710
subst 19692 19693 19300 19698 19711
refl 19689
law 19713
subst 19691 19684 19300 19712 19714
+ 1 19686
= 19687 19716
refl 19685
law 19718
subst 19717 17280 17267 17316 19719
subst 19688 19689 19534 19715 19720
* 688 3837
+ 17281 691
= 19722 19723
spec 2901 265 2902
spec 19724 3818 19725
subst 19683 19685 19534 19721 19726
= 19311 691
refl 1435
law 19729
subst 19728 1426 3825 3934 19730
subst 19680 19681 19534 19727 19731
refl 1437
law 19733
subst 19679 1435 19534 19732 19734
subst 19533 19589 19536 19677 19735
subst 19533 19536 19322 19588 19736
refl 19530
law 19738
subst 19532 1437 19322 19737 19739
+ 1 19313
= 19314 19741
= 19310 1
+ 19295 19297
+ 19317 19744
+ 19300 18432
+ 19325 19746
= 19747 1
+ 19297 19299
+ 19295 19749
+ 17384 19750
+ 18432 19324
+ 19300 19752
+ 17586 19753
= 19754 1
+ 17384 19749
+ 19295 19756
+ 17586 19752
+ 19300 19758
= 19759 19339
+ 17586 19359
+ 18432 17588
= 19761 19762
spec 19415 19297 19416
spec 19763 19299 19764
refl 19757
law 19766
subst 19760 19756 19318 19765 19767
+ 17586 19339
+ 19300 17588
= 19769 19770
spec 19415 19295 19416
spec 19771 19749 19772
subst 19755 19757 19319 19768 19773
+ 19299 19744
+ 17384 19775
+ 19324 19746
+ 17586 19777
= 19778 17588
= 19777 1
+ 19299 19297
+ 19295 19781
+ 19324 18432
+ 19300 19783
= 19784 19339
+ 1 19324
= 19455 19786
spec 15 19299 1908
spec 19787 19297 19788
refl 19782
law 19790
subst 19785 19781 19749 19789 19791
+ 19324 19339
+ 19300 19455
= 19793 19794
spec 19463 19295 19464
spec 19795 19297 19796
subst 19780 19782 19750 19792 19797
refl 19776
law 19799
subst 19779 19775 19750 19798 19800
spec 19490 19744 19496
subst 19748 19776 19751 19801 19802
subst 19748 19751 19319 19774 19803
+ 19317 1433
+ 19325 19309
= 19806 19488
= 19309 1
+ 1329 3857
* 19809 1
+ 3857 11244
* 19811 5
= 19812 1
+ 6532 6537
* 11244 5
+ 6536 19815
= 19816 1
+ 19295 6537
+ 19300 19815
= 19819 19339
= 19815 1
* 127 3042
* 142 5590
= 19823 1
* 263 529
spec 18090 529 18091
* 456 529
= 18158 2935
refl 19827
law 19829
subst 19828 456 263 3898 19830
= 1 18158
spec 17351 529 18105
subst 19832 19827 19822 19833 19830
subst 19824 19827 19825 19831 19834
subst 19824 19825 19297 19826 19835
* 142 689
= 19837 558
refl 18183
law 19839
subst 19838 533 3042 5609 19840
spec 18285 1 18286
subst 19821 18183 19822 19841 19842
subst 19821 19822 19297 19836 19843
refl 19818
law 19845
subst 19820 6537 19297 19844 19846
+ 1 19815
= 19816 19848
= 6536 1
* 17 3895
* 127 5657
= 19852 1
* 265 142
spec 17340 142 17341
* 70 142
* 163 529
= 19857 3042
refl 19856
law 19859
subst 19858 70 265 3923 19860
= 1 19857
spec 4131 142 17354
subst 19862 19856 19851 19863 19860
subst 19853 19856 19854 19861 19864
subst 19853 19854 19295 19855 19865
* 127 530
= 19867 456
refl 18825
law 19869
subst 19868 558 3895 19649 19870
spec 18184 1 18185
subst 19850 18825 19851 19871 19872
subst 19850 19851 19295 19866 19873
refl 19814
law 19875
subst 19849 6532 19295 19874 19876
subst 19817 19818 19744 19847 19877
* 19811 1
+ 6537 11402
= 19879 19880
+ 11244 5
* 19882 1
+ 11402 59
= 19883 19884
all 19885
spec 80 1329 1908
spec 19886 3857 19887
spec 19881 1 19888
subst 19813 19814 19744 19878 19889
= 19309 64
= 19285 1
+ 3857 1329
+ 1 11244
= 11373 19894
spec 15 3857 1908
spec 19895 1329 19896
+ 3857 161
+ 11244 1419
= 19899 11373
refl 19898
law 19901
subst 19900 161 1329 17590 19902
= 19285 17594
refl 1420
law 19905
subst 19904 1419 3857 11637 19906
subst 19892 19898 19893 19903 19907
subst 19892 19893 19809 19897 19908
refl 1433
law 19910
subst 19891 1420 19809 19909 19911
subst 19808 19810 19744 19890 19912
refl 19805
law 19914
subst 19807 1433 19744 19913 19915
+ 1 19309
= 19310 19917
= 19308 1
+ 1324 3965
* 19920 5
+ 17536 2983
* 19922 17
= 19923 1
* 1324 5
+ 19925 6613
* 17536 17
* 2983 17
+ 19927 19928
= 19929 1
+ 17384 6613
+ 17586 19928
= 19932 17588
= 19928 1
* 127 3829
* 142 1324
= 19936 1
* 3818 142
spec 18826 142 18827
* 163 142
* 161 529
= 19941 3042
refl 19940
law 19943
subst 19942 163 3818 3929 19944
= 1 19941
spec 18855 142 18856
subst 19946 19940 19935 19947 19944
subst 19937 19940 19938 19945 19948
subst 19937 19938 19299 19939 19949
* 127 556
* 142 1422
= 19952 558
refl 19951
law 19954
subst 19953 556 3829 18441 19955
* 142 533
= 11481 19957
spec 18103 142 18104
spec 19958 5 19959
subst 19934 19951 19935 19956 19960
subst 19934 19935 19299 19950 19961
refl 19931
law 19963
subst 19933 6613 19299 19962 19964
+ 1 19928
= 19929 19966
= 19927 1
* 17 530
* 127 4923
= 19970 456
refl 19969
law 19972
subst 19971 530 5657 5695 19973
spec 18940 5 18941
subst 19968 19969 17391 19974 19975
subst 19968 17391 17384 17416 19976
refl 19926
law 19978
subst 19967 19925 17384 19977 19979
subst 19930 19931 19317 19965 19980
* 19922 1
+ 18796 11481
= 19982 19983
+ 18162 5
* 19985 1
* 18162 1
+ 19987 59
= 19986 19988
all 19989
spec 80 1324 1908
spec 19990 3965 19991
spec 19984 5 19992
subst 19924 19926 19317 19981 19993
= 19308 265
= 19287 1
+ 3965 1324
+ 1 2983
= 11316 19998
spec 15 3965 1908
spec 19999 1324 20000
+ 3965 1422
+ 2983 16926
= 20003 11316
refl 20002
law 20005
subst 20004 1422 1324 17286 20006
+ 1 16926
= 19287 20008
refl 1423
law 20010
subst 20009 1189 3965 11645 20011
subst 19996 20002 19997 20007 20012
subst 19996 19997 19920 20001 20013
refl 1432
law 20015
subst 19995 1423 19920 20014 20016
subst 19919 19921 19317 19994 20017
refl 1434
law 20019
subst 19918 1432 19317 20018 20020
subst 19743 19805 19745 19916 20021
subst 19743 19745 19319 19804 20022
refl 1438
law 20024
subst 19742 1434 19319 20023 20025
subst 19316 19530 19323 19740 20026
subst 19316 19323 19307 19529 20027
subst 19315 1438 19307 20028 20025
+ 19322 19319
+ 19332 19327
= 20031 1
+ 19295 19305
+ 17267 20033
+ 17537 19339
+ 19300 17539
= 20035 20036
+ 19579 1
+ 5 20038
= 19582 20039
all 20040
spec 34 17267 1908
spec 20041 19295 20042
spec 20037 19305 20043
+ 19321 19319
+ 17267 20045
+ 19331 19327
+ 17537 20047
= 20048 17539
= 20047 1
+ 19295 19304
+ 19296 20051
+ 19328 19339
+ 19300 19357
= 20053 20054
* 17 2989
+ 20056 8
+ 20056 1
+ 5 20058
= 20057 20059
all 20060
spec 34 19296 1908
spec 20061 19295 20062
spec 20055 19304 20063
+ 19320 19319
+ 19296 20065
+ 19330 19327
+ 19328 20067
= 20068 19357
= 20067 1
+ 19297 19302
+ 19295 20071
+ 19298 20072
+ 18432 19346
+ 19300 20074
+ 18920 20075
= 20076 1
+ 19298 20071
+ 19295 20078
+ 18920 20074
+ 19300 20080
= 20081 19339
+ 18920 19359
+ 18432 19406
= 20083 20084
* 127 11244
+ 20086 8
+ 20086 1
+ 5 20088
= 20087 20089
all 20090
spec 34 19298 1908
spec 20091 19297 20092
spec 20085 19302 20093
refl 20079
law 20095
subst 20082 20078 19304 20094 20096
+ 18920 19339
+ 19300 19406
= 20098 20099
spec 20091 19295 20092
spec 20100 20071 20101
subst 20077 20079 20051 20097 20102
+ 19300 19319
+ 19298 20104
+ 19329 19327
+ 18920 20106
= 20107 19406
= 20106 1
+ 19300 19318
+ 19295 20110
+ 19329 19326
+ 19300 20112
= 20113 19339
= 20112 1
+ 19300 19317
+ 19297 20116
+ 19329 19325
+ 18432 20118
= 20119 19359
= 20118 1
+ 19300 19299
+ 17384 20122
+ 19329 19324
+ 17586 20124
= 20125 17588
spec 19554 19299 19555
refl 20123
law 20128
subst 20126 20122 19301 20127 20129
+ 19329 17588
+ 17586 19552
= 20131 20132
spec 19568 17384 19569
spec 20133 19299 20134
subst 20121 20123 19302 20130 20135
refl 20117
law 20137
subst 20120 20116 19302 20136 20138
+ 19329 19359
+ 18432 19552
= 20140 20141
spec 19568 19297 19569
spec 20142 19317 20143
subst 20115 20117 20071 20139 20144
refl 20111
law 20146
subst 20114 20110 20071 20145 20147
+ 19329 19339
+ 19300 19552
= 20149 20150
spec 19568 19295 19569
spec 20151 19318 20152
subst 20109 20111 20072 20148 20153
refl 20105
law 20155
subst 20108 20104 20072 20154 20156
+ 19330 1
+ 18920 19552
= 20158 20159
+ 20086 5
+ 20161 1
= 20162 20087
all 20163
spec 23 19298 1908
spec 20164 19300 20165
spec 20160 19319 20166
subst 20070 20105 20073 20157 20167
subst 20070 20073 20051 20103 20168
refl 20066
law 20170
subst 20069 20065 20051 20169 20171
+ 19331 1
+ 19328 20158
= 20173 20174
+ 20056 5
+ 20176 1
= 20177 20057
all 20178
spec 23 19296 1908
spec 20179 19320 20180
spec 20175 19319 20181
subst 20050 20066 20052 20172 20182
subst 20050 20052 20033 20064 20183
refl 20046
law 20185
subst 20049 20045 20033 20184 20186
+ 19332 1
+ 17537 20173
= 20188 20189
spec 19584 19321 19585
spec 20190 19319 20191
subst 20032 20046 20034 20187 20192
subst 20032 20034 19307 20044 20193
+ 19322 1430
+ 19332 19292
= 20196 20188
= 19292 1
+ 19295 19299
+ 19297 17384
+ 20199 20200
+ 19300 19324
+ 18432 17586
+ 20202 20203
= 20204 1
+ 19299 20200
+ 19295 20206
+ 19324 20203
+ 19300 20208
= 20209 19339
= 20208 1
+ 19299 17384
+ 19297 20212
+ 19324 17586
+ 18432 20214
= 20215 19359
spec 19787 17384 19788
refl 20213
law 20218
subst 20216 20212 19317 20217 20219
+ 19324 19359
+ 18432 19455
= 20221 20222
spec 19463 19297 19464
spec 20223 17384 20224
subst 20211 20213 19318 20220 20225
refl 20207
law 20227
subst 20210 20206 19318 20226 20228
+ 20202 1
= 20230 19794
spec 19525 19299 19526
spec 20231 20200 20232
subst 20205 20207 19319 20229 20233
+ 20199 1429
+ 20202 19291
= 20236 20230
= 19291 1
* 529 3826
* 688 3830
= 20240 1
* 529 263
+ 20242 17435
* 688 3829
+ 20244 17436
= 20245 1
+ 19297 17435
+ 18432 17436
= 20248 19359
refl 20247
law 20250
subst 20249 17435 17384 17464 20251
+ 1 17436
= 20245 20253
= 20244 1
* 1 1419
= 18447 59
refl 20256
law 20258
subst 20257 1419 3857 11637 20259
* 3042 127
spec 17293 127 17294
* 533 127
* 689 142
= 20264 3895
refl 20263
law 20266
subst 20265 533 3042 5609 20267
= 1 20264
spec 17305 127 17311
subst 20269 20263 20242 20270 20267
subst 20255 20263 20261 20268 20271
subst 20255 20261 20256 20262 20272
subst 20255 20256 19297 20260 20273
refl 20243
law 20275
subst 20254 20242 19297 20274 20276
subst 20246 20247 20200 20252 20277
* 688 3844
+ 20244 691
= 20279 20280
spec 2901 263 2902
spec 20281 3817 20282
subst 20241 20243 20200 20278 20283
= 19291 691
refl 1429
law 20286
subst 20285 1428 3826 3911 20287
subst 20238 20239 20200 20284 20288
refl 20235
law 20290
subst 20237 1429 20200 20289 20291
+ 1 19291
= 19292 20293
= 19290 1
* 142 3825
* 529 3828
= 20297 1
* 142 265
* 142 3818
+ 20299 20300
* 529 1329
+ 19684 20302
= 20303 1
+ 19295 20300
+ 19300 20302
= 20306 19339
= 20302 1
* 5 1189
* 17 3009
= 20310 70
refl 20309
law 20312
subst 20311 1189 3965 11645 20313
* 3829 127
spec 18437 127 18438
* 556 127
* 1422 142
= 20318 3895
refl 20317
law 20320
subst 20319 556 3829 18441 20321
= 1 20318
spec 19621 127 19622
subst 20323 20317 20300 20324 20321
subst 20308 20317 20315 20322 20325
subst 20308 20315 20309 20316 20326
subst 20308 20309 19299 20314 20327
refl 20305
law 20329
subst 20307 20300 19299 20328 20330
+ 1 20302
= 20303 20332
= 19684 1
= 19693 59
refl 18898
law 20336
subst 20335 161 1329 17590 20337
* 3895 17
spec 19643 17 19644
* 558 17
= 19701 263
refl 20341
law 20343
subst 20342 558 3895 19649 20344
= 1 19701
spec 18102 17 19654
subst 20346 20341 20299 20347 20344
subst 20334 20341 20339 20345 20348
subst 20334 20339 18898 20340 20349
subst 20334 18898 19295 20338 20350
refl 20301
law 20352
subst 20333 20299 19295 20351 20353
subst 20304 20305 20199 20331 20354
* 529 3837
+ 19684 533
= 20356 20357
spec 2995 265 2996
spec 20358 3818 20359
subst 20298 20301 20199 20355 20360
= 19290 533
refl 1427
law 20363
subst 20362 1426 3825 3934 20364
subst 20295 20296 20199 20361 20365
refl 1430
law 20367
subst 20294 1427 20199 20366 20368
subst 20198 20235 20201 20292 20369
subst 20198 20201 19319 20234 20370
refl 20195
law 20372
subst 20197 1430 19319 20371 20373
+ 1 19292
= 19293 20375
= 19289 1
+ 17267 19296
+ 19320 20378
+ 17537 19328
+ 19330 20380
= 20381 1
+ 19296 19300
+ 17267 20383
+ 19298 20384
+ 19328 19329
+ 17537 20386
+ 18920 20387
= 20388 1
+ 19298 20383
+ 17267 20390
+ 18920 20386
+ 17537 20392
= 20393 17539
+ 18920 19357
+ 19328 19406
= 20395 20396
spec 20091 19296 20092
spec 20397 19300 20398
refl 20391
law 20400
subst 20394 20390 19321 20399 20401
+ 18920 17539
+ 17537 19406
= 20403 20404
spec 20091 17267 20092
spec 20405 20383 20406
subst 20389 20391 19322 20402 20407
+ 19300 20378
+ 19298 20409
+ 19329 20380
+ 18920 20411
= 20412 19406
= 20411 1
+ 19300 19296
+ 17267 20415
+ 19329 19328
+ 17537 20417
= 20418 17539
spec 19554 19296 19555
refl 20416
law 20421
subst 20419 20415 20383 20420 20422
+ 19329 17539
= 20424 19577
spec 19568 17267 19569
spec 20425 19296 20426
subst 20414 20416 20384 20423 20427
refl 20410
law 20429
subst 20413 20409 20384 20428 20430
spec 20160 20378 20166
subst 20382 20410 20385 20431 20432
subst 20382 20385 19322 20408 20433
+ 19320 1424
+ 19330 19288
= 20436 20158
= 19288 1
* 19920 1
* 19922 5
= 20440 1
+ 18435 6614
* 17536 5
* 2983 5
+ 20443 20444
= 20445 1
+ 17267 6614
+ 17537 20444
= 20448 17539
= 20444 1
* 127 3895
* 142 5657
= 20452 1
* 263 142
spec 18090 142 18091
* 456 142
* 556 529
= 20457 3042
refl 20456
law 20459
subst 20458 456 263 3898 20460
= 1 20457
spec 17351 142 18105
subst 20462 20456 20451 20463 20460
subst 20453 20456 20454 20461 20464
subst 20453 20454 19296 20455 20465
* 142 530
= 20467 558
refl 18923
law 20469
subst 20468 558 3895 19649 20470
spec 19958 1 19959
subst 20450 18923 20451 20471 20472
subst 20450 20451 19296 20466 20473
refl 20447
law 20475
subst 20449 6614 19296 20474 20476
+ 1 20444
= 20445 20478
= 20443 1
* 127 689
= 20481 456
refl 18436
law 20483
subst 20482 533 3042 5609 20484
spec 18940 1 18941
subst 20480 18436 17331 20485 20486
subst 20480 17331 17267 17358 20487
refl 20442
law 20489
subst 20479 18435 17267 20488 20490
subst 20446 20447 20378 20477 20491
spec 19984 1 19992
subst 20441 20442 20378 20492 20493
= 19288 64
refl 1424
law 20496
subst 20495 1423 19920 20014 20497
subst 20438 20439 20378 20494 20498
refl 20435
law 20500
subst 20437 1424 20378 20499 20501
+ 1 19288
= 19289 20503
= 19286 1
* 19809 5
* 19811 17
= 20507 1
* 1329 5
+ 20509 6536
* 3857 17
* 11244 17
+ 20511 20512
= 20513 1
+ 19298 6536
+ 18920 20512
= 20516 19406
= 20512 1
* 142 5662
= 20519 1
* 3818 529
spec 18826 529 18827
* 161 688
= 20523 2935
refl 19857
law 20525
subst 20524 163 3818 3929 20526
= 1 20523
spec 18855 529 18856
subst 20528 19857 19852 20529 20526
subst 20520 19857 20521 20527 20530
subst 20520 20521 19300 20522 20531
* 142 4923
= 20533 558
refl 19867
law 20535
subst 20534 530 5657 5695 20536
spec 18285 5 18286
subst 20518 19867 19852 20537 20538
subst 20518 19852 19300 20532 20539
refl 20515
law 20541
subst 20517 6536 19300 20540 20542
+ 1 20512
= 20513 20544
= 20511 1
* 17 3829
* 127 1324
= 20548 1
* 3817 142
spec 17400 142 17401
* 69 142
= 18801 3042
refl 20552
law 20554
subst 20553 69 3817 3906 20555
= 1 18801
spec 17411 142 17412
subst 20557 20552 20547 20558 20555
subst 20549 20552 20550 20556 20559
subst 20549 20550 19298 20551 20560
* 17 556
* 127 1422
= 20563 456
refl 20562
law 20565
subst 20564 556 3829 18441 20566
spec 18184 5 18185
subst 20546 20562 20547 20567 20568
subst 20546 20547 19298 20561 20569
refl 20510
law 20571
subst 20545 20509 19298 20570 20572
subst 20514 20515 19320 20543 20573
spec 19881 5 19888
subst 20508 20510 19320 20574 20575
= 19286 265
refl 1421
law 20578
subst 20577 1420 19809 19909 20579
subst 20505 20506 19320 20576 20580
refl 1425
law 20582
subst 20504 1421 19320 20581 20583
subst 20377 20435 20379 20502 20584
subst 20377 20379 19322 20434 20585
refl 1431
law 20587
subst 20376 1425 19322 20586 20588
subst 19294 20195 20030 20374 20589
subst 19294 20030 19307 20194 20590
subst 19294 19307 1438 20029 20591
gen 20592
gen 20593
gen 20594
gen 20595
gen 20596
gen 20597
mp 1445 19284 20598
intro 20599
imp 736 1388
spec 20601 1 1908
* 250 1
= 20603 726
imp 20604 89
all 20605
imp 20606 89
spec 1401 1 1908
spec 1400 127 20608
= 20603 727
imp 20610 89
all 20611
imp 20612 89
= 20603 260
imp 20614 89
all 20615
imp 20616 89
= 788 5
imp 20618 89
all 20619
imp 20620 89
= 788 8999
imp 20622 89
all 20623
imp 20624 89
= 788 1796
imp 20626 89
all 20627
imp 20628 89
imp 20625 20629
imp 20621 20630
= 18154 5
imp 20632 89
all 20633
imp 20634 89
= 18154 18
imp 20636 89
all 20637
imp 20638 89
= 18154 17
imp 20640 89
all 20641
imp 20642 89
imp 20639 20643
imp 20635 20644
all 20645
spec 514 252 1908
spec 20646 260 20647
spec 20631 249 20648
spec 794 1 1908
spec 793 17 20650
mp 329 20651 1908
mp 20617 20649 20652
= 1 727
refl 261
law 20655
subst 20654 261 250 1908 20656
spec 793 5 20650
mp 806 20658 1908
subst 20621 250 261 20657 20659
mp 20613 20653 20660
mp 20607 20609 20661
mp 325 20602 20662
mp 329 20663 1908
intro 20664
intro 20665
gen 20666
intro 20667
intro 20668
gen 20669
gen 20670
gen 20671
mp 1418 20600 20672
intro 20673
= 20603 249
imp 20675 89
all 20676
imp 20677 89
spec 1400 5 20608
imp 20621 20625
imp 20629 20680
imp 20635 20639
imp 20643 20682
all 20683
spec 1406 252 1908
spec 20684 260 20685
spec 20681 249 20686
spec 793 127 20650
mp 1271 1908 19070
intro 20689
dne 20690
mp 325 20688 20691
mp 20607 20687 20692
mp 1269 1908 1908
intro 20694
intro 20695
mp 1271 1908 20696
intro 20697
dne 20698
mp 329 1908 1908
intro 20700
intro 20701
mp 1268 20699 20702
intro 20703
dne 20704
mp 329 20651 20705
mp 20617 20693 20706
subst 20621 261 250 1908 20707
mp 20678 20679 20708
intro 20709
intro 20710
gen 20711
gen 20712
gen 20713
gen 20714
mp 1413 20674 20715
intro 20716
= 558 588
imp 20718 89
all 20719
imp 20720 89
= 533 5581
imp 20722 89
all 20723
imp 20724 89
= 17365 588
spec 20723 8 1908
* 529 18
= 20728 1
+ 1422 530
= 20730 1
= 542 143
refl 568
law 20733
subst 20732 558 17 1908 20734
+ 1 530
= 20730 20736
refl 17366
law 20738
subst 20737 556 127 1908 20739
subst 20731 568 588 20735 20740
* 529 25
+ 1422 533
= 20742 20743
spec 2995 5 2996
spec 20744 1 20745
subst 20729 17366 588 20741 20746
mp 20726 20727 20747
intro 20748
mp 20725 1908 20749
intro 20750
gen 20751
mp 19046 1908 20752
intro 20753
dne 20754
mp 20721 1908 20755
intro 20756
gen 20757
mp 496 1908 20758
intro 20759
dne 20760
intro 20761
intro 20762
gen 20763
gen 20764
gen 20765
mp 1407 20717 20766
intro 20767
imp 618 1401
all 20769
all 20770
imp 17661 1401
spec 20770 208 1908
spec 20772 1 20773
mp 17657 20774 17665
gen 20775
intro 20776
all 20772
imp 20770 20778
all 20779
imp 17675 1401
all 20781
ind 20770
mp 20782 20783 17707
imp 813 1007
imp 20785 89
imp 20786 89
all 20787
spec 1039 5 1908
mp 924 20789 1908
= 533 142
imp 20791 89
all 20792
imp 20793 89
= 691 5
imp 20795 89
all 20796
imp 20797 89
* 1189 1
= 20799 556
imp 20800 89
all 20801
imp 20802 89
imp 505 20803
all 4983
spec 1299 17 1908
spec 20805 5 20806
spec 20804 1 20807
= 18154 250
imp 20809 89
all 20810
imp 20811 89
imp 20812 505
= 184 529
imp 20814 89
all 20815
imp 20816 89
imp 5850 1401
spec 20818 5 1908
= 7 1189
imp 20820 89
all 20821
imp 20822 89
= 25 17
imp 20824 89
all 20825
imp 20826 89
s 9960
+ 20828 1
= 20829 556
imp 20830 89
all 20831
imp 20832 89
imp 136 20833
imp 455 20834
imp 17814 20835
all 17827
spec 17852 17 17853
spec 20837 5 20838
spec 20836 5 20839
mp 17843 20840 18680
= 0 5
imp 20842 89
= 2 17
imp 20844 89
all 20845
imp 20846 89
spec 17870 5 17871
spec 112 5 1908
mp 20847 20848 20849
= 529 1
= 1137 1
* 17 0
mul0 17
law 20854
= 456 17879
refl 20853
law 20857
subst 20856 0 5 5045 20858
subst 20852 20853 0 20855 20859
= 1 1137
refl 69
law 20862
subst 20861 69 142 1908 20863
subst 20851 69 0 20860 20864
mp 4912 1908 20865
intro 20866
subst 206 0 5 1908 17913
mp 306 20867 20868
intro 20869
mp 20843 20850 20870
mp 279 20841 20871
spec 107 5 1908
mp 20827 20872 20873
subst 20823 1446 5 6001 20874
subst 17693 69 142 1908 20875
mp 20817 20819 20876
spec 20813 1 20877
* 260 249
* 20879 1
* 260 250
= 20880 20881
imp 20882 89
all 20883
imp 20884 89
= 249 0
imp 20886 89
= 260 0
imp 20888 89
* 726 260
* 20890 1
* 726 5
= 20891 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 20635
imp 20889 20897
= 726 0
imp 20899 89
* 1796 17
* 20901 1
* 1796 5
= 20902 20903
imp 20904 89
all 20905
imp 20906 89
imp 20907 484
imp 20900 20908
all 20909
spec 1305 249 1908
spec 20910 250 20911
spec 20898 252 20912
spec 294 17 1908
mp 1301 20914 18777
mp 20887 20913 20915
= 20891 5
imp 20917 89
all 20918
imp 20919 89
* 249 252
= 726 1
* 70 70
= 18808 1
* 1 249
* 1 20925
= 1 20881
= 20881 1
* 1 265
* 17 20929
* 127 18816
= 20931 1
* 17 265
* 1 20933
= 18871 59
= 18870 1
* 265 17
spec 17340 17 17341
* 70 17
= 18876 263
refl 20939
law 20941
subst 20940 70 265 3923 20942
= 1 18876
spec 4131 17 17354
subst 20944 20939 20933 20945 20942
subst 20936 20939 20937 20943 20946
subst 20936 20937 20925 20938 20947
refl 20934
law 20949
subst 20935 20933 20925 20948 20950
spec 17340 265 17341
* 70 265
* 163 3818
* 1 3818
= 20954 20955
refl 20953
law 20957
subst 20956 70 265 3923 20958
= 1 20954
spec 4131 265 17354
subst 20960 20953 20930 20961 20958
subst 20932 20953 266 20959 20962
subst 20932 266 20934 20952 20963
subst 20932 20934 20926 20951 20964
* 17 18759
* 127 18779
= 20967 456
= 18779 1
* 1 70
= 18840 59
refl 20970
law 20972
subst 20971 70 265 3923 20973
* 265 1
spec 17340 1 17341
* 70 1
= 18847 64
refl 20977
law 20979
subst 20978 70 265 3923 20980
= 1 18847
spec 4131 1 17354
subst 20982 20977 18759 20983 20980
subst 20969 20977 20975 20981 20984
subst 20969 20975 20970 20976 20985
subst 20969 20970 20929 20974 20986
refl 20966
law 20988
subst 20968 18759 20929 20987 20989
spec 18170 252 18171
subst 20928 20966 20930 20990 20991
subst 20928 20930 20926 20965 20992
refl 20921
law 20994
subst 20927 20921 20926 20993 20995
= 18867 1
subst 20997 20934 20926 20951 20952
* 265 70
= 18892 17338
refl 20999
law 21001
subst 21000 70 265 3923 21002
* 1 163
= 18808 21004
refl 20923
law 21006
subst 21005 70 265 3923 21007
subst 20924 20999 266 21003 21008
subst 20924 266 20926 20998 21009
subst 20924 20926 20921 20996 21010
= 252 18808
= 1 163
refl 70
law 21014
subst 21013 70 127 1908 21015
subst 3473 127 70 21016 16215
subst 21012 70 127 21017 21007
subst 20922 20923 20921 21011 21018
= 11121 1
= 1 20879
= 20879 1
* 17 1334
* 127 21023
= 21024 1
* 127 1334
* 17 21026
= 21027 70
= 21026 1
* 3817 17
spec 17400 17 17401
* 1137 127
= 21032 263
refl 4120
law 21034
subst 21033 69 3817 3906 21035
= 1 21032
spec 17411 17 17412
subst 21037 4120 4108 21038 21035
subst 21029 4120 21030 21036 21039
subst 21029 21030 4024 21031 21040
refl 4109
law 21042
subst 21028 4108 4024 21041 21043
spec 17400 3817 17401
* 1137 1334
* 1 1334
= 21046 21047
refl 4144
law 21049
subst 21048 69 3817 3906 21050
= 1 21046
spec 17411 3817 17412
subst 21052 4144 4104 21053 21050
subst 21025 4144 4300 21051 21054
subst 21025 4300 4109 21045 21055
subst 21025 4109 4025 21044 21056
* 127 249
* 127 21058
= 21059 456
= 21058 1
* 17 1137
= 21062 70
refl 4163
law 21064
subst 21063 69 3817 3906 21065
* 3817 5
spec 17400 5 17401
* 1137 17
= 21069 265
refl 4171
law 21071
subst 21070 69 3817 3906 21072
= 1 21069
spec 17411 5 17412
subst 21074 4171 4158 21075 21072
subst 21061 4171 21067 21073 21076
subst 21061 21067 4163 21068 21077
subst 21061 4163 4103 21066 21078
refl 4159
law 21080
subst 21060 4158 4103 21079 21081
spec 18170 250 18171
subst 21022 4159 4104 21082 21083
subst 21022 4104 4025 21057 21084
refl 4017
law 21086
subst 21021 4017 4025 21085 21087
* 1334 1334
= 21089 1
subst 21090 4109 4025 21044 21045
* 1334 1137
= 21092 4323
refl 15949
law 21094
subst 21093 69 3817 3906 21095
* 1 1137
= 11121 21097
refl 11106
law 21099
subst 21098 69 3817 3906 21100
subst 21020 15949 4300 21096 21101
subst 21020 4300 4025 21091 21102
subst 21020 4025 4017 21088 21103
= 252 11121
subst 2602 142 69 20864 15604
subst 21105 69 142 21106 21100
subst 18807 11106 4017 21104 21107
subst 2051 726 4017 21108 1908
subst 20920 260 20921 21019 21109
mp 20885 20916 21110
mp 792 20878 21111
mp 484 20808 21112
subst 18713 69 142 1908 21113
subst 20798 70 127 1908 21114
mp 20794 1908 21115
intro 21116
gen 21117
mp 3154 1908 21118
intro 21119
dne 21120
intro 21121
* 726 1
= 21123 260
imp 21124 89
all 21125
imp 21126 89
= 70 726
imp 21128 89
all 21129
imp 21130 89
= 456 1796
imp 21132 89
all 21133
imp 21134 89
= 6342 5
imp 21136 89
all 21137
imp 21138 89
imp 21139 505
imp 21135 21140
= 558 5
imp 21142 89
all 21143
imp 21144 89
imp 484 21145
imp 19047 21146
all 21147
spec 854 5 1908
spec 21148 260 21149
spec 21141 249 21150
= 456 530
imp 21152 89
all 21153
imp 21154 89
imp 1310 21155
spec 19053 127 19054
spec 21156 127 21157
mp 3152 21158 1908
mp 21131 21151 21159
mp 21127 21160 1908
mp 18971 19034 21161
mp 3155 21122 21162
mp 1102 1908 21163
intro 21164
gen 21165
mp 328 1908 21166
intro 21167
dne 21168
intro 21169
mp 20785 1908 20702
intro 21171
dne 21172
mp 329 21170 21173
intro 21174
mp 20785 1908 3179
intro 21176
dne 21177
mp 813 21175 21178
intro 21179
mp 20786 21180 1908
mp 497 1908 21181
intro 21182
gen 21183
mp 20788 20790 21184
intro 21185
dne 21186
mp 484 1908 21187
intro 21188
subst 1011 5 51 1908 5044
subst 806 51 5 21190 5016
mp 484 1908 21191
intro 21192
mp 924 21189 21193
intro 21194
dne 21195
mp 484 1908 21196
intro 21197
= 48 250
imp 21199 89
all 21200
imp 21201 89
* 5 0
= 21203 1
spec 482 0 1908
= 20853 1
spec 302 1 1908
mp 292 21207 1908
subst 807 1 0 21208 2031
mul0 5
law 21210
subst 21206 0 1 21209 21211
mp 21204 21205 21212
intro 21213
intro 21214
spec 832 252 1908
mp 21202 21216 1908
mp 292 21215 21217
intro 21218
= 59 249
imp 21220 89
all 21221
imp 21222 89
= 249 1
= 252 246
subst 21225 0 5 5045 19144
subst 21224 246 0 16996 21226
subst 21223 250 0 21227 1908
mp 21202 21219 21228
mp 484 1908 21229
intro 21230
mp 834 21198 21231
intro 21232
dne 21233
intro 21234
gen 21235
intro 21236
imp 1136 1401
spec 21238 1 1908
mp 434 21239 19194
intro 21240
gen 21241
mp 20770 21237 21242
intro 21243
gen 21244
intro 21245
gen 21246
mp 20780 20784 21247
mp 20771 20777 21248
mp 1402 20768 21249
intro 21250
imp 1338 806
imp 806 1338
imp 21253 89
imp 21252 21254
= 59 3965
imp 21256 89
all 21257
imp 21258 89
imp 21259 329
imp 329 21259
imp 21261 89
imp 21260 21262
imp 21263 89
imp 18709 21264
imp 18713 325
imp 325 18713
imp 21267 89
imp 21266 21268
imp 21269 89
imp 1374 21270
all 21271
spec 1386 5 1908
spec 21272 17 21273
spec 21265 1 21274
mp 1390 21275 1908
mp 21252 1908 1908
intro 21277
intro 21278
mp 21255 21276 21279
intro 21280
dne 21281
subst 484 69 3817 3906 1908
mp 1338 21282 21283
intro 21284
mp 1391 1908 21285
subst 20861 69 3817 3906 20863
spec 16249 17 16250
mp 806 21288 1908
subst 484 3817 69 21287 21289
intro 21290
mp 1392 21286 21291
intro 21292
intro 21293
gen 21294
gen 21295
gen 21296
mp 1399 21251 21297
intro 21298
spec 53 17 1908
= 59 163
imp 21301 89
all 21302
imp 21303 89
imp 329 1360
imp 806 21305
all 21306
imp 21307 89
imp 1356 21308
imp 21309 89
imp 21310 89
imp 97 21311
imp 21312 89
= 55 127
imp 21314 89
all 21315
imp 21316 89
imp 325 1360
imp 329 21318
all 21319
imp 21320 89
imp 21317 21321
imp 21322 89
imp 21323 89
imp 1356 21324
imp 21325 89
= 59 1189
imp 21327 89
all 21328
imp 21329 89
= 59 4906
imp 21331 89
all 21332
imp 21333 89
imp 21330 21334
imp 18713 21335
imp 21326 21336
= 55 142
imp 21338 89
all 21339
imp 21340 89
imp 736 1360
imp 325 21342
all 21343
imp 21344 89
imp 21341 21345
imp 21346 89
imp 21347 89
imp 21317 21348
imp 21349 89
= 59 6021
imp 21351 89
all 21352
imp 21353 89
imp 1333 21354
imp 1338 21355
imp 21350 21356
all 21357
imp 732 325
imp 736 21359
all 21360
imp 21361 89
imp 1310 21362
imp 21363 89
imp 21364 89
imp 1314 21365
imp 21366 89
imp 1328 1338
imp 1333 21368
imp 21367 21369
all 21370
all 21371
spec 1345 1 1908
spec 1344 5 21373
spec 21372 51 21374
spec 21358 17 21375
spec 21337 1 21376
spec 1371 1 1908
spec 1370 5 21378
mp 1374 21379 1908
mp 21313 21377 21380
= 265 70
spec 21302 17 1908
subst 21013 70 265 3923 21015
mp 21382 21383 21384
intro 21385
mp 21304 21381 21386
mp 1378 21387 1908
subst 484 6021 17 21300 21388
intro 21389
mp 1379 1908 21390
spec 16238 5 16239
mp 329 21392 1908
intro 21393
mp 1380 21391 21394
intro 21395
intro 21396
gen 21397
gen 21398
gen 21399
mp 1387 21299 21400
intro 21401
spec 97 5 1908
mp 1356 1908 21403
mp 97 1908 5016
spec 1348 1 1908
spec 1347 51 21406
mp 329 19207 1908
mp 806 21408 1908
mp 317 21407 21409
intro 21410
intro 21411
gen 21412
mp 1363 21405 21413
intro 21414
mp 1366 21404 21415
intro 21416
intro 21417
gen 21418
gen 21419
mp 1372 21402 21420
intro 21421
subst 505 5 1 1908 19156
intro 21423
gen 21424
gen 21425
mp 1349 21422 21426
intro 21427
= 59 3857
imp 21429 89
all 21430
imp 21431 89
= 59 18162
imp 21433 89
all 21434
imp 21435 89
= 59 11244
imp 21437 89
all 21438
imp 21439 89
imp 21440 806
imp 21436 21441
all 21442
imp 21443 89
imp 21432 21444
imp 21445 89
imp 21446 89
imp 18701 21447
imp 21448 89
imp 21449 89
all 21450
= 59 18237
imp 21452 89
all 21453
imp 21454 89
imp 21455 1077
all 21456
imp 21457 89
imp 806 21458
imp 21459 89
imp 21460 89
imp 21436 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
spec 1290 3829 1908
spec 21466 3818 21467
= 70 3965
imp 21469 89
all 21470
imp 21471 89
= 456 3857
imp 21473 89
all 21474
imp 21475 89
= 456 17536
imp 21477 89
all 21478
imp 21479 89
mp 21446 1908 1908
intro 21481
intro 21482
mp 21448 1908 21483
intro 21484
dne 21485
mp 21443 1908 1908
intro 21487
intro 21488
mp 21445 21486 21489
intro 21490
dne 21491
spec 21442 17 21492
= 1324 1324
spec 21478 529 1908
refl 1324
law 21496
mp 21494 21495 21497
intro 21498
mp 21480 21493 21499
= 1329 1329
spec 21474 142 1908
refl 1329
law 21503
mp 21501 21502 21504
intro 21505
mp 21476 21500 21506
= 456 2983
imp 21508 89
all 21509
imp 21510 89
= 70 2983
imp 21512 89
all 21513
imp 21514 89
imp 505 21145
imp 1102 21516
= 533 17
imp 21518 89
all 21519
imp 21520 89
imp 484 19211
imp 21521 21522
all 21523
spec 854 17 1908
spec 21524 5 21525
spec 21517 3965 21526
= 456 11244
imp 21528 89
all 21529
imp 21530 89
= 456 18162
imp 21532 89
all 21533
imp 21534 89
= 59 11405
imp 21536 89
all 21537
imp 21538 89
imp 21539 329
imp 21455 21540
= 70 11244
imp 21542 89
all 21543
imp 21544 89
all 21541
imp 21546 89
imp 21545 21547
= 70 18162
imp 21549 89
all 21550
imp 21551 89
imp 21548 89
imp 21553 89
imp 21552 21554
mp 21553 1908 1908
intro 21556
intro 21557
mp 21555 1908 21558
intro 21559
dne 21560
mp 21546 1908 1908
intro 21562
intro 21563
mp 21548 21561 21564
intro 21565
dne 21566
spec 21541 17 21567
mp 21535 21568 1908
mp 21531 21569 1908
mp 497 21527 21570
= 59 2989
imp 21572 89
all 21573
imp 21574 89
spec 4983 142 4987
imp 2039 732
imp 2075 21577
= 533 688
imp 21579 89
all 21580
imp 21581 89
all 21578
imp 21583 89
imp 21582 21584
= 533 2035
imp 21586 89
all 21587
imp 21588 89
imp 21585 89
imp 21590 89
imp 21589 21591
mp 21590 1908 1908
intro 21593
intro 21594
mp 21592 1908 21595
intro 21596
dne 21597
mp 21583 1908 1908
intro 21599
intro 21600
mp 21585 21598 21601
intro 21602
dne 21603
spec 21578 1 21604
= 4905 18162
imp 21606 89
all 21607
imp 21608 89
spec 4920 688 4933
mp 4911 21610 1908
subst 17896 456 5 1908 17898
mp 21552 1908 1908
intro 21613
intro 21614
mp 21555 1908 21615
intro 21616
dne 21617
subst 21455 5 456 21612 21618
mp 21609 21611 21619
mp 2039 21605 21620
= 4905 11244
imp 21622 89
all 21623
imp 21624 89
spec 4920 529 4933
mp 4911 21626 1908
mp 21545 1908 1908
intro 21628
intro 21629
mp 21548 21561 21630
intro 21631
dne 21632
subst 21539 5 456 21612 21633
mp 21625 21627 21634
mp 732 21621 21635
mp 736 21576 21636
subst 21575 456 5 1908 21637
mp 21515 21571 21638
mp 21511 1908 21639
intro 21640
gen 21641
mp 504 21507 21642
intro 21643
dne 21644
mp 21472 1908 21645
intro 21646
gen 21647
mp 21451 21468 21648
intro 21649
dne 21650
mp 1338 1908 21651
intro 21652
= 1 1334
= 263 0
spec 49 17 1908
subst 21655 0 5 5045 21656
refl 3817
law 21658
subst 21654 3817 0 21657 21659
spec 102 1 1908
subst 484 0 3817 21660 21661
mp 1338 1908 21662
intro 21663
mp 834 21653 21664
intro 21665
dne 21666
intro 21667
intro 21668
intro 21669
gen 21670
gen 21671
gen 21672
gen 21673
gen 21674
mp 1346 21428 21675
intro 21676
spec 495 1 1908
mp 4911 18123 1908
= 163 17
* 163 208
= 21681 235
* 161 208
* 127 208
= 21683 21684
= 161 127
imp 21685 21686
* 1419 208
= 21688 236
= 1419 5
imp 21689 21690
all 21691
spec 244 163 1908
spec 21692 17 21693
spec 21687 1 21694
= 18853 456
= 19941 1
* 1189 5
* 3009 17
= 21699 1
subst 21700 161 1329 17590 1908
= 1 21699
= 21699 265
refl 21698
law 21704
subst 21703 1189 3965 11645 21705
subst 21700 6613 19299 19962 21706
subst 21702 21698 19299 21707 21705
subst 21697 19938 19299 19939 19945
subst 21697 19299 21698 21708 21709
subst 21697 21698 1329 21701 21710
subst 21696 142 208 1908 21711
mp 21682 21695 21712
mp 21680 1908 21713
intro 21714
gen 21715
mp 18122 21679 21716
intro 21717
dne 21718
mp 481 21678 21719
intro 21720
mp 497 1908 21721
intro 21722
gen 21723
mp 1295 1908 21724
intro 21725
dne 21726
intro 21727
intro 21728
gen 21729
gen 21730
gen 21731
mp 1306 21677 21732
intro 21733
= 20799 161
imp 21735 89
all 21736
imp 21737 89
spec 21736 1 1908
= 21698 1
* 142 163
= 21741 558
refl 17410
law 21743
subst 21742 70 5 1908 21744
= 1 21741
= 21741 1
* 127 265
= 20300 1
= 20309 59
refl 21097
law 21751
subst 21750 1137 1334 17521 21752
* 263 17
spec 18090 17 18091
* 456 17
= 20317 263
refl 21756
law 21758
subst 21757 456 263 3898 21759
= 1 20317
spec 17351 17 18105
subst 21761 21756 21748 21762 21759
subst 21749 21756 21754 21760 21763
subst 21749 21754 21097 21755 21764
subst 21749 21097 21047 21753 21765
subst 21742 70 265 3923 21744
subst 21747 21748 21047 21766 21767
subst 21746 17410 21047 21768 21744
= 6613 1
* 17 263
= 19935 1
* 265 127
spec 17340 127 17341
* 70 127
= 19940 3895
refl 21775
law 21777
subst 21776 70 265 3923 21778
= 1 19940
spec 4131 127 17354
subst 21780 21775 21771 21781 21778
subst 21772 21775 21773 21779 21782
subst 21772 21773 21047 21774 21783
= 19951 456
refl 17399
law 21786
subst 21785 456 263 3898 21787
spec 18924 1 18925
subst 21770 17399 21771 21788 21789
subst 21770 21771 21047 21784 21790
= 21698 64
refl 1292
law 21793
subst 21792 1137 1334 17521 21794
subst 21740 4323 21047 21791 21795
subst 21740 21047 17410 21769 21796
subst 21740 17410 163 21745 21797
mp 1293 21739 21798
intro 21799
mp 21738 1908 21800
intro 21801
gen 21802
mp 483 1908 21803
intro 21804
dne 21805
intro 21806
gen 21807
gen 21808
gen 21809
mp 1300 21734 21810
intro 21811
imp 736 1077
all 21813
imp 21814 89
imp 806 21815
imp 21816 89
imp 21817 89
imp 325 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 18002 21823
= 25 142
imp 21825 89
all 21826
imp 21827 89
imp 21828 1285
all 21829
spec 1288 5 1908
spec 21830 5 21831
spec 21824 1 21832
mp 20827 21833 20873
gen 21834
gen 21835
mp 1291 21812 21836
intro 21837
= 25 412
imp 21839 89
all 21840
imp 21841 89
imp 21842 1285
all 21843
all 21844
imp 1288 21845
all 21846
= 25 0
imp 21848 89
all 21849
imp 21850 89
imp 21851 1285
all 21852
all 21853
ind 1288
imp 329 1049
all 21856
imp 21857 89
imp 92 21858
imp 21859 89
imp 21860 89
imp 806 21861
imp 21862 89
spec 1283 1 1908
imp 329 329
imp 806 21865
all 21866
imp 21867 89
imp 19151 21868
imp 21869 89
imp 21870 89
imp 484 21871
imp 21872 89
spec 492 5 1908
mp 21851 21874 1908
subst 1011 5 0 21875 5044
spec 1057 1 1908
subst 21873 0 5 21876 21877
mp 21863 21864 21878
intro 21879
intro 21880
gen 21881
gen 21882
mp 21854 21855 21883
imp 449 807
= 457 17
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
imp 434 21890
imp 21891 89
imp 455 21892
imp 21893 89
imp 21885 21894
imp 21895 89
imp 21896 89
all 21897
spec 1074 5 16525
imp 1272 89
all 21900
imp 21901 89
imp 1125 89
all 21903
= 8 142
imp 21905 89
all 21906
imp 21907 89
= 25 529
imp 21909 89
all 21910
imp 21911 89
imp 21912 1285
= 25 688
imp 21914 89
all 21915
imp 21916 89
imp 21917 1285
all 21918
spec 21919 1 1908
spec 21913 17 21920
= 7 939
imp 21922 89
all 21923
imp 21924 89
spec 797 1 1908
spec 796 127 21926
= 128 939
imp 21928 89
all 21929
imp 21930 89
spec 17804 412 17805
mp 21893 1908 1908
intro 21933
intro 21934
mp 21895 1908 21935
intro 21936
dne 21937
imp 1607 89
= 2 127
imp 21940 89
all 21941
imp 21942 89
spec 17870 17 17871
spec 112 17 1908
mp 21943 21944 21945
subst 206 0 17 1908 17913
mp 449 1908 21947
intro 21948
mp 21939 21946 21949
mp 455 21938 21950
mp 434 1908 1908
intro 21952
intro 21953
mp 21891 21951 21954
intro 21955
dne 21956
mp 434 21932 21957
mp 21931 21958 1908
mp 21925 21927 21959
mp 21908 21921 21960
imp 732 1109
all 21962
imp 21963 89
imp 325 21964
imp 21965 89
imp 21966 89
imp 736 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
spec 21970 1 1908
= 17 127
imp 4912 21974
+ 533 127
= 21976 142
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
imp 1188 21981
imp 21982 89
imp 18006 21983
imp 21984 89
imp 21975 21985
imp 21986 89
imp 732 806
imp 325 21988
all 21989
imp 21990 89
imp 736 21991
imp 21992 89
imp 21993 89
imp 329 21994
imp 21995 89
imp 21996 21969
imp 21987 21997
imp 4921 740
= 184 688
imp 22000 89
all 22001
imp 22002 89
+ 691 17
= 22004 529
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
imp 22003 22009
imp 22010 89
imp 18016 22011
imp 22012 89
imp 21999 22013
imp 22014 89
imp 2039 806
imp 329 22016
all 22017
imp 22018 89
imp 732 22019
imp 22020 89
imp 22021 89
imp 806 22022
imp 22023 89
imp 2039 21988
all 22025
imp 22026 89
imp 736 22027
imp 22028 89
imp 22029 89
imp 732 22030
imp 22031 89
imp 22024 22032
imp 22015 22033
all 22034
imp 17874 1243
= 275 2035
imp 22037 89
all 22038
imp 22039 89
= 184 2035
imp 22041 89
all 22042
imp 22043 89
+ 2898 17
= 22045 127
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22044 22050
imp 22051 89
imp 22040 22052
imp 22053 89
imp 22036 22054
imp 22055 89
imp 2075 806
imp 329 22057
all 22058
imp 22059 89
imp 2039 22060
imp 22061 89
imp 22062 89
imp 806 22063
imp 22064 89
imp 2075 1086
all 22066
imp 22067 89
imp 329 22068
imp 22069 89
imp 22070 89
imp 2039 22071
imp 22072 89
imp 22065 22073
imp 22056 22074
all 22075
all 22076
spec 1277 127 1908
spec 22077 17 22078
spec 22035 5 22079
spec 21998 1 22080
mp 1264 22081 1908
mp 1125 22082 1908
mp 1272 21973 22083
intro 22084
mp 21972 1908 22085
intro 22086
gen 22087
mp 21904 21961 22088
intro 22089
dne 22090
mp 21902 1908 22091
intro 22092
gen 22093
mp 21898 21899 22094
intro 22095
dne 22096
mp 1285 1908 22097
intro 22098
subst 21873 0 5 5045 21877
mp 21863 21864 22100
intro 22101
mp 1285 1908 22102
intro 22103
mp 834 22099 22104
intro 22105
dne 22106
intro 22107
gen 22108
gen 22109
intro 22110
gen 22111
mp 21847 21884 22112
mp 1289 21838 22113
intro 22114
imp 736 21988
all 22116
imp 22117 89
imp 736 22118
imp 22119 89
imp 22120 89
imp 325 22121
imp 22122 89
imp 22123 21969
imp 732 1077
all 22125
imp 22126 89
imp 806 22127
imp 22128 89
imp 22129 89
imp 736 22130
imp 22131 89
imp 329 21988
all 22133
imp 22134 89
imp 736 22135
imp 22136 89
imp 22137 89
imp 806 22138
imp 22139 89
imp 22132 22140
all 22141
spec 1097 17 1908
spec 22142 127 22143
spec 22124 1 22144
+ 142 533
= 642 22146
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
+ 529 691
= 5562 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 21996 22123
imp 22161 22162
+ 529 2897
= 22164 17165
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 736 22016
all 22172
imp 22173 89
imp 732 22174
imp 22175 89
imp 22176 89
imp 325 22177
imp 22178 89
imp 22179 22024
imp 22171 22180
all 22181
+ 142 15732
= 22183 17055
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 325 22057
all 22191
imp 22192 89
imp 2039 22193
imp 22194 89
imp 22195 89
imp 329 22196
imp 22197 89
imp 22198 22065
imp 22190 22199
all 22200
all 22201
spec 1130 127 1908
spec 22202 5 22203
spec 22182 17 22204
spec 22163 1 22205
imp 4912 450
+ 533 5
= 22208 142
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 1198 22213
imp 22214 89
imp 18006 22215
imp 22216 89
imp 22207 22217
imp 22218 89
+ 17 689
= 22220 22154
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
all 22225
imp 22226 89
imp 22219 22227
spec 5348 127 5349
spec 22228 5 22229
mp 1264 22230 1908
mp 22153 22206 22231
mp 1125 22232 1908
mp 1117 22145 22233
intro 22234
intro 22235
gen 22236
gen 22237
gen 22238
gen 22239
mp 1278 22115 22240
intro 22241
imp 449 206
+ 163 1
= 22244 142
imp 22245 89
imp 1136 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 455 22251
imp 22252 89
imp 22243 22253
imp 22254 89
imp 22255 89
all 22256
= 435 529
imp 22258 89
imp 434 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 279 22264
imp 22265 89
imp 1155 22266
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
spec 1163 17 1908
spec 22271 5 22272
+ 529 558
= 557 22274
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
spec 22279 1 1908
+ 5 70
+ 127 20853
= 22283 22284
spec 1232 0 1908
= 516 1
+ 163 17
= 22288 1
+ 142 17879
= 1 22290
= 22290 1
+ 127 0
add0 127
law 22294
= 22290 143
refl 22284
law 22297
subst 22296 20853 0 20855 22298
subst 22292 22293 127 22295 22299
subst 22291 22284 127 22300 22298
imp 449 1732
+ 456 17
= 22303 142
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 635 22308
imp 22309 89
imp 455 22310
imp 22311 89
imp 22302 22312
imp 22313 89
imp 1242 306
= 162 529
imp 22316 89
imp 1198 22317
imp 22318 89
imp 22319 89
all 22320
imp 22321 89
imp 1248 22322
imp 22323 89
imp 22315 22324
imp 22325 89
imp 1242 3473
+ 558 5
= 22328 529
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
imp 1136 22333
imp 22334 89
imp 1248 22335
imp 22336 89
imp 22327 22337
imp 22338 89
imp 22339 22245
imp 22326 22340
imp 4912 306
+ 1422 1
= 22343 688
imp 22344 89
imp 5850 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
imp 18006 22350
imp 22351 89
imp 22342 22352
imp 22353 89
imp 4912 2602
= 22208 688
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
imp 1198 22360
imp 22361 89
imp 18006 22362
imp 22363 89
imp 22355 22364
imp 22365 89
imp 22366 1200
imp 22354 22367
all 22368
= 1138 2035
imp 22370 89
imp 1136 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 455 22376
imp 22377 89
imp 1132 22378
imp 22379 89
imp 449 2637
= 457 2035
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 434 22386
imp 22387 89
imp 455 22388
imp 22389 89
imp 22381 22390
imp 22391 89
= 435 688
imp 22392 22393
imp 22380 22394
all 22395
all 22396
spec 1228 127 1908
spec 22397 17 22398
spec 22369 1 22399
spec 22341 5 22400
mp 22255 22401 1908
mp 22314 22402 1908
subst 22289 127 22284 22301 22403
+ 265 5
= 1 22288
= 22288 42
refl 1060
law 22408
subst 22407 70 265 3923 22409
subst 22406 1060 22405 22410 22409
+ 5 265
spec 4663 265 4664
= 516 25
refl 22283
law 22415
subst 22414 70 265 3923 22416
subst 22287 22412 22405 22413 22417
subst 22287 22405 1060 22411 22418
subst 22287 1060 22284 22404 22419
mp 22285 22286 22420
intro 22421
mp 1234 22282 22422
intro 22423
mp 22281 1908 22424
intro 22425
gen 22426
mp 22257 22273 22427
intro 22428
dne 22429
intro 22430
gen 22431
gen 22432
gen 22433
mp 1241 22242 22434
intro 22435
imp 1242 449
= 17968 529
imp 22438 89
imp 1198 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 1248 22444
imp 22445 89
imp 22437 22446
imp 22447 89
imp 22339 1142
imp 22448 22449
imp 1248 22450
imp 22366 1203
imp 22354 22452
imp 18006 22453
all 22454
imp 22393 89
imp 434 22456
imp 22457 89
imp 22392 22458
imp 22380 22459
imp 455 22460
all 22461
all 22462
spec 1222 127 1908
spec 22463 17 22464
spec 22455 5 22465
spec 22451 1 22466
mp 455 22467 21950
mp 1149 22468 1908
mp 468 22469 1908
mp 436 1908 1908
intro 22471
intro 22472
mp 438 22470 22473
intro 22474
dne 22475
mp 436 1908 22476
intro 22477
+ 1137 5
= 22479 1
mp 451 1908 1908
intro 22481
intro 22482
mp 467 1908 22483
intro 22484
dne 22485
mp 449 22486 1908
= 22479 13
= 1137 265
subst 22489 17 0 1908 20863
subst 20852 1449 0 19247 22490
refl 435
law 22492
subst 22488 69 0 22491 22493
subst 22480 2 1 19239 22494
subst 22480 1 127 22487 22495
mp 436 1908 22496
intro 22497
mp 1301 22478 22498
intro 22499
dne 22500
intro 22501
intro 22502
gen 22503
gen 22504
gen 22505
gen 22506
mp 1229 22436 22507
intro 22508
mp 1146 1908 1908
intro 22510
intro 22511
mp 1148 1908 22512
intro 22513
dne 22514
mp 455 22515 1908
= 22479 142
imp 22517 89
imp 1252 22518
imp 22519 89
= 1253 529
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
imp 1252 22525
imp 22526 89
imp 1188 22522
imp 22528 89
= 17977 688
imp 22530 89
imp 5850 22531
imp 22532 89
imp 1243 89
imp 2761 22534
+ 1189 5
= 22536 529
imp 22537 89
imp 20817 22538
imp 22539 89
= 980 688
imp 22541 89
all 22542
imp 22543 89
+ 3009 17
= 22545 688
imp 22546 89
imp 22544 22547
imp 22548 89
+ 530 1
= 22550 688
imp 22551 89
imp 5850 22552
imp 22553 89
= 142 5
imp 22555 1206
imp 22556 89
imp 22554 22557
imp 22549 22558
= 940 2035
imp 22560 89
all 22561
imp 22562 89
+ 3011 127
= 22564 2035
imp 22565 89
imp 22563 22566
imp 22567 89
+ 689 1
= 22569 2035
imp 22570 89
imp 17788 22571
imp 22572 89
= 529 5
imp 22574 2762
imp 22575 89
imp 22573 22576
imp 22568 22577
all 22578
= 980 2071
imp 22580 89
all 22581
imp 22582 89
+ 18805 17
= 22584 2071
imp 22585 89
imp 22583 22586
imp 22587 89
+ 2897 1
= 22589 2071
imp 22590 89
imp 17792 22591
imp 22592 89
= 688 5
imp 22594 1206
imp 22595 89
imp 22593 22596
imp 22588 22597
all 22598
all 22599
= 980 2367
imp 22601 89
all 22602
imp 22603 89
* 2071 127
+ 22605 17
= 22606 2367
imp 22607 89
imp 22604 22608
imp 22609 89
= 7 2367
imp 22611 89
all 22612
imp 22613 89
+ 15732 1
= 22615 2367
imp 22616 89
imp 22614 22617
imp 22618 89
imp 22619 1208
imp 22610 22620
all 22621
all 22622
all 22623
= 1190 2807
imp 22625 89
imp 1188 22626
imp 22627 89
= 1199 2807
imp 22629 89
imp 1198 22630
imp 22631 89
imp 22632 1208
imp 22628 22633
all 22634
all 22635
all 22636
all 22637
spec 1215 529 1908
spec 22638 142 22639
spec 22624 127 22640
spec 22600 5 22641
spec 22579 1 22642
spec 22559 17 22643
mp 22540 22644 1908
mp 22529 22645 1908
mp 1243 1908 1908
intro 22647
intro 22648
mp 22535 22646 22649
intro 22650
dne 22651
subst 22533 5 17 22652 1908
intro 22653
mp 1188 1908 1908
mp 22521 22655 1908
intro 22656
mp 22529 22654 22657
mp 1194 1908 22658
intro 22659
gen 22660
mp 22523 1908 22661
intro 22662
dne 22663
intro 22664
mp 22524 1908 1908
intro 22666
intro 22667
mp 22526 1908 22668
intro 22669
dne 22670
mp 22524 22665 22671
intro 22672
mp 1252 1908 1908
intro 22674
intro 22675
mp 22526 1908 22676
intro 22677
dne 22678
mp 1252 22673 22679
intro 22680
imp 1242 740
imp 1248 22527
imp 22683 89
imp 22682 22684
mp 22683 1908 1908
intro 22686
intro 22687
mp 22685 1908 22688
intro 22689
dne 22690
mp 1248 22691 1908
mp 22527 22681 22692
intro 22693
mp 1139 1908 1908
intro 22695
intro 22696
mp 1141 1908 22697
intro 22698
dne 22699
mp 1139 22694 22700
intro 22701
mp 1136 1908 1908
intro 22703
intro 22704
mp 1141 1908 22705
intro 22706
dne 22707
mp 1136 22702 22708
intro 22709
mp 1142 22710 1908
mp 22520 1908 22711
intro 22712
gen 22713
mp 1144 22516 22714
intro 22715
dne 22716
intro 22717
intro 22718
intro 22719
gen 22720
gen 22721
gen 22722
gen 22723
mp 1223 22509 22724
intro 22725
spec 410 142 1908
= 275 412
imp 22728 89
all 22729
imp 22730 89
= 275 939
imp 22732 89
all 22733
imp 22734 89
= 940 5
imp 22736 89
all 22737
imp 22738 89
imp 22739 283
imp 22735 22740
spec 18041 183 18042
spec 22741 142 22742
imp 112 315
spec 190 0 1908
spec 22744 17 22745
mp 21943 22746 21945
mp 22731 22743 22747
intro 22655
intro 22749
mp 1193 1908 22750
intro 22751
dne 22752
mp 1188 22748 22753
mp 18006 22727 22754
= 142 17
imp 1204 89
imp 22756 22757
imp 22758 89
= 940 6
imp 22760 89
all 22761
imp 22762 89
* 208 142
+ 22764 127
= 22765 688
imp 22766 89
imp 22763 22767
imp 22768 89
* 208 17
+ 22770 5
= 22771 688
imp 22772 89
imp 188 22773
imp 22774 89
= 128 529
imp 22776 89
all 22777
imp 22778 89
= 5678 127
imp 22780 89
all 22781
imp 22782 89
= 8 688
imp 22784 89
all 22785
imp 22786 89
imp 22787 20851
imp 5824 22788
spec 229 142 1908
spec 22789 17 22790
= 980 183
imp 22792 89
all 22793
imp 22794 89
* 6 127
+ 22796 17
= 22797 2035
+ 58 142
= 22799 2035
imp 22800 21908
imp 22798 22801
imp 22795 22802
= 940 412
imp 22804 89
all 22805
imp 22806 89
* 183 5
+ 22808 127
= 22809 2071
* 183 1
+ 22811 529
= 22812 2071
imp 22813 219
imp 22810 22814
imp 22807 22815
all 22816
= 5816 939
imp 22818 89
all 22819
imp 22820 89
* 412 5
+ 22822 142
= 22823 2367
+ 417 17
= 22825 2367
imp 22826 219
imp 22824 22827
imp 22821 22828
all 22829
all 22830
= 1171 2807
= 1174 2807
imp 22833 219
imp 22832 22834
imp 1169 22835
all 22836
all 22837
all 22838
v n11
= 1171 22840
= 1174 22840
imp 22842 219
imp 22841 22843
imp 1169 22844
all 22845
all 22846
all 22847
all 22848
spec 1183 688 1908
spec 22849 1 22850
spec 22839 5 22851
spec 22831 127 22852
spec 22817 17 22853
spec 22803 142 22854
mp 188 22855 1908
mp 22772 22856 1908
mp 22766 22857 1908
mp 22783 22791 22858
= 5816 183
imp 22860 89
all 22861
imp 22862 89
* 6 529
+ 22864 142
= 22865 2035
+ 58 17
= 22867 2035
imp 22868 22787
imp 22866 22869
imp 22863 22870
= 5832 412
imp 22872 89
all 22873
imp 22874 89
+ 22808 529
= 22876 2071
+ 22811 127
= 22878 2071
imp 22879 219
imp 22877 22880
imp 22875 22881
all 22882
= 16749 939
imp 22884 89
all 22885
imp 22886 89
+ 22822 688
= 22888 2367
imp 22889 22827
imp 22887 22890
all 22891
all 22892
spec 22839 127 22851
spec 22893 5 22894
spec 22883 142 22895
spec 22871 17 22896
mp 22763 22897 1908
mp 22766 22898 1908
mp 22772 22899 1908
mp 22779 22859 22900
mp 22756 1908 22901
+ 22764 5
= 22765 22903
= 2276 42
imp 22905 22756
= 5679 13
imp 22907 22574
all 22908
spec 46 127 1908
spec 22909 5 22910
spec 22906 22764 22911
= 22865 1
= 22797 22867
subst 2602 142 17 22901 15604
refl 22771
law 22916
subst 22914 17 142 22915 22917
= 1 22797
subst 22919 22771 688 1908 22917
subst 16081 22771 22903 22918 22920
subst 22913 688 22903 22921 1908
mp 22904 22912 22922
mp 1204 22902 22923
intro 22924
intro 22925
mp 22772 1908 1908
intro 22927
intro 22928
mp 22774 1908 22929
intro 22930
dne 22931
mp 22772 22926 22932
intro 22933
mp 188 1908 1908
intro 22935
intro 22936
mp 22774 1908 22937
intro 22938
dne 22939
mp 188 22934 22940
intro 22941
+ 263 17
= 22943 2035
imp 22944 89
imp 17693 22945
imp 22946 89
subst 22947 529 208 1908 1908
mp 22775 22942 22948
intro 22949
mp 22766 1908 1908
intro 22951
intro 22952
mp 22768 1908 22953
intro 22954
dne 22955
mp 22766 22950 22956
intro 22957
mp 22763 1908 1908
intro 22959
intro 22960
mp 22768 1908 22961
intro 22962
dne 22963
mp 22763 22958 22964
intro 22965
+ 3042 142
= 22967 2035
imp 22968 89
imp 5828 22969
imp 22970 89
subst 22971 529 208 1908 1908
mp 22769 22966 22972
mp 22759 1908 22973
intro 22974
gen 22975
mp 18208 22755 22976
intro 22977
dne 22978
intro 22979
intro 22980
gen 22981
gen 22982
gen 22983
gen 22984
gen 22985
gen 22986
mp 1216 22726 22987
intro 22988
* 1165 17
+ 22990 142
s 22991
+ 22992 1
= 22993 22991
imp 22994 89
all 22995
imp 22996 89
spec 196 1171 1908
* 1165 5
+ 22999 127
+ 23000 1
= 23001 22991
imp 23002 89
all 23003
imp 23004 89
= 22993 23000
imp 23006 89
all 23007
imp 23008 89
* 5831 127
+ 23010 529
s 23011
+ 23012 1
* 5831 17
+ 23014 142
= 23013 23015
imp 23016 89
all 23017
imp 23018 89
+ 23015 1
= 23020 5
imp 23021 89
all 23022
imp 23023 89
= 23013 5
imp 23025 89
all 23026
imp 23027 89
imp 23024 23028
imp 23019 23029
* 16748 142
+ 23031 688
s 23032
+ 23033 1
= 23034 17
imp 23035 89
all 23036
imp 23037 89
= 23034 5
imp 23039 89
all 23040
imp 23041 89
imp 123 23042
imp 23038 23043
all 23044
s 1171
spec 140 23046 1908
spec 23045 1174 23047
spec 23030 1171 23048
+ 22990 1165
+ 23050 1
= 23051 23000
imp 23052 89
all 23053
imp 23054 89
= 22993 23050
imp 23056 89
all 23057
imp 23058 89
+ 23010 5831
= 23013 23060
imp 23061 89
all 23062
imp 23063 89
+ 23060 1
= 23065 5
imp 23066 89
all 23067
imp 23068 89
imp 23069 23028
imp 23064 23070
+ 1170 939
spec 23045 23072 23047
spec 23071 1174 23073
+ 22990 939
+ 23075 1
= 23076 23050
imp 23077 89
all 23078
imp 23079 89
= 22993 23075
imp 23081 89
all 23082
imp 23083 89
+ 23010 1165
= 23013 23085
imp 23086 89
all 23087
imp 23088 89
+ 23085 1
= 23090 5
imp 23091 89
all 23092
imp 23093 89
imp 23094 23028
imp 23089 23095
+ 1170 412
spec 23045 23097 23047
spec 23096 23072 23098
= 23046 23097
= 22992 1
imp 23101 23028
spec 125 23046 1908
spec 23102 23097 23103
= 1 23075
addS 1170 127
law 23106
refl 23097
law 23108
subst 23105 23097 23046 23107 23109
mp 23100 23104 23110
mp 23084 23099 23111
+ 22990 1
= 23113 22990
imp 23114 89
all 23115
imp 23116 89
+ 23010 1
= 23118 23010
imp 23119 89
all 23120
imp 23121 89
+ 23010 5
= 23090 23123
imp 23124 89
all 23125
imp 23126 89
imp 5828 23127
imp 23122 23128
+ 23031 1
= 23130 23031
imp 23131 89
all 23132
imp 23133 89
+ 23031 17
+ 23135 1
+ 23031 5
= 23136 23137
imp 23138 89
all 23139
imp 23140 89
imp 123 23141
imp 23134 23142
all 23143
s 2071
* 23145 529
+ 23146 1
= 23147 127
imp 23148 89
all 23149
imp 23150 89
+ 23146 17
+ 23152 1
= 23153 150
imp 23154 89
all 23155
imp 23156 89
imp 123 23157
imp 23151 23158
all 23159
all 23160
spec 159 1170 1908
spec 23161 1170 23162
spec 23144 412 23163
spec 23129 939 23164
spec 107 1170 1908
mp 23117 23165 23166
mp 1169 23167 1908
mp 23080 23112 23168
mp 23059 23074 23169
+ 22999 1
= 23171 23000
imp 23172 89
all 23173
imp 23174 89
= 23051 22999
imp 23176 89
all 23177
imp 23178 89
= 23065 23014
imp 23180 89
all 23181
imp 23182 89
+ 23014 1
= 23184 5
imp 23185 89
all 23186
imp 23187 89
imp 23188 23069
imp 23183 23189
+ 23031 16748
+ 23191 1
= 23192 17
imp 23193 89
all 23194
imp 23195 89
= 23192 5
imp 23197 89
all 23198
imp 23199 89
imp 123 23200
imp 23196 23201
all 23202
spec 140 23072 1908
spec 23203 1173 23204
spec 23190 1174 23205
* 1165 183
+ 23207 1
= 23208 22999
imp 23209 89
all 23210
imp 23211 89
= 23051 23207
imp 23213 89
all 23214
imp 23215 89
* 5831 412
= 23065 23217
imp 23218 89
all 23219
imp 23220 89
+ 23217 1
= 23222 5
imp 23223 89
all 23224
imp 23225 89
imp 23226 23069
imp 23221 23227
* 939 6
spec 23203 23229 23204
spec 23228 1173 23230
= 23072 23229
= 23050 1
imp 23233 23069
spec 125 23072 1908
spec 23234 23229 23235
= 1 23207
mulS 939 5
law 23238
refl 23229
law 23240
subst 23237 23229 23072 23239 23241
mp 23232 23236 23242
mp 23216 23231 23243
= 5816 1165
imp 23245 89
all 23246
imp 23247 89
= 5832 5831
imp 23249 89
all 23250
imp 23251 89
* 5831 5
= 23222 23253
imp 23254 89
all 23255
imp 23256 89
imp 17693 23257
imp 23252 23258
= 16749 16748
imp 23260 89
all 23261
imp 23262 89
* 16748 17
+ 23264 1
* 16748 5
= 23265 23266
imp 23267 89
all 23268
imp 23269 89
imp 123 23270
imp 23263 23271
all 23272
+ 23145 1
= 23274 127
imp 23275 89
all 23276
imp 23277 89
* 23145 17
+ 23279 1
= 23280 163
imp 23281 89
all 23282
imp 23283 89
imp 123 23284
imp 23278 23285
all 23286
all 23287
spec 172 939 1908
spec 23288 939 23289
spec 23273 6 23290
spec 23259 1 23291
spec 107 939 1908
mp 23248 23292 23293
mp 201 23294 1908
mp 23212 23244 23295
mp 23179 23206 23296
= 1174 1174
spec 23173 17 1908
refl 1174
law 23300
mp 23298 23299 23301
intro 23302
mp 23175 23297 23303
mp 23055 23170 23304
mp 23009 23049 23305
= 1174 1171
= 23000 1
imp 23308 23024
spec 125 1174 1908
spec 23309 1171 23310
= 1 22991
refl 1171
law 23313
subst 23312 1171 529 1908 23314
subst 23308 529 1171 23315 1908
mp 23307 23311 23316
mp 23005 23306 23317
mp 22997 22998 23318
intro 23319
imp 219 89
spec 620 1 1908
spec 619 5 23322
mp 23321 23323 1908
mp 201 23320 23324
intro 23325
dne 23326
intro 23327
intro 23328
intro 23329
gen 23330
gen 23331
gen 23332
gen 23333
gen 23334
gen 23335
mp 1184 22989 23336
intro 23337
= 435 142
imp 23339 89
imp 434 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 283 23348
spec 447 5 1908
spec 23349 1 23350
mp 206 1908 17914
intro 23352
mp 2708 17873 23353
mp 283 23351 23354
imp 22257 89
imp 1242 206
imp 1203 89
all 23358
imp 23359 89
imp 1248 23360
imp 23361 89
imp 23357 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
spec 23365 5 1908
imp 1142 22448
imp 1203 22354
all 23370
imp 22458 22380
all 23372
all 23373
spec 1153 127 1908
spec 23374 17 23375
spec 23371 5 23376
spec 23369 1 23377
mp 439 23378 1908
mp 1149 23368 23379
intro 23380
mp 23367 1908 23381
intro 23382
gen 23383
mp 441 1908 23384
intro 23385
dne 23386
mp 23356 1908 23387
intro 23388
gen 23389
mp 444 23355 23390
intro 23391
dne 23392
mp 1162 1908 23393
intro 23394
= 0 0
imp 206 23396
+ 21203 1
= 23398 17
imp 23399 89
imp 618 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 283 23405
imp 23406 89
imp 23397 23407
imp 23408 89
spec 1160 0 1908
intro 17913
mp 23397 1908 23411
spec 2709 1 2710
mp 283 23413 1908
mp 347 23414 5064
intro 23415
dne 23416
intro 23417
mp 23406 23412 23418
intro 23419
mp 23409 23410 23420
intro 23421
mp 1162 1908 23422
intro 23423
mp 207 23395 23424
intro 23425
dne 23426
gen 23427
gen 23428
mp 1164 23338 23429
intro 23430
= 275 183
imp 23432 89
all 23433
imp 23434 89
imp 201 283
imp 23435 23436
spec 18041 208 18042
spec 23437 17 23438
spec 22744 1 22745
mp 112 23440 17701
mp 315 23439 23441
mp 438 1908 21954
intro 23443
dne 23444
mp 434 23442 23445
mp 455 18767 23446
mp 1607 23447 18775
intro 23448
dne 23449
intro 23450
mp 1132 1908 23451
spec 1143 1 1908
mp 439 23453 1908
intro 23454
intro 23455
mp 1146 23452 23456
intro 23457
intro 23458
gen 23459
gen 23460
gen 23461
gen 23462
mp 1154 23431 23463
intro 23464
+ 127 69
+ 0 70
= 23466 23467
imp 23468 89
all 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
spec 526 1 1908
spec 525 5 23475
+ 142 69
= 23477 23467
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
+ 142 70
= 23466 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
+ 142 163
= 23493 16968
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
+ 529 163
+ 17 456
= 23501 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
= 23493 23502
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23509 23516
imp 23500 23517
+ 529 556
= 23519 568
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
= 23519 559
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
all 23531
imp 23532 89
imp 566 23533
imp 23526 23534
all 23535
spec 662 1 1908
spec 661 5 23537
spec 23536 17 23538
spec 23518 0 23539
+ 127 70
= 23477 23541
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 23509 16975
spec 578 1 1908
spec 577 17 23550
spec 23549 5 23551
= 690 701
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23559 23509
imp 19038 23560
+ 127 2897
= 23562 17036
imp 23563 89
all 23564
imp 23565 89
imp 23566 89
all 23567
imp 23568 89
imp 23569 566
imp 18688 23570
all 23571
spec 1107 1 1908
spec 1106 127 23573
spec 23572 17 23574
spec 23561 5 23575
mp 1114 1908 1908
intro 23577
intro 23578
mp 1116 1908 23579
intro 23580
dne 23581
mp 1113 23582 19070
intro 23583
dne 23584
mp 325 23576 23585
mp 550 23586 1908
mp 23548 23552 23587
mp 23492 23540 23588
spec 586 1 1908
spec 585 17 23590
mp 1116 1908 20702
intro 23592
dne 23593
mp 329 23591 23594
mp 23484 23589 23595
mp 23474 23476 23596
mp 806 1908 23597
mp 325 1908 23585
imp 732 329
imp 736 23600
all 23601
imp 23602 89
imp 19038 23603
imp 23604 89
imp 23605 89
imp 3152 23606
mp 23605 1908 1908
intro 23608
intro 23609
mp 23607 1908 23610
intro 23611
dne 23612
mp 23602 1908 1908
intro 23614
intro 23615
mp 23604 23613 23616
intro 23617
dne 23618
spec 23601 1 23619
+ 529 69
= 23621 23467
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
spec 525 127 23475
= 23621 23485
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
+ 688 163
= 23637 16968
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
= 23637 23502
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
all 23649
imp 23650 89
imp 23509 23651
imp 23644 23652
+ 2035 556
= 23654 568
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
= 23654 559
imp 23662 89
all 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
imp 566 23668
imp 23661 23669
all 23670
spec 661 127 23537
spec 23671 17 23672
spec 23653 0 23673
+ 529 70
= 23477 23675
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
all 23680
imp 23681 89
spec 23549 127 23551
= 22164 17036
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 23509
imp 2097 23691
= 456 2035
imp 23693 89
all 23694
imp 23695 89
imp 17071 566
imp 23696 23697
all 23698
spec 1106 142 23573
spec 23699 17 23700
spec 23692 127 23701
mp 736 23702 1908
= 5542 17036
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
all 23708
imp 23709 89
+ 17 2897
+ 688 2898
= 23711 23712
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 23710 23719
+ 17 15732
= 23721 17055
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 17071 23728
all 23729
spec 578 142 1908
spec 23730 127 23731
spec 23720 17 23732
mp 699 23733 1908
mp 22161 23703 23734
mp 23682 23683 23735
mp 23636 23674 23736
mp 329 23591 1908
mp 23484 23737 23738
mp 23628 23629 23739
mp 325 23620 23740
mp 736 23741 1908
intro 23742
intro 23743
gen 23744
mp 1119 23599 23745
intro 23746
mp 1122 23598 23747
intro 23748
intro 23749
intro 23750
gen 23751
gen 23752
gen 23753
gen 23754
mp 1131 23465 23755
intro 23756
+ 127 691
= 5562 23758
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
+ 142 2898
= 22164 23766
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
+ 688 15732
+ 529 15733
= 23774 23775
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
* 2035 1137
+ 529 23783
= 23784 23766
imp 23785 89
all 23786
imp 23787 89
spec 23780 69 1908
* 688 69
+ 142 23790
+ 127 17457
= 23791 23792
spec 23786 70 1908
= 23784 1
* 4923 5
+ 142 23796
* 5567 17
+ 529 23798
= 23799 1
+ 127 4924
* 5567 5
+ 142 23802
= 23803 1
+ 18566 127
* 2035 163
+ 142 23806
= 1 23807
= 23807 1
+ 127 18566
spec 5605 18566 5606
= 23807 143
= 23806 1
* 688 265
* 2035 3818
= 23815 1
* 5 5567
= 23817 59
spec 18450 17 18451
refl 18551
law 23820
subst 23818 4923 5662 23819 23821
* 2935 17
* 5 2035
* 23824 1
* 5 2898
= 23825 23826
spec 85 688 4116
spec 23827 17 23828
* 691 17
* 2897 127
= 23831 263
spec 18450 1 18451
refl 23830
law 23834
subst 23832 691 2935 23833 23835
= 1 23831
* 15732 1
* 2071 59
= 23838 23839
all 23840
spec 86 688 1908
spec 23841 1 23842
spec 17308 17 23843
subst 23837 23830 23814 23844 23835
subst 23816 23830 23823 23836 23845
subst 23816 23823 18551 23829 23846
subst 23816 18551 18566 23822 23847
= 23806 2898
refl 17457
law 23850
subst 23849 70 265 3923 23851
subst 23813 23814 18566 23848 23852
refl 23792
law 23854
subst 23812 17457 18566 23853 23855
subst 23809 23810 23805 23811 23856
subst 23808 23792 23805 23857 23855
= 23803 143
= 23802 1
* 17605 5
= 23861 1
* 17 2935
* 127 23824
= 23864 1
* 265 688
spec 17340 688 17341
* 70 688
* 163 2035
= 23869 15790
refl 23868
law 23871
subst 23870 70 265 3923 23872
= 1 23869
spec 4131 688 17354
subst 23874 23868 23863 23875 23872
subst 23865 23868 23866 23873 23876
subst 23865 23866 18566 23867 23877
* 127 2897
= 23879 456
refl 17446
law 23881
subst 23880 691 2935 23833 23882
* 127 2898
= 17608 23884
spec 17352 688 17353
spec 23885 1 23886
subst 23862 17446 23863 23883 23887
subst 23862 23863 18566 23878 23888
= 23802 64
refl 4924
law 23891
subst 23890 4923 5662 23819 23892
subst 23860 17445 18566 23889 23893
refl 23801
law 23895
subst 23859 4924 18566 23894 23896
subst 23804 23810 23805 23811 23897
subst 23804 23805 23792 23858 23898
+ 142 64
= 5562 23900
= 1 5567
refl 4923
law 23903
subst 23902 4923 529 1908 23904
subst 23901 529 4923 23905 5611
subst 5603 23801 23792 23899 23906
subst 5709 543 23792 23907 1908
+ 529 265
= 23799 23909
refl 23797
law 23911
subst 23910 4923 529 1908 23912
subst 23800 542 23792 23908 23913
* 5 5662
+ 23915 142
= 1 23799
+ 142 23915
spec 5680 23915 5681
= 23799 5678
= 23798 1
* 5662 5
* 17605 17
= 23923 1
* 17 5590
* 127 17555
= 23926 1
* 3817 688
spec 17400 688 17401
* 69 688
* 1137 2035
= 23931 15790
refl 23930
law 23933
subst 23932 69 3817 3906 23934
= 1 23931
spec 17411 688 17412
subst 23936 23930 23925 23937 23934
subst 23927 23930 23928 23935 23938
subst 23927 23928 23915 23929 23939
* 17 689
* 127 2079
= 23942 456
spec 18450 5 18451
refl 23941
law 23945
subst 23943 689 5590 23944 23946
spec 23885 5 23886
subst 23924 23941 23925 23947 23948
subst 23924 23925 23915 23940 23949
= 23798 265
refl 23796
law 23952
subst 23951 4923 5662 23819 23953
subst 23921 23922 23915 23950 23954
subst 23920 23796 23915 23955 23912
subst 23800 23918 23916 23919 23956
subst 23917 23797 23916 23957 23912
= 23784 5678
= 23783 1
* 688 3817
* 2035 1334
= 23962 1
* 5 4923
* 17 5567
= 23965 70
refl 23964
law 23967
subst 23966 4923 5662 23819 23968
* 5590 17
spec 18457 17 18458
* 689 17
* 2079 127
= 23973 263
refl 23972
law 23975
subst 23974 689 5590 23944 23976
= 1 23973
* 2079 1
* 2035 70
= 23979 23980
spec 23841 5 23842
spec 23981 17 23982
subst 23978 23972 23961 23983 23976
subst 23963 23972 23970 23977 23984
subst 23963 23970 23964 23971 23985
subst 23963 23964 23915 23969 23986
= 23783 2898
refl 23790
law 23989
subst 23988 69 3817 3906 23990
subst 23960 23961 23915 23987 23991
refl 23791
law 23993
subst 23959 23790 23915 23992 23994
subst 23795 23918 23916 23919 23995
subst 23795 23916 23797 23958 23996
subst 23795 23797 23792 23914 23997
mp 23793 23794 23998
intro 23999
mp 23788 23789 24000
intro 24001
mp 23782 1908 24002
intro 24003
gen 24004
mp 546 1908 24005
intro 24006
dne 24007
mp 23773 1908 24008
intro 24009
gen 24010
mp 549 1908 24011
intro 24012
dne 24013
mp 23765 1908 24014
intro 24015
gen 24016
mp 1101 1908 24017
intro 24018
dne 24019
intro 24020
intro 24021
gen 24022
gen 24023
gen 24024
gen 24025
mp 1108 23757 24026
intro 24027
mp 1082 1908 1908
intro 24029
intro 24030
mp 1084 1908 24031
intro 24032
dne 24033
mp 1081 24034 3171
intro 24035
dne 24036
mp 806 1908 24037
mp 1084 1908 20702
intro 24039
dne 24040
mp 329 1908 24041
imp 325 329
imp 736 24043
all 24044
imp 24045 89
imp 3155 24046
imp 24047 89
imp 24048 89
imp 3152 24049
mp 24048 1908 1908
intro 24051
intro 24052
mp 24050 1908 24053
intro 24054
dne 24055
mp 24045 1908 1908
intro 24057
intro 24058
mp 24047 24056 24059
intro 24060
dne 24061
spec 24044 1 24062
mp 325 24063 1908
mp 329 24064 1908
intro 24065
intro 24066
gen 24067
mp 1088 24042 24068
intro 24069
mp 1091 24038 24070
intro 24071
intro 24072
gen 24073
gen 24074
gen 24075
mp 1098 24028 24076
intro 24077
imp 468 89
all 24079
imp 24080 89
imp 22339 89
all 24082
imp 24083 89
spec 24082 1 1908
imp 1142 22339
imp 1203 22366
all 24087
imp 22458 22392
all 24089
all 24090
spec 472 127 1908
spec 24091 17 24092
spec 24088 5 24093
spec 24086 1 24094
mp 439 24095 1908
mp 468 24085 24096
intro 24097
mp 24084 1908 24098
intro 24099
gen 24100
mp 441 1908 24101
intro 24102
dne 24103
mp 24081 1908 24104
intro 24105
gen 24106
mp 444 23355 24107
intro 24108
dne 24109
mp 1074 1908 24110
intro 24111
= 5 5
imp 206 24113
+ 59 17
= 24115 17
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 201 24120
imp 24121 89
imp 283 24122
imp 24123 89
imp 24114 24124
imp 24125 89
spec 1072 5 1908
intro 5044
mp 24114 1908 24128
mp 24123 24129 23418
intro 24130
mp 24126 24127 24131
intro 24132
mp 1074 1908 24133
intro 24134
mp 207 24112 24135
intro 24136
dne 24137
gen 24138
gen 24139
mp 1076 24078 24140
intro 24141
mp 102 1908 21661
spec 92 1 1908
mp 92 1908 24144
intro 1908
intro 24146
gen 24147
mp 1051 24145 24148
intro 24149
mp 1054 24143 24150
intro 24151
gen 24152
mp 1058 24142 24153
intro 24154
= 558 1137
imp 24156 89
all 24157
imp 24158 89
* 127 64
= 24160 69
spec 24157 64 1908
= 19597 1
* 456 5
= 19614 265
refl 24164
law 24166
subst 24165 456 17 1908 24167
= 1 19614
spec 17351 5 18105
subst 24169 24164 24160 24170 24167
subst 24163 24164 69 24168 24171
mp 24161 24162 24172
intro 24173
mp 24159 1908 24174
intro 24175
gen 24176
mp 496 1908 24177
intro 24178
dne 24179
intro 24180
gen 24181
gen 24182
gen 24183
mp 1048 24155 24184
intro 24185
imp 618 1039
all 24187
all 24188
imp 17661 1039
spec 24188 208 1908
spec 24190 1 24191
mp 17657 24192 17665
gen 24193
intro 24194
all 24190
imp 24188 24196
all 24197
imp 17675 1039
all 24199
ind 24188
mp 24200 24201 17707
spec 849 1 1908
imp 2019 802
imp 283 24204
spec 225 51 1908
spec 24205 1 24206
mp 283 24207 23354
refl 51
law 24209
subst 317 51 1 1908 24210
mp 317 1908 24211
intro 24212
mp 2019 24208 24213
mp 802 24203 24214
mp 814 24215 1908
imp 20788 89
imp 434 1039
spec 24218 1 1908
mp 618 24219 1908
mp 802 2022 1908
mp 381 24221 2032
intro 24222
mp 771 24220 24223
imp 17713 89
spec 17712 1 1908
mp 329 3177 3166
intro 24227
mp 20786 24226 24228
intro 24229
intro 24230
mp 806 24231 3174
intro 24232
mp 813 24233 3182
intro 24234
mp 1035 24235 1908
mp 24225 1908 24236
intro 24237
gen 24238
mp 1037 24224 24239
intro 24240
dne 24241
intro 24242
mp 618 1908 1908
intro 24244
intro 24245
mp 840 1908 24246
intro 24247
dne 24248
mp 618 24243 24249
intro 24250
mp 840 1908 2025
intro 24252
dne 24253
mp 802 24251 24254
intro 24255
mp 841 1908 1908
intro 24257
intro 24258
mp 843 1908 24259
intro 24260
dne 24261
mp 841 24256 24262
intro 24263
mp 843 1908 3171
intro 24265
dne 24266
mp 806 24264 24267
intro 24268
mp 844 24269 1908
mp 24217 1908 24270
intro 24271
gen 24272
mp 846 24216 24273
intro 24274
dne 24275
mp 1038 1908 24276
intro 24277
imp 92 89
imp 813 24279
imp 24280 89
spec 1036 1 1908
mp 92 3177 24144
intro 24283
mp 24281 24282 24284
intro 24285
mp 1038 1908 24286
intro 24287
mp 814 24278 24288
intro 24289
dne 24290
mp 1038 1908 24291
intro 24292
imp 3347 89
imp 1033 24294
imp 24295 89
spec 1036 338 1908
mp 1033 1908 1908
spec 102 338 1908
subst 3347 0 1 5064 24299
mp 3347 24298 24300
intro 24301
mp 24296 24297 24302
intro 24303
mp 1038 1908 24304
intro 24305
mp 207 24293 24306
intro 24307
dne 24308
intro 24309
intro 24310
imp 1136 1039
spec 24312 1 1908
mp 434 24313 19194
intro 24314
gen 24315
mp 24188 24311 24316
intro 24317
gen 24318
intro 24319
gen 24320
mp 24198 24202 24321
mp 24189 24195 24322
mp 1040 24186 24323
intro 24324
imp 1757 89
all 24326
imp 24327 89
imp 24328 2018
imp 802 24329
all 24330
+ 366 1
* 338 338
= 24332 24333
imp 24334 89
all 24335
imp 24336 89
= 24332 875
imp 24338 89
all 24339
imp 24340 89
imp 219 2018
imp 802 24342
all 24343
imp 24344 1033
imp 24341 24345
imp 387 24346
spec 1021 338 1908
spec 24347 51 24348
mp 387 24349 3522
+ 366 51
= 24351 24333
spec 24335 51 1908
= 24351 1
= 1 24333
= 24333 1
* 2279 2279
= 24357 1
+ 2279 2279
spec 4204 2279 4210
* 51 2279
+ 24361 24361
= 24362 1
+ 2279 24361
= 24364 4202
= 24361 1
+ 861 861
= 24367 1
+ 51 861
= 24369 275
refl 24369
law 24371
subst 24370 861 51 9989 24372
+ 1 861
= 24367 24374
refl 24367
law 24376
subst 24375 861 51 9989 24377
subst 24368 24369 2279 24373 24378
spec 9996 51 9997
subst 24366 24367 2279 24379 24380
refl 24364
law 24382
subst 24365 24361 2279 24381 24383
+ 1 24361
= 24362 24385
refl 24362
law 24387
subst 24386 24361 2279 24381 24388
subst 24363 24364 24359 24384 24389
spec 2303 2279 2310
subst 24358 24362 24359 24390 24391
subst 24358 24359 4022 24360 24392
* 2279 338
= 24394 2301
refl 24394
law 24396
subst 24395 338 2279 2330 24397
= 24333 5921
refl 24333
law 24400
subst 24399 338 2279 2330 24401
subst 24356 24394 24357 24398 24402
subst 24356 24357 4022 24393 24403
subst 24355 24333 4022 24404 24401
= 24351 6802
refl 24351
law 24407
subst 24406 366 4021 4258 24408
subst 24354 4197 4022 4220 24409
subst 24354 4022 24333 24405 24410
mp 24352 24353 24411
intro 24412
mp 24337 24350 24413
= 383 51
imp 24415 89
all 24416
imp 24417 89
spec 196 51 1908
imp 123 802
imp 933 24420
all 24421
spec 140 338 1908
spec 24422 1 24423
spec 24421 51 24424
mp 802 24425 1908
mp 24328 24426 1908
mp 24418 24419 24427
intro 24428
intro 24429
intro 24430
gen 24431
mp 24331 24414 24432
mp 1033 24325 24433
intro 24434
all 16644
imp 24436 1007
imp 802 24437
all 24438
imp 24439 89
imp 933 24440
imp 24441 89
imp 1017 24442
imp 24442 1017
imp 24444 89
imp 24443 24445
spec 1005 5 1908
mp 24444 1908 1908
intro 24448
intro 24449
mp 24446 24447 24450
intro 24451
dne 24452
mp 933 1908 1908
imp 5025 3144
imp 802 24455
spec 24456 1 1908
mp 802 24457 1908
imp 17693 89
imp 24459 5025
spec 871 5 1908
spec 24460 1 24461
imp 16607 89
all 24463
spec 922 17 1908
+ 3737 1
= 24466 142
imp 24467 89
all 24468
imp 24469 89
= 940 3737
imp 24471 89
all 24472
imp 24473 89
= 5816 6095
imp 24475 89
all 24476
imp 24477 89
+ 6095 1
= 24479 5
imp 24480 89
all 24481
imp 24482 89
imp 24483 5828
imp 24478 24484
spec 5843 1594 5844
spec 24485 127 24486
mp 24474 24487 1908
= 24466 250
imp 24489 89
all 24490
imp 24491 89
= 24479 249
imp 24493 89
all 24494
imp 24495 89
imp 3793 24483
imp 24496 24497
* 1165 1165
+ 24499 1
= 24500 17
imp 24501 89
all 24502
imp 24503 89
= 24500 5
imp 24505 89
all 24506
imp 24507 89
imp 123 24508
imp 24504 24509
all 24510
spec 140 1594 1908
spec 24511 252 24512
spec 24498 127 24513
= 940 17
imp 24515 89
all 24516
imp 24517 89
= 24479 69
imp 24519 89
all 24520
imp 24521 89
imp 22739 24522
imp 24518 24523
= 5816 127
imp 24525 89
all 24526
imp 24527 89
= 23113 163
imp 24529 89
all 24530
imp 24531 89
imp 123 24532
imp 24528 24533
all 24534
= 5832 127
imp 24536 89
all 24537
imp 24538 89
= 23184 163
imp 24540 89
all 24541
imp 24542 89
imp 123 24543
imp 24539 24544
all 24545
all 24546
spec 172 183 1908
spec 24547 1 24548
spec 24535 183 24549
spec 24524 1 24550
imp 136 22739
imp 944 24552
= 5816 17
imp 24554 89
all 24555
imp 24556 89
imp 123 5828
imp 24557 24558
all 24559
spec 140 183 1908
spec 24560 5 24561
spec 24553 1 24562
mp 17689 24563 1908
imp 16624 136
spec 24565 1 1908
mp 16607 24566 1908
mp 123 24564 24567
mp 17693 24551 24568
mp 17693 24569 24568
mp 24492 24514 24570
mp 16600 1908 1908
intro 24572
intro 24573
mp 16606 1908 24574
intro 24575
dne 24576
mp 16600 24571 24577
mp 24470 24488 24578
mp 5806 5807 24579
mp 89 1908 24580
intro 24581
gen 24582
mp 24464 24465 24583
intro 24584
dne 24585
intro 24586
mp 869 24462 24587
mp 219 24458 24588
mp 329 24589 1908
intro 24590
intro 24591
intro 24592
gen 24593
mp 24439 24454 24594
intro 24595
mp 24442 24453 24596
intro 24597
intro 24598
intro 24599
gen 24600
gen 24601
mp 1022 24435 24602
intro 24603
mp 802 1908 2028
imp 987 89
all 24606
spec 922 5 1908
imp 18674 89
imp 17693 814
imp 17843 24610
imp 505 24611
spec 937 5 1908
spec 24612 17 24613
mp 3155 24614 1908
mp 933 24615 1908
imp 201 17693
imp 22795 24617
imp 123 22739
imp 24518 24619
all 24620
spec 140 6 1908
spec 24621 208 24622
spec 24618 17 24623
imp 136 19189
spec 190 5 1908
spec 24625 1 24626
spec 16608 1 1908
mp 987 24628 1908
mp 123 24627 24629
mp 188 24624 24630
imp 16607 1136
spec 969 17 1908
mp 17843 24633 18680
spec 24632 1 24634
mp 987 24635 1908
mp 434 24631 24636
mp 635 24616 24637
mp 24609 24638 1908
mp 89 1908 24639
intro 24640
gen 24641
mp 24607 24608 24642
intro 24643
dne 24644
intro 24645
intro 24646
intro 24647
gen 24648
mp 997 24605 24649
intro 24650
intro 24651
mp 1001 1908 24652
mp 802 24203 1908
mp 814 24654 1908
all 16625
imp 24656 3144
imp 802 24657
spec 24658 1 1908
spec 837 1 1908
spec 836 17 24660
= 64 17
spec 327 5 1908
= 3817 1
subst 11093 59 64 4124 15968
subst 24664 59 17 1908 24665
mp 24662 24663 24666
intro 24667
mp 329 24661 24668
mp 17843 18771 1908
mp 455 18767 24670
mp 1607 24671 18775
intro 24672
mp 1301 24669 24673
mp 206 24674 17914
intro 24675
mp 2708 17873 24676
mp 283 24207 24677
imp 17693 1206
spec 204 5 1908
spec 24679 17 24680
mp 635 24681 1908
subst 19148 51 1 2032 6026
subst 11093 59 5 24683 15968
subst 1205 59 17 1908 24684
mp 1243 24682 24685
intro 24686
mp 317 24687 24211
intro 24688
mp 2019 24678 24689
mp 802 24659 24690
= 3730 529
imp 24692 89
all 24693
imp 24694 89
imp 24695 24565
= 971 688
imp 24697 89
all 24698
imp 24699 89
= 881 688
imp 24701 89
all 24702
imp 24703 89
= 5832 875
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
imp 24704 24709
imp 24710 89
imp 24711 123
imp 24700 24712
all 24713
spec 991 127 1908
spec 24714 5 24715
spec 24696 1 24716
all 1140
imp 24718 89
= 971 1137
imp 24720 89
all 24721
imp 24722 89
= 3730 1189
imp 24724 89
all 24725
imp 24726 89
= 17968 5
imp 24728 89
all 24729
imp 24730 89
= 3730 5
imp 24732 89
all 24733
imp 24734 89
imp 24731 24735
imp 24727 24736
= 6090 17
imp 24738 89
all 24739
imp 24740 89
= 6090 5
imp 24742 89
all 24743
imp 24744 89
imp 123 24745
imp 24741 24746
all 24747
spec 140 250 1908
spec 24748 69 24749
spec 24737 127 24750
= 128 142
imp 24752 89
all 24753
imp 24754 89
= 3730 556
imp 24756 89
all 24757
imp 24758 89
imp 136 24759
imp 24755 24760
= 143 529
imp 24762 89
all 24763
imp 24764 89
= 162 530
imp 24766 89
all 24767
imp 24768 89
imp 123 24769
imp 24765 24770
all 24771
= 22343 163
imp 24773 89
all 24774
imp 24775 89
imp 123 24776
imp 22783 24777
all 24778
all 24779
spec 172 5 1908
spec 24780 17 24781
spec 24772 5 24782
spec 24761 5 24783
imp 132 89
imp 17802 89
imp 24786 21908
spec 221 17 1908
spec 24787 5 24788
mp 24785 24789 1908
mp 1282 24784 24790
mp 20827 24791 20873
mp 24723 24751 24792
= 69 127
imp 20852 24731
spec 125 69 1908
spec 24795 127 24796
mp 24794 24797 1908
mp 24719 24793 24798
mp 16643 24717 24799
mp 16607 24800 1908
intro 24801
gen 24802
mp 24436 24691 24803
mp 329 24804 24668
mp 89 1908 24805
intro 24806
all 16608
spec 24658 5 1908
mp 933 24809 1908
= 6090 529
imp 24811 89
all 24812
imp 24813 89
imp 16624 17802
imp 24814 24815
spec 24714 17 24715
spec 24816 1 24817
= 3730 1137
imp 24819 89
all 24820
imp 24821 89
= 6090 1189
imp 24823 89
all 24824
imp 24825 89
imp 24731 24745
imp 24826 24827
= 2223 17
imp 24829 89
all 24830
imp 24831 89
= 2223 5
imp 24833 89
all 24834
imp 24835 89
imp 123 24836
imp 24832 24837
all 24838
spec 140 249 1908
spec 24839 69 24840
spec 24828 127 24841
= 143 142
imp 24843 89
all 24844
imp 24845 89
= 6090 556
imp 24847 89
all 24848
imp 24849 89
imp 17802 24850
imp 24846 24851
= 5678 529
imp 24853 89
all 24854
imp 24855 89
= 22343 530
imp 24857 89
all 24858
imp 24859 89
imp 123 24860
imp 24856 24861
all 24862
= 2881 127
imp 24864 89
all 24865
imp 24866 89
+ 4923 1
= 24868 163
imp 24869 89
all 24870
imp 24871 89
imp 123 24872
imp 24867 24873
all 24874
all 24875
spec 172 17 1908
spec 24876 17 24877
spec 24863 17 24878
spec 24852 5 24879
mp 18002 24880 18049
mp 132 24881 1908
mp 24822 24842 24882
mp 24719 24883 24798
mp 16596 24818 24884
mp 16607 24885 1908
intro 24886
gen 24887
mp 24808 24810 24888
mp 3155 24889 1908
mp 89 1908 24890
intro 24891
mp 215 24807 24892
intro 24893
dne 24894
mp 89 1908 24895
intro 24896
gen 24897
mp 805 1908 24898
intro 24899
dne 24900
intro 24901
mp 618 24902 24249
intro 24903
mp 802 24904 24254
intro 24905
mp 841 24906 24262
intro 24907
mp 806 24908 24267
intro 24909
mp 844 24910 1908
mp 89 1908 24911
intro 24912
gen 24913
mp 846 24655 24914
intro 24915
dne 24916
intro 24917
dne 24918
intro 24919
mp 997 1908 1908
intro 24921
intro 24922
mp 999 1908 24923
intro 24924
dne 24925
mp 997 24920 24926
intro 24927
mp 999 1908 2025
intro 24929
dne 24930
mp 802 24928 24931
intro 24932
mp 1000 24933 1908
intro 24934
mp 1002 24653 24935
intro 24936
gen 24937
mp 1006 24604 24938
intro 24939
spec 871 1 1908
spec 870 5 24941
= 980 127
imp 24943 89
all 24944
imp 24945 89
spec 196 17 1908
+ 875 1
= 24948 127
imp 24949 89
all 24950
imp 24951 89
= 940 1594
imp 24953 89
all 24954
imp 24955 89
+ 1594 1
= 24957 5
imp 24958 89
all 24959
imp 24960 89
imp 24961 22739
imp 24956 24962
* 208 208
spec 24560 24964 24561
spec 24963 17 24965
mp 984 1908 1908
intro 24967
intro 24968
mp 986 1908 24969
intro 24970
dne 24971
mp 984 24966 24972
= 24948 249
imp 24974 89
all 24975
imp 24976 89
= 24957 260
imp 24978 89
all 24979
imp 24980 89
imp 24735 24961
imp 24981 24982
= 24466 17
imp 24984 89
all 24985
imp 24986 89
= 24466 5
imp 24988 89
all 24989
imp 24990 89
imp 123 24991
imp 24987 24992
all 24993
spec 140 24964 1908
spec 24994 250 24995
spec 24983 17 24996
= 24957 163
imp 24998 89
all 24999
imp 25000 89
imp 201 25001
imp 635 25002
* 412 17
+ 25004 1
= 25005 556
imp 25006 89
all 25007
imp 25008 89
imp 123 25009
imp 6058 25010
all 25011
* 939 17
+ 25013 1
= 25014 163
imp 25015 89
all 25016
imp 25017 89
imp 123 25018
imp 944 25019
all 25020
all 25021
spec 172 208 1908
spec 25022 5 25023
spec 25012 208 25024
spec 25003 5 25025
mp 618 25026 1908
mp 618 25027 1908
mp 24977 24997 25028
mp 975 25029 1908
mp 24952 24973 25030
mp 24946 24947 25031
intro 25032
mp 839 24942 25033
intro 25034
intro 25035
gen 25036
gen 25037
gen 25038
mp 992 24940 25039
intro 25040
imp 987 434
imp 17843 25042
spec 966 5 1908
spec 25043 1 25044
mp 933 25045 1908
mp 900 25046 1908
intro 25047
gen 25048
intro 25049
gen 25050
mp 970 25041 25051
intro 25052
= 184 17
imp 25054 89
all 25055
imp 25056 89
spec 196 5 1908
= 971 17
imp 25059 89
all 25060
imp 25061 89
= 184 249
imp 25063 89
all 25064
imp 25065 89
= 980 260
imp 25067 89
all 25068
imp 25069 89
imp 24735 17693
imp 25070 25071
spec 24621 250 24622
spec 25072 5 25073
spec 962 5 1908
mp 933 25075 1908
mp 25066 25074 25076
= 971 250
imp 25078 89
all 25079
imp 25080 89
= 3730 249
imp 25082 89
all 25083
imp 25084 89
imp 3793 24735
imp 25085 25086
spec 24748 252 24749
spec 25087 5 25088
= 3730 69
imp 25090 89
all 25091
imp 25092 89
imp 136 25093
imp 132 25094
spec 24780 1 24781
spec 170 5 25096
spec 25095 1 25097
mp 123 25098 1908
mp 123 25099 1908
mp 25081 25089 25100
mp 893 1908 1908
intro 25102
intro 25103
mp 899 1908 25104
intro 25105
dne 25106
mp 893 25101 25107
mp 25062 25077 25108
mp 25057 25058 25109
intro 25110
mp 215 6076 25111
intro 25112
intro 25113
gen 25114
gen 25115
mp 967 25053 25116
intro 25117
s 1446
+ 25119 1
= 25120 250
imp 25121 89
all 25122
imp 25123 89
= 7 25119
imp 25125 89
all 25126
imp 25127 89
= 184 17819
imp 25129 89
all 25130
imp 25131 89
= 17820 5
imp 25133 89
all 25134
imp 25135 89
imp 25136 201
imp 25132 25137
s 55
spec 17696 25139 17697
spec 25138 252 25140
= 208 25139
= 6 1
imp 25143 201
spec 125 208 1908
spec 25144 25139 25145
= 1 25119
= 25119 1
spec 15 1 1908
spec 14 51 25149
+ 5 51
= 1 25151
= 25151 1
s 3514
s 19259
= 25155 208
refl 25154
law 25157
subst 25156 3514 1 3617 25158
addS 1 0
law 25160
subst 25153 25154 208 25159 25161
refl 6802
law 25163
subst 25152 6802 208 25162 25164
= 25119 208
refl 25139
law 25167
subst 25166 55 1 5934 25168
subst 25148 208 6802 25165 25169
subst 25148 6802 275 25150 25170
subst 25147 25139 275 25171 25168
subst 25143 6802 275 25150 25165
subst 25143 275 25139 25172 25173
mp 25142 25146 25174
mp 25128 25141 25175
= 17820 249
imp 25177 89
all 25178
imp 25179 89
imp 3793 25136
imp 25180 25181
= 20829 17
imp 25183 89
all 25184
imp 25185 89
= 20829 5
imp 25187 89
all 25188
imp 25189 89
imp 123 25190
imp 25186 25191
all 25192
spec 140 25139 1908
spec 25193 252 25194
spec 25182 252 25195
= 17820 69
imp 25197 89
all 25198
imp 25199 89
imp 123 25200
imp 279 25201
imp 933 25202
spec 17852 1 17853
spec 17851 1 25204
spec 25203 1 25205
mp 802 25206 1908
spec 18038 1 18043
mp 352 25208 18045
mp 802 25209 1908
mp 283 25207 25210
mp 107 25211 17919
mp 25124 25196 25212
= 252 252
= 250 1
imp 25215 3793
spec 125 252 1908
spec 25216 252 25217
mp 25214 25218 15928
mp 885 25213 25219
mp 25124 25176 25220
intro 25221
gen 25222
mp 963 25118 25223
intro 25224
= 946 25013
imp 25226 89
all 25227
imp 25228 89
s 1419
+ 25230 1
* 1165 127
= 25231 25232
imp 25233 89
all 25234
imp 25235 89
+ 25232 1
= 25237 5
imp 25238 89
all 25239
imp 25240 89
= 25231 5
imp 25242 89
all 25243
imp 25244 89
imp 25241 25245
imp 25236 25246
s 11631
+ 25248 1
= 25249 17
imp 25250 89
all 25251
imp 25252 89
= 25249 5
imp 25254 89
all 25255
imp 25256 89
imp 123 25257
imp 25253 25258
all 25259
s 163
spec 140 25261 1908
spec 25260 22822 25262
spec 25247 70 25263
+ 161 51
+ 25265 1
= 25266 25013
imp 25267 89
all 25268
imp 25269 89
= 946 25265
imp 25271 89
all 25272
imp 25273 89
+ 1419 51
= 25231 25275
imp 25276 89
all 25277
imp 25278 89
+ 25275 1
= 25280 5
imp 25281 89
all 25282
imp 25283 89
imp 25284 25245
imp 25279 25285
+ 163 51
spec 25260 25287 25262
spec 25286 22822 25288
= 25261 25287
= 945 1
imp 25291 25245
spec 125 25261 1908
spec 25292 25287 25293
+ 51 3818
= 1 25265
= 25265 1
+ 3818 51
spec 3848 51 3849
= 25265 6802
refl 25287
law 25301
subst 25300 163 3818 3929 25302
subst 25297 25298 25295 25299 25303
subst 25296 25287 25295 25304 25302
s 3818
+ 1329 51
= 1 25307
= 25307 1
+ 3818 0
s 25310
+ 1329 0
s 25312
= 25313 208
add0 3818
law 25315
refl 25311
law 25317
subst 25314 25310 3818 25316 25318
addS 3818 0
law 25320
subst 25309 25311 25306 25319 25321
refl 25298
law 25323
subst 25308 25298 25306 25322 25324
= 945 208
refl 25261
law 25327
subst 25326 163 3818 3929 25328
subst 25291 25306 25298 25325 25329
subst 25291 25298 25295 25299 25330
subst 25291 25295 25287 25305 25331
mp 25290 25294 25332
mp 25274 25289 25333
+ 161 17
+ 25335 1
= 25336 25013
imp 25337 89
all 25338
imp 25339 89
= 25266 25335
imp 25341 89
all 25342
imp 25343 89
+ 1419 127
= 25280 25345
imp 25346 89
all 25347
imp 25348 89
+ 25345 1
= 25350 5
imp 25351 89
all 25352
imp 25353 89
imp 25354 25284
imp 25349 25355
+ 11631 51
+ 25357 1
= 25358 17
imp 25359 89
all 25360
imp 25361 89
= 25358 5
imp 25363 89
all 25364
imp 25365 89
imp 123 25366
imp 25362 25367
all 25368
+ 163 5
spec 140 25287 1908
spec 25369 25370 25371
spec 25356 22822 25372
= 162 161
imp 25374 89
all 25375
imp 25376 89
+ 1419 1
= 25378 1419
imp 25379 89
all 25380
imp 25381 89
+ 1419 5
= 25280 25383
imp 25384 89
all 25385
imp 25386 89
imp 283 25387
imp 25382 25388
+ 11631 1
= 25390 11631
imp 25391 89
all 25392
imp 25393 89
+ 11631 17
+ 25395 1
+ 11631 5
= 25396 25397
imp 25398 89
all 25399
imp 25400 89
imp 123 25401
imp 25394 25402
all 25403
+ 17053 1
= 25405 127
imp 25406 89
all 25407
imp 25408 89
+ 17053 17
+ 25410 1
= 25411 150
imp 25412 89
all 25413
imp 25414 89
imp 123 25415
imp 25409 25416
all 25417
all 25418
spec 159 163 1908
spec 25419 163 25420
spec 25404 51 25421
spec 25389 5 25422
spec 107 163 1908
mp 25377 25423 25424
mp 279 25425 1908
mp 25344 25373 25426
= 25370 22822
= 25335 1
imp 25429 25354
spec 125 25370 1908
spec 25430 22822 25431
+ 5 3818
= 1 25013
= 25013 1
* 6783 5
* 16013 17
= 25437 1
+ 1446 163
+ 5996 161
= 25440 1
+ 5 163
+ 17 161
= 25443 25
refl 25442
law 25445
subst 25444 163 3818 3929 25446
= 25440 6746
refl 25439
law 25449
subst 25448 1446 5 6001 25450
subst 25441 25442 25433 25447 25451
* 16013 1
+ 55 558
= 25453 25454
spec 2308 127 2309
spec 25455 5 25456
subst 25438 25439 25433 25452 25457
= 25013 265
= 939 1
= 1 6792
= 6792 1
s 22293
+ 142 0
s 25464
= 25465 208
refl 25463
law 25467
subst 25466 22293 127 22295 25468
addS 127 0
law 25470
subst 25462 25463 412 25469 25471
refl 6790
law 25473
subst 25461 6790 412 25472 25474
subst 25460 6790 6783 6795 25475
refl 22822
law 25477
subst 25459 412 6783 25476 25478
subst 25435 25436 25433 25458 25479
subst 25434 22822 25433 25480 25478
+ 3818 5
spec 3848 5 3849
= 25335 42
refl 25370
law 25485
subst 25484 163 3818 3929 25486
subst 25429 25482 25433 25483 25487
subst 25429 25433 22822 25481 25488
mp 25428 25432 25489
mp 25340 25427 25490
mp 25270 25334 25491
mp 25229 25264 25492
= 25237 556
imp 25494 89
all 25495
imp 25496 89
imp 136 25497
imp 16728 25498
= 23184 530
imp 25500 89
all 25501
imp 25502 89
imp 123 25503
imp 16738 25504
all 25505
= 23265 163
imp 25507 89
all 25508
imp 25509 89
imp 123 25510
imp 16753 25511
all 25512
all 25513
spec 172 412 1908
spec 25514 17 25515
spec 25506 5 25516
spec 25499 1 25517
mp 944 25518 1908
mp 123 25519 1908
mp 25018 25493 25520
intro 25521
intro 25522
intro 25523
gen 25524
gen 25525
gen 25526
gen 25527
mp 957 25225 25528
intro 25529
imp 1206 814
imp 17709 25531
imp 505 25532
spec 928 5 1908
spec 25533 1 25534
mp 484 25535 1908
spec 2020 5 2021
mp 933 25537 1908
mp 1620 25538 21190
intro 25539
mp 924 25536 25540
spec 24679 1 24680
mp 201 25542 1908
mp 202 25541 25543
intro 25544
intro 25545
intro 25546
gen 25547
gen 25548
mp 938 25530 25549
intro 25550
mp 810 1908 1908
intro 25552
intro 25553
mp 812 1908 25554
intro 25555
dne 25556
spec 809 5 25557
mp 484 25558 1908
mp 924 25559 1908
mp 119 1908 25560
intro 25561
intro 25562
intro 25563
intro 25564
gen 25565
gen 25566
mp 929 25551 25567
intro 25568
= 881 183
imp 25570 89
all 25571
imp 25572 89
s 183
+ 25574 1
= 25575 875
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 25573 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 922 25585
all 25586
= 881 0
imp 25588 89
all 25589
imp 25590 89
= 275 875
imp 25592 89
all 25593
imp 25594 89
imp 25595 89
imp 25591 25596
imp 25597 89
imp 25598 89
all 25599
imp 25600 89
ind 922
spec 25599 0 1908
mp 868 25603 1908
intro 25604
mp 25601 25602 25605
= 881 939
imp 25607 89
all 25608
imp 25609 89
s 939
+ 25611 1
= 25612 875
imp 25613 89
all 25614
imp 25615 89
imp 25616 89
imp 25610 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 987 25622
spec 918 5 1908
spec 25623 1 25624
mp 900 25625 1908
mp 916 1908 25626
intro 25627
gen 25628
mp 921 1908 25629
intro 25630
dne 25631
intro 25632
gen 25633
mp 25587 25606 25634
mp 923 25569 25635
intro 25636
= 24948 183
imp 25638 89
all 25639
imp 25640 89
s 6
* 25642 25642
= 25575 25643
imp 25644 89
all 25645
imp 25646 89
imp 25647 89
imp 25641 25648
imp 25649 89
spec 914 208 1908
* 25574 25574
= 7 25652
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
imp 24961 25657
imp 25658 89
= 8 1594
imp 25660 89
all 25661
imp 25662 89
= 875 1
imp 25663 25664
imp 24961 25665
spec 229 24964 1908
spec 25666 6 25667
= 906 5
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
= 8 412
imp 25674 89
all 25675
imp 25676 89
imp 25673 25677
spec 871 6 1908
spec 25678 24964 25679
mp 25580 25680 1908
mp 25641 25668 25681
mp 897 1908 1908
intro 25683
intro 25684
mp 899 1908 25685
intro 25686
dne 25687
mp 897 25682 25688
spec 888 208 1908
subst 25659 24964 6 25689 25690
mp 25650 25651 25691
intro 25692
mp 916 1908 25693
intro 25694
spec 914 1 1908
= 25 183
imp 25697 89
all 25698
imp 25699 89
imp 136 3793
imp 975 25701
= 3730 17
imp 25703 89
all 25704
imp 25705 89
imp 123 24735
imp 25706 25707
all 25708
spec 140 252 1908
spec 25709 5 25710
spec 25702 6 25711
mp 893 25712 25107
spec 117 5 1908
mp 25700 25713 25714
mp 25573 1908 25715
mp 25579 25716 1908
intro 25717
mp 25582 25696 25718
intro 25719
mp 916 1908 25720
intro 25721
mp 25580 25695 25722
intro 25723
dne 25724
intro 25725
gen 25726
gen 25727
mp 919 25637 25728
intro 25729
spec 107 252 1908
mp 885 1908 25731
spec 879 1 1908
mp 879 25732 25733
intro 25734
gen 25735
mp 889 25730 25736
intro 25737
s 252
+ 25739 5924
= 25740 24964
spec 877 5924 1908
+ 873 4442
= 25743 1
+ 1 252
+ 1 25745
+ 51 25746
= 1 875
* 275 275
* 2304 2304
= 25750 1
+ 275 25745
spec 4208 1 4209
spec 4207 25745 25753
* 1 275
+ 9994 25755
* 51 2304
* 5 2304
+ 25757 25758
= 25759 1
+ 275 25755
+ 2304 25758
= 25762 4205
= 25758 1
+ 52 252
+ 5956 250
+ 1 250
= 25766 25767
refl 25765
law 25769
subst 25768 52 1 5962 25770
spec 5974 1 5975
subst 25764 25765 25745 25771 25772
refl 25761
law 25774
subst 25763 25755 25745 25773 25775
+ 1 25758
= 25759 25777
= 25757 1
+ 861 1446
= 25780 1
+ 51 55
+ 51 1446
= 25783 275
refl 25782
law 25785
subst 25784 55 1 5934 25786
= 25780 5938
refl 9995
law 25789
subst 25788 861 51 9989 25790
subst 25781 25782 275 25787 25791
spec 9996 1 9997
subst 25779 9995 275 25792 25793
refl 25756
law 25795
subst 25778 9994 275 25794 25796
subst 25760 25761 25752 25776 25797
spec 2308 1 2309
spec 2307 275 25799
subst 25751 25756 25752 25798 25800
subst 25751 25752 25747 25754 25801
* 275 208
* 2304 6
= 25804 2305
refl 25803
law 25806
subst 25805 208 275 25173 25807
* 1 6
= 875 25809
refl 24964
law 25811
subst 25810 208 275 25173 25812
subst 25664 25803 25749 25808 25813
subst 25664 25749 25747 25802 25814
subst 25748 24964 25747 25815 25812
+ 51 252
+ 25817 5924
+ 51 250
+ 25819 4442
= 25820 1
+ 252 5924
+ 51 25822
+ 250 4442
+ 51 25824
= 25825 275
= 25824 1
+ 252 1
+ 1 25828
+ 250 5
+ 5 25830
= 25831 8
= 881 25767
spec 15 252 1908
spec 25833 1 25834
refl 25829
law 25836
subst 25832 25828 25745 25835 25837
+ 250 8
+ 5 881
= 25839 25840
+ 5 971
= 4482 25842
all 25843
spec 34 252 1908
spec 25844 1 25845
spec 25841 1 25846
subst 25827 25829 25746 25838 25847
refl 25823
law 25849
subst 25826 25822 25746 25848 25850
+ 25819 1
+ 51 881
= 25852 25853
spec 4208 252 4209
spec 25854 5924 25855
subst 25821 25823 25747 25851 25856
= 25743 4443
= 873 1
+ 252 51
spec 25833 51 25834
+ 250 51
= 1 25862
= 25862 1
+ 252 0
s 25865
+ 250 0
s 25867
= 25868 208
add0 252
law 25870
refl 25866
law 25872
subst 25869 25865 252 25871 25873
addS 252 0
law 25875
subst 25864 25866 25739 25874 25876
refl 25860
law 25878
subst 25863 25860 25739 25877 25879
subst 25859 25860 25817 25861 25880
refl 25740
law 25882
subst 25858 25739 25817 25881 25883
subst 25744 25818 25747 25857 25884
subst 25744 25747 24964 25816 25885
mp 25741 25742 25886
intro 25887
gen 25888
mp 880 25738 25889
intro 25890
mp 201 1908 23324
intro 25892
dne 25893
intro 25894
gen 25895
gen 25896
mp 872 25891 25897
intro 25898
+ 246 0
= 25900 0
spec 858 0 1908
= 25900 1
+ 0 0
add0 0
law 25905
= 25900 3514
refl 25900
law 25908
subst 25907 246 0 16996 25909
subst 25903 25904 0 25906 25910
mp 25901 25902 25911
intro 25912
mp 860 1908 25913
= 2317 861
spec 863 0 1908
= 2317 1
subst 25917 51 861 19106 2321
mp 25915 25916 25918
intro 25919
mp 865 25914 25920
intro 25921
mp 868 25899 25922
intro 25923
= 533 127
imp 25925 89
all 25926
imp 25927 89
= 17350 17
spec 25926 59 1908
= 17254 1
* 1422 5
= 25932 1
= 25932 64
refl 4905
law 25935
subst 25934 556 127 1908 25936
subst 25933 456 17 1908 25937
= 1 25932
spec 19621 1 19622
subst 25939 4905 17350 25940 25936
subst 25931 4905 17 25938 25941
mp 25929 25930 25942
intro 25943
mp 25928 1908 25944
intro 25945
gen 25946
mp 496 1908 25947
intro 25948
dne 25949
mp 19047 1908 25950
intro 25951
gen 25952
mp 496 1908 25953
intro 25954
dne 25955
intro 25956
intro 25957
gen 25958
gen 25959
gen 25960
mp 855 25924 25961
intro 25962
spec 826 1 1908
mp 802 25964 1908
mp 814 25965 1908
imp 434 89
imp 802 25967
imp 25968 89
imp 25969 89
imp 329 25970
imp 25971 89
imp 25972 89
all 25973
imp 25974 89
spec 25973 1 1908
spec 836 5 24660
mp 806 25977 1908
spec 2709 5 2710
spec 18038 5 18043
mp 352 25980 18045
mp 933 25981 1908
mp 279 25979 25982
mp 20842 25983 5045
intro 25984
mp 834 25978 25985
mp 206 25986 17914
intro 25987
mp 2708 17873 25988
mp 283 24207 25989
mp 2019 25990 24213
mp 802 1908 25991
spec 225 1 1908
spec 224 5 25993
mp 834 5038 25985
mp 219 25994 25995
mp 815 25996 1908
mp 618 25992 25997
intro 25998
mp 841 3169 25999
intro 26000
mp 844 25976 26001
intro 26002
intro 26003
mp 815 1908 1908
intro 26005
intro 26006
mp 817 1908 26007
intro 26008
dne 26009
mp 815 26004 26010
intro 26011
mp 771 1908 1908
intro 26013
intro 26014
mp 817 1908 26015
intro 26016
dne 26017
mp 771 26012 26018
intro 26019
mp 818 1908 1908
intro 26021
intro 26022
mp 820 1908 26023
intro 26024
dne 26025
mp 818 26020 26026
intro 26027
mp 820 1908 3171
intro 26029
dne 26030
mp 806 26028 26031
intro 26032
mp 821 26033 1908
mp 25975 1908 26034
intro 26035
gen 26036
mp 823 25966 26037
intro 26038
dne 26039
intro 26040
intro 26041
gen 26042
mp 850 25963 26043
intro 26044
mp 206 1908 5069
intro 26046
intro 26047
intro 26048
gen 26049
gen 26050
mp 838 26045 26051
intro 26052
= 1 1449
refl 48
law 26055
subst 26054 48 5 1908 26056
subst 1205 48 0 19265 26057
mp 306 1908 26058
intro 26059
gen 26060
mp 830 1908 26061
intro 26062
dne 26063
intro 26064
gen 26065
mp 833 26053 26066
intro 26067
imp 1011 89
imp 26069 89
imp 771 26070
imp 26071 89
imp 26072 89
imp 329 26073
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
spec 26076 1 1908
mp 815 26013 1908
intro 26080
mp 818 3169 26081
intro 26082
mp 821 26079 26083
intro 26084
mp 26078 1908 26085
intro 26086
dne 26087
intro 26088
intro 26089
gen 26090
mp 810 2023 26091
intro 26092
mp 813 1908 26093
intro 26094
dne 26095
intro 26096
intro 26097
gen 26098
mp 827 26068 26099
intro 26100
+ 17 51
+ 26102 1
= 26103 25151
imp 26104 89
all 26105
imp 26106 89
= 5634 18
imp 26108 89
all 26109
imp 26110 89
= 143 17
imp 26112 89
all 26113
imp 26114 89
imp 26111 26115
all 26116
spec 181 5 1908
spec 26117 1 26118
spec 179 51 26119
= 184 25151
imp 26121 89
all 26122
imp 26123 89
= 26103 183
imp 26125 89
all 26126
imp 26127 89
+ 6790 1
= 26129 412
imp 26130 89
all 26131
imp 26132 89
= 26129 5
imp 26134 89
all 26135
imp 26136 89
imp 17693 26137
imp 26133 26138
+ 6792 1
= 26140 17
imp 26141 89
all 26142
imp 26143 89
= 26140 5
imp 26145 89
all 26146
imp 26147 89
imp 123 26148
imp 26144 26149
all 26150
spec 140 25151 1908
spec 26151 6 26152
spec 26139 6802 26153
= 25151 6
= 26102 1
imp 26156 26137
spec 125 25151 1908
spec 26157 6 26158
= 1 183
= 183 1
spec 4663 51 4664
= 1 26102
+ 17 0
s 26164
= 26165 208
refl 25155
law 26167
subst 26166 19259 5 19261 26168
addS 5 0
law 26170
subst 26156 25155 6 26169 26171
refl 25151
law 26173
subst 26163 25151 6 26172 26174
subst 26161 25151 2304 26162 26175
refl 6
law 26177
subst 26160 6 2304 26176 26178
subst 26156 2304 6 26179 26162
mp 26155 26159 26180
mp 26128 26154 26181
= 7 25151
imp 26183 89
all 26184
imp 26185 89
spec 24618 6802 24623
mp 188 26187 1908
= 208 6802
spec 25144 6802 25145
subst 25152 6802 275 25150 25164
subst 25143 275 6802 26191 25173
mp 26189 26190 26192
mp 26186 26188 26193
mp 26124 26182 26194
mp 26107 26120 26195
intro 26196
gen 26197
gen 26198
mp 798 26101 26199
intro 26200
= 18154 249
imp 26202 89
all 26203
imp 26204 89
= 20921 250
spec 26203 252 1908
= 252 249
subst 21013 70 5 1908 21015
subst 26208 5 70 26209 3803
= 1 18808
subst 26211 20923 20926 21010 21007
subst 20928 20926 20923 26212 20993
subst 20928 20923 250 26210 26213
mp 26206 26207 26214
intro 26215
mp 26205 1908 26216
intro 26217
gen 26218
mp 483 1908 26219
intro 26220
dne 26221
intro 26222
gen 26223
gen 26224
mp 795 26201 26225
intro 26226
+ 726 368
= 26228 664
imp 26229 89
all 26230
imp 26231 89
imp 26232 89
all 26233
imp 26234 89
spec 672 17 1908
+ 17 368
= 26237 664
imp 26238 89
all 26239
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
+ 2532 368
+ 17 370
= 26245 26246
imp 26247 89
all 26248
imp 26249 89
imp 26250 89
all 26251
imp 26252 89
+ 1796 368
= 26254 400
imp 26255 89
all 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
+ 1795 368
= 26262 400
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
+ 2356 368
= 26270 400
imp 26271 89
all 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
= 26262 26246
imp 26278 89
all 26279
imp 26280 89
imp 26281 89
all 26282
imp 26283 89
+ 51 17
+ 26285 370
= 26245 26286
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
all 26291
imp 26292 89
imp 26284 26293
imp 26277 26294
+ 2650 368
= 26296 400
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
all 26301
imp 26302 89
+ 127 368
= 26304 26246
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
all 26309
imp 26310 89
+ 3434 368
= 26312 26286
imp 26313 89
all 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
imp 26311 26319
imp 26303 26320
all 26321
+ 2674 368
+ 142 370
= 26323 26324
imp 26325 89
all 26326
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
+ 2674 127
+ 26332 368
+ 148 370
= 26333 26334
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
imp 26311 26341
imp 26331 26342
all 26343
all 26344
+ 529 368
= 26346 26324
imp 26347 89
all 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
+ 709 368
= 26354 26334
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
imp 26311 26361
imp 26353 26362
all 26363
all 26364
all 26365
spec 724 367 1908
spec 26366 726 26367
spec 26345 51 26368
spec 26322 260 26369
spec 26295 51 26370
spec 408 142 1908
mp 5271 26372 1908
mp 26269 26371 26373
spec 408 127 1908
mp 5298 26375 1908
mp 26261 26374 26376
subst 26253 2279 338 2716 26377
subst 26244 727 249 1908 26378
mp 26235 26236 26379
intro 26380
mp 5298 26381 5300
intro 26382
mp 5271 26383 5273
intro 26384
dne 26385
intro 26386
mp 317 26387 5362
mp 778 1908 26388
intro 26389
mp 207 26390 5371
intro 26391
dne 26392
intro 26393
mp 775 26394 5376
mp 778 1908 26395
intro 26396
= 51 338
spec 2020 338 2021
mp 387 26399 3522
spec 738 338 1908
imp 352 5417
imp 26402 89
spec 2775 1 1908
+ 1535 0
= 1 26405
= 26405 1
+ 5924 0
add0 5924
law 26409
= 26405 3514
refl 354
law 26412
subst 26411 353 5924 5950 26413
subst 26407 26408 5924 26410 26414
subst 26406 354 5924 26415 26413
subst 5926 5924 354 26416 5950
subst 5926 354 529 1908 26417
mp 2763 26404 26418
intro 26419
intro 26420
mp 5416 16488 1908
intro 26422
mp 26403 26421 26423
mp 2777 1908 26424
intro 26425
gen 26426
mp 5418 1908 26427
intro 26428
dne 26429
intro 26430
mp 5419 1908 1908
intro 26432
intro 26433
mp 5421 1908 26434
intro 26435
dne 26436
mp 5419 26431 26437
intro 26438
mp 5421 1908 16508
intro 26440
dne 26441
mp 352 26439 26442
intro 26443
mp 5423 1908 1908
intro 26445
intro 26446
mp 5425 1908 26447
intro 26448
dne 26449
mp 352 26450 2718
mp 5422 26444 26451
mp 2766 26401 26452
imp 352 1551
imp 26454 89
spec 2764 1 1908
subst 5926 354 142 1908 26417
mp 2754 26456 26457
intro 26458
intro 26459
mp 1550 16488 1908
intro 26461
mp 26455 26460 26462
mp 2766 1908 26463
intro 26464
gen 26465
mp 1552 1908 26466
intro 26467
dne 26468
intro 26469
mp 1553 1908 1908
intro 26471
intro 26472
mp 1555 1908 26473
intro 26474
dne 26475
mp 1553 26470 26476
intro 26477
mp 1555 1908 16508
intro 26479
dne 26480
mp 352 26478 26481
intro 26482
mp 1557 1908 1908
intro 26484
intro 26485
mp 1559 1908 26486
intro 26487
dne 26488
mp 352 26489 2718
mp 1556 26483 26490
mp 2757 26453 26491
subst 1027 338 51 26492 2715
mp 26398 26400 26493
intro 26494
mp 1560 26495 5440
intro 26496
mp 5426 26497 5428
intro 26498
dne 26499
mp 778 1908 26500
intro 26501
mp 207 5388 26502
intro 26503
dne 26504
mp 778 1908 26505
intro 26506
mp 834 26397 26507
intro 26508
dne 26509
intro 26510
mp 343 26511 5495
intro 26512
mp 5082 26513 5529
intro 26514
intro 26515
intro 26516
intro 26517
gen 26518
gen 26519
gen 26520
gen 26521
gen 26522
mp 787 26227 26523
intro 26524
= 5582 711
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
+ 5581 691
= 710 26533
imp 26534 89
all 26535
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
+ 12164 2897
+ 6246 2898
= 26541 26542
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
+ 6246 2897
= 26550 17036
imp 26551 89
all 26552
imp 26553 89
imp 26554 89
all 26555
imp 26556 89
= 26541 17036
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 26557 26564
imp 26549 26565
+ 2035 529
+ 26567 15732
= 26568 17055
imp 26569 89
all 26570
imp 26571 89
imp 26572 89
all 26573
imp 26574 89
= 26568 17064
imp 26576 89
all 26577
imp 26578 89
imp 26579 89
all 26580
imp 26581 89
imp 17071 26582
imp 26575 26583
all 26584
spec 17112 150 17113
spec 26585 18 26586
spec 26566 25 26587
+ 5146 2897
+ 3414 2898
= 26589 26590
imp 26591 89
all 26592
imp 26593 89
imp 26594 89
all 26595
imp 26596 89
imp 5550 26597
+ 15990 15732
+ 588 15733
= 26599 26600
imp 26601 89
all 26602
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
imp 17134 26607
all 26608
+ 148 17082
+ 588 17084
= 26610 26611
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 17092 26618
all 26619
all 26620
spec 686 142 1908
spec 26621 127 26622
spec 26609 17 26623
spec 26598 5 26624
mp 699 26625 1908
mp 26540 26588 26626
+ 528 2897
+ 532 2898
= 26628 26629
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
all 26634
imp 26635 89
imp 17172 26636
+ 17 529
+ 26638 15732
+ 532 15733
= 26639 26640
imp 26641 89
all 26642
imp 26643 89
imp 26644 89
all 26645
imp 26646 89
imp 17190 26647
all 26648
+ 528 17082
+ 532 17084
= 26650 26651
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 17092 26658
all 26659
all 26660
spec 583 142 1908
spec 26661 5 26662
spec 26649 1 26663
spec 26637 17 26664
mp 708 26665 1908
mp 26532 26627 26666
intro 26667
intro 26668
gen 26669
gen 26670
gen 26671
gen 26672
gen 26673
mp 725 26525 26674
intro 26675
= 5579 26533
imp 26677 89
all 26678
imp 26679 89
spec 26547 5 1908
spec 26678 1 1908
+ 542 17
+ 5551 127
= 26684 1
+ 543 17
+ 5562 127
= 26687 1
= 1 5582
subst 26689 675 5584 5654 5651
+ 5588 17
+ 17328 127
= 26692 1
+ 3042 588
+ 5590 5581
= 26695 5591
refl 26694
law 26697
subst 26696 588 532 5649 26698
+ 17328 1
+ 5590 143
= 26700 26701
+ 17556 1
+ 17555 8
= 26703 26704
all 26705
spec 23 3042 1908
spec 26706 127 26707
spec 26702 17 26708
subst 26693 26694 5584 26699 26709
= 26687 16083
refl 26686
law 26712
subst 26711 543 5588 5613 26713
subst 26688 26691 5584 26710 26714
subst 26688 5584 675 26690 26715
= 26684 16083
refl 26683
law 26718
subst 26717 542 543 1908 26719
subst 26685 26686 675 26716 26720
= 1 26684
+ 5665 17
+ 17388 127
= 26724 1
+ 5657 148
+ 5662 709
= 26727 5667
refl 26726
law 26729
subst 26728 148 528 5701 26730
+ 17388 1
+ 5662 5678
= 26732 26733
+ 17606 1
+ 17605 8
= 26735 26736
all 26737
spec 23 5657 1908
spec 26738 142 26739
spec 26734 17 26740
subst 26725 26726 5658 26731 26741
subst 26717 542 5665 5714 26719
subst 26685 26723 5658 26742 26743
subst 26722 26683 5658 26744 26719
subst 5580 5658 26683 26745 5706
subst 5580 26683 675 26721 26746
mp 676 26682 26747
intro 26748
mp 26680 26681 26749
intro 26750
mp 26549 1908 26751
intro 26752
gen 26753
mp 546 1908 26754
intro 26755
dne 26756
mp 26540 1908 26757
intro 26758
gen 26759
mp 549 1908 26760
intro 26761
dne 26762
intro 26763
gen 26764
gen 26765
gen 26766
gen 26767
mp 687 26676 26768
intro 26769
+ 1535 1
= 26771 17
imp 26772 89
imp 342 26773
imp 26774 89
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
spec 447 1 1908
spec 446 338 26781
mp 352 26782 2718
= 24332 367
imp 26784 89
all 26785
imp 26786 89
= 383 367
imp 26788 89
all 26789
imp 26790 89
+ 51 368
= 26792 664
imp 26793 89
all 26794
imp 26795 89
imp 26796 89
all 26797
imp 26798 89
= 26792 26246
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
all 26804
imp 26805 89
= 7 367
imp 26807 89
all 26808
imp 26809 89
imp 26810 381
imp 26791 26811
imp 26806 26812
= 184 367
imp 26814 89
all 26815
imp 26816 89
imp 26810 119
imp 26817 26818
imp 26311 26819
all 26820
spec 640 367 1908
spec 26821 51 26822
spec 26813 338 26823
+ 726 370
= 26792 26825
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
all 26830
imp 26831 89
+ 1796 370
= 26792 26833
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
all 26838
imp 26839 89
= 26254 26246
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 26847 26806
imp 26840 26848
+ 127 370
= 26792 26850
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
all 26855
imp 26856 89
imp 26311 26806
imp 26857 26858
all 26859
+ 142 368
= 26861 26850
imp 26862 89
all 26863
imp 26864 89
imp 26865 89
all 26866
imp 26867 89
= 26861 26246
imp 26869 89
all 26870
imp 26871 89
imp 26872 89
all 26873
imp 26874 89
imp 26311 26875
imp 26868 26876
all 26877
all 26878
spec 662 367 1908
spec 26879 51 26880
spec 26860 249 26881
spec 26849 338 26882
= 26228 400
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
all 26888
imp 26889 89
= 26237 26833
imp 26891 89
all 26892
imp 26893 89
imp 26894 89
all 26895
imp 26896 89
imp 26847 26897
= 26237 26850
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
all 26903
imp 26904 89
imp 26311 26905
all 26906
spec 578 367 1908
spec 26907 249 26908
spec 26898 51 26909
spec 408 17 1908
mp 1573 26911 1908
mp 26890 26910 26912
mp 26832 26883 26913
mp 26235 26914 1908
mp 26799 26824 26915
+ 338 338
= 26917 367
spec 26789 338 1908
= 26917 1
+ 2279 338
= 26921 4202
refl 26921
law 26923
subst 26922 338 2279 2330 26924
+ 1 338
= 26917 26926
refl 26917
law 26928
subst 26927 338 2279 2330 26929
subst 26920 26921 24359 26925 26930
subst 26920 24359 4022 24360 26931
subst 26920 4022 367 6311 26932
mp 26918 26919 26933
intro 26934
mp 26791 26916 26935
= 24351 367
spec 26785 51 1908
subst 24354 4022 367 6311 24410
mp 26937 26938 26939
intro 26940
mp 26787 26936 26941
mp 26398 26400 26942
intro 26943
+ 2144 1
= 26945 127
imp 26946 89
imp 342 26947
imp 26948 89
imp 26949 770
= 26771 142
imp 26951 89
imp 342 26952
imp 26953 89
imp 26954 3485
all 26955
imp 449 2602
= 457 688
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
imp 434 26962
imp 26963 89
imp 455 26964
imp 26965 89
imp 26957 26966
imp 26967 89
imp 22261 26968
all 26969
all 26970
spec 472 17 1908
spec 26971 338 26972
spec 26956 5 26973
spec 26950 1 26974
mp 26775 26975 1908
subst 770 1 51 1908 26976
mp 1573 26944 26977
intro 26978
mp 342 16988 1908
mp 207 26980 1908
mp 317 26979 26981
mp 89 1908 26982
intro 26983
+ 0 368
= 26985 664
imp 26986 89
all 26987
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
= 26985 26246
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
all 26997
imp 26998 89
imp 26810 347
imp 6304 27000
imp 26999 27001
spec 26821 0 26822
spec 27002 338 27003
= 26985 26825
imp 27005 89
all 27006
imp 27007 89
imp 27008 89
all 27009
imp 27010 89
= 26985 26833
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
all 27016
imp 27017 89
imp 26847 26999
imp 27018 27019
= 26985 26850
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
all 27025
imp 27026 89
imp 26311 26999
imp 27027 27028
all 27029
spec 26879 0 26880
spec 27030 249 27031
spec 27020 338 27032
= 26228 371
imp 27034 89
all 27035
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
spec 26898 0 26909
spec 379 17 1908
mp 1619 27042 1908
mp 27040 27041 27043
mp 27011 27033 27044
mp 26235 27045 1908
mp 26992 27004 27046
mp 6304 27047 6318
mp 26787 27048 26941
mp 2707 2719 27049
intro 27050
subst 770 1 0 1908 26976
mp 1619 27051 27052
mp 89 1908 27053
intro 27054
mp 207 26984 27055
intro 27056
dne 27057
intro 27058
mp 26772 1908 1908
intro 27060
intro 27061
mp 26774 1908 27062
intro 27063
dne 27064
mp 26772 27059 27065
intro 27066
mp 26774 1908 3688
intro 27068
dne 27069
mp 342 27067 27070
intro 27071
mp 26775 27072 1908
mp 89 1908 27073
intro 27074
gen 27075
mp 26777 1908 27076
intro 27077
dne 27078
mp 89 1908 27079
intro 27080
gen 27081
mp 26780 26783 27082
intro 27083
dne 27084
intro 27085
gen 27086
mp 673 26770 27087
intro 27088
= 690 23758
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
all 27094
imp 27095 89
= 5542 23766
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
all 27101
imp 27102 89
= 17127 23775
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
+ 2071 17082
+ 688 17084
= 27111 27112
imp 27113 89
all 27114
imp 27115 89
imp 27116 89
all 27117
imp 27118 89
* 2071 148
+ 2035 27120
= 27121 23775
imp 27122 89
all 27123
imp 27124 89
spec 27117 150 1908
* 2035 150
+ 688 27127
* 2035 25
+ 142 27129
= 27128 27130
spec 27123 25 1908
= 27121 1
+ 5568 2897
* 2071 142
+ 2035 27135
+ 27136 2375
= 27137 1
+ 529 2079
+ 27139 2897
+ 688 22605
+ 27141 2375
= 27142 1
+ 22164 2079
+ 688 2375
+ 27145 22605
= 27146 1
+ 23766 2079
+ 17183 22605
= 27149 1
+ 17555 142
+ 15790 27151
* 2071 150
+ 529 27153
= 1 27154
= 27154 1
+ 15790 17555
+ 142 27157
* 5 2071
+ 27159 18145
+ 529 27160
= 27161 1
+ 142 17555
+ 15790 27163
+ 529 18145
+ 27159 27165
+ 27159 1
= 27166 27167
spec 5680 17555 5681
refl 27164
law 27170
subst 27168 27163 27151 27169 27171
+ 529 27167
+ 27159 5678
= 27173 27174
spec 11684 15790 11685
spec 27175 17555 27176
subst 27162 27164 27152 27172 27177
= 27154 5678
= 27153 1
* 2035 42
* 2071 622
= 27182 1
+ 2898 2079
+ 15732 22605
= 27185 1
+ 15790 2079
+ 27159 22605
= 27188 27167
spec 18401 17 18402
refl 27187
law 27191
subst 27189 2079 17555 27190 27192
+ 1 22605
= 27185 27194
spec 18401 1 18402
refl 27184
law 27197
subst 27195 2898 15790 27196 27198
subst 27186 27187 27157 27193 27199
* 2367 8
+ 17082 17084
= 27201 27202
all 27203
spec 74 2035 1908
spec 27204 1 27205
spec 15735 17 27206
subst 27183 27184 27157 27200 27207
= 27153 15733
= 128 16083
spec 15 17 1908
spec 27210 1 27211
refl 27129
law 27213
subst 27209 25 42 27212 27214
subst 27180 27181 27157 27208 27215
refl 27130
law 27217
subst 27179 27129 27157 27216 27218
subst 27156 27158 27152 27178 27219
subst 27155 27130 27152 27220 27218
+ 15790 142
+ 27222 17555
+ 27159 529
+ 27224 18145
= 27225 1
+ 27224 1
= 27227 27174
* 17 2367
+ 27229 5
+ 27230 1
+ 27229 8
= 27231 27232
all 27233
spec 23 15790 1908
spec 27234 142 27235
spec 27228 17555 27236
subst 27226 27164 27152 27172 27237
+ 27222 2079
+ 27224 22605
= 27240 27227
refl 27239
law 27242
subst 27241 2079 17555 27190 27243
= 27149 27194
= 17183 1
+ 142 15790
spec 5680 15790 5681
= 17183 5678
refl 23766
law 27250
subst 27249 2898 15790 27196 27251
subst 27246 27247 27222 27248 27252
refl 27148
law 27254
subst 27245 23766 27222 27253 27255
subst 27150 27239 27223 27244 27256
subst 27150 27223 27152 27238 27257
subst 27150 27152 27130 27221 27258
= 27146 27194
refl 27144
law 27261
subst 27260 22164 23766 1908 27262
subst 27147 27148 27130 27259 27263
+ 17555 529
+ 23824 27265
= 1 27146
+ 23824 529
+ 27268 17555
* 17 2071
+ 27270 688
+ 27271 18145
= 27272 1
+ 529 17555
+ 23824 27274
+ 688 18145
+ 27270 27276
+ 27270 1
= 27277 27278
spec 11694 17555 11695
refl 27275
law 27281
subst 27279 27274 27265 27280 27282
+ 27271 1
+ 27270 2881
= 27284 27285
* 127 2367
+ 27287 5
+ 27288 1
+ 27287 8
= 27289 27290
all 27291
spec 23 23824 1908
spec 27292 529 27293
spec 27286 17555 27294
subst 27273 27275 27266 27283 27295
+ 27268 2079
+ 27271 22605
= 27298 27284
refl 27297
law 27300
subst 27299 2079 17555 27190 27301
= 27145 1
+ 529 23824
spec 11694 23824 11695
= 27145 2881
spec 18401 5 18402
refl 22164
law 27308
subst 27306 2897 23824 27307 27309
subst 27303 27304 27268 27305 27310
subst 27260 22164 27268 27311 27262
subst 27147 27297 27269 27302 27312
subst 27147 27269 27266 27296 27313
subst 27267 27144 27266 27314 27262
+ 27265 23824
+ 18145 688
+ 27317 27270
= 27318 1
+ 17555 27268
+ 18145 27278
+ 18145 1
+ 27270 27322
= 27321 27323
* 142 2367
+ 27325 8
+ 27325 1
+ 5 27327
= 27326 27328
all 27329
spec 34 17555 1908
spec 27330 23824 27331
spec 27324 529 27332
+ 17555 27304
+ 688 27270
+ 18145 27335
= 27336 27322
refl 27334
law 27338
subst 27337 27304 27268 27305 27339
+ 27317 1
+ 18145 2881
= 27341 27342
+ 27325 5
+ 27344 1
= 27345 27326
all 27346
spec 23 17555 1908
spec 27347 529 27348
spec 27343 23824 27349
subst 27319 27334 27320 27340 27350
subst 27319 27320 27266 27333 27351
+ 27265 2897
+ 27317 2375
= 27354 27341
refl 27353
law 27356
subst 27355 2897 23824 27307 27357
+ 1 2375
= 27142 27359
= 27141 1
= 27141 2881
refl 27139
law 27363
subst 27362 2079 17555 27190 27364
subst 27361 27274 27265 27280 27365
refl 27140
law 27367
subst 27360 27139 27265 27366 27368
subst 27143 27353 27316 27358 27369
subst 27143 27316 27266 27352 27370
subst 27143 27266 27144 27315 27371
subst 27143 27144 27130 27264 27372
= 27137 27359
refl 27134
law 27375
subst 27374 5568 27139 1908 27376
subst 27138 27140 27130 27373 27377
+ 17605 688
+ 23824 27379
= 1 27137
+ 27379 23824
* 142 2071
+ 27383 2035
+ 27384 27270
= 27385 1
+ 23824 688
+ 17605 27387
+ 27383 27278
+ 27383 1
+ 27270 27390
= 27389 27391
* 529 2367
+ 27393 8
+ 27393 1
+ 5 27395
= 27394 27396
all 27397
spec 34 17605 1908
spec 27398 23824 27399
spec 27392 688 27400
+ 688 23824
+ 17605 27402
+ 2035 27270
+ 27383 27404
= 27405 27390
+ 1 2035
= 12395 27407
spec 15 688 1908
spec 27408 23824 27409
refl 27403
law 27411
subst 27406 27402 27387 27410 27412
+ 27384 1
+ 27383 12395
= 27414 27415
+ 27393 5
+ 27417 1
= 27418 27394
all 27419
spec 23 17605 1908
spec 27420 688 27421
spec 27416 23824 27422
subst 27386 27403 27388 27413 27423
subst 27386 27388 27380 27401 27424
+ 27379 2897
+ 27384 2375
= 27427 27414
refl 27426
law 27429
subst 27428 2897 23824 27307 27430
= 27136 1
+ 688 17605
spec 27408 17605 27409
= 27136 12395
spec 18401 127 18402
refl 5568
law 27437
subst 27435 5567 17605 27436 27438
subst 27432 27433 27379 27434 27439
subst 27374 5568 27379 27440 27376
subst 27138 27426 27382 27431 27441
subst 27138 27382 27380 27425 27442
subst 27381 27134 27380 27443 27376
+ 23824 17605
+ 688 27445
+ 27270 27383
+ 2035 27447
= 27448 1
+ 23824 27433
+ 2035 27383
+ 27270 27451
= 27452 27278
refl 27450
law 27454
subst 27453 27433 27379 27434 27455
+ 2035 27278
+ 27270 12395
= 27457 27458
+ 2071 8
+ 5 16069
= 27460 27461
all 27462
spec 34 688 1908
spec 27463 23824 27464
spec 27459 17605 27465
subst 27449 27450 27380 27456 27466
= 27121 12395
= 27120 1
* 2035 622
* 2071 528
= 27471 1
+ 2897 5567
+ 2375 27135
= 27474 1
+ 23824 5567
+ 27270 27135
= 27477 27278
refl 27476
law 27479
subst 27478 5567 17605 27436 27480
+ 1 27135
= 27474 27482
refl 27473
law 27484
subst 27483 2897 23824 27307 27485
subst 27475 27476 27445 27481 27486
* 2071 25
+ 2375 15733
= 27488 27489
spec 27204 5 27205
spec 27490 127 27491
subst 27472 27473 27445 27487 27492
= 27120 15733
refl 27127
law 27495
subst 27494 150 622 9790 27496
subst 27469 27470 27445 27493 27497
refl 27128
law 27499
subst 27468 27127 27445 27498 27500
subst 27133 27446 27380 27467 27501
subst 27133 27380 27134 27444 27502
subst 27133 27134 27130 27378 27503
mp 27131 27132 27504
intro 27505
mp 27125 27126 27506
intro 27507
mp 27119 1908 27508
intro 27509
gen 27510
mp 23769 1908 27511
intro 27512
dne 27513
mp 27110 1908 27514
intro 27515
gen 27516
mp 23772 1908 27517
intro 27518
dne 27519
mp 27103 1908 27520
intro 27521
gen 27522
mp 546 1908 27523
intro 27524
dne 27525
mp 27096 1908 27526
intro 27527
gen 27528
mp 549 1908 27529
intro 27530
dne 27531
intro 27532
intro 27533
gen 27534
gen 27535
gen 27536
gen 27537
mp 663 27089 27538
intro 27539
+ 5 142
= 980 27541
imp 27542 89
all 27543
imp 27544 89
imp 27545 136
imp 657 27546
+ 5 529
= 184 27548
imp 27549 89
all 27550
imp 27551 89
imp 27552 123
imp 708 27553
all 27554
spec 630 17 1908
spec 27555 5 27556
spec 27547 1 27557
mp 566 27558 1908
= 128 622
imp 27560 89
all 27561
imp 27562 89
imp 17802 17693
imp 6058 27564
spec 24621 17 24622
spec 27565 42 27566
mp 635 27567 1908
spec 27561 1 1908
mp 4663 27569 27212
intro 27570
mp 27563 27568 27571
mp 626 27559 27572
mp 123 5029 27573
= 7 532
imp 27575 89
all 27576
imp 27577 89
= 184 27541
imp 27579 89
all 27580
imp 27581 89
imp 27582 123
imp 650 27583
spec 27555 1 27556
spec 27584 5 27585
+ 17 530
= 27587 22146
imp 27588 89
all 27589
imp 27590 89
imp 27591 89
all 27592
imp 27593 89
imp 657 27594
= 22220 23758
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
imp 708 27602
all 27603
spec 578 17 1908
spec 27604 5 27605
spec 27595 1 27606
mp 566 27607 1908
mp 575 27586 27608
= 128 532
imp 27610 89
all 27611
imp 27612 89
spec 17804 4656 17805
mp 434 27614 1908
= 18 4656
spec 27611 5 1908
spec 27210 5 27211
mp 27616 27617 27618
intro 27619
mp 27613 27615 27620
mp 27578 27609 27621
mp 219 27574 27622
intro 27623
intro 27624
intro 27625
gen 27626
gen 27627
gen 27628
mp 641 27540 27629
intro 27630
+ 622 1
= 27632 17
imp 27633 89
all 27634
imp 27635 89
= 980 528
imp 27637 89
all 27638
imp 27639 89
= 10684 5
imp 27641 89
all 27642
imp 27643 89
imp 27644 17693
imp 27640 27645
spec 24621 42 24622
spec 27646 5 27647
mp 626 27648 1908
imp 201 27644
imp 650 27650
+ 26638 1
= 27652 5
imp 27653 89
all 27654
imp 27655 89
imp 201 27656
imp 708 27657
all 27658
spec 613 17 1908
spec 27659 1 27660
spec 27651 5 27661
mp 575 27662 27608
mp 618 27663 6077
mp 27636 27649 27664
mp 25057 25058 27665
intro 27666
dne 27667
intro 27668
intro 27669
gen 27670
gen 27671
gen 27672
mp 631 27631 27673
intro 27674
imp 6073 5025
spec 221 5 1908
spec 27676 1 27677
mp 215 27678 1908
mp 219 25994 27679
imp 1205 136
spec 125 5 1908
spec 27681 1 27682
subst 807 1 5 1908 2031
mp 119 27683 27684
mp 123 1908 27685
intro 27686
mp 815 27680 27687
intro 27688
gen 27689
gen 27690
mp 621 27675 27691
intro 27692
= 128 412
imp 27694 89
all 27695
imp 27696 89
imp 17693 136
imp 27697 27698
imp 123 17802
imp 26115 27700
all 27701
spec 140 5 1908
spec 27702 6 27703
spec 27699 1 27704
mp 25700 27705 25714
mp 201 27706 1908
= 5630 17
imp 27708 89
all 27709
imp 27710 89
= 174 17
imp 27712 89
all 27713
imp 27714 89
= 5630 150
imp 27716 89
all 27717
imp 27718 89
+ 11614 1
= 27720 148
imp 27721 89
all 27722
imp 27723 89
= 149 5
imp 27725 89
all 27726
imp 27727 89
= 27720 5
imp 27729 89
all 27730
imp 27731 89
imp 27728 27732
imp 27724 27733
= 11700 17
imp 27735 89
all 27736
imp 27737 89
= 11700 5
imp 27739 89
all 27740
imp 27741 89
imp 123 27742
imp 27738 27743
all 27744
spec 140 532 1908
spec 27745 25 27746
spec 27734 5 27747
= 27720 5633
imp 27749 89
all 27750
imp 27751 89
imp 17951 27752
imp 24846 27753
+ 3414 1
= 27755 2226
imp 27756 89
all 27757
imp 27758 89
imp 123 27759
imp 24856 27760
all 27761
+ 5146 1
= 27763 150
imp 27764 89
all 27765
imp 27766 89
imp 123 27767
imp 24867 27768
all 27769
all 27770
spec 159 17 1908
spec 27771 17 27772
spec 27762 127 27773
spec 27754 1 27774
mp 18002 27775 18049
imp 207 17951
imp 19211 27777
spec 487 127 1908
spec 27778 1 27779
+ 148 533
= 542 27781
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 27788 21145
imp 21145 27788
imp 27790 89
imp 27789 27791
+ 3414 691
= 690 27793
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 19211
imp 19211 27800
imp 27802 89
imp 27801 27803
imp 27804 89
+ 588 2898
= 23562 27806
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
all 27811
imp 27812 89
imp 27813 20798
imp 20798 27813
imp 27815 89
imp 27814 27816
imp 27817 89
all 27818
spec 603 127 1908
spec 27819 17 27820
spec 27805 1 27821
mp 27789 1908 1908
intro 27823
intro 27824
mp 27792 27822 27825
intro 27826
dne 27827
= 1 150
refl 25
law 27830
subst 27829 25 5 1908 27831
subst 23559 5 25 27832 1908
mp 27788 27828 27833
mp 21145 27780 27834
mp 207 27835 1908
mp 17802 27776 27836
mp 27719 27748 27837
= 150 1
imp 27839 27728
spec 125 25 1908
spec 27840 5 27841
mp 120 27842 1908
mp 27715 27838 27843
intro 27844
imp 22739 2762
spec 204 17 1908
spec 27846 5 27847
mp 17689 27848 1908
= 22293 1
= 22293 128
refl 26164
law 27852
subst 27851 0 1 5064 27853
subst 27850 25 5 1908 27854
= 1 22293
add0 17
law 27857
subst 27856 26164 17 27858 27853
subst 2761 26164 5 27855 27859
mp 37 27849 27860
intro 27861
mp 207 27845 27862
mp 27711 1908 27863
intro 27864
gen 27865
mp 122 27707 27866
intro 27867
dne 27868
intro 27869
intro 27870
gen 27871
gen 27872
gen 27873
mp 614 27693 27874
intro 27875
+ 0 558
= 567 27877
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
+ 0 533
= 27587 27885
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 27892 21145
spec 526 17 1908
spec 27893 1 27894
+ 588 556
+ 22293 558
= 27896 27897
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
all 27902
imp 27903 89
+ 532 530
+ 26164 533
= 27905 27906
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
= 642 27885
imp 27914 89
all 27915
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
imp 27913 27920
+ 528 689
+ 532 691
= 27922 27923
imp 27924 89
all 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
imp 27930 23765
all 27931
imp 26636 17172
all 27933
all 27934
spec 554 17 1908
spec 27935 1 27936
spec 27932 0 27937
spec 27921 5 27938
+ 5581 530
= 27940 643
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
= 1 26164
refl 19259
law 27949
subst 27948 19259 5 19261 27950
spec 27595 8 27606
mp 596 27952 1908
subst 27594 8 8 4425 27953
subst 27947 5 19259 27951 27954
mp 27904 27939 27955
mp 27884 27895 27956
intro 27957
mp 597 1908 27958
= 27896 568
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
+ 5581 533
= 27587 27967
imp 27968 89
all 27969
imp 27970 89
imp 27971 89
all 27972
imp 27973 89
imp 27947 27974
spec 27604 8 27605
spec 27975 5 27976
+ 25464 533
= 27587 27978
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 27920 27913
imp 23765 27930
all 27987
all 26637
all 27989
spec 583 17 1908
spec 27990 1 27991
spec 27988 0 27992
spec 27986 5 27993
imp 21145 27892
spec 586 17 1908
spec 27995 1 27996
mp 505 27997 1908
mp 27884 27994 27998
subst 27985 8 8 4425 27999
subst 27947 19259 5 19261 28000
mp 27966 27977 28001
intro 28002
mp 598 27959 28003
intro 28004
gen 28005
gen 28006
gen 28007
mp 604 27876 28008
intro 28009
= 557 27877
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
all 28015
imp 28016 89
+ 17 17879
= 28018 517
imp 28019 89
all 28020
imp 28021 89
spec 28015 0 1908
+ 5 20853
= 28024 23467
spec 28020 1 1908
= 28018 1
= 163 1
+ 0 163
= 1 28029
= 28029 1
+ 0 265
spec 3 265 1908
= 28029 2
refl 23467
law 28035
subst 28034 70 265 3923 28036
subst 28031 28032 265 28033 28037
subst 28030 23467 265 28038 28036
subst 28028 265 23467 28039 3923
subst 1205 70 23467 28040 26209
= 28018 25
refl 28024
law 28043
subst 28042 20853 0 20855 28044
subst 28027 19259 5 19261 28045
subst 28027 5 23467 28041 28046
mp 28025 28026 28047
intro 28048
mp 28022 28023 28049
intro 28050
mp 28017 1908 28051
intro 28052
gen 28053
mp 483 1908 28054
intro 28055
dne 28056
intro 28057
gen 28058
gen 28059
mp 587 28010 28060
intro 28061
+ 5661 689
+ 5620 691
= 28063 28064
imp 28065 89
all 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
+ 15518 2897
+ 11614 2898
= 28072 28073
imp 28074 89
all 28075
imp 28076 89
imp 28077 89
all 28078
imp 28079 89
= 5693 28064
imp 28081 89
all 28082
imp 28083 89
spec 28078 5 1908
spec 28082 1 1908
= 5693 1
= 1 5642
= 5642 1
subst 28089 5619 5584 5641 5646
subst 28088 534 5584 28090 5645
subst 5587 5584 534 28091 5617
subst 5708 542 543 1908 5716
subst 5578 5559 534 28092 28093
= 1 5577
subst 28095 5558 5658 5718 5716
subst 28087 5660 5658 5692 5698
subst 28087 5658 5558 28096 28097
subst 28087 5558 534 28094 28098
mp 535 28086 28099
intro 28100
mp 28084 28085 28101
intro 28102
mp 28080 1908 28103
intro 28104
gen 28105
mp 546 1908 28106
intro 28107
dne 28108
mp 28071 1908 28109
intro 28110
gen 28111
mp 549 1908 28112
intro 28113
dne 28114
intro 28115
gen 28116
gen 28117
gen 28118
gen 28119
mp 584 28062 28120
intro 28121
spec 22159 1 1908
= 559 557
spec 22148 5 1908
+ 142 1422
= 1 28126
refl 557
law 28128
subst 28127 557 559 1908 28129
mp 28124 28125 28130
intro 28131
mp 22150 28123 28132
intro 28133
mp 22161 1908 28134
intro 28135
gen 28136
mp 562 1908 28137
intro 28138
dne 28139
mp 22153 1908 28140
intro 28141
gen 28142
mp 565 1908 28143
intro 28144
dne 28145
intro 28146
gen 28147
gen 28148
gen 28149
mp 579 28122 28150
intro 28151
subst 28089 5584 5559 5618 28090
subst 28087 534 5559 28153 1908
= 1 5693
subst 28155 531 5658 28097 5697
subst 5578 5658 531 28156 5718
subst 5578 531 5559 28154 28157
mp 5560 5576 28158
mp 544 5557 28159
intro 28160
mp 5555 5556 28161
intro 28162
mp 5550 1908 28163
intro 28164
gen 28165
mp 537 1908 28166
intro 28167
dne 28168
mp 699 1908 28169
intro 28170
gen 28171
mp 540 1908 28172
intro 28173
dne 28174
intro 28175
gen 28176
gen 28177
gen 28178
gen 28179
mp 555 28152 28180
intro 28181
+ 127 161
= 558 28183
imp 28184 89
all 28185
imp 28186 89
= 558 161
imp 28188 89
all 28189
imp 28190 89
= 533 5633
imp 28192 89
all 28193
imp 28194 89
imp 28195 20794
imp 19211 28196
= 691 18
imp 28198 89
all 28199
imp 28200 89
= 691 17
imp 28202 89
all 28203
imp 28204 89
imp 28201 28205
imp 20798 28206
all 28207
spec 514 127 1908
spec 28208 17 28209
spec 28197 163 28210
= 163 163
spec 28189 5 1908
mp 28212 28213 18909
intro 28214
mp 28191 28211 28215
= 456 516
spec 28185 1 1908
= 556 1
= 1 28183
refl 516
law 28221
subst 28220 516 517 1908 28222
+ 0 556
= 1 28224
= 28224 1
+ 0 263
spec 3 263 1908
= 28224 2
refl 517
law 28230
subst 28229 456 263 3898 28231
subst 28226 28227 263 28228 28232
subst 28225 517 263 28233 28231
subst 28219 263 517 28234 3898
subst 28219 517 516 28223 28235
mp 28217 28218 28236
intro 28237
mp 28187 28216 28238
mp 1102 1908 28239
intro 28240
gen 28241
mp 520 1908 28242
intro 28243
dne 28244
mp 497 1908 28245
intro 28246
gen 28247
mp 523 1908 28248
intro 28249
dne 28250
intro 28251
gen 28252
gen 28253
mp 527 28182 28254
intro 28255
= 456 4656
imp 28257 89
all 28258
imp 28259 89
= 558 18
imp 28261 89
all 28262
imp 28263 89
imp 28264 21145
imp 19047 28265
= 533 18
imp 28267 89
all 28268
imp 28269 89
imp 28270 19211
imp 21521 28271
all 28272
spec 509 17 1908
spec 28273 1 28274
spec 28266 5 28275
mp 505 28276 1908
subst 21145 8 13 4665 1908
mp 28260 28277 28278
intro 28279
intro 28280
gen 28281
gen 28282
gen 28283
mp 515 28256 28284
intro 28285
+ 5581 1
= 28287 142
imp 28288 89
all 28289
imp 28290 89
spec 102 142 1908
subst 20798 0 17 18775 28292
intro 28293
= 128 0
imp 28295 89
all 28296
imp 28297 89
spec 492 17 1908
+ 0 142
= 5630 28300
imp 28301 89
all 28302
imp 28303 89
+ 0 5
= 5634 28305
imp 28306 89
all 28307
imp 28308 89
= 143 0
imp 28310 89
all 28311
imp 28312 89
imp 28309 28313
= 2227 18
imp 28315 89
all 28316
imp 28317 89
imp 28318 17947
all 28319
spec 181 17 1908
spec 28320 0 28321
spec 28314 127 28322
= 28287 28300
imp 28324 89
all 28325
imp 28326 89
= 5630 5581
imp 28328 89
all 28329
imp 28330 89
= 27720 6246
imp 28332 89
all 28333
imp 28334 89
+ 6246 1
= 28336 5
imp 28337 89
all 28338
imp 28339 89
imp 28340 27732
imp 28335 28341
+ 0 127
spec 27745 588 27746
spec 28342 28343 28344
= 532 588
= 5620 1
imp 28347 27732
spec 125 532 1908
spec 28348 588 28349
= 1 5581
refl 588
law 28352
subst 28351 588 532 5649 28353
mp 28346 28350 28354
mp 28331 28345 28355
= 143 28300
imp 28357 89
all 28358
imp 28359 89
= 28336 529
imp 28361 89
all 28362
imp 28363 89
imp 17951 28340
imp 28364 28365
+ 6268 1
= 28367 17
imp 28368 89
all 28369
imp 28370 89
= 28367 5
imp 28372 89
all 28373
imp 28374 89
imp 123 28375
imp 28371 28376
all 28377
spec 140 588 1908
spec 28378 127 28379
spec 28366 28343 28380
mp 28291 28381 1908
= 127 28343
= 142 1
imp 28384 17951
spec 125 127 1908
spec 28385 28343 28386
= 1 28300
spec 3 127 1908
refl 28343
law 28390
subst 28388 28343 127 28389 28391
mp 28383 28387 28392
mp 28360 28382 28393
mp 28327 28356 28394
mp 28304 28323 28395
mp 28298 28299 28396
mp 449 28294 28397
intro 28398
= 22550 142
imp 28400 89
all 28401
imp 28402 89
= 28287 530
imp 28404 89
all 28405
imp 28406 89
= 28336 4923
imp 28408 89
all 28409
imp 28410 89
= 24868 5
imp 28412 89
all 28413
imp 28414 89
imp 28415 28340
imp 28411 28416
spec 28378 558 28379
spec 28417 127 28418
= 588 558
= 5581 1
imp 28421 28340
spec 125 588 1908
spec 28422 558 28423
= 1 530
refl 558
law 28426
subst 28425 558 588 1908 28427
mp 28420 28424 28428
mp 28407 28419 28429
= 22343 142
imp 28431 89
all 28432
imp 28433 89
= 22550 1422
imp 28435 89
all 28436
imp 28437 89
= 24868 16926
imp 28439 89
all 28440
imp 28441 89
+ 16926 1
= 28443 5
imp 28444 89
all 28445
imp 28446 89
imp 28447 28415
imp 28442 28448
+ 5567 1
= 28450 17
imp 28451 89
all 28452
imp 28453 89
= 28450 5
imp 28455 89
all 28456
imp 28457 89
imp 123 28458
imp 28454 28459
all 28460
spec 140 558 1908
spec 28461 556 28462
spec 28449 127 28463
= 2881 688
imp 28465 89
all 28466
imp 28467 89
= 24868 689
imp 28469 89
all 28470
imp 28471 89
imp 123 28472
imp 28468 28473
= 12395 2035
imp 28475 89
all 28476
imp 28477 89
+ 2079 1
= 28479 2897
imp 28480 89
all 28481
imp 28482 89
imp 123 28483
imp 28478 28484
all 28485
= 16069 127
imp 28487 89
all 28488
imp 28489 89
+ 2375 1
= 28491 163
imp 28492 89
all 28493
imp 28494 89
imp 123 28495
imp 28490 28496
all 28497
all 28498
spec 172 142 1908
spec 28499 142 28500
spec 28486 1 28501
spec 28474 5 28502
spec 107 142 1908
mp 24856 28503 28504
mp 219 28505 27679
mp 28438 28464 28506
= 556 127
= 1422 1
imp 28509 28447
spec 125 556 1908
spec 28510 127 28511
mp 28508 28512 1908
mp 28434 28507 28513
mp 28403 28430 28514
mp 28291 28399 28515
mp 25928 1908 28516
intro 28517
= 691 142
imp 28519 89
all 28520
imp 28521 89
spec 28520 1 1908
= 22146 5581
= 5647 2276
= 689 142
imp 28525 28526
+ 1 2079
= 28528 13
= 2079 5
imp 28529 28530
all 28531
spec 46 533 1908
spec 28532 127 28533
spec 28527 142 28534
= 690 1
+ 16926 689
= 28537 1
* 688 150
= 28539 1
= 28539 691
refl 20742
law 28542
subst 28541 25 5 1908 28543
subst 28540 530 5581 1908 28544
= 1 28539
* 688 128
+ 16926 691
= 28547 28548
spec 2901 17 2902
spec 28549 1 28550
subst 28546 20742 20743 28551 28543
subst 28538 20742 5581 28545 28552
= 690 5647
refl 22146
law 28555
subst 28554 142 1422 18613 28556
subst 28536 20743 5581 28553 28557
mp 28524 28535 28558
mp 25925 28523 28559
intro 28560
mp 28522 1908 28561
intro 28562
gen 28563
mp 122 1908 28564
intro 28565
dne 28566
mp 25928 1908 28567
intro 28568
mp 215 28518 28569
intro 28570
dne 28571
mp 25928 1908 28572
intro 28573
gen 28574
mp 20720 1908 28575
intro 28576
dne 28577
mp 19047 1908 28578
intro 28579
gen 28580
mp 496 1908 28581
intro 28582
dne 28583
intro 28584
intro 28585
gen 28586
gen 28587
gen 28588
mp 510 28286 28589
intro 28590
spec 228 0 2701
mp 491 28592 1908
mp 112 28593 17701
intro 28594
gen 28595
mp 493 28591 28596
intro 28597
= 22244 17
imp 28599 89
all 28600
imp 28601 89
= 128 163
imp 28603 89
all 28604
imp 28605 89
= 143 161
imp 28607 89
all 28608
imp 28609 89
= 162 5
imp 28611 89
all 28612
imp 28613 89
imp 28614 17802
imp 28610 28615
spec 17954 70 17955
spec 28616 5 28617
= 143 556
imp 28619 89
all 28620
imp 28621 89
imp 283 28622
spec 479 17 1908
spec 28623 1 28624
mp 283 28625 23354
mp 28606 28618 28626
imp 28028 28614
spec 125 70 1908
spec 28628 5 28629
mp 481 28630 1908
mp 28602 28627 28631
intro 28632
= 163 456
subst 28634 1 0 1908 21015
subst 28028 20853 0 20855 28635
subst 1205 70 0 28636 26209
mp 306 1908 28637
intro 28638
mp 207 28633 28639
mp 132 1908 28640
intro 28641
gen 28642
mp 483 1908 28643
intro 28644
dne 28645
intro 28646
intro 28647
gen 28648
gen 28649
mp 488 28598 28650
intro 28651
+ 6021 1
= 28653 69
imp 28654 89
all 28655
imp 28656 89
= 25 6021
imp 28658 89
all 28659
imp 28660 89
= 128 4940
imp 28662 89
all 28663
imp 28664 89
+ 4940 1
= 28666 5
imp 28667 89
all 28668
imp 28669 89
imp 28670 136
imp 28665 28671
spec 27702 5956 27703
spec 28672 59 28673
= 5 5956
spec 27681 5956 27682
= 1 6021
refl 5956
law 28678
subst 28677 5956 5 6026 28679
mp 28675 28676 28680
mp 28661 28674 28681
= 28666 163
imp 28683 89
all 28684
imp 28685 89
imp 283 28686
imp 18002 28687
= 162 556
imp 28689 89
all 28690
imp 28691 89
imp 123 28692
imp 24846 28693
all 28694
spec 24780 5 24781
spec 28695 51 28696
spec 28688 1 28697
mp 20827 28698 20873
mp 283 28699 1908
mp 28657 28682 28700
intro 28701
gen 28702
gen 28703
mp 480 28652 28704
intro 28705
mp 451 1908 23451
mp 434 1908 23445
spec 459 5 1908
mp 438 1908 22473
intro 28710
dne 28711
mp 436 28709 28712
intro 28713
mp 461 28708 28714
intro 28715
intro 28716
mp 465 28707 28717
intro 28718
intro 28719
gen 28720
gen 28721
gen 28722
gen 28723
mp 473 28706 28724
intro 28725
spec 410 1 1908
mp 283 28727 1908
imp 22251 89
all 28729
imp 28730 89
imp 22264 89
all 28732
imp 28733 89
subst 1011 5 208 1908 5044
+ 22811 5
= 28736 142
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
imp 17661 28741
imp 28742 89
imp 28743 89
all 28744
spec 429 1 1908
spec 428 17 28746
+ 22822 1
= 28748 529
imp 28749 89
imp 21925 28750
imp 28751 89
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
all 28756
imp 28757 89
= 7 1165
imp 28759 89
all 28760
imp 28761 89
+ 1170 1
= 28763 688
imp 28764 89
imp 28762 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
imp 28770 89
all 28771
imp 28772 89
spec 28771 1 1908
imp 19185 28738
imp 28775 89
spec 28753 5 1908
mp 19185 1908 1908
mp 28737 28778 1908
intro 28779
mp 28776 28777 28780
intro 28781
mp 28755 28774 28782
intro 28783
mp 28773 1908 28784
intro 28785
gen 28786
mp 28739 1908 28787
intro 28788
dne 28789
intro 28790
mp 28740 1908 1908
intro 28792
intro 28793
mp 28742 1908 28794
intro 28795
dne 28796
mp 28740 28791 28797
intro 28798
mp 17661 1908 1908
intro 28800
intro 28801
mp 28742 1908 28802
intro 28803
dne 28804
mp 17661 28799 28805
intro 28806
mp 28743 28807 1908
mp 28758 1908 28808
intro 28809
gen 28810
mp 28745 28747 28811
intro 28812
dne 28813
subst 28734 208 5 28735 28814
mp 28731 1908 28815
intro 28816
gen 28817
mp 211 28728 28818
intro 28819
dne 28820
intro 28821
gen 28822
gen 28823
mp 448 28726 28824
intro 28825
= 418 183
imp 28827 89
all 28828
imp 28829 89
imp 28830 89
imp 416 28831
imp 28832 89
imp 28833 89
all 28834
imp 28835 89
imp 428 28836
all 28837
= 28736 0
imp 28839 89
all 28840
imp 28841 89
imp 28842 89
imp 17661 28843
imp 28844 89
imp 28845 89
all 28846
imp 28847 89
ind 428
+ 58 0
= 28850 0
imp 28851 89
all 28852
imp 28853 89
imp 28854 89
imp 315 28855
imp 28856 89
spec 28846 0 1908
spec 315 1 1908
mp 315 1908 28859
* 208 0
+ 28861 0
= 28862 0
spec 28852 0 1908
* 6 0
+ 28865 0
= 28866 1
mul0 208
law 28868
add0 28861
law 28870
subst 28867 28861 0 28869 28871
mp 28863 28864 28872
intro 28873
mp 28854 28860 28874
intro 28875
mp 28857 28858 28876
intro 28877
mp 28848 28849 28878
+ 1173 5
= 28880 412
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
imp 21925 28885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
mp 422 1908 1908
intro 28891
intro 28892
mp 424 1908 28893
intro 28894
dne 28895
* 1165 1
+ 28897 5
= 28898 939
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
imp 28762 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
= 6 412
imp 28909 89
= 25575 939
imp 28911 89
all 28912
imp 28913 89
+ 1173 183
= 28915 412
imp 28916 89
all 28917
imp 28918 89
imp 28919 89
imp 28914 28920
imp 28921 89
spec 28906 6 1908
= 184 939
imp 28924 89
all 28925
imp 28926 89
imp 26161 89
imp 28928 25672
imp 17693 28929
spec 225 6 1908
spec 28930 412 28931
mp 28927 28932 1908
mp 28910 28933 1908
mp 28914 1908 28934
+ 417 6
= 28936 183
spec 28917 1 1908
+ 1170 183
= 28939 1
s 418
+ 1170 17
s 28942
= 28943 208
refl 28941
law 28945
subst 28944 418 17 1908 28946
addS 417 5
law 28948
subst 28940 28941 183 28947 28949
mp 28937 28938 28950
intro 28951
mp 28919 28935 28952
intro 28953
mp 28922 28923 28954
intro 28955
mp 28908 1908 28956
intro 28957
+ 1173 0
= 28959 412
imp 28960 89
all 28961
imp 28962 89
imp 28963 89
imp 22735 28964
imp 28965 89
spec 28906 0 1908
spec 315 127 1908
mp 22735 1908 28968
* 412 208
+ 28970 0
= 28971 183
spec 28961 208 1908
+ 23229 0
= 28974 1
+ 417 412
= 23072 1
+ 64 1
+ 64 183
= 28978 28979
= 1 939
subst 26160 6 412 1908 26178
refl 412
law 28983
subst 28981 412 6 28982 28984
+ 58 6
refl 28986
law 28987
subst 28980 6 412 28985 28988
subst 28977 28936 183 28950 28989
mulS 412 1
law 28991
add0 28970
law 28993
subst 28975 28970 28976 28992 28994
subst 28975 28976 183 28990 28995
mp 28972 28973 28996
intro 28997
mp 28963 28969 28998
intro 28999
mp 28966 28967 29000
intro 29001
mp 28908 1908 29002
intro 29003
mp 28910 28958 29004
intro 29005
dne 29006
mp 28908 1908 29007
intro 29008
gen 29009
mp 421 28896 29010
intro 29011
dne 29012
intro 29013
mp 416 1908 1908
intro 29015
intro 29016
mp 424 1908 29017
intro 29018
dne 29019
mp 416 29014 29020
mp 28890 1908 29021
intro 29022
gen 29023
mp 427 1908 29024
intro 29025
dne 29026
intro 29027
gen 29028
mp 28838 28879 29029
gen 29030
mp 430 28826 29031
intro 29032
spec 213 1 1908
mp 207 29034 23416
intro 29035
gen 29036
mp 411 29033 29037
intro 29038
+ 260 368
= 29040 400
imp 29041 89
all 29042
imp 29043 89
imp 29044 89
all 29045
imp 29046 89
imp 387 390
imp 29048 89
* 367 0
+ 249 29050
= 29051 400
imp 29052 89
all 29053
imp 29054 89
spec 29045 0 1908
+ 250 29050
* 367 25828
+ 51 29058
= 29057 29059
spec 29053 25828 1908
= 29051 1
* 5858 5858
= 29063 1
+ 252 252
+ 252 29065
+ 252 29066
+ 1 29067
+ 1 29068
+ 1 29069
+ 1 29070
+ 51 29071
* 367 25830
+ 51 29073
= 1 29074
= 29074 275
= 29073 1
* 4022 25745
+ 5 250
* 4022 29079
= 29080 1
+ 1 29066
+ 1 29082
+ 1 29083
+ 25745 29084
+ 5 4431
+ 5 29086
+ 5 29087
+ 29079 29088
= 29089 1
+ 252 29084
+ 1 29091
+ 250 29088
+ 5 29093
= 29094 8
= 29093 1
+ 252 29083
+ 1 29097
+ 250 29087
+ 5 29099
= 29100 8
= 29099 1
+ 252 29082
+ 1 29103
+ 250 29086
+ 5 29105
= 29106 8
spec 25841 29066 25846
refl 29104
law 29109
subst 29107 29103 29068 29108 29110
spec 25841 29082 25846
subst 29102 29104 29069 29111 29112
refl 29098
law 29114
subst 29101 29097 29069 29113 29115
spec 25841 29083 25846
subst 29096 29098 29070 29116 29117
refl 29092
law 29119
subst 29095 29091 29070 29118 29120
+ 29079 1
= 29122 25840
spec 22 252 4659
spec 29123 29084 29124
subst 29090 29092 29071 29121 29125
* 51 25745
* 4021 25745
+ 29127 29128
* 51 29079
* 4021 29079
+ 29130 29131
= 29132 1
+ 25745 29128
+ 29079 29131
= 29135 29122
= 29131 1
+ 1 29065
+ 1 29138
+ 25745 29139
+ 5 4430
+ 5 29141
+ 29079 29142
= 29143 1
+ 252 29139
+ 1 29145
+ 250 29142
+ 5 29147
= 29148 8
= 29147 1
+ 252 29138
+ 1 29151
+ 250 29141
+ 5 29153
= 29154 8
spec 25841 29065 25846
refl 29152
law 29157
subst 29155 29151 29082 29156 29158
spec 25841 29138 25846
subst 29150 29152 29083 29159 29160
refl 29146
law 29162
subst 29149 29145 29083 29161 29163
spec 29123 29139 29124
subst 29144 29146 29084 29164 29165
* 2279 25745
+ 29127 29167
* 2279 29079
+ 29130 29169
= 29170 1
+ 25745 29167
+ 29079 29169
= 29173 29122
= 29169 1
+ 25745 25745
+ 29079 29079
= 29177 1
+ 252 25745
+ 1 29179
+ 250 29079
+ 5 29181
= 29182 8
spec 25841 252 25846
refl 29180
law 29185
subst 29183 29179 29138 29184 29186
spec 29123 25745 29124
subst 29178 29180 29139 29187 29188
+ 29127 29127
+ 29130 29130
= 29191 1
+ 25745 29127
+ 29079 29130
= 29194 29122
= 29130 1
* 51 252
+ 55 29197
+ 1446 4795
= 29199 1
+ 1 29197
+ 5 4795
= 29202 8
spec 56 252 1908
refl 29201
law 29205
subst 29203 29197 252 29204 29206
+ 1 4795
= 29199 29208
refl 29198
law 29210
subst 29209 55 1 5934 29211
subst 29200 29201 25745 29207 29212
spec 4819 1 4820
spec 4818 252 29214
subst 29196 29198 25745 29213 29215
refl 29193
law 29217
subst 29195 29127 25745 29216 29218
+ 1 29130
= 29191 29220
refl 29190
law 29222
subst 29221 29127 25745 29216 29223
subst 29192 29193 29176 29219 29224
spec 2303 25745 2310
subst 29175 29190 29176 29225 29226
subst 29175 29176 29139 29189 29227
refl 29172
law 29229
subst 29174 29167 29139 29228 29230
+ 1 29169
= 29170 29232
refl 29168
law 29234
subst 29233 29127 25745 29216 29235
subst 29171 29172 29140 29231 29236
spec 4078 25745 4079
subst 29137 29168 29140 29237 29238
subst 29137 29140 29084 29166 29239
refl 29134
law 29241
subst 29136 29128 29084 29240 29242
+ 1 29131
= 29132 29244
refl 29129
law 29246
subst 29245 29127 25745 29216 29247
subst 29133 29134 29085 29243 29248
spec 4093 25745 4094
subst 29081 29129 29085 29249 29250
subst 29081 29085 29071 29126 29251
* 4022 25828
* 4022 25830
= 29254 4091
refl 29253
law 29256
subst 29255 25828 25745 25835 29257
* 1 25830
= 29073 29259
refl 29058
law 29261
subst 29260 367 4022 4263 29262
subst 29077 29253 29078 29258 29263
subst 29077 29078 29071 29252 29264
refl 29059
law 29266
subst 29076 29058 29071 29265 29267
subst 29075 29059 29072 29268 29267
+ 51 5924
* 29270 29270
+ 51 4442
* 29272 29272
= 29273 1
+ 29270 29069
+ 5 4432
+ 5 29276
+ 29272 29277
= 29278 1
+ 5924 29069
+ 51 29280
+ 4442 29277
+ 51 29282
= 29283 275
+ 4442 1
+ 5 8
= 29285 29286
spec 22 1 4659
spec 29287 29069 29288
refl 29281
law 29290
subst 29284 29280 29071 29289 29291
+ 29272 1
+ 51 29285
= 29293 29294
spec 4208 5924 4209
spec 29295 29069 29296
subst 29279 29281 29072 29292 29297
* 51 29270
* 5924 29270
+ 29299 29300
* 51 29272
* 4442 29272
+ 29302 29303
= 29304 1
+ 29270 29300
+ 29272 29303
= 29307 29293
= 29303 1
+ 29138 29138
+ 29141 29141
= 29311 1
+ 29065 29138
+ 1 29313
+ 4430 29141
+ 5 29315
= 29316 8
= 29315 1
+ 252 29151
+ 250 29153
= 29320 881
refl 29319
law 29322
subst 29321 29151 29082 29156 29323
+ 4430 1
+ 250 881
= 29325 29326
spec 4484 252 4485
spec 29327 29138 29328
subst 29318 29319 29103 29324 29329
subst 29318 29103 29068 29108 29330
refl 29314
law 29332
subst 29317 29313 29068 29331 29333
+ 29141 1
+ 5 29325
= 29335 29336
spec 22 29065 4659
spec 29337 29138 29338
subst 29312 29314 29069 29334 29339
* 1 29270
+ 29341 29341
* 5 29272
+ 29343 29343
= 29344 1
+ 29138 29341
+ 29141 29343
= 29347 29335
= 29343 1
* 1 5924
+ 52 29350
+ 5956 4562
= 29352 1
+ 1 29350
+ 5 4562
= 29355 8
spec 4635 1 4636
refl 29354
law 29358
subst 29356 29350 29065 29357 29359
+ 1 4562
= 29352 29361
refl 29351
law 29363
subst 29362 52 1 5962 29364
subst 29353 29354 29138 29360 29365
spec 5974 5924 5975
subst 29349 29351 29138 29366 29367
refl 29346
law 29369
subst 29348 29341 29138 29368 29370
+ 1 29343
= 29344 29372
refl 29342
law 29374
subst 29373 29341 29138 29368 29375
subst 29345 29346 29310 29371 29376
* 4442 1
+ 59 59
= 29378 29379
spec 79 1 4646
spec 29380 29270 29381
subst 29309 29342 29310 29377 29382
subst 29309 29310 29069 29340 29383
refl 29306
law 29385
subst 29308 29300 29069 29384 29386
+ 1 29303
= 29304 29388
= 29302 1
* 51 5924
+ 861 29391
* 51 4442
+ 861 29393
= 29394 1
+ 51 29391
+ 51 29393
= 29397 275
= 29393 1
spec 4818 1 29214
subst 29399 2302 5924 5943 29400
refl 29396
law 29402
subst 29398 29391 5924 29401 29403
+ 1 29393
= 29394 29405
refl 29392
law 29407
subst 29406 861 51 9989 29408
subst 29395 29396 29270 29404 29409
spec 9996 5924 9997
subst 29390 29392 29270 29410 29411
refl 29301
law 29413
subst 29389 29299 29270 29412 29414
subst 29305 29306 29275 29387 29415
* 29272 1
+ 55 29378
= 29417 29418
spec 2308 5924 2309
spec 29419 29270 29420
subst 29274 29301 29275 29416 29421
subst 29274 29275 29072 29298 29422
* 29270 388
* 29272 5858
= 29425 29417
= 5858 1
+ 5924 51
+ 4442 51
= 29429 1
+ 1 275
+ 5 275
= 29432 4206
spec 34 1 1908
spec 33 51 29434
spec 29433 1 29435
+ 1 6802
+ 5 25151
= 29438 8
refl 29437
law 29440
subst 29439 6802 275 25150 29441
spec 29287 51 29288
subst 29430 29437 29431 29442 29443
subst 29430 29431 29270 29436 29444
= 5858 6802
refl 388
law 29447
subst 29446 353 5924 5950 29448
subst 29427 29428 29270 29445 29449
refl 29424
law 29451
subst 29426 388 29270 29450 29452
* 1 5858
= 29063 29454
refl 10755
law 29456
subst 29455 388 29270 29450 29457
subst 29064 29424 29271 29453 29458
subst 29064 29271 29072 29423 29459
subst 29064 29072 29059 29269 29460
+ 252 29050
= 29462 29063
= 1 5858
subst 29464 388 5 1908 29448
subst 1011 5 388 29465 5044
+ 29063 29050
= 29467 1
= 1 29063
subst 29469 10755 29072 29460 29457
+ 29072 0
add0 29072
law 29472
+ 29072 29050
+ 5 29277
+ 5 29475
+ 51 29476
+ 29477 29050
+ 29477 1
= 29478 29479
= 29050 1
* 4022 0
mul0 4022
law 29483
* 1 0
= 29050 29485
refl 29050
law 29487
subst 29486 367 4022 4263 29488
subst 29481 29482 0 29484 29489
refl 29474
law 29491
subst 29480 29050 0 29490 29492
+ 1 29050
= 29467 29494
+ 10755 29050
refl 29496
law 29497
subst 29495 10755 29072 29460 29498
subst 29468 29474 29471 29493 29499
subst 29468 29471 29072 29473 29500
subst 29468 29072 10755 29470 29501
subst 29463 388 5 29466 29502
subst 29062 10755 29059 29461 29503
mp 29060 29061 29504
intro 29505
mp 29055 29056 29506
intro 29507
intro 29508
mp 389 16439 1908
intro 29510
mp 29049 29509 29511
mp 29047 1908 29512
intro 29513
gen 29514
mp 391 1908 29515
intro 29516
dne 29517
intro 29518
mp 392 1908 1908
intro 29520
intro 29521
mp 394 1908 29522
intro 29523
dne 29524
mp 392 29519 29525
intro 29526
mp 394 1908 16459
intro 29528
dne 29529
mp 387 29527 29530
intro 29531
mp 396 1908 1908
intro 29533
intro 29534
mp 398 1908 29535
intro 29536
dne 29537
mp 352 29538 2718
mp 395 29532 29539
intro 29540
gen 29541
mp 409 29039 29542
intro 29543
= 29040 371
imp 29545 89
all 29546
imp 29547 89
imp 29548 89
all 29549
imp 29550 89
imp 352 356
imp 29552 89
= 29051 371
imp 29554 89
all 29555
imp 29556 89
spec 29549 0 1908
* 367 252
+ 0 29559
= 29057 29560
spec 29555 252 1908
* 354 354
* 26405 26405
= 29564 1
* 367 250
+ 0 29566
= 1 29567
= 29567 1
+ 0 29067
spec 3 29067 1908
= 29567 2
= 29566 1
* 4022 252
* 4022 250
= 29575 1
* 4021 252
+ 29197 29577
* 4021 250
+ 4795 29579
= 29580 1
+ 252 29577
+ 250 29579
= 29583 881
= 29579 1
* 2279 252
+ 29197 29586
* 2279 250
+ 4795 29588
= 29589 1
+ 252 29586
+ 250 29588
= 29592 881
= 29588 1
+ 29197 29197
+ 4795 4795
= 29596 1
+ 252 29197
+ 250 4795
= 29599 881
refl 29598
law 29601
subst 29600 29197 252 29204 29602
= 29596 29208
refl 29595
law 29605
subst 29604 29197 252 29204 29606
subst 29597 29598 29065 29603 29607
spec 2303 252 2310
subst 29594 29595 29065 29608 29609
refl 29591
law 29611
subst 29593 29586 29065 29610 29612
+ 1 29588
= 29589 29614
refl 29587
law 29616
subst 29615 29197 252 29204 29617
subst 29590 29591 29066 29613 29618
spec 4078 252 4079
subst 29585 29587 29066 29619 29620
refl 29582
law 29622
subst 29584 29577 29066 29621 29623
+ 1 29579
= 29580 29625
refl 29578
law 29627
subst 29626 29197 252 29204 29628
subst 29581 29582 29067 29624 29629
spec 4093 252 4094
subst 29576 29578 29067 29630 29631
= 29566 4012
refl 29559
law 29634
subst 29633 367 4022 4263 29635
subst 29573 29574 29067 29632 29636
refl 29560
law 29638
subst 29572 29559 29067 29637 29639
subst 29569 29570 29067 29571 29640
subst 29568 29560 29067 29641 29639
* 5924 5924
* 4442 4442
= 29644 1
+ 29065 29065
spec 29327 29065 29328
+ 29350 29350
+ 4562 4562
= 29649 1
+ 29065 29350
+ 4430 4562
= 29652 29325
refl 29651
law 29654
subst 29653 29350 29065 29357 29655
= 29649 29361
refl 29648
law 29658
subst 29657 29350 29065 29357 29659
subst 29650 29651 29646 29656 29660
spec 29380 5924 29381
subst 29645 29648 29646 29661 29662
subst 29645 29646 29067 29647 29663
* 5924 354
* 4442 26405
= 29666 29378
refl 29665
law 29668
subst 29667 354 5924 26415 29669
* 1 26405
= 29564 29671
refl 29563
law 29673
subst 29672 354 5924 26415 29674
subst 29565 29665 29643 29670 29675
subst 29565 29643 29067 29664 29676
subst 29565 29067 29560 29642 29677
= 29462 29564
subst 26406 354 5 1908 26413
subst 1011 5 354 29680 5044
+ 29564 29050
= 29682 1
= 1 29564
subst 29684 29563 29067 29677 29674
+ 29067 0
add0 29067
law 29687
+ 29067 29050
+ 4432 29050
+ 4432 1
= 29690 29691
refl 29689
law 29693
subst 29692 29050 0 29490 29694
= 29682 29494
+ 29563 29050
refl 29697
law 29698
subst 29696 29563 29067 29677 29699
subst 29683 29689 29686 29695 29700
subst 29683 29686 29067 29688 29701
subst 29683 29067 29563 29685 29702
subst 29679 354 5 29681 29703
subst 29062 29563 29560 29678 29704
mp 29561 29562 29705
intro 29706
mp 29557 29558 29707
intro 29708
intro 29709
mp 355 16488 1908
intro 29711
mp 29553 29710 29712
mp 29551 1908 29713
intro 29714
gen 29715
mp 357 1908 29716
intro 29717
dne 29718
intro 29719
mp 358 1908 1908
intro 29721
intro 29722
mp 360 1908 29723
intro 29724
dne 29725
mp 358 29720 29726
intro 29727
mp 360 1908 16508
intro 29729
dne 29730
mp 352 29728 29731
intro 29732
mp 362 1908 1908
intro 29734
intro 29735
mp 364 1908 29736
intro 29737
dne 29738
mp 352 29739 2718
mp 361 29733 29740
intro 29741
gen 29742
mp 380 29544 29743
intro 29744
imp 802 201
imp 745 29746
spec 17696 338 17697
spec 29747 1 29748
mp 342 29749 1908
mp 802 29750 24214
mp 195 17679 29751
intro 29752
dne 29753
mp 317 1908 29754
intro 29755
mp 317 1908 1908
intro 29757
mp 771 29756 29758
intro 29759
dne 29760
intro 29761
intro 29762
gen 29763
mp 345 29745 29764
intro 29765
= 251 246
imp 449 834
imp 29768 89
imp 806 318
all 29770
mp 449 1908 1908
intro 29772
intro 29773
mp 29768 1908 29774
intro 29775
dne 29776
intro 5380
intro 29778
mp 29768 1908 29779
intro 29780
dne 29781
subst 2014 5 0 29782 1908
subst 29771 17 0 29777 29783
mp 320 1908 29784
intro 29785
+ 260 252
= 29787 246
imp 1242 207
imp 29789 89
imp 29788 29790
spec 310 17 1908
spec 29791 5 29792
mp 29767 29793 1908
mp 29769 29786 29794
intro 29795
= 261 252
subst 29797 1 0 1908 1908
mp 29767 29796 29798
intro 29799
intro 29800
intro 29801
gen 29802
gen 29803
gen 29804
mp 337 29766 29805
intro 29806
spec 315 0 1908
mp 3206 3207 29808
imp 49 89
all 29810
imp 29811 89
spec 319 0 1908
spec 92 0 1908
mp 29812 29813 29814
mp 29812 29815 29814
mp 3202 29809 29816
intro 29817
mp 321 29807 29818
intro 29819
gen 23441
mp 316 29820 29821
intro 29822
= 250 0
spec 302 5 1908
= 2 249
imp 29826 89
all 29827
imp 29828 89
= 971 0
imp 29830 89
all 29831
imp 29832 89
= 8 260
imp 29834 89
all 29835
imp 29836 89
imp 29837 21224
imp 24735 29838
spec 229 250 1908
spec 29839 0 29840
+ 251 1
= 29842 0
imp 29843 89
all 29844
imp 29845 89
imp 16085 89
all 29847
imp 29848 89
= 3730 261
imp 29850 89
all 29851
imp 29852 89
+ 261 1
= 29854 5
imp 29855 89
all 29856
imp 29857 89
imp 29858 24735
imp 29853 29859
spec 24748 304 24749
spec 29860 0 29861
= 304 304
spec 29847 252 1908
mp 29863 29864 16087
intro 29865
mp 29849 29862 29866
= 304 0
= 251 1
imp 29869 29858
spec 125 304 1908
spec 29870 0 29871
subst 29869 246 0 16996 1908
mp 29868 29872 29873
mp 29846 29867 29874
mp 29833 29841 29875
spec 112 250 1908
mp 29829 29876 29877
mp 29824 29825 29878
mp 306 1908 29879
= 2 250
imp 29881 89
all 29882
imp 29883 89
= 8 249
imp 29885 89
all 29886
imp 29887 89
imp 29888 25215
imp 3793 29889
spec 229 252 1908
spec 29890 0 29891
= 881 251
imp 29893 89
all 29894
imp 29895 89
= 971 261
imp 29897 89
all 29898
imp 29899 89
imp 29858 3793
imp 29900 29901
spec 25709 304 25710
spec 29902 0 29903
+ 252 250
= 29905 304
spec 29894 250 1908
= 1 251
+ 1 249
= 971 29909
spec 15 250 1908
spec 29910 252 29911
subst 29908 304 29905 29912 16087
mp 29906 29907 29913
intro 29914
mp 29896 29904 29915
mp 29846 29916 29874
mp 25591 29892 29917
spec 112 252 1908
mp 29884 29918 29919
mp 292 21207 29920
mp 206 29880 29921
intro 29922
intro 29923
gen 29924
gen 29925
mp 311 29823 29926
intro 29927
spec 294 1 1908
mp 207 29929 1908
mp 292 29930 1908
intro 29931
dne 29932
mp 206 1908 29933
intro 29934
mp 206 1908 1908
intro 29936
mp 207 29935 29937
intro 29938
dne 29939
intro 29940
gen 29941
mp 303 29928 29942
intro 29943
= 250 208
imp 29945 89
all 29946
spec 213 252 1908
mp 293 29948 29930
* 727 208
= 29950 18138
* 2198 208
= 29952 18141
imp 29953 6194
* 1797 208
= 29955 236
= 1797 5
imp 29956 29957
all 29958
spec 244 727 1908
spec 29959 249 29960
spec 29954 1 29961
* 2198 1
= 29963 18154
* 2198 249
= 29965 1
* 3829 3829
+ 29967 18867
* 1324 1324
+ 29969 18868
= 29970 1
subst 21090 4025 4017 21088 21091
subst 29971 4300 4017 29972 1908
* 5 18078
+ 18812 29974
= 1 29970
+ 29974 18812
* 17 1796
* 17 29978
+ 29979 1
+ 1 29979
= 29980 29981
spec 15 29974 1908
spec 29982 18812 29983
+ 29974 18867
+ 29979 18868
= 29986 29980
refl 29985
law 29988
subst 29987 18867 18812 18891 29989
+ 1 18868
= 29970 29991
= 29969 1
* 5 18085
* 529 1324
* 17 29995
= 29996 70
= 29995 1
* 3829 142
spec 18437 142 18438
* 1422 529
= 30001 3042
refl 18094
law 30003
subst 30002 556 3829 18441 30004
= 1 30001
spec 19621 142 19622
subst 30006 18094 18085 30007 30004
subst 29998 18094 29999 30005 30008
subst 29998 29999 18078 30000 30009
refl 29994
law 30011
subst 29997 18085 18078 30010 30012
spec 18437 3829 18438
subst 29993 29994 29974 30013 30014
refl 29968
law 30016
subst 29992 29967 29974 30015 30017
subst 29971 29985 29977 29990 30018
subst 29971 29977 29975 29984 30019
subst 29976 29968 29975 30020 30017
+ 260 726
* 30022 250
* 2468 249
= 30024 1
* 726 250
+ 20881 30026
* 726 249
* 1796 249
+ 30028 30029
= 30030 1
+ 18812 30026
* 17 726
* 17 30033
+ 30034 30029
+ 30034 1
= 30035 30036
= 30029 1
* 5 3829
* 142 30039
* 17 1324
* 529 30041
= 30042 1
* 556 3829
* 1422 1324
= 30045 17267
refl 30044
law 30047
subst 30046 556 3829 18441 30048
= 1 30045
spec 19621 3829 19622
subst 30050 30044 30040 30051 30048
subst 30043 30044 29967 30049 30052
subst 30043 29967 29994 30014 30053
subst 30043 29994 29974 30013 30054
* 142 250
* 142 30056
* 529 249
* 529 30058
= 30059 533
= 30058 1
* 5 556
* 17 1422
= 30063 70
refl 30062
law 30065
subst 30064 556 3829 18441 30066
* 3829 5
spec 18437 5 18438
* 556 5
* 1422 17
= 30071 265
refl 30070
law 30073
subst 30072 556 3829 18441 30074
= 1 30071
spec 19621 5 19622
subst 30076 30070 30056 30077 30074
subst 30061 30070 30068 30075 30078
subst 30061 30068 30062 30069 30079
subst 30061 30062 30039 30067 30080
refl 30057
law 30082
subst 30060 30056 30039 30081 30083
* 529 533
= 6342 30085
spec 18197 142 18198
spec 30086 250 30087
subst 30038 30057 30040 30084 30088
subst 30038 30040 29974 30055 30089
refl 30032
law 30091
subst 30037 30026 29974 30090 30092
+ 1 30029
= 30030 30094
= 30028 1
* 142 18167
= 30097 1
* 161 1329
= 30099 19295
refl 20954
law 30101
subst 30100 163 3818 3929 30102
= 1 30099
spec 18855 3818 18856
subst 30104 20954 20931 30105 30102
subst 30098 20954 18867 30103 30106
subst 30098 18867 18871 18890 30107
subst 30098 18871 18812 18889 30108
* 142 18164
= 30110 558
refl 20967
law 30112
subst 30111 18779 18816 18861 30113
= 21123 17891
spec 18103 127 18104
spec 30115 250 30116
subst 30096 20967 20931 30114 30117
subst 30096 20931 18812 30109 30118
refl 30027
law 30120
subst 30095 20881 18812 30119 30121
subst 30031 30032 29975 30093 30122
* 2468 1
+ 21123 6342
= 30124 30125
* 8999 1
+ 6342 59
= 30127 30128
all 30129
spec 80 260 1908
spec 30130 726 30131
spec 30126 250 30132
subst 30025 30027 29975 30123 30133
= 29965 20925
spec 2235 260 2236
* 727 250
refl 30137
law 30138
subst 30135 727 30022 30136 30139
subst 29966 30023 29975 30134 30140
subst 29966 29975 29968 30021 30141
subst 29966 29968 4017 29973 30142
subst 29964 250 208 1908 30143
mp 29951 29962 30144
mp 728 1908 30145
intro 30146
gen 30147
mp 29947 29949 30148
intro 30149
dne 30150
intro 30151
intro 30152
gen 30153
gen 30154
gen 30155
gen 30156
mp 301 29944 30157
intro 30158
= 0 252
= 275 250
imp 30161 89
all 30162
imp 30163 89
spec 2709 252 2710
spec 290 1 1908
spec 289 1 30166
mp 283 30167 23354
mp 283 30168 23354
mp 30164 30165 30169
subst 15925 252 0 1908 15928
mp 30160 30170 30171
intro 30172
intro 30173
gen 30174
mp 295 30159 30175
intro 30176
+ 861 1
= 30178 69
imp 30179 89
all 30180
imp 30181 89
= 30178 5
imp 30183 89
all 30184
imp 30185 89
imp 30186 283
imp 865 30187
spec 18041 861 18042
spec 30188 59 30189
= 51 861
imp 381 283
spec 125 51 1908
spec 30192 861 30193
mp 30191 30194 19106
mp 865 30190 30195
= 30178 163
imp 30197 89
all 30198
imp 30199 89
imp 283 30200
imp 455 30201
= 18017 556
imp 30203 89
all 30204
imp 30205 89
imp 123 30206
imp 1248 30207
all 30208
spec 18032 5 18033
spec 30209 51 30210
spec 30202 1 30211
mp 279 30212 1908
mp 283 30213 1908
mp 30182 30196 30214
intro 30215
intro 30216
gen 30217
gen 30218
mp 291 30177 30219
intro 30220
= 29968 1
* 252 261
* 250 727
= 30224 1
* 252 250
* 250 249
= 30227 1
= 1 4300
refl 268
law 30230
subst 30229 268 4013 4307 30231
* 5 59
= 20603 30233
spec 85 1 4116
spec 30234 250 30235
subst 30228 4013 268 30232 30236
= 20603 30227
refl 30226
law 30239
subst 30238 250 261 20657 30240
subst 30225 30226 268 30237 30241
* 1 18075
+ 20926 30243
= 1 30224
+ 249 260
* 252 30246
* 250 30022
= 30248 1
* 252 249
* 252 260
+ 30250 30251
* 250 260
* 250 726
+ 30253 30254
= 30255 1
+ 20926 30251
+ 18812 30254
+ 18812 1
= 30258 30259
spec 30234 260 30235
refl 30257
law 30262
subst 30260 30251 30243 30261 30263
+ 1 30254
= 30255 30265
spec 30234 249 30235
refl 30252
law 30268
subst 30266 30250 20926 30267 30269
subst 30256 30257 30244 30264 30270
* 250 3730
+ 30253 20603
= 30272 30273
* 249 8
* 249 5
+ 30276 788
= 30275 30277
all 30278
spec 74 252 1908
spec 30279 249 30280
spec 30274 260 30281
subst 30249 30252 30244 30271 30282
= 30224 20603
spec 8915 249 8916
refl 30223
law 30286
subst 30284 261 30246 30285 30287
subst 30225 30247 30244 30283 30288
subst 30245 30223 30244 30289 30287
+ 30243 20926
+ 29974 1
+ 1 29974
= 30292 30293
spec 15 30243 1908
spec 30294 20926 30295
+ 30243 266
= 29985 30292
refl 30297
law 30299
subst 30298 266 20926 20998 30300
+ 1 18867
= 29968 30302
= 29967 1
* 1 18084
= 29994 59
refl 30305
law 30307
subst 30306 18084 18075 18109 30308
spec 18090 263 18091
subst 30304 30305 30243 30309 30310
refl 267
law 30312
subst 30303 264 30243 30311 30313
subst 30222 30297 30291 30301 30314
subst 30222 30291 30244 30296 30315
subst 30222 30244 30223 30290 30316
subst 30222 30223 268 30242 30317
intro 30318
gen 30319
gen 30320
gen 30321
gen 30322
mp 274 30221 30323
intro 30324
= 30246 1
= 1 261
+ 1 260
= 3730 30328
spec 15 249 1908
spec 30329 250 30330
refl 251
law 30332
subst 30327 251 254 30331 30333
subst 30326 251 252 1908 30334
intro 30335
gen 30336
gen 30337
gen 30338
mp 259 30325 30339
intro 30340
= 247 1
+ 0 246
= 30343 2
refl 30343
law 30345
subst 30344 246 0 16996 30346
+ 1 246
= 247 30348
refl 247
law 30350
subst 30349 246 0 16996 30351
subst 30342 30343 25904 30347 30352
subst 30342 25904 0 25906 30353
subst 30342 0 246 19145 30354
mp 248 30341 30355
intro 30356
= 236 235
= 235 21684
imp 30359 21974
imp 24755 30360
= 21684 236
imp 30362 1204
imp 26115 30363
all 30364
spec 241 5 1908
spec 30365 17 30366
spec 30361 1 30367
mp 1282 30368 24790
* 127 6
= 1 30370
refl 235
law 30372
subst 30371 235 236 1908 30373
mp 30358 30369 30374
subst 1011 5 17 30375 5044
mp 37 1908 30376
intro 30377
= 21684 235
= 127 17
imp 30379 30380
imp 147 30381
* 142 208
= 30383 236
imp 30384 22555
imp 17947 30385
all 30386
spec 241 17 1908
spec 30387 5 30388
spec 30382 1 30389
mp 132 30390 1908
mp 237 30391 1908
mp 37 1908 30392
intro 30393
mp 24785 30378 30394
intro 30395
dne 30396
intro 30397
gen 30398
gen 30399
gen 30400
mp 245 30357 30401
intro 30402
= 25809 0
= 142 143
= 1 25464
refl 22293
law 30407
subst 30406 22293 127 22295 30408
subst 30405 0 1 5064 30409
subst 28384 128 17 1908 30410
intro 30411
= 28978 0
= 4317 0
imp 30414 206
spec 233 64 1908
spec 30415 1 30416
+ 3817 5
= 30418 1
* 5 183
= 1 30420
mulS 1 5
law 30422
refl 25809
law 30424
subst 30421 25809 28978 30423 30425
subst 30419 25809 0 1908 30426
mp 30413 30417 30427
mp 206 30412 30428
intro 30429
+ 30370 25809
+ 30370 0
= 30431 30432
+ 1 30420
= 30434 3514
= 30420 0
imp 30435 30436
* 17 412
+ 1 30438
= 30439 13
= 30438 5
imp 30440 30441
all 30442
spec 46 25809 1908
spec 30443 0 30444
spec 30437 30370 30445
* 142 183
+ 30447 30420
= 30448 1
* 128 6
* 5633 183
= 30451 1
* 17 6
* 127 183
= 30454 1
+ 30447 0
= 1 30456
add0 30370
law 30458
refl 30432
law 30460
subst 30457 30432 30370 30459 30461
= 1 30447
refl 30370
law 30464
subst 30463 30370 30453 1908 30465
subst 30455 30370 30432 30462 30466
* 1 183
= 30451 30468
refl 30450
law 30470
subst 30469 128 17 1908 30471
subst 30452 30453 30432 30467 30472
+ 3818 127
+ 64 30474
+ 1 30475
= 1 30451
* 16083 2304
* 27541 26285
= 30479 1
+ 1 64
+ 30481 30474
+ 5 3817
+ 30483 1
+ 5 4317
= 30484 30485
spec 22 64 4659
spec 30486 30474 30487
* 1 2304
* 127 2304
+ 30489 30490
* 5 26285
* 142 26285
+ 30492 30493
= 30494 1
+ 30481 30490
+ 30483 30493
= 30497 30484
= 30493 1
+ 127 3818
spec 5605 3818 5606
+ 4940 163
+ 4906 161
= 30503 1
+ 127 163
+ 142 161
= 30506 143
refl 30505
law 30508
subst 30507 163 3818 3929 30509
= 30503 6746
refl 30502
law 30512
subst 30511 4940 127 4942 30513
subst 30504 30505 30500 30510 30514
spec 9929 5 9930
subst 30499 30502 30500 30515 30516
subst 30499 30500 30474 30501 30517
refl 30496
law 30519
subst 30498 30490 30474 30518 30520
+ 1 30493
= 30494 30522
= 30492 1
+ 52 64
+ 5956 3817
+ 1 3817
= 30526 30527
refl 30525
law 30529
subst 30528 52 1 5962 30530
spec 5974 5 5975
subst 30524 30525 30481 30531 30532
refl 30491
law 30534
subst 30523 30489 30481 30533 30535
subst 30495 30496 30482 30521 30536
* 27541 1
+ 59 558
= 30538 30539
spec 79 127 4646
spec 30540 2304 30541
subst 30480 30491 30482 30537 30542
subst 30480 30482 30476 30488 30543
* 16083 6
* 27541 183
= 30546 30538
refl 30545
law 30548
subst 30547 6 2304 26176 30549
spec 5605 1 5606
subst 30469 128 16083 30551 30471
subst 30452 30545 30478 30550 30552
subst 30452 30478 30476 30544 30553
subst 30477 30450 30476 30554 30471
+ 30474 30481
+ 1329 142
+ 30557 30483
= 30558 1
+ 64 127
+ 1 30560
+ 3818 30561
+ 3817 142
+ 5 30563
+ 1329 30564
= 30565 1
+ 3818 30560
+ 1 30567
+ 1329 30563
+ 5 30569
= 30570 8
+ 1329 4317
+ 3817 3846
= 30572 30573
spec 3862 64 3863
spec 30574 127 30575
refl 30568
law 30577
subst 30571 30567 30475 30576 30578
+ 5 3846
= 3875 30580
spec 3862 1 3863
spec 30581 30560 30582
subst 30566 30568 30476 30579 30583
+ 127 30481
+ 3818 30585
+ 142 30483
+ 1329 30587
= 30588 3846
= 30587 1
+ 127 64
+ 1 30591
+ 142 3817
+ 5 30593
= 30594 8
spec 5605 64 5606
refl 30592
law 30597
subst 30595 30591 30560 30596 30598
spec 7479 1 7480
spec 5597 64 30600
subst 30590 30592 30561 30599 30601
refl 30586
law 30603
subst 30589 30585 30561 30602 30604
+ 30557 1
= 30606 7475
spec 9294 127 9295
spec 30607 30481 30608
subst 30559 30586 30562 30605 30609
subst 30559 30562 30476 30584 30610
+ 30474 25809
+ 30557 30420
= 30613 30606
= 30420 1
= 30420 59
subst 30616 6 2304 26176 30425
subst 30615 30489 30481 30533 30617
refl 30612
law 30619
subst 30614 25809 30481 30618 30620
= 30448 30434
= 30447 1
= 30447 558
subst 30624 6 2304 26176 30465
subst 30623 30490 30474 30518 30625
refl 30431
law 30627
subst 30622 30370 30474 30626 30628
subst 30449 30612 30556 30621 30629
subst 30449 30556 30476 30611 30630
subst 30449 30476 30450 30555 30631
subst 30449 30450 30432 30473 30632
mp 30433 30446 30633
mp 30404 30430 30634
mp 30380 1908 30635
intro 30636
gen 30637
mp 131 1908 30638
intro 30639
dne 30640
intro 30641
intro 30642
gen 30643
gen 30644
gen 30645
mp 242 30403 30646
intro 30647
+ 5 208
= 30649 0
= 208 0
imp 30650 30651
imp 232 30652
all 30653
= 3514 0
imp 30655 23396
ind 232
mp 30656 30657 23411
= 9 0
nz 8
law 30660
s 18
= 30662 1
+ 17 6
= 1 30664
addS 5 1
law 30666
refl 30649
law 30668
subst 30665 30649 9 30667 30669
subst 30663 30649 0 1908 30670
mp 30659 30661 30671
intro 30672
dne 30673
intro 30674
intro 30675
gen 30676
mp 30654 30658 30677
gen 30678
mp 234 30648 30679
intro 30680
spec 24621 1 24622
spec 17695 5 30682
imp 1206 17693
imp 136 30684
spec 225 5 1908
spec 30685 1 30686
mp 123 30687 1908
mp 202 30688 1908
mp 201 30683 30689
mp 219 30690 1908
mp 25057 25058 30691
intro 30692
dne 30693
intro 30694
intro 30695
gen 30696
gen 30697
mp 230 30681 30698
intro 30699
mp 207 29034 1908
spec 942 1 1908
+ 939 5
= 30703 1
= 30703 143
+ 51 16083
+ 127 208
+ 142 6
= 1 30708
= 30708 1
+ 142 2304
= 30711 1
+ 51 5633
= 30713 275
refl 6786
law 30715
subst 30714 128 16083 30551 30716
spec 9759 1 9760
subst 30712 6786 30706 30717 30718
= 30708 143
refl 30707
law 30721
subst 30720 208 275 25173 30722
subst 30710 6785 30706 30719 30723
subst 30709 30707 30706 30724 30722
+ 6783 1
+ 16013 5
= 30727 1
+ 16013 1
= 30729 9758
spec 4208 127 4209
spec 30730 1 30731
subst 30728 6786 30706 30717 30732
= 30703 13
refl 980
law 30735
subst 30734 412 6783 25476 30736
subst 30704 30726 30706 30733 30737
subst 30704 30706 30707 30725 30738
subst 30705 208 5 28735 30739
subst 30704 150 17 10757 30740
mp 17686 30702 30741
intro 30742
mp 944 1908 30743
intro 30744
gen 30745
mp 211 30701 30746
intro 30747
dne 30748
mp 17689 1908 30749
intro 30750
= 127 128
subst 30752 0 1 5064 27859
subst 2761 25 5 1908 30753
mp 37 1908 30754
intro 30755
dne 30756
mp 17689 1908 30757
intro 30758
mp 207 30751 30759
intro 30760
dne 30761
mp 17689 1908 30762
intro 30763
gen 30764
mp 122 1908 30765
intro 30766
dne 30767
intro 30768
intro 30769
gen 30770
gen 30771
mp 226 30700 30772
intro 30773
= 8 183
imp 30775 89
all 30776
imp 30777 89
imp 869 30778
all 30779
imp 221 30780
all 30781
imp 112 89
imp 30783 491
all 30784
ind 221
mp 112 1908 17701
intro 30787
dne 30788
intro 30789
gen 30790
mp 30785 30786 30791
= 8 939
imp 30793 89
all 30794
imp 30795 89
spec 190 1 1908
spec 189 17 30797
spec 24787 1 1908
imp 17802 22763
spec 190 17 1908
spec 30800 1 30801
mp 136 30802 1908
subst 22739 208 5 28735 30803
mp 17689 1908 30804
intro 30805
mp 6073 30799 30806
mp 5025 30798 30807
subst 30796 208 5 28735 30808
mp 21842 1908 30809
intro 30810
gen 30811
mp 211 30701 30812
intro 30813
dne 30814
mp 30778 1908 30815
intro 30816
spec 112 6 1908
subst 25677 0 1 5064 30818
mp 30778 1908 30819
intro 30820
mp 207 30817 30821
intro 30822
dne 30823
intro 30824
gen 30825
intro 30826
gen 30827
mp 30782 30792 30828
mp 222 30774 30829
intro 30830
imp 30651 89
= 6 208
imp 30833 89
all 30834
imp 30835 89
imp 30832 30836
imp 213 30837
all 30838
imp 23396 89
= 0 208
imp 30841 89
all 30842
imp 30843 89
imp 30840 30844
ind 213
mp 23396 1908 17913
intro 30847
dne 30848
intro 30849
mp 30845 30846 30850
= 208 208
spec 30834 1 1908
refl 208
law 30854
mp 30852 30853 30855
intro 30856
intro 30857
intro 30858
gen 30859
mp 30839 30851 30860
mp 214 30831 30861
intro 30862
mp 201 30683 1908
spec 125 1 1908
spec 124 5 30865
subst 1011 5 1 1908 5044
mp 807 30866 30867
mp 219 30864 30868
mp 25057 25058 30869
intro 30870
intro 30871
gen 30872
gen 30873
mp 205 30863 30874
intro 30875
nz 1
law 30877
= 30649 19259
+ 1 6
= 30880 3514
= 6 0
imp 30881 30882
+ 1 183
= 30884 13
= 183 5
imp 30885 30886
all 30887
spec 46 208 1908
spec 30888 0 30889
spec 30883 5 30890
= 30664 1
+ 183 5
= 30893 1
subst 30894 5 19259 27951 1908
+ 51 13
= 1 30893
+ 26285 5
= 30898 1
+ 51 18
= 30900 275
refl 4206
law 30902
subst 30901 8 13 4665 30903
+ 26285 1
= 30905 9742
spec 4208 5 4209
spec 30906 1 30907
subst 30899 4206 30896 30904 30908
= 30893 13
refl 7
law 30911
subst 30910 6 2304 26176 30912
subst 30894 4205 30896 30909 30913
subst 30897 7 30896 30914 30912
+ 17 2304
= 30916 1
spec 9743 1 9748
subst 30917 4206 30896 30904 30918
= 30664 25
subst 30920 208 275 25173 30669
subst 30892 29432 30896 30919 30921
subst 30892 30896 7 30915 30922
subst 30892 7 19259 30895 30923
mp 30879 30891 30924
mp 30651 30878 30925
mp 89 1908 30926
intro 30927
gen 30928
mp 194 1908 30929
intro 30930
dne 30931
intro 30932
gen 30933
mp 197 30876 30934
intro 30935
spec 22793 1 1908
= 16705 208
subst 1011 5 25 27832 5044
= 16705 1
+ 51 42
s 25
= 1 16706
= 16706 1
+ 42 51
+ 622 51
= 30946 1
+ 1 26285
spec 29433 17 29435
+ 1 26102
+ 5 6790
= 30951 8
spec 27210 51 27211
refl 30950
law 30954
subst 30952 26102 26285 30953 30955
= 27632 9744
spec 22 17 4659
spec 30957 51 30958
subst 30947 30950 30948 30956 30959
subst 30947 30948 30941 30949 30960
s 42
= 1 30946
+ 42 0
s 30964
+ 622 0
s 30966
= 30967 208
add0 42
law 30969
refl 30965
law 30971
subst 30968 30964 42 30970 30972
addS 42 0
law 30974
subst 30947 30965 30962 30973 30975
refl 30945
law 30977
subst 30963 30945 30962 30976 30978
= 16706 208
refl 30942
law 30981
subst 30980 25 42 27212 30982
subst 30944 30962 30945 30979 30983
subst 30944 30945 30941 30961 30984
subst 30943 30942 30941 30985 30982
+ 6783 5
= 30987 1
+ 51 150
= 30989 275
refl 9742
law 30991
subst 30990 25 42 27212 30992
= 30726 6786
spec 4208 17 4209
spec 30994 1 30995
subst 30988 9742 30941 30993 30996
= 16705 13
= 412 1
= 1 6790
= 6790 1
= 25463 208
refl 26165
law 31003
subst 31002 26164 17 27858 31004
addS 17 0
law 31006
subst 31001 26165 183 31005 31007
refl 26102
law 31009
subst 31000 26102 183 31008 31010
subst 30999 26102 26285 30953 31011
refl 184
law 31013
subst 30998 183 26285 31012 31014
subst 30940 30905 30941 30997 31015
subst 30940 30941 30942 30986 31016
subst 30938 25 5 30939 31017
mp 185 30937 31018
intro 31019
mp 22795 1908 31020
intro 31021
gen 31022
mp 122 1908 31023
intro 31024
dne 31025
intro 31026
gen 31027
gen 31028
mp 191 30936 31029
intro 31030
spec 145 1 1908
+ 128 5
= 31033 18
= 5634 128
= 5633 127
imp 31035 31036
= 27755 8
= 3414 5
imp 31038 31039
all 31040
spec 40 128 1908
spec 31041 17 31042
spec 31037 5 31043
+ 5633 17
= 31045 1
+ 1 622
+ 148 5
= 1 31048
= 31048 1
+ 528 5
= 31051 1
+ 5 16083
spec 9746 1 9747
spec 32 127 31054
+ 17 5633
= 31056 25
refl 9744
law 31058
subst 31057 128 16083 30551 31059
spec 10685 1 10686
subst 31052 9744 31053 31060 31061
subst 31052 31053 31047 31055 31062
= 31048 13
refl 174
law 31065
subst 31064 150 622 9790 31066
subst 31050 27632 31047 31063 31067
subst 31049 174 31047 31068 31066
+ 16083 5
+ 27541 17
= 31071 1
+ 1 150
+ 5 148
= 31074 8
refl 31073
law 31076
subst 31075 150 622 9790 31077
+ 27541 1
= 31079 5596
spec 22 127 4659
spec 31080 5 31081
subst 31072 31073 31047 31078 31082
= 31045 42
refl 31033
law 31085
subst 31084 128 16083 30551 31086
subst 31046 31070 31047 31083 31087
subst 31046 31047 174 31069 31088
subst 31046 174 18 1908 31089
mp 31034 31044 31090
mp 129 31032 31091
intro 31092
mp 147 1908 31093
intro 31094
gen 31095
mp 177 1908 31096
intro 31097
dne 31098
intro 31099
gen 31100
gen 31101
gen 31102
mp 182 31031 31103
intro 31104
= 25378 161
imp 31106 89
all 31107
imp 31108 89
= 25390 1419
imp 31110 89
all 31111
imp 31112 89
+ 3818 558
+ 1419 31114
= 31115 161
spec 31111 31114 1908
+ 1329 64
+ 11631 31118
= 31119 263
= 1 5146
refl 2226
law 31122
subst 31121 2226 142 1908 31123
subst 2602 142 2226 31124 15604
* 5146 5
+ 1329 31126
+ 11631 31127
* 5146 1
= 31128 31129
= 1 5633
refl 128
law 31132
subst 31131 128 17 1908 31133
subst 450 17 128 31134 4894
= 31128 1
+ 3818 3857
+ 3042 31137
+ 64 31138
* 2226 128
* 5146 5633
= 1 31141
= 31141 1
* 27548 16083
+ 17 688
* 31145 27541
= 31146 1
+ 64 3818
+ 3042 3857
+ 31148 31149
+ 3817 1329
+ 5590 11244
+ 31151 31152
= 31153 1
+ 3818 31149
+ 64 31155
+ 1329 31152
+ 3817 31157
= 31158 4317
+ 1329 5591
+ 5590 3846
= 31160 31161
spec 3862 3042 3863
spec 31162 3857 31163
refl 31156
law 31165
subst 31159 31155 31138 31164 31166
+ 31151 1
= 31168 30573
spec 4470 3818 4471
spec 31169 31149 31170
subst 31154 31156 31139 31167 31171
* 5 16083
* 529 16083
+ 31173 31174
* 17 27541
* 688 27541
+ 31176 31177
= 31178 1
+ 31148 31174
+ 31151 31177
= 31181 31168
= 31177 1
+ 533 1419
+ 689 11631
= 31185 1
+ 3042 1419
+ 5590 11631
= 31188 5591
refl 31187
law 31190
subst 31189 1419 3857 11637 31191
= 31185 11641
refl 31184
law 31194
subst 31193 533 3042 5609 31195
subst 31186 31187 31149 31192 31196
spec 2901 1 2902
spec 2994 127 31198
subst 31183 31184 31149 31197 31199
refl 31180
law 31201
subst 31182 31174 31149 31200 31202
+ 1 31177
= 31178 31204
= 31176 1
+ 59 3818
+ 69 1329
= 31208 3847
refl 31207
law 31210
subst 31209 59 64 4124 31211
spec 72 127 4589
subst 31206 31207 31148 31212 31213
refl 31175
law 31215
subst 31205 31173 31148 31214 31216
subst 31179 31180 31150 31203 31217
* 31145 1
+ 70 691
= 31219 31220
spec 4607 529 4608
spec 31221 16083 31222
subst 31147 31175 31150 31218 31223
subst 31147 31150 31139 31172 31224
* 27548 128
* 31145 5633
= 31227 31219
refl 31226
law 31229
subst 31228 128 16083 30551 31230
* 1 5633
= 31141 31232
spec 11694 5 11695
refl 31140
law 31235
subst 31233 2226 27548 31234 31236
subst 31143 31226 31144 31231 31237
subst 31143 31144 31139 31225 31238
subst 31142 31140 31139 31239 31236
+ 3042 3818
+ 64 31241
+ 3857 31242
+ 5590 1329
+ 3817 31244
+ 11244 31245
= 31246 1
+ 3857 31241
+ 64 31248
+ 11244 31244
+ 3817 31250
= 31251 4317
= 31250 1
+ 3857 3818
+ 3042 31254
+ 11244 1329
+ 5590 31256
= 31257 5591
spec 19895 3818 19896
refl 31255
law 31260
subst 31258 31254 31137 31259 31261
+ 11244 5591
+ 5590 11373
= 31263 31264
spec 11832 3042 11833
spec 31265 3818 31266
subst 31253 31255 31138 31262 31267
refl 31249
law 31269
subst 31252 31248 31138 31268 31270
+ 11244 4317
+ 3817 11373
= 31272 31273
spec 11832 64 11833
spec 31274 31241 31275
subst 31247 31249 31139 31271 31276
+ 3818 9702
+ 3857 31278
+ 11244 31127
= 31280 11373
= 31127 1
+ 64 3042
+ 3818 31283
+ 3817 5590
+ 1329 31285
= 31286 1
+ 3818 3042
+ 64 31288
+ 1329 5590
+ 3817 31290
= 31291 4317
spec 3848 3042 3849
refl 31289
law 31294
subst 31292 31288 31241 31293 31295
spec 30574 3042 30575
subst 31287 31289 31242 31296 31297
= 31127 3846
= 31126 1
* 27548 1
* 31145 5
= 31302 1
+ 59 533
+ 69 689
= 31305 1
+ 64 533
+ 3817 689
= 31308 4317
refl 31307
law 31310
subst 31309 533 3042 5609 31311
= 31305 5647
refl 31304
law 31314
subst 31313 59 64 4124 31315
subst 31306 31307 31283 31312 31316
spec 31221 1 31222
subst 31303 31304 31283 31317 31318
= 31126 64
refl 9702
law 31321
subst 31320 2226 27548 31234 31322
subst 31300 31301 31283 31319 31323
refl 31278
law 31325
subst 31299 9702 31283 31324 31326
subst 31282 31284 31242 31298 31327
refl 31279
law 31329
subst 31281 31278 31242 31328 31330
+ 1 31127
= 31128 31332
+ 1419 31278
refl 31334
law 31335
subst 31333 1419 3857 11637 31336
subst 31136 31279 31243 31331 31337
subst 31136 31243 31139 31277 31338
subst 31136 31139 31140 31240 31339
subst 31130 128 17 31135 31340
subst 31120 2226 142 31125 31341
mp 31116 31117 31342
intro 31343
mp 31113 1908 31344
intro 31345
gen 31346
mp 131 1908 31347
intro 31348
dne 31349
mp 31109 1908 31350
intro 31351
gen 31352
mp 146 1908 31353
intro 31354
dne 31355
intro 31356
intro 31357
gen 31358
gen 31359
gen 31360
gen 31361
mp 173 31105 31362
intro 31363
+ 709 1
= 31365 148
imp 31366 89
all 31367
imp 31368 89
+ 12164 1
= 31370 709
imp 31371 89
all 31372
imp 31373 89
+ 709 8
= 31375 148
spec 31372 8 1908
+ 12164 18
= 31378 16083
= 31378 27763
= 31378 1
+ 5 5661
+ 1 31382
+ 2226 128
+ 5146 5633
= 1 31385
= 31385 1
+ 27548 16083
+ 31145 27541
= 31389 1
+ 1 5661
+ 5 31391
spec 32 5661 31054
+ 529 16083
+ 5 31394
+ 688 27541
+ 17 31396
= 31397 25
= 31396 1
+ 1 709
+ 5 12164
= 31401 8
refl 31400
law 31403
subst 31402 709 5661 14680 31404
spec 12398 1 12399
spec 11683 127 31406
subst 31399 31400 31391 31405 31407
refl 31395
law 31409
subst 31398 31394 31391 31408 31410
+ 31145 1
+ 17 2881
= 31412 31413
spec 6404 529 6405
spec 31414 16083 31415
subst 31390 31395 31392 31411 31416
subst 31390 31392 31383 31393 31417
+ 27548 128
+ 31145 5633
= 31420 31412
refl 31419
law 31422
subst 31421 128 16083 30551 31423
+ 1 5633
= 31385 31425
refl 31384
law 31427
subst 31426 2226 27548 31234 31428
subst 31387 31419 31388 31424 31429
subst 31387 31388 31383 31418 31430
subst 31386 31384 31383 31431 31428
+ 5661 13
+ 15518 4656
= 31434 1
+ 1 27548
+ 127 31436
+ 5 31145
+ 142 31438
= 31439 1
+ 127 27548
+ 1 31441
+ 142 31145
+ 5 31443
= 31444 8
spec 7547 529 7548
refl 31442
law 31447
subst 31445 31441 31382 31446 31448
spec 5597 27548 30600
subst 31440 31442 31383 31449 31450
+ 529 13
+ 127 31452
+ 688 4656
+ 142 31454
= 31455 143
= 31454 1
+ 1 2226
+ 5 5146
= 31459 8
refl 31458
law 31461
subst 31460 2226 27548 31234 31462
spec 11683 5 31406
subst 31457 31458 31436 31463 31464
refl 31453
law 31466
subst 31456 31452 31436 31465 31467
spec 15532 13 15533
subst 31435 31453 31437 31468 31469
subst 31435 31437 31383 31451 31470
+ 5661 8
+ 15518 18
= 31473 15531
refl 31472
law 31475
subst 31474 8 13 4665 31476
+ 1 18
= 31378 31478
refl 31375
law 31480
subst 31479 709 5661 14680 31481
subst 31381 31472 31433 31477 31482
subst 31381 31433 31383 31471 31483
subst 31381 31383 31384 31432 31484
subst 31380 128 17 31135 31485
subst 31379 2226 142 31125 31486
mp 31376 31377 31487
intro 31488
mp 31374 1908 31489
intro 31490
gen 31491
mp 131 1908 31492
intro 31493
dne 31494
mp 31369 1908 31495
intro 31496
gen 31497
mp 146 1908 31498
intro 31499
dne 31500
intro 31501
intro 31502
gen 31503
gen 31504
gen 31505
gen 31506
mp 160 31364 31507
intro 31508
= 5595 17
spec 22781 8 1908
+ 529 18
= 31512 1
= 31512 13
= 1 3414
refl 5633
law 31516
subst 31515 5633 127 1908 31517
subst 3473 127 5633 31518 16215
+ 1 27541
+ 3414 5
= 1 31521
= 31521 1
+ 26638 5
= 31524 1
+ 5 2276
spec 32 142 31054
+ 17 2226
= 31528 25
spec 5680 1 5681
refl 5596
law 31531
subst 31529 143 2276 31530 31532
+ 17 5678
= 27652 31534
spec 6404 142 6405
spec 31535 1 31536
subst 31525 5596 31526 31533 31537
subst 31525 31526 31520 31527 31538
= 31521 13
spec 5680 5 5681
refl 5634
law 31542
subst 31540 5633 27541 31541 31543
subst 31523 31079 31520 31539 31544
subst 31522 5634 31520 31545 31543
+ 142 13
+ 529 4656
= 31548 1
+ 5 3414
= 31550 8
refl 31425
law 31552
subst 31551 5633 27541 31541 31553
spec 11684 1 11685
spec 7478 5 31555
subst 31549 31425 31520 31554 31556
= 31512 5678
refl 5595
law 31559
subst 31558 8 13 4665 31560
subst 31513 31547 31520 31557 31561
subst 31513 31520 5634 31546 31562
subst 31514 5633 127 31519 31563
subst 31513 128 17 31135 31564
mp 31510 31511 31565
intro 31566
mp 22783 1908 31567
intro 31568
gen 31569
mp 131 1908 31570
intro 31571
dne 31572
mp 26115 1908 31573
intro 31574
gen 31575
mp 131 1908 31576
intro 31577
dne 31578
intro 31579
intro 31580
gen 31581
gen 31582
gen 31583
mp 141 31509 31584
intro 31585
= 19259 1
spec 121 0 1908
= 26164 1
subst 31589 5 1 1908 19261
mp 31587 31588 31590
intro 31591
intro 31592
gen 31593
gen 31594
mp 126 31586 31595
intro 31596
= 6802 208
spec 115 51 1908
= 1 6
subst 31600 208 275 25173 30855
subst 25153 275 208 31601 25150
mp 31598 31599 31602
intro 31603
gen 31604
mp 118 31597 31605
intro 31606
spec 110 1 1908
mp 3 31608 19239
intro 31609
gen 31610
mp 113 31607 31611
intro 31612
= 3514 1
spec 105 0 1908
mp 31614 31615 3617
intro 31616
gen 31617
mp 108 31613 31618
intro 31619
= 29485 0
spec 100 0 1908
mul0 1
law 31623
mp 31621 31622 31624
intro 31625
gen 31626
mp 103 31620 31627
intro 31628
spec 95 1 1908
mp 56 31630 5934
intro 31631
gen 31632
mp 98 31629 31633
intro 31634
spec 90 51 1908
mp 53 31636 5962
intro 31637
gen 31638
mp 93 31635 31639
intro 31640
* 69 208
* 17 236
= 31642 31643
imp 84 31644
all 31645
* 59 0
* 5 29485
= 31647 31648
ind 84
* 69 0
= 31651 1
= 20853 70
= 1 21203
refl 29485
law 31655
subst 31654 29485 0 31624 31656
refl 21203
law 31658
subst 31653 0 29485 31657 31659
= 1 20853
subst 31661 21203 0 21211 31659
subst 347 21203 31648 31660 31662
mul0 59
law 31664
subst 31652 0 31648 31663 31665
mp 31649 31650 31666
* 1137 6
= 31668 1
+ 82 69
* 1137 5
+ 31671 1137
= 31672 1
+ 83 69
* 127 69
+ 31675 1137
= 31676 1
+ 59 5
* 17 31678
+ 69 17
* 127 31680
= 31681 456
= 1 30453
mulS 5 1
law 31684
refl 236
law 31686
subst 31683 236 31678 31685 31687
refl 31679
law 31689
subst 31682 31678 236 31688 31690
= 1 31681
* 127 435
+ 31675 456
= 31693 31694
spec 17368 59 17369
spec 31695 5 31696
subst 31692 31679 31674 31697 31690
subst 31677 31679 31643 31691 31698
+ 1 1137
= 31672 31700
refl 31670
law 31702
subst 31701 82 83 1908 31703
subst 31673 31674 31643 31699 31704
mulS 69 1
law 31706
subst 31669 31670 31643 31705 31707
intro 31708
gen 31709
mp 31646 31667 31710
gen 31711
gen 31712
mp 87 31641 31713
intro 31714
* 588 5
= 31716 1
* 1 18
* 5 588
= 31719 1
+ 265 64
= 3840 1
+ 70 64
+ 163 3817
= 31724 22244
spec 66 1 1908
spec 65 5 31726
refl 31723
law 31728
subst 31725 64 59 31727 31729
= 3840 30527
spec 65 17 31726
refl 31721
law 31733
subst 31731 265 70 31732 31734
subst 31722 31723 77 31730 31735
* 5 128
+ 3818 59
= 31737 31738
spec 73 17 4627
spec 31739 5 31740
subst 31720 31721 77 31736 31741
* 588 1
* 1 588
= 31743 31744
spec 66 18 1908
spec 31745 1 31746
subst 31717 31718 77 31742 31747
gen 31748
gen 31749
gen 31750
mp 81 31715 31751
intro 31752
* 17 30649
+ 69 235
= 31754 31755
imp 72 31756
all 31757
* 5 3514
+ 59 21203
= 31759 31760
ind 72
* 17 19259
= 31763 1
+ 59 0
+ 69 0
= 31766 435
refl 31765
law 31768
subst 31767 0 21203 31662 31769
= 1 31766
add0 59
law 31772
subst 31771 31765 59 31773 31769
subst 11148 31765 31760 31770 31774
= 31763 70
refl 31759
law 31777
subst 31776 3514 1 3617 31778
subst 31764 59 31760 31775 31779
mp 31761 31762 31780
* 127 30664
= 31782 1
* 17 9
* 127 30662
= 31785 1
+ 68 17
* 127 18
+ 31788 127
= 31789 1
+ 71 17
+ 1137 163
+ 31792 127
= 31793 1
+ 70 17
+ 69 31795
+ 163 127
+ 1137 31797
= 31798 1138
mulS 17 1
law 31800
subst 30371 235 31795 31801 30373
refl 31796
law 31803
subst 31799 31795 235 31802 31804
+ 31792 1
+ 1137 22244
= 31806 31807
+ 22536 1
+ 1189 8
= 31809 31810
all 31811
spec 23 69 1908
spec 31812 70 31813
spec 31808 17 31814
subst 31794 31796 31755 31805 31815
= 31789 16083
refl 31787
law 31818
subst 31817 68 71 1908 31819
subst 31790 31791 31755 31816 31820
mulS 17 8
law 31822
subst 31786 31787 31755 31821 31823
= 31782 456
refl 31754
law 31826
subst 31825 30649 9 30667 31827
subst 31783 31784 31755 31824 31828
intro 31829
gen 31830
mp 31758 31781 31831
gen 31832
gen 31833
mp 75 31753 31834
intro 31835
* 208 5
= 236 31837
imp 65 31838
all 31839
= 29485 48
ind 65
subst 26054 48 0 19265 26056
subst 21204 0 48 31843 31624
mp 31841 31842 31844
= 30453 1
= 31680 1
+ 64 5
* 6 17
= 1 31849
spec 62 1 1908
spec 61 5 31851
refl 31837
law 31853
subst 31850 31837 31848 31852 31854
= 31680 42
refl 31678
law 31857
subst 31856 59 64 1908 31858
subst 31847 31848 31837 31855 31859
subst 31846 31678 31837 31860 31685
intro 31861
gen 31862
mp 31840 31845 31863
gen 31864
mp 67 31836 31865
intro 31866
* 6 208
+ 236 208
= 31868 31869
imp 61 31870
all 31871
+ 29485 0
= 28861 31873
ind 61
= 28865 1
+ 21203 0
= 1 31877
add0 29485
law 31879
refl 31873
law 31881
subst 31878 31873 29485 31880 31882
subst 347 29485 31873 31883 31657
subst 31876 0 31873 31884 28869
mp 31874 31875 31885
* 183 6
= 31887 1
+ 22808 183
= 31889 1
+ 60 6
+ 69 5
+ 31892 183
= 31893 1
+ 60 5
s 31895
+ 31892 17
s 31897
= 31898 1
+ 31678 1
s 31900
+ 31680 5
s 31902
= 31903 1
+ 31678 208
+ 31680 6
= 31906 30880
refl 31905
law 31908
subst 31907 31678 236 31688 31909
= 1 31906
addS 31678 1
law 31912
subst 31911 31905 31901 31913 31909
subst 31904 31905 31869 31910 31914
= 31898 208
+ 31892 1
+ 435 5
= 31917 31918
+ 22479 1
+ 1138 5
= 31920 31921
all 31922
spec 29 59 1908
spec 31923 1 31924
spec 31919 5 31925
refl 31896
law 31927
subst 31916 31895 31900 31926 31928
subst 31899 31901 31869 31915 31929
addS 60 5
law 31931
subst 31894 31896 31869 31930 31932
= 31889 30884
subst 31934 58 60 1908 28988
subst 31890 31891 31869 31933 31935
mulS 6 1
law 31937
subst 31888 28986 31869 31936 31938
intro 31939
gen 31940
mp 31872 31886 31941
gen 31942
mp 63 31867 31943
intro 31944
* 51 208
= 31946 208
imp 56 31947
all 31948
* 51 0
= 31950 0
ind 56
mul0 51
law 31953
mp 31951 31952 31954
* 51 6
= 31956 1
+ 55 51
+ 1446 51
= 31959 1
+ 55 0
s 31961
+ 1446 0
s 31963
= 31964 1
subst 25166 55 1 1908 25168
= 31964 208
add0 55
law 31968
refl 31962
law 31970
subst 31967 31961 55 31969 31971
subst 31965 25139 208 31966 31972
addS 55 0
law 31974
subst 31960 31962 208 31973 31975
mulS 51 1
law 31977
subst 31957 31958 208 31976 31978
intro 31979
gen 31980
mp 31949 31955 31981
mp 57 31945 31982
intro 31983
= 5956 1
+ 29485 1
+ 21203 5
= 31987 1
= 31987 13
refl 31986
law 31990
subst 31989 29485 0 31624 31991
subst 31988 2 1 19239 31992
mulS 1 0
law 31994
subst 31985 31986 1 31993 31995
gen 31996
mp 54 31984 31997
intro 31998
* 0 208
= 32000 0
imp 49 32001
all 32002
= 246 0
ind 49
mp 32004 32005 16996
* 0 6
= 32007 1
+ 48 0
+ 1449 0
= 32010 1
add0 48
law 32012
subst 32011 48 0 1908 32013
mulS 0 1
law 32015
subst 32008 32009 0 32014 32016
intro 32017
gen 32018
mp 32003 32006 32019
mp 50 31999 32020
intro 32021
= 128 25
imp 32023 30380
= 143 8
imp 32025 22555
all 32026
spec 40 17 1908
spec 32027 5 32028
spec 32024 1 32029
= 622 1
spec 14 5 25149
subst 32031 13 8 32032 1908
subst 27839 42 8 32033 27212
mp 36 32030 32034
intro 32035
gen 32036
gen 32037
gen 32038
mp 47 32022 32039
intro 32040
+ 17 208
= 32042 30649
imp 32043 37
imp 38 32044
all 32045
= 19259 3514
imp 32047 119
ind 38
subst 31589 3514 1 3617 1908
subst 1205 19259 1 32050 27951
intro 32051
mp 32048 32049 32052
= 30942 9
inj 25 8
law 32055
+ 127 6
= 32057 1
subst 32058 30649 9 30667 1908
= 1 32057
addS 17 1
law 32061
refl 32042
law 32063
subst 32060 32042 30942 32062 32064
subst 30944 32042 9 32059 32065
mp 32054 32056 32066
mp 36 1908 32067
intro 32068
intro 32069
gen 32070
mp 32046 32053 32071
gen 32072
gen 32073
mp 41 32041 32074
intro 32075
+ 127 18
= 32077 1
+ 588 5
= 32079 1
+ 17 128
= 605 32081
spec 6404 17 6405
spec 32082 1 32083
= 32079 13
refl 19
law 32086
subst 32085 18 4656 27618 32087
subst 32080 4657 31 32084 32088
= 1 32079
+ 588 1
+ 127 25
= 32091 32092
spec 5636 5 5637
spec 32093 1 32094
subst 32090 19 20 32095 32087
subst 32078 19 31 32089 32096
gen 32097
gen 32098
gen 32099
mp 35 32076 32100
intro 32101
+ 17 13
+ 150 17
= 1 32104
spec 5636 1 5637
spec 6403 5 32106
refl 26
law 32108
subst 32105 26 32103 32107 32109
= 32077 128
refl 20
law 32112
subst 32111 8 13 4665 32113
subst 32078 32103 26 32110 32114
subst 32080 20 26 32115 32095
gen 32116
gen 32117
gen 32118
mp 30 32102 32119
intro 32120
+ 18 208
+ 17 30649
= 32122 32123
imp 21 32124
all 32125
+ 8 0
+ 5 3514
= 32127 32128
ind 21
+ 18 0
= 32131 1
= 18 25
= 1 19259
refl 3514
law 32135
subst 32134 3514 1 3617 32136
subst 32133 1 3514 32137 4425
add0 8
law 32139
subst 32132 8 32128 32138 32140
mp 32129 32130 32141
+ 588 6
= 32143 1
s 19
s 32079
= 32146 1
s 20
s 32077
= 32149 1
+ 17 9
+ 127 30662
= 32152 128
refl 32151
law 32154
subst 32153 9 30649 30670 32155
= 1 32152
addS 17 8
law 32158
subst 32157 32151 32148 32159 32155
subst 32150 32151 32123 32156 32160
= 32146 208
refl 32145
law 32163
subst 32162 19 20 1908 32164
subst 32147 32148 32123 32161 32165
addS 18 1
law 32167
subst 32144 32145 32123 32166 32168
intro 32169
gen 32170
mp 32126 32142 32171
gen 32172
gen 32173
mp 24 32121 32174
intro 32175
+ 208 5
= 30649 32177
imp 14 32178
all 32179
= 3514 2
ind 14
= 1 28305
refl 2
law 32184
subst 32183 2 1 19239 32185
subst 31587 1 2 32186 3617
mp 32181 32182 32187
s 13
+ 6 17
= 1 32190
spec 11 1 1908
spec 10 5 32192
refl 32177
law 32194
subst 32191 32177 32189 32193 32195
= 30662 208
refl 9
law 32198
subst 32197 8 13 1908 32199
subst 30663 32189 32177 32196 32200
subst 30892 9 32177 32201 30667
intro 32202
gen 32203
mp 32180 32188 32204
gen 32205
mp 16 32176 32206
intro 32207
+ 6 208
s 30649
= 32209 32210
imp 10 32211
all 32212
+ 208 0
= 32214 25154
ind 10
+ 6 0
= 32217 1
subst 30833 1 3514 32137 30855
add0 208
law 32220
subst 32218 208 25154 32219 32221
mp 32215 32216 32222
+ 183 6
= 32224 1
s 7
s 30893
= 32227 1
s 9
s 30662
= 32230 208
refl 32229
law 32232
subst 32231 9 30649 30670 32233
= 32227 208
refl 32226
law 32236
subst 32235 7 9 1908 32237
subst 32228 32229 32210 32234 32238
addS 6 1
law 32240
subst 32225 32226 32210 32239 32241
intro 32242
gen 32243
mp 32213 32223 32244
gen 32245
mp 12 32208 32246
intro 32247
+ 0 208
= 32249 208
imp 3 32250
all 32251
= 25904 0
ind 3
mp 32253 32254 25906
+ 0 6
= 32256 1
s 2
s 28305
= 32259 208
refl 32258
law 32261
subst 32260 2 1 1908 32262
addS 0 1
law 32264
subst 32257 32258 208 32263 32265
intro 32266
gen 32267
mp 32252 32255 32268
mp 4 32248 32269"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = (n3 * n3)) → ((n1 = (n4 * n4)) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) → (((((n1 + (n4 * n4)) = (n3 * n3)) → ((((n2 = ((n3 * n3) + (n4 * n4))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n4) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) = n2) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = (Nat.succ 0)) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1))) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n4) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = (((Nat.succ (Nat.succ 0)) * n0) * n1)) → False)) → False) → (n5 = (Nat.succ 0))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 + n4) = (Nat.succ 0)) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = ((n0 * n0) + (n1 * n1))) → False)) → False) → (n5 = (Nat.succ 0))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = (n3 * n3)) ∧ (n1 = (n4 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2))))) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) ∧ (((n1 + (n4 * n4)) = (n3 * n3)) ∧ ((n2 = ((n3 * n3) + (n4 * n4))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 = n4) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) * n5) = n2)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n1))))) → (((n2 + n3) = (Nat.succ 0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1)))) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 = n4) → False) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = (((Nat.succ (Nat.succ 0)) * n0) * n1))) → (n5 = (Nat.succ 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 + n4) = (Nat.succ 0)) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = ((n0 * n0) + (n1 * n1)))) → (n5 = (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))) :=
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
