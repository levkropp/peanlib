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
imp 528 36
imp 523 529
imp 530 36
imp 531 36
imp 516 532
imp 533 36
imp 534 36
imp 510 535
imp 536 36
imp 537 36
imp 499 538
imp 539 36
imp 540 36
imp 469 541
imp 542 36
imp 543 36
imp 460 544
imp 545 36
imp 546 36
imp 407 547
imp 548 36
imp 549 36
imp 373 550
imp 551 36
imp 552 36
imp 347 553
imp 554 36
imp 555 36
imp 330 556
imp 557 36
imp 558 36
imp 312 559
imp 560 36
imp 561 36
imp 301 562
imp 563 36
imp 564 36
imp 269 565
imp 566 36
imp 567 36
imp 261 568
imp 569 36
imp 570 36
imp 242 571
imp 572 36
imp 573 36
imp 239 574
imp 575 36
imp 576 36
imp 226 577
imp 578 36
imp 579 36
imp 159 580
imp 581 36
imp 582 36
imp 149 583
imp 584 36
imp 585 36
imp 120 586
imp 587 36
imp 588 36
imp 84 589
imp 590 36
imp 591 36
imp 74 592
imp 593 36
imp 594 36
imp 54 595
imp 596 36
imp 597 36
imp 46 598
imp 599 36
imp 600 36
imp 43 601
imp 602 36
imp 603 36
imp 34 604
imp 605 36
imp 606 36
imp 17 607
imp 608 36
imp 609 36
imp 3 610
imp 611 36"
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
imp 1715 89
imp 1711 1716
imp 1717 89
imp 1718 89
imp 1704 1719
imp 1720 89
imp 1721 89
imp 1698 1722
imp 1723 89
imp 1724 89
imp 1690 1725
imp 1726 89
imp 1727 89
imp 1673 1728
imp 1729 89
imp 1730 89
imp 1659 1731
imp 1732 89
imp 1733 89
imp 1581 1734
imp 1735 89
imp 1736 89
imp 1547 1737
imp 1738 89
imp 1739 89
imp 1478 1740
imp 1741 89
imp 1742 89
imp 1058 1743
imp 1744 89
imp 1745 89
imp 1454 1746
imp 1747 89
imp 1748 89
imp 1445 1749
imp 1750 89
imp 1751 89
imp 1418 1752
imp 1753 89
imp 1754 89
imp 1413 1755
imp 1756 89
imp 1757 89
imp 1402 1758
imp 1759 89
imp 1760 89
imp 795 1761
imp 1762 89
imp 1763 89
imp 787 1764
imp 1765 89
imp 1766 89
imp 673 1767
imp 1768 89
imp 1769 89
imp 409 1770
imp 1771 89
imp 1772 89
imp 380 1773
imp 1774 89
imp 1775 89
imp 345 1776
imp 1777 89
imp 1778 89
imp 337 1779
imp 1780 89
imp 1781 89
imp 311 1782
imp 1783 89
imp 1784 89
imp 303 1785
imp 1786 89
imp 1787 89
imp 301 1788
imp 1789 89
imp 1790 89
imp 274 1791
imp 1792 89
imp 1793 89
imp 259 1794
imp 1795 89
hyp
mp 248 1797 1797
mp 259 1797 1797
mp 274 1797 1797
mp 301 1797 1797
mp 303 1797 1797
mp 311 1797 1797
mp 337 1797 1797
mp 345 1797 1797
mp 380 1797 1797
mp 409 1797 1797
mp 673 1797 1797
mp 787 1797 1797
mp 795 1797 1797
mp 1402 1797 1797
mp 1413 1797 1797
mp 1418 1797 1797
mp 1445 1797 1797
mp 1454 1797 1797
mp 1058 1797 1797
mp 1478 1797 1797
mp 1547 1797 1797
mp 1581 1797 1797
mp 1659 1797 1797
mp 1673 1797 1797
mp 1690 1797 1797
mp 1698 1797 1797
mp 1704 1797 1797
mp 1711 1797 1797
mp 1715 1825 1797
intro 1826
mp 1718 1824 1827
intro 1828
mp 1721 1823 1829
intro 1830
mp 1724 1822 1831
intro 1832
mp 1727 1821 1833
intro 1834
mp 1730 1820 1835
intro 1836
mp 1733 1819 1837
intro 1838
mp 1736 1818 1839
intro 1840
mp 1739 1817 1841
intro 1842
mp 1742 1816 1843
intro 1844
mp 1745 1815 1845
intro 1846
mp 1748 1814 1847
intro 1848
mp 1751 1813 1849
intro 1850
mp 1754 1812 1851
intro 1852
mp 1757 1811 1853
intro 1854
mp 1760 1810 1855
intro 1856
mp 1763 1809 1857
intro 1858
mp 1766 1808 1859
intro 1860
mp 1769 1807 1861
intro 1862
mp 1772 1806 1863
intro 1864
mp 1775 1805 1865
intro 1866
mp 1778 1804 1867
intro 1868
mp 1781 1803 1869
intro 1870
mp 1784 1802 1871
intro 1872
mp 1787 1801 1873
intro 1874
mp 1790 1800 1875
intro 1876
mp 1793 1799 1877
intro 1878
mp 1796 1798 1879
intro 1880
intro 1881
= 881 249
imp 1883 89
all 1884
imp 1885 89
s 249
+ 1887 1
= 1888 875
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
= 971 249
imp 1896 89
all 1897
imp 1898 89
= 1888 1594
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1899 1904
imp 1905 89
+ 260 1
= 1907 260
imp 1908 89
all 1909
imp 1910 89
s 260
+ 1912 1
* 412 412
= 1913 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1911 1919
imp 1920 89
= 881 260
imp 1922 89
all 1923
imp 1924 89
= 1913 875
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1925 1930
imp 1931 89
imp 1932 1205
imp 1921 1933
= 971 726
imp 1935 89
all 1936
imp 1937 89
s 726
+ 1939 1
= 1940 1594
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
= 881 726
imp 1948 89
all 1949
imp 1950 89
= 1940 875
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1951 1956
imp 1957 89
imp 1958 119
imp 1947 1959
all 1960
spec 1605 250 1797
spec 1961 5 1962
spec 1934 1 1963
spec 888 5 1797
mp 1906 1964 1965
= 971 5
imp 1967 89
all 1968
imp 1969 89
= 7 1594
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1970 1975
imp 1976 89
= 1 249
refl 250
law 1979
subst 1978 250 252 1797 1980
spec 888 1 1797
subst 1977 252 250 1981 1982
mp 1895 1966 1983
intro 1984
gen 1985
gen 1986
mp 1715 1882 1987
intro 1988
+ 1137 556
+ 161 163
+ 1990 1991
= 1992 1
* 5 17
* 5 127
+ 1994 1995
+ 263 1996
+ 265 1997
+ 1991 1990
= 1 1999
= 1999 1
+ 265 1995
+ 263 1994
+ 2002 2003
+ 1995 1329
* 5 142
+ 2006 1334
+ 2005 2007
= 2008 1
+ 1995 2003
+ 265 2010
+ 1329 2007
+ 1995 2012
+ 1995 1
= 2013 2014
= 2012 1
+ 1995 1994
+ 263 2017
+ 1329 1334
+ 2006 2019
+ 2006 1
= 2020 2021
+ 1329 1
+ 1 1329
= 2023 2024
spec 15 1995 1797
spec 2025 1994 2026
refl 2018
law 2028
subst 2022 2017 1996 2027 2029
+ 1329 2021
+ 2006 2023
= 2031 2032
* 127 529
+ 2034 8
+ 2034 1
+ 5 2036
= 2035 2037
all 2038
spec 34 1995 1797
spec 2039 263 2040
spec 2033 1994 2041
subst 2016 2018 1997 2030 2042
refl 2011
law 2044
subst 2015 2010 1997 2043 2045
+ 2005 1
+ 1995 2023
= 2047 2048
+ 1329 5
+ 2050 1
+ 1329 8
= 2051 2052
all 2053
spec 23 265 1797
spec 2054 1995 2055
spec 2049 2003 2056
subst 2009 2011 1998 2046 2057
+ 2002 1428
+ 2005 1990
= 2060 2047
= 1990 1
+ 1994 263
+ 1334 1
+ 1 1334
= 2064 2065
spec 15 1994 1797
spec 2066 263 2067
+ 1994 456
+ 1334 556
= 2070 2064
* 1 142
= 558 2072
spec 66 127 1797
spec 2073 1 2074
refl 2069
law 2076
subst 2071 456 263 2075 2077
+ 1 556
= 1990 2079
= 456 263
spec 66 17 1797
spec 2081 5 2082
refl 1428
law 2084
subst 2080 69 1994 2083 2085
subst 2062 2069 2063 2078 2086
subst 2062 2063 2003 2068 2087
refl 2059
law 2089
subst 2061 1428 2003 2088 2090
+ 1 1990
= 1999 2092
= 1991 1
+ 1995 265
spec 2025 265 2026
+ 1995 70
+ 1329 163
= 2098 2023
spec 2081 1 2082
refl 2097
law 2101
subst 2099 70 265 2100 2102
+ 1 163
= 1991 2104
spec 2073 5 2074
refl 1426
law 2107
subst 2105 163 1995 2106 2108
subst 2094 2097 2095 2103 2109
subst 2094 2095 2002 2096 2110
refl 1706
law 2112
subst 2093 1426 2002 2111 2113
subst 2001 2059 2004 2091 2114
subst 2001 2004 1998 2058 2115
subst 2000 1706 1998 2116 2113
+ 2003 2002
+ 2007 2005
= 2119 1
+ 265 1996
+ 263 2121
+ 2006 2014
+ 1995 2021
= 2123 2124
+ 1324 8
+ 1324 1
+ 5 2127
= 2126 2128
all 2129
spec 34 263 1797
spec 2130 265 2131
spec 2125 1996 2132
+ 1994 2002
+ 263 2134
+ 1334 2005
+ 2006 2136
= 2137 2021
+ 1334 2014
+ 1995 2064
= 2139 2140
* 127 142
+ 2142 8
+ 2142 1
+ 5 2144
= 2143 2145
all 2146
spec 34 1994 1797
spec 2147 265 2148
spec 2141 1995 2149
refl 2135
law 2151
subst 2138 2134 2121 2150 2152
+ 2007 1
+ 2006 2064
= 2154 2155
+ 1324 5
+ 2157 1
= 2158 2126
all 2159
spec 23 263 1797
spec 2160 1994 2161
spec 2156 2002 2162
subst 2120 2135 2122 2153 2163
subst 2120 2122 1998 2133 2164
+ 2003 1426
+ 2007 1991
= 2167 2154
refl 2166
law 2169
subst 2168 1426 2002 2111 2170
+ 1 1991
= 1992 2172
refl 1705
law 2174
subst 2173 1428 2003 2088 2175
subst 1993 2166 2118 2171 2176
subst 1993 2118 1998 2165 2177
subst 1993 1998 1706 2117 2178
gen 2179
gen 2180
gen 2181
gen 2182
mp 1711 1989 2183
intro 2184
* 338 69
* 2186 2186
= 2187 1
* 1 250
* 1 2189
+ 2190 2190
+ 2190 2191
+ 2190 2192
* 249 250
* 367 2194
= 1 2195
= 2195 1
+ 51 51
+ 51 2198
+ 51 2199
* 2200 2190
* 5 249
* 5 2202
* 2200 2203
= 2204 1
* 51 2190
* 2199 2190
+ 2206 2207
* 51 2203
* 2199 2203
+ 2209 2210
= 2211 1
+ 2190 2207
+ 2203 2210
+ 2203 1
= 2214 2215
= 2210 1
* 2198 2190
+ 2206 2218
* 2198 2203
+ 2209 2220
= 2221 1
+ 2190 2218
+ 2203 2220
= 2224 2215
= 2220 1
+ 2206 2206
+ 2209 2209
= 2228 1
+ 2190 2206
+ 2203 2209
= 2231 2215
spec 56 2190 1797
refl 2230
law 2234
subst 2232 2206 2190 2233 2235
+ 1 2209
= 2228 2237
refl 2227
law 2239
subst 2238 2206 2190 2233 2240
subst 2229 2230 2191 2236 2241
* 2198 1
+ 55 55
= 2243 2244
+ 51 5
* 2246 1
+ 55 59
= 2247 2248
all 2249
spec 80 51 1797
spec 2250 51 2251
spec 2245 2190 2252
subst 2226 2227 2191 2242 2253
refl 2223
law 2255
subst 2225 2218 2191 2254 2256
+ 1 2220
= 2221 2258
refl 2219
law 2260
subst 2259 2206 2190 2233 2261
subst 2222 2223 2192 2257 2262
* 2199 1
+ 55 2243
= 2264 2265
spec 2250 2198 2251
spec 2266 2190 2267
subst 2217 2219 2192 2263 2268
refl 2213
law 2270
subst 2216 2207 2192 2269 2271
+ 1 2210
= 2211 2273
refl 2208
law 2275
subst 2274 2206 2190 2233 2276
subst 2212 2213 2193 2272 2277
* 2200 1
+ 55 2264
= 2279 2280
spec 2250 2199 2251
spec 2281 2190 2282
subst 2205 2208 2193 2278 2283
* 2200 1700
* 2200 2194
= 2286 2279
= 2194 1
* 1 64
* 5 2289
* 5 1994
* 17 2291
= 2292 1
* 5 64
* 1 2294
* 17 1994
* 5 2296
= 2297 59
= 2296 1
* 64 5
* 1994 1
* 5 70
= 2301 2302
spec 86 1 1797
spec 85 5 2304
spec 2303 5 2305
* 59 5
* 69 17
= 2308 265
= 70 265
spec 66 5 1797
spec 2310 1 2311
refl 2307
law 2313
subst 2309 59 64 2312 2314
= 1 2308
* 163 1
* 127 59
= 2317 2318
all 2319
spec 86 5 1797
spec 2320 1 2321
spec 84 5 2322
subst 2316 2307 2294 2323 2314
subst 2299 2307 2300 2315 2324
subst 2299 2300 2189 2306 2325
refl 2295
law 2327
subst 2298 2294 2189 2326 2328
spec 2303 64 2305
* 59 64
* 69 1994
* 1 1994
= 2332 2333
refl 2331
law 2335
subst 2334 59 64 2312 2336
= 1 2332
spec 84 64 2322
subst 2338 2331 2290 2339 2336
subst 2293 2331 268 2337 2340
subst 2293 268 2295 2330 2341
subst 2293 2295 2190 2329 2342
* 5 252
* 5 2344
* 17 250
* 17 2346
= 2347 70
= 2346 1
* 1 59
* 5 69
= 2351 59
refl 2350
law 2353
subst 2352 59 64 2312 2354
* 64 1
spec 2303 1 2305
* 59 1
* 69 5
= 2359 64
refl 2358
law 2361
subst 2360 59 64 2312 2362
= 1 2359
spec 84 1 2322
subst 2364 2358 2344 2365 2362
subst 2349 2358 2356 2363 2366
subst 2349 2356 2350 2357 2367
subst 2349 2350 2289 2355 2368
refl 2345
law 2370
subst 2348 2344 2289 2369 2371
* 17 70
= 788 2373
spec 2320 5 2321
spec 2374 252 2375
subst 2288 2345 2290 2372 2376
subst 2288 2290 2190 2343 2377
refl 2285
law 2379
subst 2287 1700 2190 2378 2380
* 1 2194
= 2195 2382
= 367 1
+ 2199 51
= 2385 1
+ 2198 51
+ 51 2387
= 2388 275
+ 2198 1
+ 51 275
= 2390 2391
+ 2246 1
+ 51 8
= 2393 2394
all 2395
spec 23 51 1797
spec 2396 51 2397
spec 2392 51 2398
refl 2388
law 2400
subst 2389 2387 2199 2399 2401
+ 2199 1
+ 51 2390
= 2403 2404
spec 2396 2198 2397
spec 2405 51 2406
subst 2386 2388 2200 2402 2407
s 2199
= 1 2385
+ 2199 0
s 2411
= 2412 208
add0 2199
law 2414
refl 2412
law 2416
subst 2413 2411 2199 2415 2417
addS 2199 0
law 2419
subst 2386 2412 2409 2418 2420
refl 2385
law 2422
subst 2410 2385 2409 2421 2423
= 367 208
= 366 1
s 2198
= 1 2387
= 2387 1
+ 2198 0
s 2430
= 2431 208
add0 2198
law 2433
refl 2431
law 2435
subst 2432 2430 2198 2434 2436
addS 2198 0
law 2438
subst 2429 2431 2427 2437 2439
refl 2387
law 2441
subst 2428 2387 2427 2440 2442
= 366 208
= 1 2198
= 2198 1
+ 51 0
s 2447
= 2448 208
add0 51
law 2450
refl 2448
law 2452
subst 2449 2447 51 2451 2453
addS 51 0
law 2455
subst 2446 2448 338 2454 2456
refl 2198
law 2458
subst 2445 2198 338 2457 2459
refl 366
law 2461
subst 2444 338 2198 2460 2462
subst 2426 2427 2387 2443 2463
subst 2426 2387 2199 2399 2464
refl 367
law 2466
subst 2425 366 2199 2465 2467
subst 2384 2409 2385 2424 2468
subst 2384 2385 2200 2408 2469
refl 1701
law 2471
subst 2383 367 2200 2470 2472
subst 2197 2285 2201 2381 2473
subst 2197 2201 2193 2284 2474
subst 2196 1701 2193 2475 2472
+ 64 64
* 2477 2477
+ 1994 1994
* 2479 2479
= 2480 1
+ 2191 2191
+ 2203 2203
+ 2483 1
+ 2203 2215
= 2484 2485
* 17 260
* 17 2487
+ 2488 5
+ 2489 1
+ 2488 8
= 2490 2491
all 2492
spec 23 2190 1797
spec 2493 2190 2494
spec 2486 2191 2495
* 64 2477
+ 2497 2497
* 1994 2479
+ 2499 2499
= 2500 1
+ 2191 2497
+ 2483 2499
= 2503 2484
= 2499 1
+ 268 268
* 1994 1994
+ 2507 2507
= 2508 1
+ 2190 268
+ 2203 2507
= 2511 2215
= 2507 1
subst 2513 2295 2190 2329 2330
refl 2510
law 2515
subst 2512 268 2190 2514 2516
+ 1 2507
= 2508 2518
refl 2506
law 2520
subst 2519 268 2190 2514 2521
subst 2509 2510 2191 2517 2522
+ 1994 1
* 1994 2524
+ 2507 2301
= 2525 2526
* 1334 8
* 1334 5
* 1334 1
+ 2529 2530
= 2528 2531
all 2532
spec 74 64 1797
spec 2533 64 2534
spec 2527 64 2535
subst 2505 2506 2191 2523 2536
refl 2502
law 2538
subst 2504 2497 2191 2537 2539
+ 1 2499
= 2500 2541
refl 2498
law 2543
subst 2542 2497 2191 2537 2544
subst 2501 2502 2482 2540 2545
* 2479 1
+ 2301 2301
= 2547 2548
+ 1334 5
* 2550 1
+ 2530 59
= 2551 2552
all 2553
spec 80 64 1797
spec 2554 64 2555
spec 2549 2477 2556
subst 2481 2498 2482 2546 2557
subst 2481 2482 2193 2496 2558
* 2477 1633
* 2479 2186
= 2561 2547
= 2186 1
* 2198 64
* 2198 1994
= 2565 1
* 51 64
+ 2567 2567
* 51 1994
+ 2569 2569
= 2570 1
+ 64 2567
+ 1994 2569
= 2573 2524
spec 56 64 1797
refl 2572
law 2576
subst 2574 2567 64 2575 2577
+ 1 2569
= 2570 2579
refl 2568
law 2581
subst 2580 2567 64 2575 2582
subst 2571 2572 2477 2578 2583
spec 2245 64 2252
subst 2566 2568 2477 2584 2585
* 2198 59
* 2198 69
= 2588 2243
refl 2587
law 2590
subst 2589 59 64 2312 2591
* 1 69
= 2186 2593
refl 1633
law 2595
subst 2594 338 2198 2460 2596
subst 2563 2587 2564 2592 2597
subst 2563 2564 2477 2586 2598
refl 2560
law 2600
subst 2562 1633 2477 2599 2601
* 1 2186
= 2187 2603
refl 1699
law 2605
subst 2604 1633 2477 2599 2606
subst 2188 2560 2478 2602 2607
subst 2188 2478 2193 2559 2608
subst 2188 2193 1701 2476 2609
gen 2610
gen 2611
mp 1704 2185 2612
intro 2613
* 367 1137
+ 250 2615
= 2616 1
* 8 5
* 367 2618
+ 252 2619
* 18 17
* 367 2621
+ 250 2622
= 2623 1
+ 8 5
* 2625 2625
* 42 42
* 588 588
= 2627 2628
= 1 18
refl 8
law 2631
subst 2630 8 17 1797 2632
refl 1693
law 2634
subst 2629 17 8 2633 2635
+ 250 250
+ 250 2637
+ 250 2638
+ 64 2639
+ 64 2640
+ 64 2641
+ 64 2642
+ 252 2643
+ 18 17
* 2645 2645
= 1 2646
= 2646 1
+ 5 5
+ 1 2649
* 2650 2650
+ 17 17
+ 5 2652
* 2653 2653
= 2654 1
+ 252 2477
+ 2656 2641
+ 250 2479
+ 249 249
+ 249 2659
+ 249 2660
+ 1994 2661
+ 1994 2662
+ 2658 2663
= 2664 1
+ 2477 2641
+ 252 2666
+ 2479 2663
+ 250 2668
= 2669 881
+ 2479 1
+ 1994 2524
= 2671 2672
+ 2550 1
+ 1334 8
= 2674 2675
all 2676
spec 23 64 1797
spec 2677 64 2678
spec 2673 2641 2679
refl 2667
law 2681
subst 2670 2666 2643 2680 2682
+ 2658 1
+ 250 2671
= 2684 2685
+ 249 5
+ 2687 1
+ 249 8
= 2688 2689
all 2690
spec 23 252 1797
spec 2691 2477 2692
spec 2686 2641 2693
subst 2665 2667 2644 2683 2694
* 1 2650
* 2649 2650
+ 2696 2697
* 5 2653
* 2652 2653
+ 2699 2700
= 2701 1
+ 2656 2697
+ 2658 2700
= 2704 2684
= 2700 1
+ 64 2637
+ 2707 2707
+ 1994 2659
+ 2709 2709
= 2710 1
+ 2637 2707
+ 64 2712
+ 2659 2709
+ 1994 2714
= 2715 2524
= 2714 1
+ 64 2638
+ 250 2718
+ 249 2524
+ 1994 971
= 2720 2721
+ 260 8
+ 5 1907
= 2723 2724
all 2725
spec 34 250 1797
spec 2726 64 2727
spec 2722 2638 2728
+ 250 2707
+ 250 2730
+ 249 2709
+ 249 2732
= 2733 971
spec 2722 2637 2728
refl 2731
law 2736
subst 2734 2730 2718 2735 2737
+ 2659 1
+ 249 971
= 2739 2740
+ 260 5
+ 2742 1
= 2743 2723
all 2744
spec 23 250 1797
spec 2745 250 2746
spec 2741 2707 2747
subst 2717 2731 2719 2738 2748
subst 2717 2719 2640 2729 2749
refl 2713
law 2751
subst 2716 2712 2640 2750 2752
+ 2709 1
+ 1994 2739
= 2754 2755
spec 2677 2637 2678
spec 2756 2707 2757
subst 2711 2713 2641 2753 2758
* 5 2650
+ 2760 2760
* 17 2653
+ 2762 2762
= 2763 1
+ 2707 2760
+ 2709 2762
= 2766 2754
= 2762 1
* 5 2649
+ 59 2769
* 17 2652
+ 69 2771
= 2772 1
+ 64 2769
+ 1994 2771
= 2775 2524
* 17 25
+ 249 70
= 2777 2778
* 127 8
+ 163 456
= 2780 2781
all 2782
spec 74 5 1797
spec 2783 5 2784
spec 2779 5 2785
refl 2774
law 2787
subst 2776 2769 2637 2786 2788
+ 1 2771
= 2772 2790
refl 2770
law 2792
subst 2791 59 64 2312 2793
subst 2773 2774 2707 2789 2794
spec 2783 1 2784
spec 72 2649 2796
subst 2768 2770 2707 2795 2797
refl 2765
law 2799
subst 2767 2760 2707 2798 2800
+ 1 2762
= 2763 2802
refl 2761
law 2804
subst 2803 2760 2707 2798 2805
subst 2764 2765 2708 2801 2806
* 2652 1
+ 70 70
= 2808 2809
* 150 1
+ 456 59
= 2811 2812
all 2813
spec 80 5 1797
spec 2814 5 2815
spec 2810 2650 2816
subst 2706 2761 2708 2807 2817
subst 2706 2708 2641 2759 2818
refl 2703
law 2820
subst 2705 2697 2641 2819 2821
+ 1 2700
= 2701 2823
= 2699 1
* 1 2649
+ 252 2826
* 5 2652
+ 250 2828
= 2829 881
* 5 25
+ 1994 59
= 2831 2832
spec 74 1 1797
spec 73 5 2834
spec 2833 5 2835
refl 2827
law 2837
subst 2830 2826 2477 2836 2838
* 5 8
+ 250 59
= 2840 2841
spec 73 1 2834
spec 2842 2649 2843
subst 2825 2827 2656 2839 2844
refl 2698
law 2846
subst 2824 2696 2656 2845 2847
subst 2702 2703 2657 2822 2848
* 2653 1
+ 59 2808
= 2850 2851
spec 80 1 1797
spec 79 2649 2853
spec 2852 2650 2854
subst 2655 2698 2657 2849 2855
subst 2655 2657 2644 2695 2856
* 2650 2625
* 2653 2645
= 2859 2850
= 2645 1
+ 13 5
+ 5 17
+ 2863 1
= 2864 31
spec 23 1 1797
spec 22 5 2866
spec 2865 5 2867
= 2645 42
= 25 42
spec 15 5 1797
spec 2870 1 2871
refl 2625
law 2873
subst 2869 8 13 2872 2874
subst 2861 2862 2650 2868 2875
refl 2858
law 2877
subst 2860 2625 2650 2876 2878
* 1 2645
= 2646 2880
refl 2626
law 2882
subst 2881 2625 2650 2876 2883
subst 2648 2858 2651 2879 2884
subst 2648 2651 2644 2857 2885
subst 2647 2626 2644 2886 2883
= 2623 881
= 2622 1
+ 64 250
* 2200 2890
+ 1994 249
* 2200 2892
= 2893 1
+ 64 2718
+ 64 2895
+ 2890 2896
+ 1994 2660
+ 1994 2898
+ 1994 2899
+ 2892 2900
= 2901 1
+ 250 2896
+ 64 2903
+ 249 2900
+ 1994 2905
= 2906 2524
= 2905 1
+ 250 2895
+ 64 2909
+ 249 2899
+ 1994 2911
= 2912 2524
= 2911 1
+ 64 2719
+ 249 2898
+ 1994 2916
= 2917 2524
refl 2915
law 2919
subst 2918 2719 2640 2729 2920
spec 2722 2718 2728
subst 2914 2915 2641 2921 2922
refl 2910
law 2924
subst 2913 2909 2641 2923 2925
spec 2722 2895 2728
subst 2908 2910 2642 2926 2927
refl 2904
law 2929
subst 2907 2903 2642 2928 2930
+ 2892 1
= 2932 2721
spec 2677 250 2678
spec 2933 2896 2934
subst 2902 2904 2643 2931 2935
* 51 2890
* 2199 2890
+ 2937 2938
* 51 2892
* 2199 2892
+ 2940 2941
= 2942 1
+ 2890 2938
+ 2892 2941
= 2945 2932
= 2941 1
+ 64 2707
+ 2890 2948
+ 1994 2709
+ 2892 2950
= 2951 1
+ 250 2948
+ 64 2953
+ 249 2950
+ 1994 2955
= 2956 2524
= 2955 1
+ 64 2730
+ 1994 2732
= 2960 2524
refl 2959
law 2962
subst 2961 2730 2718 2735 2963
spec 2722 2707 2728
subst 2958 2959 2895 2964 2965
refl 2954
law 2967
subst 2957 2953 2895 2966 2968
spec 2933 2948 2934
subst 2952 2954 2896 2969 2970
* 2198 2890
+ 2937 2972
* 2198 2892
+ 2940 2974
= 2975 1
+ 2890 2972
+ 2892 2974
= 2978 2932
= 2974 1
+ 2890 2890
+ 2892 2892
= 2982 1
+ 250 2890
+ 64 2984
+ 249 2892
+ 1994 2986
= 2987 2524
spec 2722 250 2728
refl 2985
law 2990
subst 2988 2984 2707 2989 2991
spec 2933 2890 2934
subst 2983 2985 2948 2992 2993
+ 2937 2937
+ 2940 2940
= 2996 1
+ 2890 2937
+ 2892 2940
= 2999 2932
= 2940 1
* 51 250
+ 2567 3002
* 51 249
+ 2569 3004
= 3005 1
+ 64 3002
+ 1994 3004
= 3008 2524
spec 56 250 1797
refl 3007
law 3011
subst 3009 3002 250 3010 3012
+ 1 3004
= 3005 3014
refl 3003
law 3016
subst 3015 2567 64 2575 3017
subst 3006 3007 2890 3013 3018
* 51 2524
+ 2569 55
= 3020 3021
* 51 8
+ 1446 55
= 3023 3024
all 3025
spec 74 51 1797
spec 3026 64 3027
spec 3022 250 3028
subst 3001 3003 2890 3019 3029
refl 2998
law 3031
subst 3000 2937 2890 3030 3032
+ 1 2940
= 2996 3034
refl 2995
law 3036
subst 3035 2937 2890 3030 3037
subst 2997 2998 2981 3033 3038
spec 2245 2890 2252
subst 2980 2995 2981 3039 3040
subst 2980 2981 2948 2994 3041
refl 2977
law 3043
subst 2979 2972 2948 3042 3044
+ 1 2974
= 2975 3046
refl 2973
law 3048
subst 3047 2937 2890 3030 3049
subst 2976 2977 2949 3045 3050
spec 2266 2890 2267
subst 2947 2973 2949 3051 3052
subst 2947 2949 2896 2971 3053
refl 2944
law 3055
subst 2946 2938 2896 3054 3056
+ 1 2941
= 2942 3058
refl 2939
law 3060
subst 3059 2937 2890 3030 3061
subst 2943 2944 2897 3057 3062
spec 2281 2890 2282
subst 2894 2939 2897 3063 3064
subst 2894 2897 2643 2936 3065
* 2200 2618
* 2200 2621
= 3068 2279
= 2621 1
* 13 5
* 2863 1
+ 59 70
= 3072 3073
spec 79 5 2853
spec 3074 5 3075
= 2621 265
refl 2618
law 3078
subst 3077 8 13 2872 3079
subst 3070 3071 2890 3076 3080
refl 3067
law 3082
subst 3069 2618 2890 3081 3083
* 1 2621
= 2622 3085
refl 2619
law 3087
subst 3086 367 2200 2470 3088
subst 2889 3067 2891 3084 3089
subst 2889 2891 2643 3066 3090
refl 2620
law 3092
subst 2888 2619 2643 3091 3093
subst 2624 2644 2626 2887 3094
subst 2624 2626 1693 2636 3095
* 367 265
+ 250 3097
= 3098 2623
refl 17
law 3100
subst 450 17 8 2633 3101
subst 3099 8 17 3102 3093
subst 2617 2620 1693 3096 3103
intro 3104
gen 3105
gen 3106
gen 3107
mp 1698 2614 3108
intro 3109
spec 1678 1 1797
* 556 1
* 142 51
= 3112 3113
imp 3114 89
all 3115
imp 3116 89
imp 1242 89
= 142 0
imp 3119 89
* 1422 1
= 3121 530
imp 3122 89
all 3123
imp 3124 89
imp 3125 484
imp 3120 3126
= 529 0
imp 3128 89
* 688 17
* 3130 1
= 3131 689
imp 3132 89
all 3133
imp 3134 89
imp 3135 484
imp 3129 3136
all 3137
spec 1305 127 1797
spec 3138 1 3139
spec 3127 51 3140
mp 3118 3141 1797
= 3121 5
imp 3143 89
all 3144
imp 3145 89
* 127 51
= 1 3113
spec 53 127 1797
refl 3147
law 3150
subst 3148 3147 127 3149 3151
= 3112 529
imp 3153 89
all 3154
imp 3155 89
= 3112 688
imp 3157 89
all 3158
imp 3159 89
v n7
= 59 3161
imp 3162 89
all 3163
imp 3164 89
imp 732 736
imp 3165 3166
= 558 529
imp 3168 89
all 3169
imp 3170 89
all 3167
imp 3172 89
imp 3171 3173
= 558 688
imp 3175 89
all 3176
imp 3177 89
imp 3174 89
imp 3179 89
imp 3178 3180
mp 3179 1797 1797
intro 3182
intro 3183
mp 3181 1797 3184
intro 3185
dne 3186
mp 3172 1797 1797
intro 3188
intro 3189
mp 3174 3187 3190
intro 3191
dne 3192
spec 3167 456 3193
imp 484 3125
imp 484 3135
all 3196
spec 1299 127 1797
spec 3197 1 3198
spec 3195 17 3199
mp 329 3200 1797
subst 3146 1137 529 1797 3201
mp 3160 3194 3202
spec 3195 5 3199
mp 806 3204 1797
subst 3146 163 142 1797 3205
mp 3156 3203 3206
subst 3146 127 3147 3152 3207
mp 3117 3142 3208
mp 1360 3111 3209
intro 3210
intro 3211
gen 3212
intro 3213
intro 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
gen 3220
gen 3221
mp 1690 3110 3222
intro 3223
spec 1676 1 1797
spec 1675 51 3225
mp 1360 3226 1797
spec 97 1 1797
mp 97 3227 3228
intro 3229
gen 3230
mp 1679 3224 3231
intro 3232
= 8 127
imp 3234 89
all 3235
imp 3236 89
imp 3237 1205
imp 136 3238
spec 229 5 1797
spec 3239 1 3240
imp 207 136
imp 505 3242
spec 487 5 1797
spec 3243 1 3244
mp 484 3245 1797
mp 207 3246 1797
mp 123 3241 3247
spec 487 1 1797
spec 486 5 3249
mp 806 3250 1797
mp 834 3251 1797
mp 219 3248 3252
mp 119 1797 3253
intro 3254
refl 5
law 3256
subst 1011 5 0 1797 3257
subst 119 0 5 3258 1797
intro 3259
= 48 17
imp 3261 89
all 3262
imp 3263 89
spec 832 5 1797
subst 329 1 0 1797 1797
mp 3264 3265 3266
mp 306 3260 3267
refl 1
law 3269
subst 807 1 5 3268 3270
mp 119 1797 3271
intro 3272
mp 207 3255 3273
intro 3274
dne 3275
mp 119 1797 3276
intro 3277
subst 807 1 0 1797 3270
subst 1205 0 1 3279 1797
intro 3280
spec 832 1 1797
subst 806 5 0 1797 1797
mp 831 3282 3283
mp 206 3281 3284
mp 119 1797 3285
intro 3286
mp 834 3278 3287
intro 3288
dne 3289
intro 3290
intro 3291
gen 3292
gen 3293
mp 1677 3233 3294
intro 3295
imp 834 775
= 0 51
= 275 51
imp 3299 89
all 3300
imp 3301 89
imp 347 89
imp 283 3303
spec 204 0 1797
spec 3304 51 3305
= 2447 51
spec 3300 0 1797
mp 3307 3308 2451
intro 3309
mp 3302 3306 3310
+ 0 1535
+ 51 353
= 3312 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 3312 1537
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 342 347
imp 352 3328
imp 3327 3329
+ 127 1535
= 3331 1537
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 342 119
imp 745 3339
imp 3338 3340
all 3341
spec 640 338 1797
spec 3342 0 3343
spec 3330 51 3344
+ 142 1535
= 3346 3313
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
+ 142 353
= 3312 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
+ 529 353
= 3312 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
+ 529 1535
= 3370 1537
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 3327
imp 3369 3378
+ 127 353
= 3312 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3338 3327
imp 3387 3388
all 3389
= 3346 3380
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
= 3346 1537
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3338 3404
imp 3397 3405
all 3406
all 3407
spec 662 338 1797
spec 3408 0 3409
spec 3390 17 3410
spec 3379 51 3411
+ 0 353
= 3346 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 17 1535
= 3421 3362
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3377 3428
= 3421 3380
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3338 3436
all 3437
spec 578 338 1797
spec 3438 17 3439
spec 3429 0 3440
* 529 529
+ 142 3442
+ 3443 1535
+ 0 3442
+ 3445 353
= 3444 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
+ 529 17
+ 3454 1535
+ 0 17
+ 3456 353
= 3455 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
= 3370 3413
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3464 3471
+ 688 17
+ 3473 1535
+ 588 353
= 3474 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
+ 688 1535
= 3483 3380
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3482 3490
all 3491
+ 148 1535
= 3493 3475
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 3397
all 3501
all 3502
spec 1663 338 1797
spec 3503 17 3504
spec 3492 0 3505
spec 3472 260 3506
* 688 688
+ 529 3508
+ 3509 1535
= 3510 1537
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
+ 0 260
+ 0 726
= 1 3519
spec 3 260 1797
refl 3518
law 3522
subst 3520 3518 260 3521 3523
+ 3508 353
= 3421 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
+ 127 726
= 1 3533
refl 1665
law 3535
subst 3534 1665 726 1797 3536
+ 51 1535
+ 3442 353
= 3538 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
+ 3508 1535
= 3547 3313
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
* 3161 3161
+ 3555 1535
= 3556 3313
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 3538 1537
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 3556 1537
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3570 3577
imp 3563 3578
v n8
* 3580 3580
+ 3581 1535
= 3582 3380
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
= 3582 1537
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3338 3596
imp 3589 3597
all 3598
spec 3408 726 3409
spec 3599 51 3600
spec 3579 260 3601
= 51 142
imp 346 3603
= 388 529
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 387 3609
imp 3610 89
imp 352 3611
imp 3612 89
imp 3604 3613
imp 3614 89
= 1 529
imp 346 3616
= 759 688
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 342 3622
imp 3623 89
imp 352 3624
imp 3625 89
imp 3617 3626
imp 3627 89
imp 3628 3577
spec 1546 142 1797
spec 3629 51 3630
subst 3628 5 51 1797 1797
mp 3615 3631 3632
mp 3554 3602 3633
+ 3442 1535
= 3635 3313
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 3547 1537
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 3532
spec 3438 260 3439
spec 3650 51 3651
= 51 127
imp 346 3653
= 388 142
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 387 3659
imp 3660 89
imp 352 3661
imp 3662 89
imp 3654 3663
imp 3664 89
= 1 142
imp 346 3666
= 759 529
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 342 3672
imp 3673 89
imp 352 3674
imp 3675 89
imp 3667 3676
imp 3677 89
imp 3678 3649
spec 1546 127 1797
spec 3679 51 3680
subst 3678 1 51 1797 1797
mp 3665 3681 3682
mp 3642 3652 3683
mp 3546 3634 3684
subst 3532 726 1665 3537 3685
subst 3517 260 3518 3524 3686
mp 3453 3507 3687
mp 3420 3441 3688
mp 3361 3412 3689
= 3538 3354
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
= 3421 3313
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3570 3704
spec 3438 51 3439
spec 3705 17 3706
imp 770 3428
imp 306 3666
= 1060 529
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 618 3714
imp 3715 89
imp 279 3716
imp 3717 89
imp 3709 3718
imp 3719 89
+ 688 456
= 516 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3720 3728
all 3729
spec 1240 17 1797
spec 3730 338 3731
spec 3708 51 3732
mp 1573 3733 1797
mp 3697 3707 3734
mp 3353 3690 3735
mp 3320 3345 3736
= 2198 338
spec 350 51 1797
refl 338
law 3740
subst 1027 338 2198 2460 3741
mp 3738 3739 3742
intro 3743
mp 352 3737 3744
+ 338 0
= 3746 338
spec 385 0 1797
= 3746 1
+ 1 0
= 3746 3750
refl 3746
law 3752
subst 3751 338 2198 2460 3753
subst 3749 2430 2198 2434 3754
subst 3749 2198 338 3742 3755
mp 3747 3748 3756
intro 3757
mp 387 3745 3758
mp 3298 3311 3759
intro 3760
dne 3761
intro 3762
mp 207 1797 1797
mp 317 3763 3764
mp 778 1797 3765
intro 3766
mp 775 1797 1797
mp 206 3768 1797
intro 3769
intro 3770
mp 778 1797 3771
intro 3772
mp 207 3767 3773
intro 3774
dne 3775
intro 3776
mp 834 1797 1797
mp 775 3777 3778
mp 778 1797 3779
intro 3780
mp 306 1797 1797
mp 317 3782 3764
intro 3783
mp 773 1797 3784
intro 3785
dne 3786
intro 3787
mp 778 1797 3788
intro 3789
= 3312 3539
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 3547 3413
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
= 3556 3413
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3327 3577
imp 3811 3812
spec 3599 0 3600
spec 3813 260 3814
= 0 142
imp 346 3816
= 354 529
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 352 3822
imp 3823 89
imp 352 3824
imp 3825 89
imp 3817 3826
imp 3827 89
spec 3629 0 3630
subst 3628 5 0 1797 1797
mp 3828 3829 3830
mp 3804 3815 3831
= 3635 3413
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
spec 3650 0 3651
spec 3679 0 3680
subst 3678 1 0 1797 1797
mp 1560 3841 3842
mp 3839 3840 3843
mp 3797 3832 3844
subst 3532 726 1665 3537 3845
subst 3517 260 3518 3524 3846
mp 3453 3507 3847
mp 3420 3441 3848
mp 3361 3412 3849
mp 3353 3850 3735
mp 3320 3345 3851
mp 352 3852 3744
mp 387 3853 3758
mp 3298 3311 3854
intro 3855
dne 3856
mp 778 1797 3857
intro 3858
mp 207 3790 3859
intro 3860
dne 3861
mp 778 1797 3862
intro 3863
mp 834 3781 3864
intro 3865
dne 3866
intro 3867
imp 745 761
imp 3869 89
spec 344 5 1797
mp 745 3871 1797
intro 3872
mp 745 1797 1797
mp 760 3874 1797
intro 3875
mp 3870 3873 3876
mp 3297 1797 3877
intro 3878
gen 3879
mp 762 1797 3880
intro 3881
dne 3882
intro 3883
mp 763 1797 1797
intro 3885
intro 3886
mp 765 1797 3887
intro 3888
dne 3889
mp 763 3884 3890
intro 3891
mp 342 1797 1797
intro 3893
intro 3894
mp 765 1797 3895
intro 3896
dne 3897
mp 342 3892 3898
intro 3899
mp 767 1797 1797
intro 3901
intro 3902
mp 769 1797 3903
intro 3904
dne 3905
mp 352 3906 3744
mp 766 3900 3907
mp 343 3868 3908
intro 3909
= 17 51
imp 1301 3911
= 980 338
imp 3913 89
all 3914
imp 3915 89
imp 3916 748
imp 3917 89
spec 344 17 1797
mp 3916 3919 1797
intro 3920
mp 3916 1797 1797
mp 747 3922 1797
intro 3923
mp 3918 3921 3924
mp 3912 1797 3925
intro 3926
gen 3927
mp 749 1797 3928
intro 3929
dne 3930
intro 3931
mp 750 1797 1797
intro 3933
intro 3934
mp 752 1797 3935
intro 3936
dne 3937
mp 750 3932 3938
intro 3939
intro 3874
intro 3941
mp 752 1797 3942
intro 3943
dne 3944
mp 745 3940 3945
intro 3946
mp 754 1797 1797
intro 3948
intro 3949
mp 756 1797 3950
intro 3951
dne 3952
mp 352 3953 3744
mp 753 3947 3954
mp 3297 3910 3955
intro 3956
intro 3957
intro 3958
intro 3959
gen 3960
gen 3961
gen 3962
gen 3963
gen 3964
mp 1673 3296 3965
intro 3966
* 3161 5
+ 688 3968
* 3161 1
+ 529 3970
= 3969 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
+ 529 3130
= 3979 692
imp 3980 89
all 3981
imp 3982 89
spec 3976 5 1797
spec 3981 1 1797
+ 17 542
+ 17 543
= 3986 3987
+ 1 3979
+ 142 689
+ 1 3990
= 3989 3991
= 3979 3990
imp 3992 3993
* 3161 127
+ 688 3995
+ 1 3996
= 3997 13
= 3996 5
imp 3998 3999
all 4000
spec 46 542 1797
spec 4001 543 4002
spec 3994 17 4003
+ 127 3979
= 4005 1
+ 709 3130
= 4007 1
+ 142 127
+ 4009 689
= 4010 1
* 1 529
+ 4012 532
+ 127 3990
= 1 4014
= 4014 1
+ 4012 127
+ 17 4017
* 5 688
+ 4019 1
+ 127 4020
+ 4019 128
= 4021 4022
+ 142 8
+ 5 143
= 4024 4025
all 4026
spec 34 17 1797
spec 4027 4012 4028
spec 4023 127 4029
= 4014 128
= 3990 1
+ 127 4012
+ 1 142
= 143 4034
spec 15 127 1797
spec 4035 4012 4036
= 3990 143
* 1 688
= 691 4039
spec 66 529 1797
spec 4040 1 4041
refl 543
law 4043
subst 4038 533 4012 4042 4044
subst 4032 4033 4017 4037 4045
refl 3987
law 4047
subst 4031 543 4017 4046 4048
subst 4016 4018 4013 4030 4049
subst 4015 3987 4013 4050 4048
+ 532 4012
+ 127 142
+ 4053 4019
= 4054 1
+ 17 4033
+ 142 4019
+ 127 4057
= 4058 128
refl 4056
law 4060
subst 4059 4033 4017 4037 4061
+ 4053 1
+ 127 143
= 4063 4064
+ 142 5
+ 4066 1
= 4067 4024
all 4068
spec 23 17 1797
spec 4069 127 4070
spec 4065 4012 4071
subst 4055 4056 4018 4062 4072
subst 4055 4018 4013 4030 4073
+ 4053 689
= 4075 4063
refl 534
law 4077
subst 4076 533 4012 4042 4078
+ 1 689
= 4010 4080
spec 4035 17 4036
refl 675
law 4083
subst 4081 588 532 4082 4084
subst 4011 534 4052 4079 4085
subst 4011 4052 4013 4074 4086
subst 4011 4013 3987 4051 4087
subst 4008 675 3987 4088 1797
* 5 529
+ 4090 528
= 1 4007
+ 528 4090
+ 127 529
* 17 688
+ 4094 4095
= 4096 1
+ 4090 142
+ 17 4098
+ 4095 1
+ 127 4100
+ 4095 128
= 4101 4102
spec 4027 4090 4028
spec 4103 142 4104
+ 142 4090
+ 17 4106
+ 529 4095
+ 127 4108
= 4109 128
+ 529 1
+ 1 529
= 4111 4112
spec 15 142 1797
spec 4113 4090 4114
refl 4107
law 4116
subst 4110 4106 4098 4115 4117
+ 4094 1
+ 127 4111
= 4119 4120
spec 4069 142 4070
spec 4121 4090 4122
subst 4097 4107 4099 4118 4123
subst 4097 4099 4091 4105 4124
+ 4094 3130
= 4126 4119
spec 4040 5 4041
refl 531
law 4129
subst 4127 530 4090 4128 4130
+ 1 3130
= 4007 4132
spec 4113 17 4114
refl 674
law 4135
subst 4133 148 528 4134 4136
subst 4008 531 4093 4131 4137
subst 4008 4093 4091 4125 4138
subst 4092 674 4091 4139 4136
= 4005 128
= 3979 1
= 3979 4111
refl 542
law 4144
subst 4143 530 4090 4128 4145
subst 4142 4106 4098 4115 4146
refl 3986
law 4148
subst 4141 542 4098 4147 4149
subst 4006 4099 4091 4105 4150
subst 4006 4091 674 4140 4151
subst 4006 674 3987 4089 4152
mp 3988 4004 4153
mp 544 3985 4154
intro 4155
mp 3983 3984 4156
intro 4157
mp 3978 1797 4158
intro 4159
gen 4160
mp 678 1797 4161
intro 4162
dne 4163
mp 699 1797 4164
intro 4165
gen 4166
mp 681 1797 4167
intro 4168
dne 4169
intro 4170
gen 4171
gen 4172
gen 4173
gen 4174
mp 1664 3967 4175
intro 4176
= 529 1633
+ 142 252
= 4179 250
= 127 304
imp 4181 1638
imp 4182 89
imp 4183 89
imp 4180 4184
imp 4185 89
imp 4186 89
imp 4178 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 352 1610
imp 4196 89
= 688 1633
+ 529 252
= 4199 250
= 142 304
imp 4201 1638
imp 4202 89
imp 4203 89
imp 4200 4204
imp 4205 89
imp 4206 89
imp 4198 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 387 1564
imp 4216 89
= 3161 1633
+ 688 252
= 4219 250
= 529 304
imp 4221 1638
imp 4222 89
imp 4223 89
imp 4220 4224
imp 4225 89
imp 4226 89
imp 4218 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 940 142
imp 4236 89
all 4237
imp 4238 89
spec 196 127 1797
= 4111 142
imp 4241 89
all 4242
imp 4243 89
= 940 529
imp 4245 89
all 4246
imp 4247 89
+ 1165 1
= 4249 688
imp 4250 89
all 4251
imp 4252 89
+ 688 1
= 4254 5
imp 4255 89
all 4256
imp 4257 89
= 4249 5
imp 4259 89
all 4260
imp 4261 89
imp 4258 4262
imp 4253 4263
s 688
+ 4265 1
= 4266 17
imp 4267 89
all 4268
imp 4269 89
= 4266 5
imp 4271 89
all 4272
imp 4273 89
imp 123 4274
imp 4270 4275
all 4276
spec 140 412 1797
spec 4277 142 4278
spec 4264 127 4279
= 7 688
imp 4281 89
all 4282
imp 4283 89
* 338 17
+ 4285 51
s 4286
+ 4287 1
= 4288 5
imp 4289 89
all 4290
imp 4291 89
+ 1535 51
s 1535
+ 4294 1
= 4295 4285
imp 4296 89
all 4297
imp 4298 89
s 4285
+ 4300 1
* 338 127
= 4301 4302
imp 4303 89
all 4304
imp 4305 89
+ 4302 5
= 4288 4307
imp 4308 89
all 4309
imp 4310 89
imp 283 4311
imp 4306 4312
s 4302
+ 4314 1
* 338 142
= 4315 4316
imp 4317 89
all 4318
imp 4319 89
+ 4302 17
s 4321
+ 4322 1
+ 4316 5
= 4323 4324
imp 4325 89
all 4326
imp 4327 89
imp 123 4328
imp 4320 4329
all 4330
s 4316
+ 4332 1
= 4333 127
imp 4334 89
all 4335
imp 4336 89
+ 4316 17
s 4338
+ 4339 1
= 4340 150
imp 4341 89
all 4342
imp 4343 89
imp 123 4344
imp 4337 4345
all 4346
all 4347
spec 1592 353 1797
spec 4348 1535 4349
spec 4331 51 4350
spec 4313 51 4351
= 7 4302
imp 4353 89
all 4354
imp 4355 89
* 1 338
* 5 338
= 4358 1
+ 1 1
= 1 1535
= 1535 1
* 2198 5
= 4363 1
+ 1446 1446
= 4365 1
+ 1 55
+ 5 1446
= 4368 8
spec 56 1 1797
refl 4367
law 4371
subst 4369 55 1 4370 4372
+ 1 1446
= 4365 4374
refl 2244
law 4376
subst 4375 55 1 4370 4377
subst 4366 4367 4360 4373 4378
spec 2245 1 2252
subst 4364 2244 4360 4379 4380
= 1535 64
refl 353
law 4383
subst 4382 338 2198 2460 4384
subst 4362 2243 4360 4381 4385
subst 4361 353 4360 4386 4384
* 1 2198
* 5 2198
= 4389 1
+ 52 52
* 5 51
+ 4392 4392
= 4393 1
+ 1 52
+ 5 4392
= 4396 8
spec 53 1 1797
refl 4395
law 4399
subst 4397 52 1 4398 4400
+ 1 4392
= 4393 4402
refl 4391
law 4404
subst 4403 52 1 4398 4405
subst 4394 4395 4360 4401 4406
* 5 275
+ 4392 59
= 4408 4409
spec 73 51 2834
spec 4410 51 4411
subst 4390 4391 4360 4407 4412
= 4358 59
refl 4357
law 4415
subst 4414 338 2198 2460 4416
subst 4359 4388 4360 4413 4417
subst 4359 4360 353 4387 4418
* 17 338
s 4420
+ 4421 1
= 4422 5
imp 4423 89
all 4424
imp 4425 89
= 4420 1
= 1 4285
= 4285 1
* 2198 17
= 4430 1
* 51 17
+ 4432 4432
= 4433 1
+ 17 4432
= 4435 25
spec 56 5 1797
refl 4368
law 4438
subst 4436 1446 5 4437 4439
+ 1 4432
= 4433 4441
refl 4365
law 4443
subst 4442 1446 5 4437 4444
subst 4434 4368 2649 4440 4445
spec 2245 5 2252
subst 4431 4365 2649 4446 4447
= 4285 265
refl 1535
law 4450
subst 4449 338 2198 2460 4451
subst 4429 4363 2649 4448 4452
subst 4428 1535 2649 4453 4451
* 17 2198
= 4455 1
* 17 51
+ 4457 4457
= 4458 1
+ 17 4457
= 4460 25
spec 53 5 1797
refl 4396
law 4463
subst 4461 4392 5 4462 4464
+ 1 4457
= 4458 4466
refl 4393
law 4468
subst 4467 4392 5 4462 4469
subst 4459 4396 2649 4465 4470
* 17 275
+ 4457 70
= 4472 4473
spec 2783 51 2784
spec 4474 51 4475
subst 4456 4393 2649 4471 4476
= 4420 70
refl 4358
law 4479
subst 4478 338 2198 2460 4480
subst 4427 4389 2649 4477 4481
subst 4427 2649 1535 4454 4482
= 4422 163
imp 4484 89
all 4485
imp 4486 89
imp 802 4487
imp 352 4488
imp 635 4489
= 980 142
imp 4491 89
all 4492
imp 4493 89
s 1137
+ 4495 1
= 4496 556
imp 4497 89
all 4498
imp 4499 89
imp 123 4500
imp 279 4501
imp 4494 4502
all 4503
spec 956 1 1797
spec 955 5 4505
spec 4504 338 4506
spec 4490 338 4507
imp 136 89
imp 4509 434
spec 620 5 1797
spec 4510 1 4511
mp 215 4512 1797
mp 618 4508 4513
mp 352 4514 3744
spec 107 338 1797
mp 387 4515 4516
subst 4426 4358 1535 4483 4517
subst 4356 4357 353 4419 4518
mp 4299 4352 4519
spec 107 51 1797
mp 3302 4520 4521
subst 4292 4293 142 1797 4522
subst 4284 388 127 1797 4523
mp 4248 4280 4524
+ 726 1
= 4526 726
imp 4527 89
all 4528
imp 4529 89
* 939 939
= 1940 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
+ 3442 1
= 4539 726
imp 4540 89
all 4541
imp 4542 89
+ 3508 1
= 4544 3442
imp 4545 89
all 4546
imp 4547 89
= 881 3442
imp 4549 89
all 4550
imp 4551 89
s 3442
+ 4553 1
= 4554 875
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 4258
imp 4548 4562
= 971 3508
imp 4564 89
all 4565
imp 4566 89
= 881 3508
imp 4568 89
all 4569
imp 4570 89
s 3508
+ 4572 1
= 4573 875
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 123
imp 4567 4581
all 4582
spec 991 260 1797
spec 4583 142 4584
spec 4563 127 4585
+ 3508 3442
+ 4587 1
= 4588 726
imp 4589 89
all 4590
imp 4591 89
= 4539 4587
imp 4593 89
all 4594
imp 4595 89
+ 3555 3508
= 4544 4597
imp 4598 89
all 4599
imp 4600 89
+ 4597 1
= 4602 5
imp 4603 89
all 4604
imp 4605 89
= 4544 5
imp 4607 89
all 4608
imp 4609 89
imp 4606 4610
imp 4601 4611
+ 3555 1
= 4613 17
imp 4614 89
all 4615
imp 4616 89
= 4613 5
imp 4618 89
all 4619
imp 4620 89
imp 123 4621
imp 4617 4622
all 4623
+ 3442 726
spec 140 726 1797
spec 4624 4625 4626
spec 4612 260 4627
+ 726 3442
= 4629 4625
spec 4594 3442 1797
= 1 4587
+ 1 3508
= 4544 4633
spec 15 3442 1797
spec 4634 726 4635
refl 4625
law 4637
subst 4632 4625 4629 4636 4638
mp 4630 4631 4639
intro 4640
mp 4596 4628 4641
= 4625 260
= 4587 1
imp 4644 4606
spec 125 4625 1797
spec 4645 260 4646
mp 4643 4647 1797
mp 4592 4642 4648
mp 4543 4586 4649
spec 888 127 1797
mp 4538 4650 4651
mp 4244 4525 4652
mp 4239 4240 4653
intro 4654
dne 4655
= 3580 1633
+ 3161 252
= 4658 250
= 688 304
imp 4660 1638
imp 4661 89
imp 4662 89
imp 4659 4663
imp 4664 89
imp 4665 89
imp 4657 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
+ 4009 51
= 59 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 1350
all 4680
= 4675 250
= 17 252
imp 4683 89
imp 4682 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
+ 18 51
* 4692 1
= 4693 260
+ 529 142
+ 4695 51
= 59 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 330
all 4701
+ 588 51
* 4703 5
= 4704 252
= 4696 250
imp 4706 1465
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4705 4714
imp 4702 4715
+ 688 529
+ 4717 51
= 59 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 330
all 4723
* 4675 5
= 4725 252
= 4718 250
imp 4727 1465
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4726 4735
imp 4724 4736
all 4737
spec 1477 4692 1797
spec 4738 1 4739
spec 4716 127 4740
mp 4681 4741 1797
= 1 726
imp 2425 89
all 4744
= 367 0
imp 4746 89
spec 213 367 1797
= 0 367
= 275 367
imp 4750 89
all 4751
imp 4752 89
spec 3304 367 3305
+ 51 366
= 4755 367
spec 4751 366 1797
= 4755 1
= 1 367
subst 4759 367 2200 2470 2467
= 4755 275
refl 4755
law 4762
subst 4761 366 2199 2465 4763
subst 4758 2200 367 4760 4764
mp 4756 4757 4765
intro 4766
mp 4753 4754 4767
subst 4759 367 0 1797 2467
mp 4749 4768 4769
intro 4770
mp 4747 4748 4771
= 726 4704
* 726 208
* 4704 208
= 4774 4775
* 3442 208
* 4675 17
* 4778 208
= 4777 4779
= 3442 4778
imp 4780 4781
* 3508 208
= 4783 236
= 3508 5
imp 4784 4785
all 4786
spec 244 726 1797
spec 4787 4704 4788
spec 4782 1 4789
* 3442 1
* 4778 1
= 4791 4792
* 3442 367
= 4794 1
* 367 726
* 4704 367
* 367 3442
= 4798 1
* 367 4704
* 367 4778
= 4801 1
+ 1995 1995
+ 1995 4803
+ 1995 4804
+ 1994 4805
+ 1994 4806
+ 1994 4807
+ 1994 4808
+ 5 4809
+ 5 4810
+ 5 4811
+ 5 4812
* 4778 367
= 1 4814
= 4814 1
+ 5 1996
* 4817 2200
+ 1334 1329
+ 17 4819
* 4820 2200
= 4821 1
+ 5 2649
+ 5 4823
+ 4824 4809
+ 17 2652
+ 17 4826
+ 1329 1329
+ 1329 4828
+ 1329 4829
+ 1334 4830
+ 1334 4831
+ 1334 4832
+ 1334 4833
+ 4827 4834
= 4835 1
+ 4823 4809
+ 5 4837
+ 4826 4834
+ 17 4839
= 4840 25
= 4839 1
+ 2649 4809
+ 5 4843
+ 2652 4834
+ 17 4845
= 4846 25
+ 2652 1
+ 17 25
= 4848 4849
+ 127 8
= 174 4851
all 4852
spec 23 5 1797
spec 4853 5 4854
spec 4850 4809 4855
refl 4844
law 4857
subst 4847 4843 4811 4856 4858
+ 4826 1
+ 17 4848
= 4860 4861
spec 4853 2649 4854
spec 4862 4809 4863
subst 4842 4844 4812 4859 4864
refl 4838
law 4866
subst 4841 4837 4812 4865 4867
+ 4827 1
+ 17 4860
= 4869 4870
spec 4853 4823 4854
spec 4871 4809 4872
subst 4836 4838 4813 4868 4873
* 5 2200
* 1996 2200
+ 4875 4876
* 17 2200
* 4819 2200
+ 4878 4879
= 4880 1
+ 4824 4876
+ 4827 4879
= 4883 4869
= 4879 1
+ 1994 2479
+ 1994 4886
+ 4887 4805
+ 1334 1334
+ 1334 4889
+ 1334 4890
+ 4891 4830
= 4892 1
+ 4886 4805
+ 1994 4894
+ 4890 4830
+ 1334 4896
= 4897 2064
= 4896 1
+ 2479 4805
+ 1994 4900
+ 4889 4830
+ 1334 4902
= 4903 2064
+ 4889 1
+ 1334 2064
= 4905 4906
+ 2142 5
+ 4908 1
= 4909 2143
all 4910
spec 23 1994 1797
spec 4911 1994 4912
spec 4907 4805 4913
refl 4901
law 4915
subst 4904 4900 4807 4914 4916
+ 4890 1
+ 1334 4905
= 4918 4919
spec 4911 2479 4912
spec 4920 4805 4921
subst 4899 4901 4808 4917 4922
refl 4895
law 4924
subst 4898 4894 4808 4923 4925
+ 4891 1
+ 1334 4918
= 4927 4928
spec 4911 4886 4912
spec 4929 4805 4930
subst 4893 4895 4809 4926 4931
* 1994 2200
* 1995 2200
+ 4933 4934
* 1334 2200
* 1329 2200
+ 4936 4937
= 4938 1
+ 4887 4934
+ 4891 4937
= 4941 4927
= 4937 1
* 1995 51
* 1995 2199
+ 4944 4945
* 1329 51
* 1329 2199
+ 4947 4948
= 4949 1
+ 1995 4945
+ 1329 4948
= 4952 2023
= 4948 1
* 1995 2198
+ 4944 4955
* 1329 2198
+ 4947 4957
= 4958 1
+ 1995 4955
+ 1329 4957
= 4961 2023
= 4957 1
+ 4944 4944
+ 4947 4947
= 4965 1
+ 1995 4944
+ 1329 4947
= 4968 2023
spec 53 1995 1797
refl 4967
law 4971
subst 4969 4944 1995 4970 4972
+ 1 4947
= 4965 4974
refl 4964
law 4976
subst 4975 4944 1995 4970 4977
subst 4966 4967 4803 4973 4978
* 1329 275
* 1329 1
+ 4947 4981
= 4980 4982
* 2034 8
* 2034 5
* 2034 1
+ 4985 4986
= 4984 4987
all 4988
spec 74 1995 1797
spec 4989 51 4990
spec 4983 51 4991
subst 4963 4964 4803 4979 4992
refl 4960
law 4994
subst 4962 4955 4803 4993 4995
+ 1 4957
= 4958 4997
refl 4956
law 4999
subst 4998 4944 1995 4970 5000
subst 4959 4960 4804 4996 5001
spec 4983 2198 4991
subst 4954 4956 4804 5002 5003
refl 4951
law 5005
subst 4953 4945 4804 5004 5006
+ 1 4948
= 4949 5008
refl 4946
law 5010
subst 5009 4944 1995 4970 5011
subst 4950 4951 4805 5007 5012
spec 4983 2199 4991
subst 4943 4946 4805 5013 5014
refl 4940
law 5016
subst 4942 4934 4805 5015 5017
+ 1 4937
= 4938 5019
= 4936 1
* 1994 51
* 1994 2199
+ 5022 5023
* 1334 51
* 1334 2199
+ 5025 5026
= 5027 1
+ 1994 5023
+ 1334 5026
= 5030 2064
= 5026 1
* 1994 2198
+ 5022 5033
* 1334 2198
+ 5025 5035
= 5036 1
+ 1994 5033
+ 1334 5035
= 5039 2064
= 5035 1
+ 5022 5022
+ 5025 5025
= 5043 1
+ 1994 5022
+ 1334 5025
= 5046 2064
spec 53 1994 1797
refl 5045
law 5049
subst 5047 5022 1994 5048 5050
+ 1 5025
= 5043 5052
refl 5042
law 5054
subst 5053 5022 1994 5048 5055
subst 5044 5045 2479 5051 5056
* 1334 275
+ 5025 2530
= 5058 5059
* 2142 8
* 2142 5
* 2142 1
+ 5062 5063
= 5061 5064
all 5065
spec 74 1994 1797
spec 5066 51 5067
spec 5060 51 5068
subst 5041 5042 2479 5057 5069
refl 5038
law 5071
subst 5040 5033 2479 5070 5072
+ 1 5035
= 5036 5074
refl 5034
law 5076
subst 5075 5022 1994 5048 5077
subst 5037 5038 4886 5073 5078
spec 5060 2198 5068
subst 5032 5034 4886 5079 5080
refl 5029
law 5082
subst 5031 5023 4886 5081 5083
+ 1 5026
= 5027 5085
refl 5024
law 5087
subst 5086 5022 1994 5048 5088
subst 5028 5029 4887 5084 5089
spec 5060 2199 5068
subst 5021 5024 4887 5090 5091
refl 4935
law 5093
subst 5020 4933 4887 5092 5094
subst 4939 4940 4888 5018 5095
* 4819 1
+ 2530 4981
= 5097 5098
* 4908 1
+ 5063 59
= 5100 5101
all 5102
spec 80 1994 1797
spec 5103 1995 5104
spec 5099 2200 5105
subst 4885 4935 4888 5096 5106
subst 4885 4888 4809 4932 5107
refl 4882
law 5109
subst 4884 4876 4809 5108 5110
+ 1 4879
= 4880 5112
= 4878 1
* 5 2199
+ 4392 5115
* 17 2199
+ 4457 5117
= 5118 1
+ 5 5115
+ 17 5117
= 5121 25
= 5117 1
+ 4392 4389
+ 4457 4455
= 5125 1
+ 5 4389
+ 17 4455
= 5128 25
refl 5127
law 5130
subst 5129 4389 2649 4477 5131
+ 1 4455
= 5125 5133
refl 5124
law 5135
subst 5134 4392 5 4462 5136
subst 5126 5127 4823 5132 5137
spec 4474 2198 4475
subst 5123 5124 4823 5138 5139
refl 5120
law 5141
subst 5122 5115 4823 5140 5142
+ 1 5117
= 5118 5144
refl 5116
law 5146
subst 5145 4392 5 4462 5147
subst 5119 5120 4824 5143 5148
spec 4474 2199 4475
subst 5114 5116 4824 5149 5150
refl 4877
law 5152
subst 5113 4875 4824 5151 5153
subst 4881 4882 4825 5111 5154
* 4820 1
+ 70 5097
= 5156 5157
spec 2814 1996 2815
spec 5158 2200 5159
subst 4822 4877 4825 5155 5160
subst 4822 4825 4813 4874 5161
* 4817 367
* 4820 367
= 5164 5156
refl 5163
law 5166
subst 5165 367 2200 2470 5167
* 1 367
= 4814 5169
= 4778 1
+ 51 532
* 5172 5
+ 51 4053
* 5174 17
= 5175 1
* 532 5
+ 1446 5177
* 4053 17
+ 4432 5179
= 5180 1
+ 5 5177
+ 17 5179
= 5183 25
= 5179 1
+ 69 163
+ 1137 161
= 5187 1
+ 1994 163
+ 1334 161
= 5190 2064
refl 5189
law 5192
subst 5191 163 1995 2106 5193
+ 1 161
= 5187 5195
refl 5186
law 5197
subst 5196 69 1994 2083 5198
subst 5188 5189 1996 5194 5199
* 4053 1
+ 456 558
= 5201 5202
* 4066 1
+ 558 59
= 5204 5205
all 5206
spec 80 17 1797
spec 5207 127 5208
spec 5203 5 5209
subst 5185 5186 1996 5200 5210
refl 5182
law 5212
subst 5184 5177 1996 5211 5213
+ 1 5179
= 5180 5215
refl 5178
law 5217
subst 5216 1446 5 4437 5218
subst 5181 5182 4817 5214 5219
* 5174 1
+ 55 5201
= 5221 5222
spec 2250 532 2251
spec 5223 5 5224
subst 5176 5178 4817 5220 5225
= 4778 265
= 4675 1
+ 532 51
+ 4053 51
= 5230 1
+ 51 127
+ 17 5232
+ 127 275
+ 51 128
= 5234 5235
spec 4027 51 4028
spec 5236 127 5237
+ 127 51
+ 17 5239
+ 142 51
+ 127 5241
= 5242 128
spec 4035 51 4036
refl 5240
law 5245
subst 5243 5239 5232 5244 5246
spec 4065 51 4071
subst 5231 5240 5233 5247 5248
subst 5231 5233 5172 5238 5249
+ 1 51
= 4675 5251
refl 4703
law 5253
subst 5252 588 532 4082 5254
subst 5228 5229 5172 5250 5255
refl 4704
law 5257
subst 5227 4703 5172 5256 5258
subst 5171 5173 4817 5226 5259
refl 4797
law 5261
subst 5170 4704 4817 5260 5262
subst 4816 5163 4818 5168 5263
subst 4816 4818 4813 5162 5264
subst 4815 4797 4813 5265 5262
* 2200 4817
* 2200 4820
= 5268 1
+ 1994 4804
+ 1994 5270
+ 1994 5271
+ 5 5272
+ 5 5273
+ 5 5274
+ 4817 5275
+ 1334 4829
+ 1334 5277
+ 1334 5278
+ 17 5279
+ 17 5280
+ 17 5281
+ 4820 5282
= 5283 1
+ 1996 5275
+ 5 5285
+ 4819 5282
+ 17 5287
= 5288 25
= 5287 1
+ 5 4808
+ 5 5291
+ 5 5292
+ 1994 5293
+ 17 4833
+ 17 5295
+ 17 5296
+ 1334 5297
= 5298 1
+ 1994 5292
+ 5 5300
+ 1334 5296
+ 17 5302
= 5303 25
= 5302 1
+ 1994 5291
+ 5 5306
+ 1334 5295
+ 17 5308
= 5309 25
+ 1334 25
+ 17 2064
= 5311 5312
spec 2147 5 2148
spec 5313 4808 5314
refl 5307
law 5316
subst 5310 5306 4810 5315 5317
spec 5313 5291 5314
subst 5305 5307 4811 5318 5319
refl 5301
law 5321
subst 5304 5300 4811 5320 5322
spec 5313 5292 5314
subst 5299 5301 4812 5323 5324
+ 1995 5275
+ 1994 5326
+ 1329 5282
+ 1334 5328
= 5329 2064
= 5328 1
+ 1995 5274
+ 5 5332
+ 1329 5281
+ 17 5334
= 5335 25
= 5334 1
+ 1995 5273
+ 5 5338
+ 1329 5280
+ 17 5340
= 5341 25
= 5340 1
+ 1995 5272
+ 5 5344
+ 1329 5279
+ 17 5346
= 5347 25
= 5346 1
+ 1995 5271
+ 1994 5350
+ 1329 5278
+ 1334 5352
= 5353 2064
= 5352 1
+ 1995 5270
+ 1994 5356
+ 1329 5277
+ 1334 5358
= 5359 2064
+ 1329 2064
+ 1334 2023
= 5361 5362
spec 2039 1994 2040
spec 5363 4804 5364
refl 5357
law 5366
subst 5360 5356 4806 5365 5367
spec 5363 5270 5364
subst 5355 5357 4807 5368 5369
refl 5351
law 5371
subst 5354 5350 4807 5370 5372
spec 5363 5271 5364
subst 5349 5351 4808 5373 5374
refl 5345
law 5376
subst 5348 5344 4808 5375 5377
+ 1329 25
+ 17 2023
= 5379 5380
spec 2039 5 2040
spec 5381 5272 5382
subst 5343 5345 5291 5378 5383
refl 5339
law 5385
subst 5342 5338 5291 5384 5386
spec 5381 5273 5382
subst 5337 5339 5292 5387 5388
refl 5333
law 5390
subst 5336 5332 5292 5389 5391
spec 5381 5274 5382
subst 5331 5333 5293 5392 5393
refl 5327
law 5395
subst 5330 5326 5293 5394 5396
+ 4819 1
= 5398 5362
spec 4911 1995 4912
spec 5399 5275 5400
subst 5290 5327 5294 5397 5401
subst 5290 5294 4812 5325 5402
refl 5286
law 5404
subst 5289 5285 4812 5403 5405
+ 4820 1
+ 17 5398
= 5407 5408
spec 4853 1996 4854
spec 5409 5275 5410
subst 5284 5286 4813 5406 5411
* 51 4817
* 2199 4817
+ 5413 5414
* 51 4820
* 2199 4820
+ 5416 5417
= 5418 1
+ 4817 5414
+ 4820 5417
= 5421 5407
= 5417 1
+ 1994 4803
+ 1994 5424
+ 5 5425
+ 5 5426
+ 4817 5427
+ 1334 4828
+ 1334 5429
+ 17 5430
+ 17 5431
+ 4820 5432
= 5433 1
+ 1996 5427
+ 5 5435
+ 4819 5432
+ 17 5437
= 5438 25
= 5437 1
+ 5 5271
+ 5 5441
+ 1994 5442
+ 17 5278
+ 17 5444
+ 1334 5445
= 5446 1
+ 1994 5441
+ 5 5448
+ 1334 5444
+ 17 5450
= 5451 25
spec 5313 5271 5314
refl 5449
law 5454
subst 5452 5448 5273 5453 5455
spec 5313 5441 5314
subst 5447 5449 5274 5456 5457
+ 1995 5427
+ 1994 5459
+ 1329 5432
+ 1334 5461
= 5462 2064
= 5461 1
+ 1995 5426
+ 5 5465
+ 1329 5431
+ 17 5467
= 5468 25
= 5467 1
+ 1995 5425
+ 5 5471
+ 1329 5430
+ 17 5473
= 5474 25
= 5473 1
+ 1995 5424
+ 1994 5477
+ 1329 5429
+ 1334 5479
= 5480 2064
spec 5363 4803 5364
refl 5478
law 5483
subst 5481 5477 5270 5482 5484
spec 5363 5424 5364
subst 5476 5478 5271 5485 5486
refl 5472
law 5488
subst 5475 5471 5271 5487 5489
spec 5381 5425 5382
subst 5470 5472 5441 5490 5491
refl 5466
law 5493
subst 5469 5465 5441 5492 5494
spec 5381 5426 5382
subst 5464 5466 5442 5495 5496
refl 5460
law 5498
subst 5463 5459 5442 5497 5499
spec 5399 5427 5400
subst 5440 5460 5443 5500 5501
subst 5440 5443 5274 5458 5502
refl 5436
law 5504
subst 5439 5435 5274 5503 5505
spec 5409 5427 5410
subst 5434 5436 5275 5506 5507
* 2198 4817
+ 5413 5509
* 2198 4820
+ 5416 5511
= 5512 1
+ 4817 5509
+ 4820 5511
= 5515 5407
= 5511 1
+ 4817 4817
+ 4820 4820
= 5519 1
+ 1996 4817
+ 5 5521
+ 4819 4820
+ 17 5523
= 5524 25
= 5523 1
+ 5 5424
+ 1994 5527
spec 5313 5424 5314
+ 1995 4817
+ 1994 5530
+ 1329 4820
+ 1334 5532
= 5533 2064
= 5532 1
+ 1995 1996
+ 5 5536
+ 1329 4819
+ 17 5538
= 5539 25
spec 5363 1995 5364
refl 5537
law 5542
subst 5540 5536 5424 5541 5543
spec 5381 1996 5382
subst 5535 5537 5527 5544 5545
refl 5531
law 5547
subst 5534 5530 5527 5546 5548
spec 5399 4817 5400
subst 5526 5531 5528 5549 5550
subst 5526 5528 5426 5529 5551
refl 5522
law 5553
subst 5525 5521 5426 5552 5554
spec 5409 4817 5410
subst 5520 5522 5427 5555 5556
+ 5413 5413
+ 5416 5416
= 5559 1
+ 4817 5413
+ 4820 5416
= 5562 5407
= 5416 1
* 51 1996
+ 1446 5565
* 51 4819
+ 4432 5567
= 5568 1
+ 5 5565
+ 17 5567
= 5571 25
= 5567 1
* 51 1995
+ 2569 5574
* 51 1334
* 51 1329
+ 5576 5577
= 5578 1
+ 1994 5574
+ 1334 5577
= 5581 2064
spec 56 1995 1797
refl 5580
law 5584
subst 5582 5574 1995 5583 5585
+ 1 5577
= 5578 5587
spec 56 1994 1797
refl 5575
law 5590
subst 5588 2569 1994 5589 5591
subst 5579 5580 1996 5586 5592
* 51 2064
+ 5576 55
= 5594 5595
spec 3026 1994 3027
spec 5596 1995 5597
subst 5573 5575 1996 5593 5598
refl 5570
law 5600
subst 5572 5565 1996 5599 5601
+ 1 5567
= 5568 5603
refl 5566
law 5605
subst 5604 1446 5 4437 5606
subst 5569 5570 4817 5602 5607
* 51 25
+ 4432 55
= 5609 5610
spec 3026 5 3027
spec 5611 1996 5612
subst 5564 5566 4817 5608 5613
refl 5561
law 5615
subst 5563 5413 4817 5614 5616
+ 1 5416
= 5559 5618
refl 5558
law 5620
subst 5619 5413 4817 5614 5621
subst 5560 5561 5518 5617 5622
spec 2245 4817 2252
subst 5517 5558 5518 5623 5624
subst 5517 5518 5427 5557 5625
refl 5514
law 5627
subst 5516 5509 5427 5626 5628
+ 1 5511
= 5512 5630
refl 5510
law 5632
subst 5631 5413 4817 5614 5633
subst 5513 5514 5428 5629 5634
spec 2266 4817 2267
subst 5423 5510 5428 5635 5636
subst 5423 5428 5275 5508 5637
refl 5420
law 5639
subst 5422 5414 5275 5638 5640
+ 1 5417
= 5418 5642
refl 5415
law 5644
subst 5643 5413 4817 5614 5645
subst 5419 5420 5276 5641 5646
spec 2281 4817 2282
subst 5269 5415 5276 5647 5648
subst 5269 5276 4813 5412 5649
* 2200 4704
* 2200 4778
= 5652 2279
refl 5651
law 5654
subst 5653 4704 4817 5260 5655
* 1 4778
= 4801 5657
refl 4800
law 5659
subst 5658 367 2200 2470 5660
subst 4802 5651 5267 5656 5661
subst 4802 5267 4813 5650 5662
subst 4802 4813 4797 5266 5663
+ 3508 4796
+ 3508 4800
= 5665 5666
+ 1 4798
+ 1 4801
= 5668 5669
= 4798 4801
imp 5670 5671
* 367 3508
+ 1 5673
= 5674 13
= 5673 5
imp 5675 5676
all 5677
spec 46 4796 1797
spec 5678 4800 5679
spec 5672 3508 5680
+ 3555 4798
= 5682 1
+ 3508 3555
+ 3555 3581
= 5685 1
+ 3581 3555
= 5687 1
= 3508 1
* 4286 4286
+ 4302 51
* 5691 5691
= 5692 1
* 338 150
+ 5694 51
* 5695 5695
* 338 148
+ 5697 51
* 5698 5698
= 5699 1
+ 127 150
+ 5701 51
* 5702 5
* 367 5703
+ 5692 5704
+ 142 148
+ 5706 51
* 5707 17
* 367 5708
+ 252 5709
+ 3555 4801
= 5710 5711
+ 4316 51
= 1 5713
refl 5691
law 5715
subst 5714 5691 688 1797 5716
+ 143 51
* 5718 17
* 367 5719
+ 3555 5720
= 5721 5711
= 1 148
refl 150
law 5724
subst 5723 150 17 1797 5725
refl 5666
law 5727
subst 5722 17 150 5726 5728
subst 5712 688 5691 5717 5729
+ 260 260
+ 260 5731
+ 260 5732
+ 127 5733
+ 127 5734
+ 127 5735
+ 127 5736
+ 1995 5737
+ 1995 5738
+ 1995 5739
+ 1995 5740
+ 1995 5741
+ 1995 5742
+ 1995 5743
+ 1995 5744
+ 250 5745
+ 250 5746
+ 250 5747
+ 250 5748
+ 5 5749
+ 5 5750
+ 5 5751
+ 5 5752
+ 51 5753
* 5713 5713
+ 5755 5709
= 1 5756
= 5756 1
+ 51 5737
+ 1995 4805
+ 1995 5760
+ 1995 5761
+ 1995 5762
+ 250 5763
+ 250 5764
+ 250 5765
+ 250 5766
+ 5 5767
+ 5 5768
+ 5 5769
+ 5 5770
+ 5759 5771
+ 726 726
+ 726 5773
+ 726 5774
+ 142 5775
+ 142 5776
+ 142 5777
+ 142 5778
+ 51 5779
+ 1329 4830
+ 1329 5781
+ 1329 5782
+ 1329 5783
+ 249 5784
+ 249 5785
+ 249 5786
+ 249 5787
+ 17 5788
+ 17 5789
+ 17 5790
+ 17 5791
+ 5780 5792
= 5793 1
+ 5737 5771
+ 51 5795
+ 5779 5792
+ 51 5797
= 5798 275
= 5797 1
+ 1995 5736
+ 1995 5801
+ 1995 5802
+ 1995 5803
+ 1995 5804
+ 1995 5805
+ 1995 5806
+ 1995 5807
+ 250 5808
+ 250 5809
+ 250 5810
+ 250 5811
+ 5 5812
+ 5 5813
+ 5 5814
+ 5 5815
+ 127 5816
+ 1329 5778
+ 1329 5818
+ 1329 5819
+ 1329 5820
+ 1329 5821
+ 1329 5822
+ 1329 5823
+ 1329 5824
+ 249 5825
+ 249 5826
+ 249 5827
+ 249 5828
+ 17 5829
+ 17 5830
+ 17 5831
+ 17 5832
+ 142 5833
= 5834 1
+ 127 5815
+ 5 5836
+ 142 5832
+ 17 5838
= 5839 25
= 5838 1
+ 127 5814
+ 5 5842
+ 142 5831
+ 17 5844
= 5845 25
= 5844 1
+ 127 5813
+ 5 5848
+ 142 5830
+ 17 5850
= 5851 25
= 5850 1
+ 127 5812
+ 5 5854
+ 142 5829
+ 17 5856
= 5857 25
= 5856 1
+ 127 5811
+ 250 5860
+ 142 5828
+ 249 5862
= 5863 971
= 5862 1
+ 127 5810
+ 250 5866
+ 142 5827
+ 249 5868
= 5869 971
= 5868 1
+ 127 5809
+ 250 5872
+ 142 5826
+ 249 5874
= 5875 971
= 5874 1
+ 127 5808
+ 250 5878
+ 142 5825
+ 249 5880
= 5881 971
= 5880 1
+ 127 5807
+ 1995 5884
+ 142 5824
+ 1329 5886
= 5887 2023
= 5886 1
+ 127 5806
+ 1995 5890
+ 142 5823
+ 1329 5892
= 5893 2023
= 5892 1
+ 127 5805
+ 1995 5896
+ 142 5822
+ 1329 5898
= 5899 2023
= 5898 1
+ 127 5804
+ 1995 5902
+ 142 5821
+ 1329 5904
= 5905 2023
= 5904 1
+ 127 5803
+ 1995 5908
+ 142 5820
+ 1329 5910
= 5911 2023
= 5910 1
+ 127 5802
+ 1995 5914
+ 142 5819
+ 1329 5916
= 5917 2023
= 5916 1
+ 127 5801
+ 1995 5920
+ 142 5818
+ 1329 5922
= 5923 2023
+ 142 2023
+ 1329 143
= 5925 5926
+ 529 8
+ 5 4111
= 5928 5929
all 5930
spec 34 127 1797
spec 5931 1995 5932
spec 5927 5736 5933
refl 5921
law 5935
subst 5924 5920 5738 5934 5936
spec 5927 5801 5933
subst 5919 5921 5739 5937 5938
refl 5915
law 5940
subst 5918 5914 5739 5939 5941
spec 5927 5802 5933
subst 5913 5915 5740 5942 5943
refl 5909
law 5945
subst 5912 5908 5740 5944 5946
spec 5927 5803 5933
subst 5907 5909 5741 5947 5948
refl 5903
law 5950
subst 5906 5902 5741 5949 5951
spec 5927 5804 5933
subst 5901 5903 5742 5952 5953
refl 5897
law 5955
subst 5900 5896 5742 5954 5956
spec 5927 5805 5933
subst 5895 5897 5743 5957 5958
refl 5891
law 5960
subst 5894 5890 5743 5959 5961
spec 5927 5806 5933
subst 5889 5891 5744 5962 5963
refl 5885
law 5965
subst 5888 5884 5744 5964 5966
spec 5927 5807 5933
subst 5883 5885 5745 5967 5968
refl 5879
law 5970
subst 5882 5878 5745 5969 5971
+ 142 971
+ 249 143
= 5973 5974
spec 5931 250 5932
spec 5975 5808 5976
subst 5877 5879 5746 5972 5977
refl 5873
law 5979
subst 5876 5872 5746 5978 5980
spec 5975 5809 5976
subst 5871 5873 5747 5981 5982
refl 5867
law 5984
subst 5870 5866 5747 5983 5985
spec 5975 5810 5976
subst 5865 5867 5748 5986 5987
refl 5861
law 5989
subst 5864 5860 5748 5988 5990
spec 5975 5811 5976
subst 5859 5861 5749 5991 5992
refl 5855
law 5994
subst 5858 5854 5749 5993 5995
+ 142 25
+ 17 143
= 5997 5998
spec 5931 5 5932
spec 5999 5812 6000
subst 5853 5855 5750 5996 6001
refl 5849
law 6003
subst 5852 5848 5750 6002 6004
spec 5999 5813 6000
subst 5847 5849 5751 6005 6006
refl 5843
law 6008
subst 5846 5842 5751 6007 6009
spec 5999 5814 6000
subst 5841 5843 5752 6010 6011
refl 5837
law 6013
subst 5840 5836 5752 6012 6014
spec 5999 5815 6000
subst 5835 5837 5753 6015 6016
+ 5736 5771
+ 127 6018
+ 5778 5792
+ 142 6020
= 6021 143
= 6020 1
+ 1995 5735
+ 1995 6024
+ 1995 6025
+ 1995 6026
+ 1995 6027
+ 1995 6028
+ 1995 6029
+ 1995 6030
+ 250 6031
+ 250 6032
+ 250 6033
+ 250 6034
+ 5 6035
+ 5 6036
+ 5 6037
+ 5 6038
+ 127 6039
+ 1329 5777
+ 1329 6041
+ 1329 6042
+ 1329 6043
+ 1329 6044
+ 1329 6045
+ 1329 6046
+ 1329 6047
+ 249 6048
+ 249 6049
+ 249 6050
+ 249 6051
+ 17 6052
+ 17 6053
+ 17 6054
+ 17 6055
+ 142 6056
= 6057 1
+ 127 6038
+ 5 6059
+ 142 6055
+ 17 6061
= 6062 25
= 6061 1
+ 127 6037
+ 5 6065
+ 142 6054
+ 17 6067
= 6068 25
= 6067 1
+ 127 6036
+ 5 6071
+ 142 6053
+ 17 6073
= 6074 25
= 6073 1
+ 127 6035
+ 5 6077
+ 142 6052
+ 17 6079
= 6080 25
= 6079 1
+ 127 6034
+ 250 6083
+ 142 6051
+ 249 6085
= 6086 971
= 6085 1
+ 127 6033
+ 250 6089
+ 142 6050
+ 249 6091
= 6092 971
= 6091 1
+ 127 6032
+ 250 6095
+ 142 6049
+ 249 6097
= 6098 971
= 6097 1
+ 127 6031
+ 250 6101
+ 142 6048
+ 249 6103
= 6104 971
= 6103 1
+ 127 6030
+ 1995 6107
+ 142 6047
+ 1329 6109
= 6110 2023
= 6109 1
+ 127 6029
+ 1995 6113
+ 142 6046
+ 1329 6115
= 6116 2023
= 6115 1
+ 127 6028
+ 1995 6119
+ 142 6045
+ 1329 6121
= 6122 2023
= 6121 1
+ 127 6027
+ 1995 6125
+ 142 6044
+ 1329 6127
= 6128 2023
= 6127 1
+ 127 6026
+ 1995 6131
+ 142 6043
+ 1329 6133
= 6134 2023
= 6133 1
+ 127 6025
+ 1995 6137
+ 142 6042
+ 1329 6139
= 6140 2023
= 6139 1
+ 127 6024
+ 1995 6143
+ 142 6041
+ 1329 6145
= 6146 2023
spec 5927 5735 5933
refl 6144
law 6149
subst 6147 6143 5801 6148 6150
spec 5927 6024 5933
subst 6142 6144 5802 6151 6152
refl 6138
law 6154
subst 6141 6137 5802 6153 6155
spec 5927 6025 5933
subst 6136 6138 5803 6156 6157
refl 6132
law 6159
subst 6135 6131 5803 6158 6160
spec 5927 6026 5933
subst 6130 6132 5804 6161 6162
refl 6126
law 6164
subst 6129 6125 5804 6163 6165
spec 5927 6027 5933
subst 6124 6126 5805 6166 6167
refl 6120
law 6169
subst 6123 6119 5805 6168 6170
spec 5927 6028 5933
subst 6118 6120 5806 6171 6172
refl 6114
law 6174
subst 6117 6113 5806 6173 6175
spec 5927 6029 5933
subst 6112 6114 5807 6176 6177
refl 6108
law 6179
subst 6111 6107 5807 6178 6180
spec 5927 6030 5933
subst 6106 6108 5808 6181 6182
refl 6102
law 6184
subst 6105 6101 5808 6183 6185
spec 5975 6031 5976
subst 6100 6102 5809 6186 6187
refl 6096
law 6189
subst 6099 6095 5809 6188 6190
spec 5975 6032 5976
subst 6094 6096 5810 6191 6192
refl 6090
law 6194
subst 6093 6089 5810 6193 6195
spec 5975 6033 5976
subst 6088 6090 5811 6196 6197
refl 6084
law 6199
subst 6087 6083 5811 6198 6200
spec 5975 6034 5976
subst 6082 6084 5812 6201 6202
refl 6078
law 6204
subst 6081 6077 5812 6203 6205
spec 5999 6035 6000
subst 6076 6078 5813 6206 6207
refl 6072
law 6209
subst 6075 6071 5813 6208 6210
spec 5999 6036 6000
subst 6070 6072 5814 6211 6212
refl 6066
law 6214
subst 6069 6065 5814 6213 6215
spec 5999 6037 6000
subst 6064 6066 5815 6216 6217
refl 6060
law 6219
subst 6063 6059 5815 6218 6220
spec 5999 6038 6000
subst 6058 6060 5816 6221 6222
+ 5735 5771
+ 127 6224
+ 5777 5792
+ 142 6226
= 6227 143
= 6226 1
+ 1995 5734
+ 1995 6230
+ 1995 6231
+ 1995 6232
+ 1995 6233
+ 1995 6234
+ 1995 6235
+ 1995 6236
+ 250 6237
+ 250 6238
+ 250 6239
+ 250 6240
+ 5 6241
+ 5 6242
+ 5 6243
+ 5 6244
+ 127 6245
+ 1329 5776
+ 1329 6247
+ 1329 6248
+ 1329 6249
+ 1329 6250
+ 1329 6251
+ 1329 6252
+ 1329 6253
+ 249 6254
+ 249 6255
+ 249 6256
+ 249 6257
+ 17 6258
+ 17 6259
+ 17 6260
+ 17 6261
+ 142 6262
= 6263 1
+ 127 6244
+ 5 6265
+ 142 6261
+ 17 6267
= 6268 25
= 6267 1
+ 127 6243
+ 5 6271
+ 142 6260
+ 17 6273
= 6274 25
= 6273 1
+ 127 6242
+ 5 6277
+ 142 6259
+ 17 6279
= 6280 25
= 6279 1
+ 127 6241
+ 5 6283
+ 142 6258
+ 17 6285
= 6286 25
= 6285 1
+ 127 6240
+ 250 6289
+ 142 6257
+ 249 6291
= 6292 971
= 6291 1
+ 127 6239
+ 250 6295
+ 142 6256
+ 249 6297
= 6298 971
= 6297 1
+ 127 6238
+ 250 6301
+ 142 6255
+ 249 6303
= 6304 971
= 6303 1
+ 127 6237
+ 250 6307
+ 142 6254
+ 249 6309
= 6310 971
= 6309 1
+ 127 6236
+ 1995 6313
+ 142 6253
+ 1329 6315
= 6316 2023
= 6315 1
+ 127 6235
+ 1995 6319
+ 142 6252
+ 1329 6321
= 6322 2023
= 6321 1
+ 127 6234
+ 1995 6325
+ 142 6251
+ 1329 6327
= 6328 2023
= 6327 1
+ 127 6233
+ 1995 6331
+ 142 6250
+ 1329 6333
= 6334 2023
= 6333 1
+ 127 6232
+ 1995 6337
+ 142 6249
+ 1329 6339
= 6340 2023
= 6339 1
+ 127 6231
+ 1995 6343
+ 142 6248
+ 1329 6345
= 6346 2023
= 6345 1
+ 127 6230
+ 1995 6349
+ 142 6247
+ 1329 6351
= 6352 2023
spec 5927 5734 5933
refl 6350
law 6355
subst 6353 6349 6024 6354 6356
spec 5927 6230 5933
subst 6348 6350 6025 6357 6358
refl 6344
law 6360
subst 6347 6343 6025 6359 6361
spec 5927 6231 5933
subst 6342 6344 6026 6362 6363
refl 6338
law 6365
subst 6341 6337 6026 6364 6366
spec 5927 6232 5933
subst 6336 6338 6027 6367 6368
refl 6332
law 6370
subst 6335 6331 6027 6369 6371
spec 5927 6233 5933
subst 6330 6332 6028 6372 6373
refl 6326
law 6375
subst 6329 6325 6028 6374 6376
spec 5927 6234 5933
subst 6324 6326 6029 6377 6378
refl 6320
law 6380
subst 6323 6319 6029 6379 6381
spec 5927 6235 5933
subst 6318 6320 6030 6382 6383
refl 6314
law 6385
subst 6317 6313 6030 6384 6386
spec 5927 6236 5933
subst 6312 6314 6031 6387 6388
refl 6308
law 6390
subst 6311 6307 6031 6389 6391
spec 5975 6237 5976
subst 6306 6308 6032 6392 6393
refl 6302
law 6395
subst 6305 6301 6032 6394 6396
spec 5975 6238 5976
subst 6300 6302 6033 6397 6398
refl 6296
law 6400
subst 6299 6295 6033 6399 6401
spec 5975 6239 5976
subst 6294 6296 6034 6402 6403
refl 6290
law 6405
subst 6293 6289 6034 6404 6406
spec 5975 6240 5976
subst 6288 6290 6035 6407 6408
refl 6284
law 6410
subst 6287 6283 6035 6409 6411
spec 5999 6241 6000
subst 6282 6284 6036 6412 6413
refl 6278
law 6415
subst 6281 6277 6036 6414 6416
spec 5999 6242 6000
subst 6276 6278 6037 6417 6418
refl 6272
law 6420
subst 6275 6271 6037 6419 6421
spec 5999 6243 6000
subst 6270 6272 6038 6422 6423
refl 6266
law 6425
subst 6269 6265 6038 6424 6426
spec 5999 6244 6000
subst 6264 6266 6039 6427 6428
+ 5734 5771
+ 127 6430
+ 5776 5792
+ 142 6432
= 6433 143
= 6432 1
+ 1995 5733
+ 1995 6436
+ 1995 6437
+ 1995 6438
+ 1995 6439
+ 1995 6440
+ 1995 6441
+ 1995 6442
+ 250 6443
+ 250 6444
+ 250 6445
+ 250 6446
+ 5 6447
+ 5 6448
+ 5 6449
+ 5 6450
+ 127 6451
+ 1329 5775
+ 1329 6453
+ 1329 6454
+ 1329 6455
+ 1329 6456
+ 1329 6457
+ 1329 6458
+ 1329 6459
+ 249 6460
+ 249 6461
+ 249 6462
+ 249 6463
+ 17 6464
+ 17 6465
+ 17 6466
+ 17 6467
+ 142 6468
= 6469 1
+ 127 6450
+ 5 6471
+ 142 6467
+ 17 6473
= 6474 25
= 6473 1
+ 127 6449
+ 5 6477
+ 142 6466
+ 17 6479
= 6480 25
= 6479 1
+ 127 6448
+ 5 6483
+ 142 6465
+ 17 6485
= 6486 25
= 6485 1
+ 127 6447
+ 5 6489
+ 142 6464
+ 17 6491
= 6492 25
= 6491 1
+ 127 6446
+ 250 6495
+ 142 6463
+ 249 6497
= 6498 971
= 6497 1
+ 127 6445
+ 250 6501
+ 142 6462
+ 249 6503
= 6504 971
= 6503 1
+ 127 6444
+ 250 6507
+ 142 6461
+ 249 6509
= 6510 971
= 6509 1
+ 127 6443
+ 250 6513
+ 142 6460
+ 249 6515
= 6516 971
= 6515 1
+ 127 6442
+ 1995 6519
+ 142 6459
+ 1329 6521
= 6522 2023
= 6521 1
+ 127 6441
+ 1995 6525
+ 142 6458
+ 1329 6527
= 6528 2023
= 6527 1
+ 127 6440
+ 1995 6531
+ 142 6457
+ 1329 6533
= 6534 2023
= 6533 1
+ 127 6439
+ 1995 6537
+ 142 6456
+ 1329 6539
= 6540 2023
= 6539 1
+ 127 6438
+ 1995 6543
+ 142 6455
+ 1329 6545
= 6546 2023
= 6545 1
+ 127 6437
+ 1995 6549
+ 142 6454
+ 1329 6551
= 6552 2023
= 6551 1
+ 127 6436
+ 1995 6555
+ 142 6453
+ 1329 6557
= 6558 2023
spec 5927 5733 5933
refl 6556
law 6561
subst 6559 6555 6230 6560 6562
spec 5927 6436 5933
subst 6554 6556 6231 6563 6564
refl 6550
law 6566
subst 6553 6549 6231 6565 6567
spec 5927 6437 5933
subst 6548 6550 6232 6568 6569
refl 6544
law 6571
subst 6547 6543 6232 6570 6572
spec 5927 6438 5933
subst 6542 6544 6233 6573 6574
refl 6538
law 6576
subst 6541 6537 6233 6575 6577
spec 5927 6439 5933
subst 6536 6538 6234 6578 6579
refl 6532
law 6581
subst 6535 6531 6234 6580 6582
spec 5927 6440 5933
subst 6530 6532 6235 6583 6584
refl 6526
law 6586
subst 6529 6525 6235 6585 6587
spec 5927 6441 5933
subst 6524 6526 6236 6588 6589
refl 6520
law 6591
subst 6523 6519 6236 6590 6592
spec 5927 6442 5933
subst 6518 6520 6237 6593 6594
refl 6514
law 6596
subst 6517 6513 6237 6595 6597
spec 5975 6443 5976
subst 6512 6514 6238 6598 6599
refl 6508
law 6601
subst 6511 6507 6238 6600 6602
spec 5975 6444 5976
subst 6506 6508 6239 6603 6604
refl 6502
law 6606
subst 6505 6501 6239 6605 6607
spec 5975 6445 5976
subst 6500 6502 6240 6608 6609
refl 6496
law 6611
subst 6499 6495 6240 6610 6612
spec 5975 6446 5976
subst 6494 6496 6241 6613 6614
refl 6490
law 6616
subst 6493 6489 6241 6615 6617
spec 5999 6447 6000
subst 6488 6490 6242 6618 6619
refl 6484
law 6621
subst 6487 6483 6242 6620 6622
spec 5999 6448 6000
subst 6482 6484 6243 6623 6624
refl 6478
law 6626
subst 6481 6477 6243 6625 6627
spec 5999 6449 6000
subst 6476 6478 6244 6628 6629
refl 6472
law 6631
subst 6475 6471 6244 6630 6632
spec 5999 6450 6000
subst 6470 6472 6245 6633 6634
+ 5733 5771
+ 127 6636
+ 5775 5792
+ 142 6638
= 6639 143
= 6638 1
+ 1995 5732
+ 1995 6642
+ 1995 6643
+ 1995 6644
+ 1995 6645
+ 1995 6646
+ 1995 6647
+ 1995 6648
+ 250 6649
+ 250 6650
+ 250 6651
+ 250 6652
+ 5 6653
+ 5 6654
+ 5 6655
+ 5 6656
+ 260 6657
+ 1329 5774
+ 1329 6659
+ 1329 6660
+ 1329 6661
+ 1329 6662
+ 1329 6663
+ 1329 6664
+ 1329 6665
+ 249 6666
+ 249 6667
+ 249 6668
+ 249 6669
+ 17 6670
+ 17 6671
+ 17 6672
+ 17 6673
+ 726 6674
= 6675 1
+ 260 6656
+ 5 6677
+ 726 6673
+ 17 6679
= 6680 25
= 6679 1
+ 260 6655
+ 5 6683
+ 726 6672
+ 17 6685
= 6686 25
= 6685 1
+ 260 6654
+ 5 6689
+ 726 6671
+ 17 6691
= 6692 25
= 6691 1
+ 260 6653
+ 5 6695
+ 726 6670
+ 17 6697
= 6698 25
= 6697 1
+ 260 6652
+ 250 6701
+ 726 6669
+ 249 6703
= 6704 971
= 6703 1
+ 260 6651
+ 250 6707
+ 726 6668
+ 249 6709
= 6710 971
= 6709 1
+ 260 6650
+ 250 6713
+ 726 6667
+ 249 6715
= 6716 971
= 6715 1
+ 260 6649
+ 250 6719
+ 726 6666
+ 249 6721
= 6722 971
= 6721 1
+ 260 6648
+ 1995 6725
+ 726 6665
+ 1329 6727
= 6728 2023
= 6727 1
+ 260 6647
+ 1995 6731
+ 726 6664
+ 1329 6733
= 6734 2023
= 6733 1
+ 260 6646
+ 1995 6737
+ 726 6663
+ 1329 6739
= 6740 2023
= 6739 1
+ 260 6645
+ 1995 6743
+ 726 6662
+ 1329 6745
= 6746 2023
= 6745 1
+ 260 6644
+ 1995 6749
+ 726 6661
+ 1329 6751
= 6752 2023
= 6751 1
+ 260 6643
+ 1995 6755
+ 726 6660
+ 1329 6757
= 6758 2023
= 6757 1
+ 260 6642
+ 1995 6761
+ 726 6659
+ 1329 6763
= 6764 2023
+ 726 2023
+ 1329 4526
= 6766 6767
+ 3442 8
+ 5 4539
= 6769 6770
all 6771
spec 34 260 1797
spec 6772 1995 6773
spec 6768 5732 6774
refl 6762
law 6776
subst 6765 6761 6436 6775 6777
spec 6768 6642 6774
subst 6760 6762 6437 6778 6779
refl 6756
law 6781
subst 6759 6755 6437 6780 6782
spec 6768 6643 6774
subst 6754 6756 6438 6783 6784
refl 6750
law 6786
subst 6753 6749 6438 6785 6787
spec 6768 6644 6774
subst 6748 6750 6439 6788 6789
refl 6744
law 6791
subst 6747 6743 6439 6790 6792
spec 6768 6645 6774
subst 6742 6744 6440 6793 6794
refl 6738
law 6796
subst 6741 6737 6440 6795 6797
spec 6768 6646 6774
subst 6736 6738 6441 6798 6799
refl 6732
law 6801
subst 6735 6731 6441 6800 6802
spec 6768 6647 6774
subst 6730 6732 6442 6803 6804
refl 6726
law 6806
subst 6729 6725 6442 6805 6807
spec 6768 6648 6774
subst 6724 6726 6443 6808 6809
refl 6720
law 6811
subst 6723 6719 6443 6810 6812
+ 726 971
+ 249 4526
= 6814 6815
spec 6772 250 6773
spec 6816 6649 6817
subst 6718 6720 6444 6813 6818
refl 6714
law 6820
subst 6717 6713 6444 6819 6821
spec 6816 6650 6817
subst 6712 6714 6445 6822 6823
refl 6708
law 6825
subst 6711 6707 6445 6824 6826
spec 6816 6651 6817
subst 6706 6708 6446 6827 6828
refl 6702
law 6830
subst 6705 6701 6446 6829 6831
spec 6816 6652 6817
subst 6700 6702 6447 6832 6833
refl 6696
law 6835
subst 6699 6695 6447 6834 6836
+ 726 25
+ 17 4526
= 6838 6839
spec 6772 5 6773
spec 6840 6653 6841
subst 6694 6696 6448 6837 6842
refl 6690
law 6844
subst 6693 6689 6448 6843 6845
spec 6840 6654 6841
subst 6688 6690 6449 6846 6847
refl 6684
law 6849
subst 6687 6683 6449 6848 6850
spec 6840 6655 6841
subst 6682 6684 6450 6851 6852
refl 6678
law 6854
subst 6681 6677 6450 6853 6855
spec 6840 6656 6841
subst 6676 6678 6451 6856 6857
+ 5732 5771
+ 260 6859
+ 5774 5792
+ 726 6861
= 6862 4526
= 6861 1
+ 1995 5731
+ 1995 6865
+ 1995 6866
+ 1995 6867
+ 1995 6868
+ 1995 6869
+ 1995 6870
+ 1995 6871
+ 250 6872
+ 250 6873
+ 250 6874
+ 250 6875
+ 5 6876
+ 5 6877
+ 5 6878
+ 5 6879
+ 260 6880
+ 1329 5773
+ 1329 6882
+ 1329 6883
+ 1329 6884
+ 1329 6885
+ 1329 6886
+ 1329 6887
+ 1329 6888
+ 249 6889
+ 249 6890
+ 249 6891
+ 249 6892
+ 17 6893
+ 17 6894
+ 17 6895
+ 17 6896
+ 726 6897
= 6898 1
+ 260 6879
+ 5 6900
+ 726 6896
+ 17 6902
= 6903 25
= 6902 1
+ 260 6878
+ 5 6906
+ 726 6895
+ 17 6908
= 6909 25
= 6908 1
+ 260 6877
+ 5 6912
+ 726 6894
+ 17 6914
= 6915 25
= 6914 1
+ 260 6876
+ 5 6918
+ 726 6893
+ 17 6920
= 6921 25
= 6920 1
+ 260 6875
+ 250 6924
+ 726 6892
+ 249 6926
= 6927 971
= 6926 1
+ 260 6874
+ 250 6930
+ 726 6891
+ 249 6932
= 6933 971
= 6932 1
+ 260 6873
+ 250 6936
+ 726 6890
+ 249 6938
= 6939 971
= 6938 1
+ 260 6872
+ 250 6942
+ 726 6889
+ 249 6944
= 6945 971
= 6944 1
+ 260 6871
+ 1995 6948
+ 726 6888
+ 1329 6950
= 6951 2023
= 6950 1
+ 260 6870
+ 1995 6954
+ 726 6887
+ 1329 6956
= 6957 2023
= 6956 1
+ 260 6869
+ 1995 6960
+ 726 6886
+ 1329 6962
= 6963 2023
= 6962 1
+ 260 6868
+ 1995 6966
+ 726 6885
+ 1329 6968
= 6969 2023
= 6968 1
+ 260 6867
+ 1995 6972
+ 726 6884
+ 1329 6974
= 6975 2023
= 6974 1
+ 260 6866
+ 1995 6978
+ 726 6883
+ 1329 6980
= 6981 2023
= 6980 1
+ 260 6865
+ 1995 6984
+ 726 6882
+ 1329 6986
= 6987 2023
spec 6768 5731 6774
refl 6985
law 6990
subst 6988 6984 6642 6989 6991
spec 6768 6865 6774
subst 6983 6985 6643 6992 6993
refl 6979
law 6995
subst 6982 6978 6643 6994 6996
spec 6768 6866 6774
subst 6977 6979 6644 6997 6998
refl 6973
law 7000
subst 6976 6972 6644 6999 7001
spec 6768 6867 6774
subst 6971 6973 6645 7002 7003
refl 6967
law 7005
subst 6970 6966 6645 7004 7006
spec 6768 6868 6774
subst 6965 6967 6646 7007 7008
refl 6961
law 7010
subst 6964 6960 6646 7009 7011
spec 6768 6869 6774
subst 6959 6961 6647 7012 7013
refl 6955
law 7015
subst 6958 6954 6647 7014 7016
spec 6768 6870 6774
subst 6953 6955 6648 7017 7018
refl 6949
law 7020
subst 6952 6948 6648 7019 7021
spec 6768 6871 6774
subst 6947 6949 6649 7022 7023
refl 6943
law 7025
subst 6946 6942 6649 7024 7026
spec 6816 6872 6817
subst 6941 6943 6650 7027 7028
refl 6937
law 7030
subst 6940 6936 6650 7029 7031
spec 6816 6873 6817
subst 6935 6937 6651 7032 7033
refl 6931
law 7035
subst 6934 6930 6651 7034 7036
spec 6816 6874 6817
subst 6929 6931 6652 7037 7038
refl 6925
law 7040
subst 6928 6924 6652 7039 7041
spec 6816 6875 6817
subst 6923 6925 6653 7042 7043
refl 6919
law 7045
subst 6922 6918 6653 7044 7046
spec 6840 6876 6841
subst 6917 6919 6654 7047 7048
refl 6913
law 7050
subst 6916 6912 6654 7049 7051
spec 6840 6877 6841
subst 6911 6913 6655 7052 7053
refl 6907
law 7055
subst 6910 6906 6655 7054 7056
spec 6840 6878 6841
subst 6905 6907 6656 7057 7058
refl 6901
law 7060
subst 6904 6900 6656 7059 7061
spec 6840 6879 6841
subst 6899 6901 6657 7062 7063
+ 5731 5771
+ 260 7065
+ 5773 5792
+ 726 7067
= 7068 4526
= 7067 1
+ 1995 260
+ 1995 7071
+ 1995 7072
+ 1995 7073
+ 1995 7074
+ 1995 7075
+ 1995 7076
+ 1995 7077
+ 250 7078
+ 250 7079
+ 250 7080
+ 250 7081
+ 5 7082
+ 5 7083
+ 5 7084
+ 5 7085
+ 260 7086
+ 1329 726
+ 1329 7088
+ 1329 7089
+ 1329 7090
+ 1329 7091
+ 1329 7092
+ 1329 7093
+ 1329 7094
+ 249 7095
+ 249 7096
+ 249 7097
+ 249 7098
+ 17 7099
+ 17 7100
+ 17 7101
+ 17 7102
+ 726 7103
= 7104 1
+ 260 7085
+ 5 7106
+ 726 7102
+ 17 7108
= 7109 25
= 7108 1
+ 260 7084
+ 5 7112
+ 726 7101
+ 17 7114
= 7115 25
= 7114 1
+ 260 7083
+ 5 7118
+ 726 7100
+ 17 7120
= 7121 25
= 7120 1
+ 260 7082
+ 5 7124
+ 726 7099
+ 17 7126
= 7127 25
= 7126 1
+ 260 7081
+ 250 7130
+ 726 7098
+ 249 7132
= 7133 971
= 7132 1
+ 260 7080
+ 250 7136
+ 726 7097
+ 249 7138
= 7139 971
= 7138 1
+ 260 7079
+ 250 7142
+ 726 7096
+ 249 7144
= 7145 971
= 7144 1
+ 260 7078
+ 250 7148
+ 726 7095
+ 249 7150
= 7151 971
= 7150 1
+ 260 7077
+ 1995 7154
+ 726 7094
+ 1329 7156
= 7157 2023
= 7156 1
+ 260 7076
+ 1995 7160
+ 726 7093
+ 1329 7162
= 7163 2023
= 7162 1
+ 260 7075
+ 1995 7166
+ 726 7092
+ 1329 7168
= 7169 2023
= 7168 1
+ 260 7074
+ 1995 7172
+ 726 7091
+ 1329 7174
= 7175 2023
= 7174 1
+ 260 7073
+ 1995 7178
+ 726 7090
+ 1329 7180
= 7181 2023
= 7180 1
+ 260 7072
+ 1995 7184
+ 726 7089
+ 1329 7186
= 7187 2023
= 7186 1
+ 260 7071
+ 1995 7190
+ 726 7088
+ 1329 7192
= 7193 2023
spec 6768 260 6774
refl 7191
law 7196
subst 7194 7190 6865 7195 7197
spec 6768 7071 6774
subst 7189 7191 6866 7198 7199
refl 7185
law 7201
subst 7188 7184 6866 7200 7202
spec 6768 7072 6774
subst 7183 7185 6867 7203 7204
refl 7179
law 7206
subst 7182 7178 6867 7205 7207
spec 6768 7073 6774
subst 7177 7179 6868 7208 7209
refl 7173
law 7211
subst 7176 7172 6868 7210 7212
spec 6768 7074 6774
subst 7171 7173 6869 7213 7214
refl 7167
law 7216
subst 7170 7166 6869 7215 7217
spec 6768 7075 6774
subst 7165 7167 6870 7218 7219
refl 7161
law 7221
subst 7164 7160 6870 7220 7222
spec 6768 7076 6774
subst 7159 7161 6871 7223 7224
refl 7155
law 7226
subst 7158 7154 6871 7225 7227
spec 6768 7077 6774
subst 7153 7155 6872 7228 7229
refl 7149
law 7231
subst 7152 7148 6872 7230 7232
spec 6816 7078 6817
subst 7147 7149 6873 7233 7234
refl 7143
law 7236
subst 7146 7142 6873 7235 7237
spec 6816 7079 6817
subst 7141 7143 6874 7238 7239
refl 7137
law 7241
subst 7140 7136 6874 7240 7242
spec 6816 7080 6817
subst 7135 7137 6875 7243 7244
refl 7131
law 7246
subst 7134 7130 6875 7245 7247
spec 6816 7081 6817
subst 7129 7131 6876 7248 7249
refl 7125
law 7251
subst 7128 7124 6876 7250 7252
spec 6840 7082 6841
subst 7123 7125 6877 7253 7254
refl 7119
law 7256
subst 7122 7118 6877 7255 7257
spec 6840 7083 6841
subst 7117 7119 6878 7258 7259
refl 7113
law 7261
subst 7116 7112 6878 7260 7262
spec 6840 7084 6841
subst 7111 7113 6879 7263 7264
refl 7107
law 7266
subst 7110 7106 6879 7265 7267
spec 6840 7085 6841
subst 7105 7107 6880 7268 7269
+ 260 5771
+ 260 7271
+ 726 5792
+ 726 7273
= 7274 4526
= 7273 1
+ 260 5770
+ 5 7277
+ 726 5791
+ 17 7279
= 7280 25
= 7279 1
+ 260 5769
+ 5 7283
+ 726 5790
+ 17 7285
= 7286 25
= 7285 1
+ 260 5768
+ 5 7289
+ 726 5789
+ 17 7291
= 7292 25
= 7291 1
+ 260 5767
+ 5 7295
+ 726 5788
+ 17 7297
= 7298 25
= 7297 1
+ 260 5766
+ 250 7301
+ 726 5787
+ 249 7303
= 7304 971
= 7303 1
+ 260 5765
+ 250 7307
+ 726 5786
+ 249 7309
= 7310 971
= 7309 1
+ 260 5764
+ 250 7313
+ 726 5785
+ 249 7315
= 7316 971
= 7315 1
+ 260 5763
+ 250 7319
+ 726 5784
+ 249 7321
= 7322 971
= 7321 1
+ 260 5762
+ 1995 7325
+ 726 5783
+ 1329 7327
= 7328 2023
= 7327 1
+ 260 5761
+ 1995 7331
+ 726 5782
+ 1329 7333
= 7334 2023
= 7333 1
+ 260 5760
+ 1995 7337
+ 726 5781
+ 1329 7339
= 7340 2023
= 7339 1
+ 260 4805
+ 1995 7343
+ 726 4830
+ 1329 7345
= 7346 2023
= 7345 1
+ 260 4804
+ 1995 7349
+ 726 4829
+ 1329 7351
= 7352 2023
= 7351 1
+ 260 4803
+ 1995 7355
+ 726 4828
+ 1329 7357
= 7358 2023
= 7357 1
+ 260 1995
+ 1995 7361
+ 726 1329
+ 1329 7363
= 7364 2023
+ 1 726
= 4526 7366
spec 15 260 1797
spec 7367 1995 7368
refl 7362
law 7370
subst 7365 7361 7071 7369 7371
spec 6768 1995 6774
subst 7360 7362 7072 7372 7373
refl 7356
law 7375
subst 7359 7355 7072 7374 7376
spec 6768 4803 6774
subst 7354 7356 7073 7377 7378
refl 7350
law 7380
subst 7353 7349 7073 7379 7381
spec 6768 4804 6774
subst 7348 7350 7074 7382 7383
refl 7344
law 7385
subst 7347 7343 7074 7384 7386
spec 6768 4805 6774
subst 7342 7344 7075 7387 7388
refl 7338
law 7390
subst 7341 7337 7075 7389 7391
spec 6768 5760 6774
subst 7336 7338 7076 7392 7393
refl 7332
law 7395
subst 7335 7331 7076 7394 7396
spec 6768 5761 6774
subst 7330 7332 7077 7397 7398
refl 7326
law 7400
subst 7329 7325 7077 7399 7401
spec 6768 5762 6774
subst 7324 7326 7078 7402 7403
refl 7320
law 7405
subst 7323 7319 7078 7404 7406
spec 6816 5763 6817
subst 7318 7320 7079 7407 7408
refl 7314
law 7410
subst 7317 7313 7079 7409 7411
spec 6816 5764 6817
subst 7312 7314 7080 7412 7413
refl 7308
law 7415
subst 7311 7307 7080 7414 7416
spec 6816 5765 6817
subst 7306 7308 7081 7417 7418
refl 7302
law 7420
subst 7305 7301 7081 7419 7421
spec 6816 5766 6817
subst 7300 7302 7082 7422 7423
refl 7296
law 7425
subst 7299 7295 7082 7424 7426
spec 6840 5767 6841
subst 7294 7296 7083 7427 7428
refl 7290
law 7430
subst 7293 7289 7083 7429 7431
spec 6840 5768 6841
subst 7288 7290 7084 7432 7433
refl 7284
law 7435
subst 7287 7283 7084 7434 7436
spec 6840 5769 6841
subst 7282 7284 7085 7437 7438
refl 7278
law 7440
subst 7281 7277 7085 7439 7441
spec 6840 5770 6841
subst 7276 7278 7086 7442 7443
refl 7272
law 7445
subst 7275 7271 7086 7444 7446
+ 5773 1
+ 726 4526
= 7448 7449
+ 3442 5
+ 7451 1
= 7452 6769
all 7453
spec 23 260 1797
spec 7454 260 7455
spec 7450 5771 7456
subst 7070 7272 7087 7447 7457
subst 7070 7087 6880 7270 7458
refl 7066
law 7460
subst 7069 7065 6880 7459 7461
+ 5774 1
+ 726 7448
= 7463 7464
spec 7454 5731 7455
spec 7465 5771 7466
subst 6864 7066 6881 7462 7467
subst 6864 6881 6657 7064 7468
refl 6860
law 7470
subst 6863 6859 6657 7469 7471
+ 5775 1
+ 726 7463
= 7473 7474
spec 7454 5732 7455
spec 7475 5771 7476
subst 6641 6860 6658 7472 7477
subst 6641 6658 6451 6858 7478
refl 6637
law 7480
subst 6640 6636 6451 7479 7481
+ 5776 1
+ 142 7473
= 7483 7484
+ 529 5
+ 7486 1
= 7487 5928
all 7488
spec 23 127 1797
spec 7489 5733 7490
spec 7485 5771 7491
subst 6435 6637 6452 7482 7492
subst 6435 6452 6245 6635 7493
refl 6431
law 7495
subst 6434 6430 6245 7494 7496
+ 5777 1
+ 142 7483
= 7498 7499
spec 7489 5734 7490
spec 7500 5771 7501
subst 6229 6431 6246 7497 7502
subst 6229 6246 6039 6429 7503
refl 6225
law 7505
subst 6228 6224 6039 7504 7506
+ 5778 1
+ 142 7498
= 7508 7509
spec 7489 5735 7490
spec 7510 5771 7511
subst 6023 6225 6040 7507 7512
subst 6023 6040 5816 6223 7513
refl 6019
law 7515
subst 6022 6018 5816 7514 7516
+ 5779 1
+ 142 7508
= 7518 7519
spec 7489 5736 7490
spec 7520 5771 7521
subst 5800 6019 5817 7517 7522
subst 5800 5817 5753 6017 7523
refl 5796
law 7525
subst 5799 5795 5753 7524 7526
+ 5780 1
+ 51 7518
= 7528 7529
spec 2396 5737 2397
spec 7530 5771 7531
subst 5794 5796 5754 7527 7532
+ 5759 5704
+ 5780 5709
= 7535 7528
= 5709 1
+ 250 4803
+ 5 7538
* 2200 7539
+ 249 4828
+ 17 7541
* 2200 7542
= 7543 1
+ 250 5761
+ 250 7545
+ 250 7546
+ 5 7547
+ 5 7548
+ 5 7549
+ 7539 7550
+ 249 5782
+ 249 7552
+ 249 7553
+ 17 7554
+ 17 7555
+ 17 7556
+ 7542 7557
= 7558 1
+ 7538 7550
+ 5 7560
+ 7541 7557
+ 17 7562
= 7563 25
= 7562 1
+ 5 5766
+ 5 7566
+ 5 7567
+ 250 7568
+ 17 5787
+ 17 7570
+ 17 7571
+ 249 7572
= 7573 1
+ 250 7567
+ 5 7575
+ 249 7571
+ 17 7577
= 7578 25
= 7577 1
+ 250 7566
+ 5 7581
+ 249 7570
+ 17 7583
= 7584 25
+ 249 25
+ 17 971
= 7586 7587
spec 2726 5 2727
spec 7588 5766 7589
refl 7582
law 7591
subst 7585 7581 5768 7590 7592
spec 7588 7566 7589
subst 7580 7582 5769 7593 7594
refl 7576
law 7596
subst 7579 7575 5769 7595 7597
spec 7588 7567 7589
subst 7574 7576 5770 7598 7599
+ 4803 7550
+ 250 7601
+ 4828 7557
+ 249 7603
= 7604 971
= 7603 1
+ 250 5762
+ 250 7607
+ 250 7608
+ 5 7609
+ 5 7610
+ 5 7611
+ 1995 7612
+ 249 5783
+ 249 7614
+ 249 7615
+ 17 7616
+ 17 7617
+ 17 7618
+ 1329 7619
= 7620 1
+ 1995 7611
+ 5 7622
+ 1329 7618
+ 17 7624
= 7625 25
= 7624 1
+ 1995 7610
+ 5 7628
+ 1329 7617
+ 17 7630
= 7631 25
= 7630 1
+ 1995 7609
+ 5 7634
+ 1329 7616
+ 17 7636
= 7637 25
= 7636 1
+ 1995 7608
+ 250 7640
+ 1329 7615
+ 249 7642
= 7643 971
= 7642 1
+ 1995 7607
+ 250 7646
+ 1329 7614
+ 249 7648
= 7649 971
+ 1329 971
+ 249 2023
= 7651 7652
spec 2039 250 2040
spec 7653 5762 7654
refl 7647
law 7656
subst 7650 7646 5764 7655 7657
spec 7653 7607 7654
subst 7645 7647 5765 7658 7659
refl 7641
law 7661
subst 7644 7640 5765 7660 7662
spec 7653 7608 7654
subst 7639 7641 5766 7663 7664
refl 7635
law 7666
subst 7638 7634 5766 7665 7667
spec 5381 7609 5382
subst 7633 7635 7566 7668 7669
refl 7629
law 7671
subst 7632 7628 7566 7670 7672
spec 5381 7610 5382
subst 7627 7629 7567 7673 7674
refl 7623
law 7676
subst 7626 7622 7567 7675 7677
spec 5381 7611 5382
subst 7621 7623 7568 7678 7679
+ 1995 7550
+ 1995 7681
+ 1329 7557
+ 1329 7683
= 7684 2023
= 7683 1
+ 1995 7549
+ 5 7687
+ 1329 7556
+ 17 7689
= 7690 25
= 7689 1
+ 1995 7548
+ 5 7693
+ 1329 7555
+ 17 7695
= 7696 25
= 7695 1
+ 1995 7547
+ 5 7699
+ 1329 7554
+ 17 7701
= 7702 25
= 7701 1
+ 1995 7546
+ 250 7705
+ 1329 7553
+ 249 7707
= 7708 971
= 7707 1
+ 1995 7545
+ 250 7711
+ 1329 7552
+ 249 7713
= 7714 971
spec 7653 5761 7654
refl 7712
law 7717
subst 7715 7711 7607 7716 7718
spec 7653 7545 7654
subst 7710 7712 7608 7719 7720
refl 7706
law 7722
subst 7709 7705 7608 7721 7723
spec 7653 7546 7654
subst 7704 7706 7609 7724 7725
refl 7700
law 7727
subst 7703 7699 7609 7726 7728
spec 5381 7547 5382
subst 7698 7700 7610 7729 7730
refl 7694
law 7732
subst 7697 7693 7610 7731 7733
spec 5381 7548 5382
subst 7692 7694 7611 7734 7735
refl 7688
law 7737
subst 7691 7687 7611 7736 7738
spec 5381 7549 5382
subst 7686 7688 7612 7739 7740
refl 7682
law 7742
subst 7685 7681 7612 7741 7743
+ 4828 1
+ 1329 2023
= 7745 7746
+ 2034 5
+ 7748 1
= 7749 2035
all 7750
spec 23 1995 1797
spec 7751 1995 7752
spec 7747 7550 7753
subst 7606 7682 7613 7744 7754
subst 7606 7613 7568 7680 7755
refl 7602
law 7757
subst 7605 7601 7568 7756 7758
+ 7541 1
+ 249 7745
= 7760 7761
spec 2745 4803 2746
spec 7762 7550 7763
subst 7565 7602 7569 7759 7764
subst 7565 7569 5770 7600 7765
refl 7561
law 7767
subst 7564 7560 5770 7766 7768
+ 7542 1
+ 17 7760
= 7770 7771
spec 4853 7538 4854
spec 7772 7550 7773
subst 7559 7561 5771 7769 7774
* 51 7539
* 2199 7539
+ 7776 7777
* 51 7542
* 2199 7542
+ 7779 7780
= 7781 1
+ 7539 7777
+ 7542 7780
= 7784 7770
= 7780 1
+ 250 4805
+ 250 7787
+ 5 7788
+ 5 7789
+ 7539 7790
+ 249 4830
+ 249 7792
+ 17 7793
+ 17 7794
+ 7542 7795
= 7796 1
+ 7538 7790
+ 5 7798
+ 7541 7795
+ 17 7800
= 7801 25
= 7800 1
+ 5 7546
+ 5 7804
+ 250 7805
+ 17 7553
+ 17 7807
+ 249 7808
= 7809 1
+ 250 7804
+ 5 7811
+ 249 7807
+ 17 7813
= 7814 25
spec 7588 7546 7589
refl 7812
law 7817
subst 7815 7811 7548 7816 7818
spec 7588 7804 7589
subst 7810 7812 7549 7819 7820
+ 4803 7790
+ 250 7822
+ 4828 7795
+ 249 7824
= 7825 971
= 7824 1
+ 250 5760
+ 250 7828
+ 5 7829
+ 5 7830
+ 1995 7831
+ 249 5781
+ 249 7833
+ 17 7834
+ 17 7835
+ 1329 7836
= 7837 1
+ 1995 7830
+ 5 7839
+ 1329 7835
+ 17 7841
= 7842 25
= 7841 1
+ 1995 7829
+ 5 7845
+ 1329 7834
+ 17 7847
= 7848 25
= 7847 1
+ 1995 7828
+ 250 7851
+ 1329 7833
+ 249 7853
= 7854 971
spec 7653 5760 7654
refl 7852
law 7857
subst 7855 7851 7545 7856 7858
spec 7653 7828 7654
subst 7850 7852 7546 7859 7860
refl 7846
law 7862
subst 7849 7845 7546 7861 7863
spec 5381 7829 5382
subst 7844 7846 7804 7864 7865
refl 7840
law 7867
subst 7843 7839 7804 7866 7868
spec 5381 7830 5382
subst 7838 7840 7805 7869 7870
+ 1995 7790
+ 1995 7872
+ 1329 7795
+ 1329 7874
= 7875 2023
= 7874 1
+ 1995 7789
+ 5 7878
+ 1329 7794
+ 17 7880
= 7881 25
= 7880 1
+ 1995 7788
+ 5 7884
+ 1329 7793
+ 17 7886
= 7887 25
= 7886 1
+ 1995 7787
+ 250 7890
+ 1329 7792
+ 249 7892
= 7893 971
spec 7653 4805 7654
refl 7891
law 7896
subst 7894 7890 7828 7895 7897
spec 7653 7787 7654
subst 7889 7891 7829 7898 7899
refl 7885
law 7901
subst 7888 7884 7829 7900 7902
spec 5381 7788 5382
subst 7883 7885 7830 7903 7904
refl 7879
law 7906
subst 7882 7878 7830 7905 7907
spec 5381 7789 5382
subst 7877 7879 7831 7908 7909
refl 7873
law 7911
subst 7876 7872 7831 7910 7912
spec 7747 7790 7753
subst 7827 7873 7832 7913 7914
subst 7827 7832 7805 7871 7915
refl 7823
law 7917
subst 7826 7822 7805 7916 7918
spec 7762 7790 7763
subst 7803 7823 7806 7919 7920
subst 7803 7806 7549 7821 7921
refl 7799
law 7923
subst 7802 7798 7549 7922 7924
spec 7772 7790 7773
subst 7797 7799 7550 7925 7926
* 2198 7539
+ 7776 7928
* 2198 7542
+ 7779 7930
= 7931 1
+ 7539 7928
+ 7542 7930
= 7934 7770
= 7930 1
+ 7539 7539
+ 7542 7542
= 7938 1
+ 7538 7539
+ 5 7940
+ 7541 7542
+ 17 7942
= 7943 25
= 7942 1
+ 5 7787
+ 250 7946
spec 7588 7787 7589
+ 4803 7539
+ 250 7949
+ 4828 7542
+ 249 7951
= 7952 971
= 7951 1
+ 250 4804
+ 5 7955
+ 1995 7956
+ 249 4829
+ 17 7958
+ 1329 7959
= 7960 1
+ 1995 7955
+ 5 7962
+ 1329 7958
+ 17 7964
= 7965 25
spec 7653 4804 7654
refl 7963
law 7968
subst 7966 7962 7787 7967 7969
spec 5381 7955 5382
subst 7961 7963 7946 7970 7971
+ 1995 7539
+ 1995 7973
+ 1329 7542
+ 1329 7975
= 7976 2023
= 7975 1
+ 1995 7538
+ 5 7979
+ 1329 7541
+ 17 7981
= 7982 25
spec 7653 4803 7654
refl 7980
law 7985
subst 7983 7979 7955 7984 7986
spec 5381 7538 5382
subst 7978 7980 7956 7987 7988
refl 7974
law 7990
subst 7977 7973 7956 7989 7991
spec 7747 7539 7753
subst 7954 7974 7957 7992 7993
subst 7954 7957 7946 7972 7994
refl 7950
law 7996
subst 7953 7949 7946 7995 7997
spec 7762 7539 7763
subst 7945 7950 7947 7998 7999
subst 7945 7947 7789 7948 8000
refl 7941
law 8002
subst 7944 7940 7789 8001 8003
spec 7772 7539 7773
subst 7939 7941 7790 8004 8005
+ 7776 7776
+ 7779 7779
= 8008 1
+ 7539 7776
+ 7542 7779
= 8011 7770
= 7779 1
* 51 7538
+ 1446 8014
* 51 7541
+ 4432 8016
= 8017 1
+ 5 8014
+ 17 8016
= 8020 25
= 8016 1
* 51 4803
+ 3002 8023
* 51 4828
+ 3004 8025
= 8026 1
+ 250 8023
+ 249 8025
= 8029 971
= 8025 1
+ 5574 5574
+ 5577 5577
= 8033 1
+ 1995 5574
+ 1329 5577
= 8036 2023
refl 8035
law 8038
subst 8037 5574 1995 5583 8039
= 8033 5587
refl 8032
law 8042
subst 8041 5574 1995 5583 8043
subst 8034 8035 4803 8040 8044
* 51 2023
+ 5577 55
= 8046 8047
spec 3026 1995 3027
spec 8048 1995 8049
subst 8031 8032 4803 8045 8050
refl 8028
law 8052
subst 8030 8023 4803 8051 8053
+ 1 8025
= 8026 8055
refl 8024
law 8057
subst 8056 3002 250 3010 8058
subst 8027 8028 7538 8054 8059
* 51 971
+ 3004 55
= 8061 8062
spec 3026 250 3027
spec 8063 4803 8064
subst 8022 8024 7538 8060 8065
refl 8019
law 8067
subst 8021 8014 7538 8066 8068
+ 1 8016
= 8017 8070
refl 8015
law 8072
subst 8071 1446 5 4437 8073
subst 8018 8019 7539 8069 8074
spec 5611 7538 5612
subst 8013 8015 7539 8075 8076
refl 8010
law 8078
subst 8012 7776 7539 8077 8079
+ 1 7779
= 8008 8081
refl 8007
law 8083
subst 8082 7776 7539 8077 8084
subst 8009 8010 7937 8080 8085
spec 2245 7539 2252
subst 7936 8007 7937 8086 8087
subst 7936 7937 7790 8006 8088
refl 7933
law 8090
subst 7935 7928 7790 8089 8091
+ 1 7930
= 7931 8093
refl 7929
law 8095
subst 8094 7776 7539 8077 8096
subst 7932 7933 7791 8092 8097
spec 2266 7539 2267
subst 7786 7929 7791 8098 8099
subst 7786 7791 7550 7927 8100
refl 7783
law 8102
subst 7785 7777 7550 8101 8103
+ 1 7780
= 7781 8105
refl 7778
law 8107
subst 8106 7776 7539 8077 8108
subst 7782 7783 7551 8104 8109
spec 2281 7539 2282
subst 7544 7778 7551 8110 8111
subst 7544 7551 5771 7775 8112
* 2200 5703
* 2200 5708
= 8115 2279
= 5708 1
+ 127 127
+ 5 8118
+ 51 8119
* 8120 5
+ 142 142
+ 17 8122
+ 51 8123
* 8124 17
= 8125 1
* 8119 5
+ 1446 8127
* 8123 17
+ 4432 8129
= 8130 1
+ 5 8127
+ 17 8129
= 8133 25
= 8129 1
* 8118 5
+ 250 8136
* 8122 17
+ 249 8138
= 8139 971
= 8138 1
+ 163 163
+ 161 161
= 8143 1
+ 1995 163
+ 1329 161
= 8146 2023
refl 8145
law 8148
subst 8147 163 1995 2106 8149
= 8143 5195
refl 8142
law 8152
subst 8151 163 1995 2106 8153
subst 8144 8145 4803 8150 8154
* 8122 1
+ 558 558
= 8156 8157
* 7486 1
+ 533 59
= 8159 8160
all 8161
spec 80 127 1797
spec 8162 127 8163
spec 8158 5 8164
subst 8141 8142 4803 8155 8165
refl 8137
law 8167
subst 8140 8136 4803 8166 8168
* 8123 1
+ 70 8156
= 8170 8171
spec 2814 8118 2815
spec 8172 5 8173
subst 8135 8137 7538 8169 8174
refl 8132
law 8176
subst 8134 8127 7538 8175 8177
+ 1 8129
= 8130 8179
refl 8128
law 8181
subst 8180 1446 5 4437 8182
subst 8131 8132 7539 8178 8183
* 8124 1
+ 55 8170
= 8185 8186
spec 2250 8119 2251
spec 8187 5 8188
subst 8126 8128 7539 8184 8189
= 5708 265
= 5707 1
+ 8119 51
+ 8123 51
= 8194 1
+ 51 8118
+ 5 8196
+ 17 275
+ 51 25
= 8198 8199
+ 5 128
= 4851 8201
all 8202
spec 34 5 1797
spec 8203 51 8204
spec 8200 8118 8205
+ 8118 51
+ 5 8207
+ 8122 51
+ 17 8209
= 8210 25
= 8209 1
+ 127 5232
+ 142 275
+ 51 143
= 8214 8215
spec 5931 51 5932
spec 8216 127 8217
+ 127 5239
+ 142 5241
= 8220 143
refl 8219
law 8222
subst 8221 5239 5232 5244 8223
+ 8122 1
+ 142 143
= 8225 8226
spec 7489 127 7490
spec 8227 51 8228
subst 8212 8219 8213 8224 8229
subst 8212 8213 8196 8218 8230
refl 8208
law 8232
subst 8211 8207 8196 8231 8233
+ 8123 1
+ 17 8225
= 8235 8236
spec 4853 8118 4854
spec 8237 51 8238
subst 8195 8208 8197 8234 8239
subst 8195 8197 8120 8206 8240
= 5707 5251
= 5706 1
+ 127 622
spec 5999 127 6000
= 5706 143
spec 4035 5 4036
refl 5701
law 8248
subst 8246 150 622 8247 8249
subst 8243 8244 8119 8245 8250
refl 5702
law 8252
subst 8242 5701 8119 8251 8253
subst 8192 8193 8120 8241 8254
refl 5703
law 8256
subst 8191 5702 8120 8255 8257
subst 8117 8121 7539 8190 8258
refl 8114
law 8260
subst 8116 5703 7539 8259 8261
* 1 5708
= 5709 8263
refl 5704
law 8265
subst 8264 367 2200 2470 8266
subst 7537 8114 7540 8262 8267
subst 7537 7540 5771 8113 8268
refl 7534
law 8270
subst 7536 5704 5771 8269 8271
+ 1 5709
= 5756 8273
= 5755 1
* 8196 8196
+ 51 8122
* 8277 8277
= 8278 1
+ 8196 5735
+ 8277 5777
= 8281 1
+ 8118 5735
+ 51 8283
+ 8122 5777
+ 51 8285
= 8286 275
spec 8227 5735 8228
refl 8284
law 8289
subst 8287 8283 5737 8288 8290
+ 8277 1
+ 51 8225
= 8292 8293
spec 2396 8118 2397
spec 8294 5735 8295
subst 8282 8284 5759 8291 8296
* 51 8196
* 8118 8196
+ 8298 8299
* 51 8277
* 8122 8277
+ 8301 8302
= 8303 1
+ 8196 8299
+ 8277 8302
= 8306 8292
= 8302 1
+ 127 5731
+ 8309 8309
+ 142 5773
+ 8311 8311
= 8312 1
+ 5731 8309
+ 127 8314
+ 5773 8311
+ 142 8316
= 8317 143
= 8316 1
+ 127 5732
+ 260 8320
+ 726 143
+ 142 4526
= 8322 8323
spec 6772 127 6773
spec 8324 5732 8325
+ 260 8309
+ 260 8327
+ 726 8311
+ 726 8329
= 8330 4526
spec 8324 5731 8325
refl 8328
law 8333
subst 8331 8327 8320 8332 8334
spec 7450 8309 7456
subst 8319 8328 8321 8335 8336
subst 8319 8321 5734 8326 8337
refl 8315
law 8339
subst 8318 8314 5734 8338 8340
+ 8311 1
+ 142 7448
= 8342 8343
spec 7489 5731 7490
spec 8344 8309 8345
subst 8313 8315 5735 8341 8346
* 127 8196
+ 8348 8348
* 142 8277
+ 8350 8350
= 8351 1
+ 8309 8348
+ 8311 8350
= 8354 8342
= 8350 1
* 127 8118
+ 3147 8357
* 142 8122
+ 3113 8359
= 8360 1
+ 127 8357
+ 142 8359
= 8363 143
* 142 143
+ 726 558
= 8365 8366
* 529 8
+ 530 533
= 8368 8369
all 8370
spec 74 127 1797
spec 8371 127 8372
spec 8367 127 8373
refl 8362
law 8375
subst 8364 8357 5731 8374 8376
+ 1 8359
= 8360 8378
refl 8358
law 8380
subst 8379 3147 127 3149 8381
subst 8361 8362 8309 8377 8382
* 142 275
+ 3113 558
= 8384 8385
spec 8371 51 8372
spec 8386 8118 8387
subst 8356 8358 8309 8383 8388
refl 8353
law 8390
subst 8355 8348 8309 8389 8391
+ 1 8350
= 8351 8393
refl 8349
law 8395
subst 8394 8348 8309 8389 8396
subst 8352 8353 8310 8392 8397
spec 8158 8196 8164
subst 8308 8349 8310 8398 8399
subst 8308 8310 5735 8347 8400
refl 8305
law 8402
subst 8307 8299 5735 8401 8403
+ 1 8302
= 8303 8405
= 8301 1
* 51 8118
+ 861 8408
* 51 8122
+ 861 8410
= 8411 1
+ 51 8408
+ 51 8410
= 8414 275
= 8410 1
* 51 127
+ 8417 8417
* 51 142
+ 8419 8419
= 8420 1
+ 127 8417
+ 142 8419
= 8423 143
spec 56 127 1797
refl 8422
law 8426
subst 8424 8417 127 8425 8427
+ 1 8419
= 8420 8429
refl 8418
law 8431
subst 8430 8417 127 8425 8432
subst 8421 8422 8118 8428 8433
* 51 143
+ 8419 55
= 8435 8436
spec 3026 127 3027
spec 8437 127 8438
subst 8416 8418 8118 8434 8439
refl 8413
law 8441
subst 8415 8408 8118 8440 8442
+ 1 8410
= 8411 8444
spec 56 51 1797
refl 8409
law 8447
subst 8445 861 51 8446 8448
subst 8412 8413 8196 8443 8449
* 51 275
+ 861 55
= 8451 8452
spec 3026 51 3027
spec 8453 8118 8454
subst 8407 8409 8196 8450 8455
refl 8300
law 8457
subst 8406 8298 8196 8456 8458
subst 8304 8305 8280 8404 8459
* 8277 1
+ 55 8156
= 8461 8462
spec 2250 8118 2251
spec 8463 8196 8464
subst 8279 8300 8280 8460 8465
subst 8279 8280 5759 8297 8466
* 8196 5691
* 8277 5713
= 8469 8461
= 5713 1
= 5713 5251
= 4316 1
* 2198 127
* 2198 142
= 8475 1
spec 2245 127 2252
subst 8476 8418 8118 8434 8477
= 4316 2072
refl 4302
law 8480
subst 8479 338 2198 2460 8481
subst 8473 8474 8118 8478 8482
subst 8472 4302 8118 8483 5716
subst 8471 8207 8196 8231 8484
refl 8468
law 8486
subst 8470 5691 8196 8485 8487
* 1 5713
= 5755 8489
refl 5692
law 8491
subst 8490 5691 8196 8485 8492
subst 8275 8468 8276 8488 8493
subst 8275 8276 5759 8467 8494
refl 5705
law 8496
subst 8274 5692 5759 8495 8497
subst 5758 7534 5772 8272 8498
subst 5758 5772 5754 7533 8499
subst 5757 5705 5754 8500 8497
+ 5 8119
+ 51 8502
* 8503 8503
+ 17 8123
+ 51 8505
* 8506 8506
= 8507 1
+ 8503 6037
+ 8506 6054
= 8510 1
+ 8502 6037
+ 51 8512
+ 8505 6054
+ 51 8514
= 8515 275
= 8514 1
+ 8119 6037
+ 5 8518
+ 8123 6054
+ 17 8520
= 8521 25
= 8520 1
+ 8118 6037
+ 5 8524
+ 8122 6054
+ 17 8526
= 8527 25
= 8526 1
+ 127 6065
+ 142 6067
= 8531 143
refl 8530
law 8533
subst 8532 6065 5814 6213 8534
spec 8227 6037 8228
subst 8529 8530 5842 8535 8536
subst 8529 5842 5751 6007 8537
refl 8525
law 8539
subst 8528 8524 5751 8538 8540
spec 8237 6037 8238
subst 8523 8525 5752 8541 8542
refl 8519
law 8544
subst 8522 8518 5752 8543 8545
+ 8505 1
+ 17 8235
= 8547 8548
spec 4853 8119 4854
spec 8549 6037 8550
subst 8517 8519 5753 8546 8551
refl 8513
law 8553
subst 8516 8512 5753 8552 8554
+ 8506 1
+ 51 8547
= 8556 8557
spec 2396 8502 2397
spec 8558 6037 8559
subst 8511 8513 5754 8555 8560
* 51 8503
* 8502 8503
+ 8562 8563
* 51 8506
* 8505 8506
+ 8565 8566
= 8567 1
+ 8503 8563
+ 8506 8566
= 8570 8556
= 8566 1
+ 250 7538
+ 5 8573
+ 250 6029
+ 250 8575
+ 5 8576
+ 8574 8577
+ 249 7541
+ 17 8579
+ 249 6046
+ 249 8581
+ 17 8582
+ 8580 8583
= 8584 1
+ 8573 8577
+ 5 8586
+ 8579 8583
+ 17 8588
= 8589 25
= 8588 1
+ 5 6034
+ 250 8592
spec 7588 6034 7589
+ 7538 8577
+ 250 8595
+ 7541 8583
+ 249 8597
= 8598 971
= 8597 1
+ 5 6033
+ 250 8601
spec 7588 6033 7589
+ 4803 8577
+ 250 8604
+ 4828 8583
+ 249 8606
= 8607 971
= 8606 1
+ 250 6030
+ 250 8610
+ 5 8611
+ 1995 8612
+ 249 6047
+ 249 8614
+ 17 8615
+ 1329 8616
= 8617 1
+ 1995 8611
+ 5 8619
+ 1329 8615
+ 17 8621
= 8622 25
= 8621 1
+ 1995 8610
+ 250 8625
+ 1329 8614
+ 249 8627
= 8628 971
spec 7653 6030 7654
refl 8626
law 8631
subst 8629 8625 6032 8630 8632
spec 7653 8610 7654
subst 8624 8626 6033 8633 8634
refl 8620
law 8636
subst 8623 8619 6033 8635 8637
spec 5381 8611 5382
subst 8618 8620 8601 8638 8639
+ 1995 8577
+ 1995 8641
+ 1329 8583
+ 1329 8643
= 8644 2023
= 8643 1
+ 1995 8576
+ 5 8647
+ 1329 8582
+ 17 8649
= 8650 25
= 8649 1
+ 1995 8575
+ 250 8653
+ 1329 8581
+ 249 8655
= 8656 971
spec 7653 6029 7654
refl 8654
law 8659
subst 8657 8653 8610 8658 8660
spec 7653 8575 7654
subst 8652 8654 8611 8661 8662
refl 8648
law 8664
subst 8651 8647 8611 8663 8665
spec 5381 8576 5382
subst 8646 8648 8612 8666 8667
refl 8642
law 8669
subst 8645 8641 8612 8668 8670
spec 7747 8577 7753
subst 8609 8642 8613 8671 8672
subst 8609 8613 8601 8640 8673
refl 8605
law 8675
subst 8608 8604 8601 8674 8676
spec 7762 8577 7763
subst 8600 8605 8602 8677 8678
subst 8600 8602 8592 8603 8679
refl 8596
law 8681
subst 8599 8595 8592 8680 8682
+ 8579 1
+ 249 7760
= 8684 8685
spec 2745 7538 2746
spec 8686 8577 8687
subst 8591 8596 8593 8683 8688
subst 8591 8593 6036 8594 8689
refl 8587
law 8691
subst 8590 8586 6036 8690 8692
+ 8580 1
+ 17 8684
= 8694 8695
spec 4853 8573 4854
spec 8696 8577 8697
subst 8585 8587 6037 8693 8698
* 5 8503
* 8119 8503
+ 8700 8701
* 17 8506
* 8123 8506
+ 8703 8704
= 8705 1
+ 8574 8701
+ 8580 8704
= 8708 8694
= 8704 1
+ 8574 6027
+ 8580 6044
= 8712 1
+ 8573 6027
+ 5 8714
+ 8579 6044
+ 17 8716
= 8717 25
= 8716 1
+ 7538 6027
+ 250 8720
+ 7541 6044
+ 249 8722
= 8723 971
= 8722 1
+ 4803 6027
+ 250 8726
+ 4828 6044
+ 249 8728
= 8729 971
spec 7747 6027 7753
refl 8727
law 8732
subst 8730 8726 6029 8731 8733
spec 7762 6027 7763
subst 8725 8727 8575 8734 8735
refl 8721
law 8737
subst 8724 8720 8575 8736 8738
spec 8686 6027 8687
subst 8719 8721 8576 8739 8740
refl 8715
law 8742
subst 8718 8714 8576 8741 8743
spec 8696 6027 8697
subst 8713 8715 8577 8744 8745
* 8118 8503
+ 8700 8747
* 8122 8506
+ 8703 8749
= 8750 1
+ 8574 8747
+ 8580 8749
= 8753 8694
= 8749 1
+ 1995 8309
+ 1995 8756
+ 8757 8757
+ 1329 8311
+ 1329 8759
+ 8760 8760
= 8761 1
+ 8756 8757
+ 1995 8763
+ 8759 8760
+ 1329 8765
= 8766 2023
= 8765 1
+ 8309 8757
+ 1995 8769
+ 8311 8760
+ 1329 8771
= 8772 2023
= 8771 1
+ 5731 8757
+ 127 8775
+ 5773 8760
+ 142 8777
= 8778 143
= 8777 1
+ 1995 8320
+ 1995 8781
+ 260 8782
+ 142 5774
+ 1329 8784
+ 1329 8785
+ 726 8786
= 8787 1
+ 260 8781
+ 1995 8789
+ 726 8785
+ 1329 8791
= 8792 2023
= 8791 1
+ 1995 8321
+ 726 8784
+ 1329 8796
= 8797 2023
refl 8795
law 8799
subst 8798 8321 5734 8326 8800
spec 6768 8320 6774
subst 8794 8795 6230 8801 8802
refl 8790
law 8804
subst 8793 8789 6230 8803 8805
spec 6768 8781 6774
subst 8788 8790 6231 8806 8807
+ 260 8757
+ 260 8809
+ 726 8760
+ 726 8811
= 8812 4526
= 8811 1
+ 260 8756
+ 1995 8815
+ 726 8759
+ 1329 8817
= 8818 2023
= 8817 1
+ 1995 8327
+ 1329 8329
= 8822 2023
refl 8821
law 8824
subst 8823 8327 8320 8332 8825
spec 6768 8309 6774
subst 8820 8821 8781 8826 8827
refl 8816
law 8829
subst 8819 8815 8781 8828 8830
spec 6768 8756 6774
subst 8814 8816 8782 8831 8832
refl 8810
law 8834
subst 8813 8809 8782 8833 8835
spec 7450 8757 7456
subst 8780 8810 8783 8836 8837
subst 8780 8783 6231 8808 8838
refl 8776
law 8840
subst 8779 8775 6231 8839 8841
spec 8344 8757 8345
subst 8774 8776 6343 8842 8843
subst 8774 6343 6025 6359 8844
refl 8770
law 8846
subst 8773 8769 6025 8845 8847
+ 8759 1
+ 1329 8342
= 8849 8850
spec 7751 8309 7752
spec 8851 8757 8852
subst 8768 8770 6026 8848 8853
refl 8764
law 8855
subst 8767 8763 6026 8854 8856
+ 8760 1
+ 1329 8849
= 8858 8859
spec 7751 8756 7752
spec 8860 8757 8861
subst 8762 8764 6027 8857 8862
* 127 8503
+ 8864 8864
* 142 8506
+ 8866 8866
= 8867 1
+ 8757 8864
+ 8760 8866
= 8870 8858
= 8866 1
+ 127 6866
+ 142 6883
= 8874 1
+ 127 6865
+ 1995 8876
+ 142 6882
+ 1329 8878
= 8879 2023
spec 5927 5731 5933
refl 8877
law 8882
subst 8880 8876 8756 8881 8883
spec 5927 6865 5933
subst 8875 8877 8757 8884 8885
* 127 8502
+ 3147 8887
* 142 8505
+ 3113 8889
= 8890 1
+ 127 8887
+ 142 8889
= 8893 143
= 8889 1
* 127 8119
+ 163 8896
* 142 8123
+ 161 8898
= 8899 1
+ 1995 8896
+ 1329 8898
= 8902 2023
= 8898 1
+ 163 8357
+ 161 8359
= 8906 1
+ 1995 8357
+ 1329 8359
= 8909 2023
refl 8908
law 8911
subst 8910 8357 5731 8374 8912
= 8906 8378
refl 8905
law 8915
subst 8914 163 1995 2106 8916
subst 8907 8908 6865 8913 8917
* 142 25
+ 161 558
= 8919 8920
spec 8371 5 8372
spec 8921 8118 8922
subst 8904 8905 6865 8918 8923
refl 8901
law 8925
subst 8903 8896 6865 8924 8926
+ 1 8898
= 8899 8928
refl 8897
law 8930
subst 8929 163 1995 2106 8931
subst 8900 8901 6866 8927 8932
spec 8921 8119 8922
subst 8895 8897 6866 8933 8934
refl 8892
law 8936
subst 8894 8887 6866 8935 8937
+ 1 8889
= 8890 8939
refl 8888
law 8941
subst 8940 3147 127 3149 8942
subst 8891 8892 8873 8938 8943
spec 8386 8502 8387
subst 8872 8888 8873 8944 8945
subst 8872 8873 8757 8886 8946
refl 8869
law 8948
subst 8871 8864 8757 8947 8949
+ 1 8866
= 8867 8951
refl 8865
law 8953
subst 8952 8864 8757 8947 8954
subst 8868 8869 8758 8950 8955
spec 8158 8503 8164
subst 8755 8865 8758 8956 8957
subst 8755 8758 6027 8863 8958
refl 8752
law 8960
subst 8754 8747 6027 8959 8961
+ 1 8749
= 8750 8963
= 8703 1
* 5 8502
+ 4392 8966
* 17 8505
+ 4457 8968
= 8969 1
+ 5 8966
+ 17 8968
= 8972 25
= 8968 1
* 5 8119
+ 250 8975
* 17 8123
+ 249 8977
= 8978 971
= 8977 1
* 5 8118
+ 250 8981
* 17 8122
+ 249 8983
= 8984 971
* 17 143
+ 1329 70
= 8986 8987
spec 2783 127 2784
spec 8988 127 8989
refl 8982
law 8991
subst 8985 8981 4803 8990 8992
spec 2779 8118 2785
subst 8980 8982 7538 8993 8994
refl 8976
law 8996
subst 8979 8975 7538 8995 8997
spec 2779 8119 2785
subst 8974 8976 8573 8998 8999
refl 8971
law 9001
subst 8973 8966 8573 9000 9002
+ 1 8968
= 8969 9004
refl 8967
law 9006
subst 9005 4392 5 4462 9007
subst 8970 8971 8574 9003 9008
spec 4474 8502 4475
subst 8965 8967 8574 9009 9010
refl 8748
law 9012
subst 8964 8700 8574 9011 9013
subst 8751 8752 8711 8962 9014
spec 8172 8503 8173
subst 8710 8748 8711 9015 9016
subst 8710 8711 8577 8746 9017
refl 8707
law 9019
subst 8709 8701 8577 9018 9020
+ 1 8704
= 8705 9022
refl 8702
law 9024
subst 9023 8700 8574 9011 9025
subst 8706 8707 8578 9021 9026
* 8505 1
+ 70 8170
= 9028 9029
spec 2814 8119 2815
spec 9030 8503 9031
subst 8572 8702 8578 9027 9032
subst 8572 8578 6037 8699 9033
refl 8569
law 9035
subst 8571 8563 6037 9034 9036
+ 1 8566
= 8567 9038
= 8565 1
* 51 8502
+ 861 9041
* 51 8505
+ 861 9043
= 9044 1
+ 51 9041
+ 51 9043
= 9047 275
= 9043 1
* 51 8119
+ 1446 9050
* 51 8123
+ 4432 9052
= 9053 1
+ 5 9050
+ 17 9052
= 9056 25
= 9052 1
+ 1446 8408
+ 4432 8410
= 9060 1
+ 5 8408
+ 17 8410
= 9063 25
refl 9062
law 9065
subst 9064 8408 8118 8440 9066
= 9060 8444
refl 9059
law 9069
subst 9068 1446 5 4437 9070
subst 9061 9062 8119 9067 9071
spec 5611 8118 5612
subst 9058 9059 8119 9072 9073
refl 9055
law 9075
subst 9057 9050 8119 9074 9076
+ 1 9052
= 9053 9078
refl 9051
law 9080
subst 9079 1446 5 4437 9081
subst 9054 9055 8502 9077 9082
spec 5611 8119 5612
subst 9049 9051 8502 9083 9084
refl 9046
law 9086
subst 9048 9041 8502 9085 9087
+ 1 9043
= 9044 9089
refl 9042
law 9091
subst 9090 861 51 8446 9092
subst 9045 9046 8503 9088 9093
spec 8453 8502 8454
subst 9040 9042 8503 9094 9095
refl 8564
law 9097
subst 9039 8562 8503 9096 9098
subst 8568 8569 8509 9037 9099
* 8506 1
+ 55 9028
= 9101 9102
spec 2250 8502 2251
spec 9103 8503 9104
subst 8508 8564 8509 9100 9105
subst 8508 8509 5754 8561 9106
* 8503 5695
* 8506 5698
= 9109 9101
= 5698 1
+ 8502 51
+ 8505 51
= 9113 1
+ 5 8120
spec 8200 8119 8205
+ 5 8193
+ 17 8194
= 9118 25
refl 9117
law 9120
subst 9119 8193 8120 8241 9121
spec 8549 51 8550
subst 9114 9117 9115 9122 9123
subst 9114 9115 8503 9116 9124
= 5698 5251
= 5697 1
* 2198 622
* 2198 528
= 9129 1
+ 622 622
+ 528 528
= 9132 1
+ 5 8244
+ 142 528
+ 17 9135
= 9136 25
refl 9134
law 9138
subst 9137 8244 8119 8245 9139
+ 528 1
= 9141 5998
spec 4853 127 4854
spec 9142 622 9143
subst 9133 9134 8502 9140 9144
* 51 622
+ 9146 9146
* 51 528
+ 9148 9148
= 9149 1
+ 622 9146
+ 528 9148
= 9152 9141
= 9148 1
+ 1446 8417
+ 4432 8419
= 9156 1
+ 5 8417
+ 17 8419
= 9159 25
refl 9158
law 9161
subst 9160 8417 127 8425 9162
= 9156 8429
refl 9155
law 9165
subst 9164 1446 5 4437 9166
subst 9157 9158 622 9163 9167
spec 5611 127 5612
subst 9154 9155 622 9168 9169
refl 9151
law 9171
subst 9153 9146 622 9170 9172
+ 1 9148
= 9149 9174
refl 9147
law 9176
subst 9175 9146 622 9170 9177
subst 9150 9151 9131 9173 9178
spec 2245 622 2252
subst 9130 9147 9131 9179 9180
subst 9130 9131 8502 9145 9181
* 2198 150
* 2198 148
= 9184 2243
refl 9183
law 9186
subst 9185 150 622 8247 9187
* 1 148
= 5697 9189
refl 5694
law 9191
subst 9190 338 2198 2460 9192
subst 9127 9183 9128 9188 9193
subst 9127 9128 8502 9182 9194
refl 5695
law 9196
subst 9126 5694 8502 9195 9197
subst 9111 9112 8503 9125 9198
refl 9108
law 9200
subst 9110 5695 8503 9199 9201
* 1 5698
= 5699 9203
refl 5696
law 9205
subst 9204 5695 8503 9199 9206
subst 5700 9108 8504 9202 9207
subst 5700 8504 5754 9107 9208
subst 5700 5754 5705 8501 9209
subst 5700 5705 5666 5730 9210
* 388 388
= 9212 5699
subst 450 17 150 5726 3101
subst 9213 150 17 9214 9206
subst 5693 5696 5666 9211 9215
= 252 5692
= 1 688
= 1 5691
refl 4286
law 9220
subst 9219 4286 529 1797 9221
refl 529
law 9223
subst 9218 529 4286 9222 9224
refl 5690
law 9226
subst 9217 4286 529 9225 9227
subst 5689 5690 5666 9216 9228
subst 5688 3442 5666 9229 1797
= 1 5687
+ 3581 1
+ 1 3581
= 9232 9233
spec 15 3555 1797
spec 9234 3508 9235
refl 4597
law 9237
subst 9231 4597 5684 9236 9238
subst 5686 4597 5666 9230 9239
= 4613 5685
= 1 4798
= 1 3581
= 3581 1
+ 4316 0
* 9245 9245
* 338 529
+ 9247 0
* 9248 9248
= 9249 1
* 2200 726
* 2200 3442
= 9252 1
* 51 726
* 2199 726
+ 9254 9255
* 51 3442
* 2199 3442
+ 9257 9258
= 9259 1
+ 726 9255
+ 3442 9258
= 9262 4539
= 9258 1
* 2198 726
+ 9254 9265
* 2198 3442
+ 9257 9267
= 9268 1
+ 726 9265
+ 3442 9267
= 9271 4539
= 9267 1
+ 9254 9254
+ 9257 9257
= 9275 1
+ 726 9254
+ 3442 9257
= 9278 4539
spec 56 726 1797
refl 9277
law 9281
subst 9279 9254 726 9280 9282
+ 1 9257
= 9275 9284
refl 9274
law 9286
subst 9285 9254 726 9280 9287
subst 9276 9277 5773 9283 9288
spec 2245 726 2252
subst 9273 9274 5773 9289 9290
refl 9270
law 9292
subst 9272 9265 5773 9291 9293
+ 1 9267
= 9268 9295
refl 9266
law 9297
subst 9296 9254 726 9280 9298
subst 9269 9270 5774 9294 9299
spec 2266 726 2267
subst 9264 9266 5774 9300 9301
refl 9261
law 9303
subst 9263 9255 5774 9302 9304
+ 1 9258
= 9259 9306
refl 9256
law 9308
subst 9307 9254 726 9280 9309
subst 9260 9261 5775 9305 9310
spec 2281 726 2282
subst 9253 9256 5775 9311 9312
* 1 3442
= 4798 9314
refl 4796
law 9316
subst 9315 367 2200 2470 9317
subst 4799 9251 5775 9313 9318
subst 9242 4796 5775 9319 9317
* 8122 8122
+ 529 529
* 9322 9322
= 9323 1
+ 5773 5773
+ 3442 3442
+ 9326 1
+ 3442 4539
= 9327 9328
+ 3508 5
+ 9330 1
+ 3508 8
= 9331 9332
all 9333
spec 23 726 1797
spec 9334 726 9335
spec 9329 5773 9336
+ 8359 8359
* 529 9322
+ 9339 9339
= 9340 1
+ 5773 8359
+ 9326 9339
= 9343 9327
* 529 4111
+ 3442 533
= 9345 9346
* 688 8
+ 689 691
= 9348 9349
all 9350
spec 74 142 1797
spec 9351 142 9352
spec 9347 142 9353
refl 9342
law 9355
subst 9344 8359 5773 9354 9356
+ 1 9339
= 9340 9358
refl 9338
law 9360
subst 9359 8359 5773 9354 9361
subst 9341 9342 9325 9357 9362
* 9322 1
+ 533 533
= 9364 9365
+ 688 5
* 9367 1
+ 691 59
= 9368 9369
all 9370
spec 80 142 1797
spec 9371 142 9372
spec 9366 8122 9373
subst 9324 9338 9325 9363 9374
subst 9324 9325 5775 9337 9375
* 8122 9245
* 9322 9248
= 9378 9364
= 9248 1
+ 8122 0
add0 8122
law 9382
= 9248 3750
= 9247 1
* 2198 529
= 9386 1
* 51 529
+ 9388 9388
= 9389 1
+ 529 9388
= 9391 4111
spec 56 142 1797
refl 8423
law 9394
subst 9392 8419 142 9393 9395
+ 1 9388
= 9389 9397
refl 8420
law 9399
subst 9398 8419 142 9393 9400
subst 9390 8423 8122 9396 9401
spec 2245 142 2252
subst 9387 8420 8122 9402 9403
= 9247 4012
refl 4316
law 9406
subst 9405 338 2198 2460 9407
subst 9385 8475 8122 9404 9408
refl 9245
law 9410
subst 9384 4316 8122 9409 9411
subst 9380 9381 8122 9383 9412
refl 9377
law 9414
subst 9379 9245 8122 9413 9415
* 1 9248
= 9249 9417
refl 9246
law 9419
subst 9418 9245 8122 9413 9420
subst 9250 9377 9321 9416 9421
subst 9250 9321 5775 9376 9422
subst 9250 5775 4796 9320 9423
= 252 9249
= 1 3580
= 1 9248
subst 9427 9245 3161 1797 9411
refl 3161
law 9429
subst 9426 3161 9245 9428 9430
subst 9425 9245 3161 9431 9420
subst 9244 9246 4796 9424 9432
refl 3555
law 9434
subst 9243 3555 4796 9433 9435
subst 9242 4796 3555 9436 9317
refl 5684
law 9438
subst 9241 3555 4796 9437 9439
subst 5683 5684 5666 9240 9440
mp 5667 5681 9441
subst 4799 4800 4797 5664 9442
* 726 2200
* 3442 2200
= 9445 1
* 726 51
* 726 2199
+ 9447 9448
* 3442 51
* 3442 2199
+ 9450 9451
= 9452 1
+ 726 9448
+ 3442 9451
= 9455 4539
= 9451 1
* 726 2198
+ 9447 9458
* 3442 2198
+ 9450 9460
= 9461 1
+ 726 9458
+ 3442 9460
= 9464 4539
= 9460 1
+ 9447 9447
+ 9450 9450
= 9468 1
+ 726 9447
+ 3442 9450
= 9471 4539
spec 53 726 1797
refl 9470
law 9474
subst 9472 9447 726 9473 9475
+ 1 9450
= 9468 9477
refl 9467
law 9479
subst 9478 9447 726 9473 9480
subst 9469 9470 5773 9476 9481
* 3442 275
+ 9450 4791
= 9483 9484
* 3508 8
* 3508 5
* 3508 1
+ 9487 9488
= 9486 9489
all 9490
spec 74 726 1797
spec 9491 51 9492
spec 9485 51 9493
subst 9466 9467 5773 9482 9494
refl 9463
law 9496
subst 9465 9458 5773 9495 9497
+ 1 9460
= 9461 9499
refl 9459
law 9501
subst 9500 9447 726 9473 9502
subst 9462 9463 5774 9498 9503
spec 9485 2198 9493
subst 9457 9459 5774 9504 9505
refl 9454
law 9507
subst 9456 9448 5774 9506 9508
+ 1 9451
= 9452 9510
refl 9449
law 9512
subst 9511 9447 726 9473 9513
subst 9453 9454 5775 9509 9514
spec 9485 2199 9493
subst 9446 9449 5775 9515 9516
= 4794 4791
* 726 367
refl 9519
law 9520
subst 9518 367 2200 2470 9521
subst 4795 9444 5775 9517 9522
subst 4795 5775 4796 9320 9523
subst 4795 4796 4797 9443 9524
subst 4793 367 208 1797 9525
mp 4776 4790 9526
mp 4773 1797 9527
intro 9528
gen 9529
mp 4745 4772 9530
intro 9531
dne 9532
refl 260
law 9534
subst 4743 260 4693 9533 9535
mp 4694 4742 9536
v n9
= 9538 1633
+ 3580 252
= 9540 250
= 3161 304
imp 9542 1638
imp 9543 89
imp 9544 89
imp 9541 9545
imp 9546 89
imp 9547 89
imp 9539 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
v n10
= 9557 1633
+ 9538 252
= 9559 250
= 3580 304
imp 9561 1638
imp 9562 89
imp 9563 89
imp 9560 9564
imp 9565 89
imp 9566 89
imp 9558 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
* 338 70
= 9538 9576
= 9540 249
+ 249 252
= 3161 9579
imp 1456 89
imp 9580 9581
imp 9582 89
imp 9583 89
imp 9578 9584
imp 9585 89
imp 9586 89
imp 9577 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
spec 9573 5 1797
spec 9590 1 1797
= 9538 1
* 338 688
+ 9596 0
= 9597 1
= 353 2186
= 1 69
= 4544 3508
imp 9601 89
all 9602
imp 9603 89
* 4265 4265
= 4573 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9604 9610
imp 9611 89
* 69 69
+ 9613 1
= 9614 3508
imp 9615 89
all 9616
imp 9617 89
s 69
* 9619 9619
= 4573 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
* 1137 1137
+ 9628 1
= 9629 3555
imp 9630 89
all 9631
imp 9632 89
s 3555
+ 9634 1
* 4495 4495
= 9635 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9633 9641
imp 9642 89
= 881 3555
imp 9644 89
all 9645
imp 9646 89
= 9635 875
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9647 9652
imp 9653 89
= 69 1
imp 9654 9655
imp 9643 9656
= 971 3581
imp 9658 89
all 9659
imp 9660 89
s 3581
+ 9662 1
= 9663 1594
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9661 9668
imp 9669 89
= 881 3581
imp 9671 89
all 9672
imp 9673 89
= 9663 875
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9674 9679
imp 9680 89
imp 9681 119
imp 9670 9682
all 9683
spec 1605 3442 1797
spec 9684 59 9685
spec 9657 529 9686
= 9629 5
imp 9688 89
all 9689
imp 9690 89
= 7 9636
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9691 9696
imp 9697 89
* 59 59
= 9613 1
* 4675 252
* 4696 250
= 9702 1
= 1 3508
* 4696 127
= 3508 9705
* 9705 208
= 4783 9707
* 3555 208
* 4718 142
* 9710 208
= 9709 9711
= 3555 9710
imp 9712 9713
* 3581 208
= 9715 236
= 3581 5
imp 9716 9717
all 9718
spec 244 3508 1797
spec 9719 9705 9720
spec 9714 1 9721
* 3555 1
* 9710 1
= 9723 9724
* 3555 367
= 9726 1
* 9705 367
* 367 3555
= 9729 1
* 367 9705
* 367 9710
= 9732 1
+ 2034 2034
+ 2034 9734
+ 2034 9735
+ 2142 9736
+ 2142 9737
+ 2142 9738
+ 2142 9739
+ 127 9740
+ 127 9741
+ 127 9742
+ 127 9743
* 9710 367
= 1 9745
= 9745 1
+ 2142 2034
+ 127 9748
* 9749 2200
* 142 529
* 142 688
+ 9751 9752
+ 142 9753
* 9754 2200
= 9755 1
+ 127 8118
+ 127 9757
+ 9758 9740
+ 142 8122
+ 142 9760
+ 9752 9752
+ 9752 9762
+ 9752 9763
+ 9751 9764
+ 9751 9765
+ 9751 9766
+ 9751 9767
+ 9761 9768
= 9769 1
+ 9757 9740
+ 127 9771
+ 9760 9768
+ 142 9773
= 9774 143
= 9773 1
+ 8118 9740
+ 127 9777
+ 8122 9768
+ 142 9779
= 9780 143
spec 8227 9740 8228
refl 9778
law 9783
subst 9781 9777 9742 9782 9784
+ 9760 1
+ 142 8225
= 9786 9787
spec 7489 8118 7490
spec 9788 9740 9789
subst 9776 9778 9743 9785 9790
refl 9772
law 9792
subst 9775 9771 9743 9791 9793
+ 9761 1
+ 142 9786
= 9795 9796
spec 7489 9757 7490
spec 9797 9740 9798
subst 9770 9772 9744 9794 9799
* 127 2200
* 9748 2200
+ 9801 9802
* 142 2200
* 9753 2200
+ 9804 9805
= 9806 1
+ 9758 9802
+ 9761 9805
= 9809 9795
= 9805 1
+ 2142 2142
+ 2142 9812
+ 2142 9813
+ 9814 9736
+ 9751 9751
+ 9751 9816
+ 9751 9817
+ 9818 9764
= 9819 1
+ 9813 9736
+ 2142 9821
+ 9817 9764
+ 9751 9823
+ 9751 1
= 9824 9825
= 9823 1
+ 9812 9736
+ 2142 9828
+ 9816 9764
+ 9751 9830
= 9831 9825
+ 9816 1
+ 9751 9825
= 9833 9834
* 529 688
+ 9836 5
+ 9837 1
+ 9836 8
= 9838 9839
all 9840
spec 23 2142 1797
spec 9841 2142 9842
spec 9835 9736 9843
refl 9829
law 9845
subst 9832 9828 9738 9844 9846
+ 9817 1
+ 9751 9833
= 9848 9849
spec 9841 9812 9842
spec 9850 9736 9851
subst 9827 9829 9739 9847 9852
refl 9822
law 9854
subst 9826 9821 9739 9853 9855
+ 9818 1
+ 9751 9848
= 9857 9858
spec 9841 9813 9842
spec 9859 9736 9860
subst 9820 9822 9740 9856 9861
* 2142 2200
* 2034 2200
+ 9863 9864
* 9751 2200
* 9752 2200
+ 9866 9867
= 9868 1
+ 9814 9864
+ 9818 9867
= 9871 9857
= 9867 1
* 2034 51
* 2034 2199
+ 9874 9875
* 9752 51
* 9752 2199
+ 9877 9878
= 9879 1
+ 2034 9875
+ 9752 9878
+ 9752 1
= 9882 9883
= 9878 1
* 2034 2198
+ 9874 9886
* 9752 2198
+ 9877 9888
= 9889 1
+ 2034 9886
+ 9752 9888
= 9892 9883
= 9888 1
+ 9874 9874
+ 9877 9877
= 9896 1
+ 2034 9874
+ 9752 9877
= 9899 9883
spec 53 2034 1797
refl 9898
law 9902
subst 9900 9874 2034 9901 9903
+ 1 9877
= 9896 9905
refl 9895
law 9907
subst 9906 9874 2034 9901 9908
subst 9897 9898 9734 9904 9909
* 9752 275
* 9752 1
+ 9877 9912
= 9911 9913
* 529 3161
* 9915 8
* 9915 5
* 9915 1
+ 9917 9918
= 9916 9919
all 9920
spec 74 2034 1797
spec 9921 51 9922
spec 9914 51 9923
subst 9894 9895 9734 9910 9924
refl 9891
law 9926
subst 9893 9886 9734 9925 9927
+ 1 9888
= 9889 9929
refl 9887
law 9931
subst 9930 9874 2034 9901 9932
subst 9890 9891 9735 9928 9933
spec 9914 2198 9923
subst 9885 9887 9735 9934 9935
refl 9881
law 9937
subst 9884 9875 9735 9936 9938
+ 1 9878
= 9879 9940
refl 9876
law 9942
subst 9941 9874 2034 9901 9943
subst 9880 9881 9736 9939 9944
spec 9914 2199 9923
subst 9873 9876 9736 9945 9946
refl 9870
law 9948
subst 9872 9864 9736 9947 9949
+ 1 9867
= 9868 9951
= 9866 1
* 2142 51
* 2142 2199
+ 9954 9955
* 9751 51
* 9751 2199
+ 9957 9958
= 9959 1
+ 2142 9955
+ 9751 9958
= 9962 9825
= 9958 1
* 2142 2198
+ 9954 9965
* 9751 2198
+ 9957 9967
= 9968 1
+ 2142 9965
+ 9751 9967
= 9971 9825
= 9967 1
+ 9954 9954
+ 9957 9957
= 9975 1
+ 2142 9954
+ 9751 9957
= 9978 9825
spec 53 2142 1797
refl 9977
law 9981
subst 9979 9954 2142 9980 9982
+ 1 9957
= 9975 9984
refl 9974
law 9986
subst 9985 9954 2142 9980 9987
subst 9976 9977 9812 9983 9988
* 9751 275
* 9751 1
+ 9957 9991
= 9990 9992
* 9836 8
* 9836 5
* 9836 1
+ 9995 9996
= 9994 9997
all 9998
spec 74 2142 1797
spec 9999 51 10000
spec 9993 51 10001
subst 9973 9974 9812 9989 10002
refl 9970
law 10004
subst 9972 9965 9812 10003 10005
+ 1 9967
= 9968 10007
refl 9966
law 10009
subst 10008 9954 2142 9980 10010
subst 9969 9970 9813 10006 10011
spec 9993 2198 10001
subst 9964 9966 9813 10012 10013
refl 9961
law 10015
subst 9963 9955 9813 10014 10016
+ 1 9958
= 9959 10018
refl 9956
law 10020
subst 10019 9954 2142 9980 10021
subst 9960 9961 9814 10017 10022
spec 9993 2199 10001
subst 9953 9956 9814 10023 10024
refl 9865
law 10026
subst 9952 9863 9814 10025 10027
subst 9869 9870 9815 9950 10028
* 9753 1
+ 9991 9912
= 10030 10031
* 9837 1
+ 9996 59
= 10033 10034
all 10035
spec 80 2142 1797
spec 10036 2034 10037
spec 10032 2200 10038
subst 9811 9865 9815 10029 10039
subst 9811 9815 9740 9862 10040
refl 9808
law 10042
subst 9810 9802 9740 10041 10043
+ 1 9805
= 9806 10045
= 9804 1
* 127 2199
+ 3147 10048
* 142 2199
+ 3113 10050
= 10051 1
+ 127 10048
+ 142 10050
= 10054 143
= 10050 1
* 127 2198
+ 3147 10057
* 142 2198
+ 3113 10059
= 10060 1
+ 127 10057
+ 142 10059
= 10063 143
= 10059 1
+ 3147 3147
+ 3113 3113
= 10067 1
+ 127 3147
+ 142 3113
= 10070 143
refl 10069
law 10072
subst 10071 3147 127 3149 10073
+ 1 3113
= 10067 10075
refl 10066
law 10077
subst 10076 3147 127 3149 10078
subst 10068 10069 8118 10074 10079
spec 8386 51 8387
subst 10065 10066 8118 10080 10081
refl 10062
law 10083
subst 10064 10057 8118 10082 10084
+ 1 10059
= 10060 10086
refl 10058
law 10088
subst 10087 3147 127 3149 10089
subst 10061 10062 9757 10085 10090
spec 8386 2198 8387
subst 10056 10058 9757 10091 10092
refl 10053
law 10094
subst 10055 10048 9757 10093 10095
+ 1 10050
= 10051 10097
refl 10049
law 10099
subst 10098 3147 127 3149 10100
subst 10052 10053 9758 10096 10101
spec 8386 2199 8387
subst 10047 10049 9758 10102 10103
refl 9803
law 10105
subst 10046 9801 9758 10104 10106
subst 9807 9808 9759 10044 10107
* 9754 1
+ 558 10030
= 10109 10110
spec 8162 9748 8163
spec 10111 2200 10112
subst 9756 9803 9759 10108 10113
subst 9756 9759 9744 9800 10114
* 9749 367
* 9754 367
= 10117 10109
refl 10116
law 10119
subst 10118 367 2200 2470 10120
= 9745 5169
= 9710 1
+ 142 529
+ 51 10124
* 10125 127
+ 529 688
+ 51 10127
* 10128 142
= 10129 1
* 10124 127
+ 8417 10131
* 10127 142
+ 8419 10133
= 10134 1
+ 127 10131
+ 142 10133
= 10137 143
= 10133 1
+ 1189 1419
* 529 142
* 688 142
+ 10141 10142
= 10143 1
+ 2142 1419
+ 9751 10142
= 10146 9825
spec 4040 127 4041
refl 10145
law 10149
subst 10147 1419 2034 10148 10150
+ 1 10142
= 10143 10152
= 533 4012
spec 66 142 1797
spec 10154 127 10155
refl 10140
law 10157
subst 10153 1189 2142 10156 10158
subst 10144 10145 9748 10151 10159
* 10127 1
+ 533 691
= 10161 10162
spec 9371 529 9372
spec 10163 127 10164
subst 10139 10140 9748 10160 10165
refl 10136
law 10167
subst 10138 10131 9748 10166 10168
+ 1 10133
= 10134 10170
refl 10132
law 10172
subst 10171 8417 127 8425 10173
subst 10135 10136 9749 10169 10174
* 10128 1
+ 55 10161
= 10176 10177
spec 2250 10124 2251
spec 10178 127 10179
subst 10130 10132 9749 10175 10180
= 9710 2072
= 4718 1
+ 10124 51
+ 10127 51
= 10185 1
+ 51 529
+ 142 10187
+ 529 275
+ 51 4111
= 10189 10190
+ 688 8
+ 5 4254
= 10192 10193
all 10194
spec 34 142 1797
spec 10195 51 10196
spec 10191 529 10197
+ 529 51
+ 142 10199
+ 688 51
+ 529 10201
= 10202 4111
+ 1 688
= 4254 10204
spec 15 529 1797
spec 10205 51 10206
refl 10200
law 10208
subst 10203 10199 10187 10207 10209
+ 10127 1
+ 529 4254
= 10211 10212
+ 9367 1
= 10214 10192
all 10215
spec 23 142 1797
spec 10216 529 10217
spec 10213 51 10218
subst 10186 10200 10188 10210 10219
subst 10186 10188 10125 10198 10220
= 4718 5251
spec 10205 142 10206
refl 4696
law 10224
subst 10222 4695 10124 10223 10225
subst 10183 10184 10125 10221 10226
refl 9705
law 10228
subst 10182 4696 10125 10227 10229
subst 10123 10126 9749 10181 10230
refl 9728
law 10232
subst 10122 9705 9749 10231 10233
subst 9747 10116 9750 10121 10234
subst 9747 9750 9744 10115 10235
subst 9746 9728 9744 10236 10233
* 2200 9749
* 2200 9754
= 10239 1
+ 2142 9735
+ 2142 10241
+ 2142 10242
+ 127 10243
+ 127 10244
+ 127 10245
+ 9749 10246
+ 9751 9763
+ 9751 10248
+ 9751 10249
+ 142 10250
+ 142 10251
+ 142 10252
+ 9754 10253
= 10254 1
+ 9748 10246
+ 127 10256
+ 9753 10253
+ 142 10258
= 10259 143
= 10258 1
+ 127 9739
+ 127 10262
+ 127 10263
+ 2142 10264
+ 142 9767
+ 142 10266
+ 142 10267
+ 9751 10268
= 10269 1
+ 2142 10263
+ 127 10271
+ 9751 10267
+ 142 10273
= 10274 143
= 10273 1
+ 2142 10262
+ 127 10277
+ 9751 10266
+ 142 10279
= 10280 143
+ 9751 143
+ 142 9825
= 10282 10283
+ 9836 1
+ 5 10285
= 9839 10286
all 10287
spec 34 2142 1797
spec 10288 127 10289
spec 10284 9739 10290
refl 10278
law 10292
subst 10281 10277 9741 10291 10293
spec 10284 10262 10290
subst 10276 10278 9742 10294 10295
refl 10272
law 10297
subst 10275 10271 9742 10296 10298
spec 10284 10263 10290
subst 10270 10272 9743 10299 10300
+ 2034 10246
+ 2142 10302
+ 9752 10253
+ 9751 10304
= 10305 9825
= 10304 1
+ 2034 10245
+ 127 10308
+ 9752 10252
+ 142 10310
= 10311 143
= 10310 1
+ 2034 10244
+ 127 10314
+ 9752 10251
+ 142 10316
= 10317 143
= 10316 1
+ 2034 10243
+ 127 10320
+ 9752 10250
+ 142 10322
= 10323 143
= 10322 1
+ 2034 10242
+ 2142 10326
+ 9752 10249
+ 9751 10328
= 10329 9825
= 10328 1
+ 2034 10241
+ 2142 10332
+ 9752 10248
+ 9751 10334
= 10335 9825
+ 9752 9825
+ 9751 9883
= 10337 10338
+ 9915 8
+ 9915 1
+ 5 10341
= 10340 10342
all 10343
spec 34 2034 1797
spec 10344 2142 10345
spec 10339 9735 10346
refl 10333
law 10348
subst 10336 10332 9737 10347 10349
spec 10339 10241 10346
subst 10331 10333 9738 10350 10351
refl 10327
law 10353
subst 10330 10326 9738 10352 10354
spec 10339 10242 10346
subst 10325 10327 9739 10355 10356
refl 10321
law 10358
subst 10324 10320 9739 10357 10359
+ 9752 143
+ 142 9883
= 10361 10362
spec 10344 127 10345
spec 10363 10243 10364
subst 10319 10321 10262 10360 10365
refl 10315
law 10367
subst 10318 10314 10262 10366 10368
spec 10363 10244 10364
subst 10313 10315 10263 10369 10370
refl 10309
law 10372
subst 10312 10308 10263 10371 10373
spec 10363 10245 10364
subst 10307 10309 10264 10374 10375
refl 10303
law 10377
subst 10306 10302 10264 10376 10378
+ 9753 1
= 10380 10338
spec 9841 2034 9842
spec 10381 10246 10382
subst 10261 10303 10265 10379 10383
subst 10261 10265 9743 10301 10384
refl 10257
law 10386
subst 10260 10256 9743 10385 10387
+ 9754 1
+ 142 10380
= 10389 10390
spec 7489 9748 7490
spec 10391 10246 10392
subst 10255 10257 9744 10388 10393
* 51 9749
* 2199 9749
+ 10395 10396
* 51 9754
* 2199 9754
+ 10398 10399
= 10400 1
+ 9749 10396
+ 9754 10399
= 10403 10389
= 10399 1
+ 2142 9734
+ 2142 10406
+ 127 10407
+ 127 10408
+ 9749 10409
+ 9751 9762
+ 9751 10411
+ 142 10412
+ 142 10413
+ 9754 10414
= 10415 1
+ 9748 10409
+ 127 10417
+ 9753 10414
+ 142 10419
= 10420 143
= 10419 1
+ 127 10242
+ 127 10423
+ 2142 10424
+ 142 10249
+ 142 10426
+ 9751 10427
= 10428 1
+ 2142 10423
+ 127 10430
+ 9751 10426
+ 142 10432
= 10433 143
spec 10284 10242 10290
refl 10431
law 10436
subst 10434 10430 10244 10435 10437
spec 10284 10423 10290
subst 10429 10431 10245 10438 10439
+ 2034 10409
+ 2142 10441
+ 9752 10414
+ 9751 10443
= 10444 9825
= 10443 1
+ 2034 10408
+ 127 10447
+ 9752 10413
+ 142 10449
= 10450 143
= 10449 1
+ 2034 10407
+ 127 10453
+ 9752 10412
+ 142 10455
= 10456 143
= 10455 1
+ 2034 10406
+ 2142 10459
+ 9752 10411
+ 9751 10461
= 10462 9825
spec 10339 9734 10346
refl 10460
law 10465
subst 10463 10459 10241 10464 10466
spec 10339 10406 10346
subst 10458 10460 10242 10467 10468
refl 10454
law 10470
subst 10457 10453 10242 10469 10471
spec 10363 10407 10364
subst 10452 10454 10423 10472 10473
refl 10448
law 10475
subst 10451 10447 10423 10474 10476
spec 10363 10408 10364
subst 10446 10448 10424 10477 10478
refl 10442
law 10480
subst 10445 10441 10424 10479 10481
spec 10381 10409 10382
subst 10422 10442 10425 10482 10483
subst 10422 10425 10245 10440 10484
refl 10418
law 10486
subst 10421 10417 10245 10485 10487
spec 10391 10409 10392
subst 10416 10418 10246 10488 10489
* 2198 9749
+ 10395 10491
* 2198 9754
+ 10398 10493
= 10494 1
+ 9749 10491
+ 9754 10493
= 10497 10389
= 10493 1
+ 9749 9749
+ 9754 9754
= 10501 1
+ 9748 9749
+ 127 10503
+ 9753 9754
+ 142 10505
= 10506 143
= 10505 1
+ 127 10406
+ 2142 10509
spec 10284 10406 10290
+ 2034 9749
+ 2142 10512
+ 9752 9754
+ 9751 10514
= 10515 9825
= 10514 1
+ 2034 9748
+ 127 10518
+ 9752 9753
+ 142 10520
= 10521 143
spec 10339 2034 10346
refl 10519
law 10524
subst 10522 10518 10406 10523 10525
spec 10363 9748 10364
subst 10517 10519 10509 10526 10527
refl 10513
law 10529
subst 10516 10512 10509 10528 10530
spec 10381 9749 10382
subst 10508 10513 10510 10531 10532
subst 10508 10510 10408 10511 10533
refl 10504
law 10535
subst 10507 10503 10408 10534 10536
spec 10391 9749 10392
subst 10502 10504 10409 10537 10538
+ 10395 10395
+ 10398 10398
= 10541 1
+ 9749 10395
+ 9754 10398
= 10544 10389
= 10398 1
* 51 9748
+ 8417 10547
* 51 9753
+ 8419 10549
= 10550 1
+ 127 10547
+ 142 10549
= 10553 143
= 10549 1
* 51 2142
* 51 2034
+ 10556 10557
* 51 9751
* 51 9752
+ 10559 10560
= 10561 1
+ 2142 10557
+ 9751 10560
= 10564 9825
spec 56 2034 1797
refl 10563
law 10567
subst 10565 10557 2034 10566 10568
+ 1 10560
= 10561 10570
spec 56 2142 1797
refl 10558
law 10573
subst 10571 10556 2142 10572 10574
subst 10562 10563 9748 10569 10575
* 51 9825
+ 10559 55
= 10577 10578
spec 3026 2142 3027
spec 10579 2034 10580
subst 10555 10558 9748 10576 10581
refl 10552
law 10583
subst 10554 10547 9748 10582 10584
+ 1 10549
= 10550 10586
refl 10548
law 10588
subst 10587 8417 127 8425 10589
subst 10551 10552 9749 10585 10590
spec 8437 9748 8438
subst 10546 10548 9749 10591 10592
refl 10543
law 10594
subst 10545 10395 9749 10593 10595
+ 1 10398
= 10541 10597
refl 10540
law 10599
subst 10598 10395 9749 10593 10600
subst 10542 10543 10500 10596 10601
spec 2245 9749 2252
subst 10499 10540 10500 10602 10603
subst 10499 10500 10409 10539 10604
refl 10496
law 10606
subst 10498 10491 10409 10605 10607
+ 1 10493
= 10494 10609
refl 10492
law 10611
subst 10610 10395 9749 10593 10612
subst 10495 10496 10410 10608 10613
spec 2266 9749 2267
subst 10405 10492 10410 10614 10615
subst 10405 10410 10246 10490 10616
refl 10402
law 10618
subst 10404 10396 10246 10617 10619
+ 1 10399
= 10400 10621
refl 10397
law 10623
subst 10622 10395 9749 10593 10624
subst 10401 10402 10247 10620 10625
spec 2281 9749 2282
subst 10240 10397 10247 10626 10627
subst 10240 10247 9744 10394 10628
* 2200 9705
* 2200 9710
= 10631 2279
refl 10630
law 10633
subst 10632 9705 9749 10231 10634
* 1 9710
= 9732 10636
refl 9731
law 10638
subst 10637 367 2200 2470 10639
subst 9733 10630 10238 10635 10640
subst 9733 10238 9744 10629 10641
subst 9733 9744 9728 10237 10642
+ 3581 5673
+ 3581 9731
= 10644 10645
+ 1 9729
+ 1 9732
= 10647 10648
= 9729 9732
imp 10649 10650
* 367 3581
+ 1 10652
= 10653 13
= 10652 5
imp 10654 10655
all 10656
spec 46 5673 1797
spec 10657 9731 10658
spec 10651 3581 10659
* 9538 9538
+ 10661 9729
= 10662 1
+ 3581 10661
* 9557 9557
+ 10661 10665
= 10666 1
+ 10661 3581
+ 10665 10661
= 10669 1
+ 9247 51
* 10671 10671
= 10672 1
* 338 709
+ 10674 51
* 10675 10675
+ 688 142
* 338 10677
+ 10678 51
* 10679 10679
= 10680 1
+ 529 709
+ 10682 51
* 10683 127
* 367 10684
+ 10672 10685
+ 688 10677
+ 10687 51
* 10688 142
* 367 10689
+ 252 10690
+ 10661 9732
= 10691 10692
+ 9596 51
= 1 10694
refl 10671
law 10696
subst 10695 10671 3580 1797 10697
+ 4254 51
* 10699 142
* 367 10700
+ 10661 10701
= 10702 10692
= 1 10677
refl 709
law 10705
subst 10704 709 142 1797 10706
refl 10645
law 10708
subst 10703 142 709 10707 10709
subst 10693 3580 10671 10698 10710
+ 3442 9326
+ 3442 10712
+ 529 10713
+ 529 10714
+ 529 10715
+ 529 10716
+ 2034 10717
+ 2034 10718
+ 2034 10719
+ 2034 10720
+ 2034 10721
+ 2034 10722
+ 2034 10723
+ 2034 10724
+ 260 10725
+ 260 10726
+ 260 10727
+ 260 10728
+ 127 10729
+ 127 10730
+ 127 10731
+ 127 10732
+ 51 10733
* 10694 10694
+ 10735 10690
= 1 10736
= 10736 1
+ 51 10717
+ 2034 9736
+ 2034 10740
+ 2034 10741
+ 2034 10742
+ 260 10743
+ 260 10744
+ 260 10745
+ 260 10746
+ 127 10747
+ 127 10748
+ 127 10749
+ 127 10750
+ 10739 10751
+ 3508 3508
+ 3508 10753
+ 3508 10754
+ 688 10755
+ 688 10756
+ 688 10757
+ 688 10758
+ 51 10759
+ 9752 9764
+ 9752 10761
+ 9752 10762
+ 9752 10763
+ 726 10764
+ 726 10765
+ 726 10766
+ 726 10767
+ 142 10768
+ 142 10769
+ 142 10770
+ 142 10771
+ 10760 10772
= 10773 1
+ 10717 10751
+ 51 10775
+ 10759 10772
+ 51 10777
= 10778 275
= 10777 1
+ 2034 10716
+ 2034 10781
+ 2034 10782
+ 2034 10783
+ 2034 10784
+ 2034 10785
+ 2034 10786
+ 2034 10787
+ 260 10788
+ 260 10789
+ 260 10790
+ 260 10791
+ 127 10792
+ 127 10793
+ 127 10794
+ 127 10795
+ 529 10796
+ 9752 10758
+ 9752 10798
+ 9752 10799
+ 9752 10800
+ 9752 10801
+ 9752 10802
+ 9752 10803
+ 9752 10804
+ 726 10805
+ 726 10806
+ 726 10807
+ 726 10808
+ 142 10809
+ 142 10810
+ 142 10811
+ 142 10812
+ 688 10813
= 10814 1
+ 529 10795
+ 127 10816
+ 688 10812
+ 142 10818
= 10819 143
= 10818 1
+ 529 10794
+ 127 10822
+ 688 10811
+ 142 10824
= 10825 143
= 10824 1
+ 529 10793
+ 127 10828
+ 688 10810
+ 142 10830
= 10831 143
= 10830 1
+ 529 10792
+ 127 10834
+ 688 10809
+ 142 10836
= 10837 143
= 10836 1
+ 529 10791
+ 260 10840
+ 688 10808
+ 726 10842
= 10843 4526
= 10842 1
+ 529 10790
+ 260 10846
+ 688 10807
+ 726 10848
= 10849 4526
= 10848 1
+ 529 10789
+ 260 10852
+ 688 10806
+ 726 10854
= 10855 4526
= 10854 1
+ 529 10788
+ 260 10858
+ 688 10805
+ 726 10860
= 10861 4526
= 10860 1
+ 529 10787
+ 2034 10864
+ 688 10804
+ 9752 10866
= 10867 9883
= 10866 1
+ 529 10786
+ 2034 10870
+ 688 10803
+ 9752 10872
= 10873 9883
= 10872 1
+ 529 10785
+ 2034 10876
+ 688 10802
+ 9752 10878
= 10879 9883
= 10878 1
+ 529 10784
+ 2034 10882
+ 688 10801
+ 9752 10884
= 10885 9883
= 10884 1
+ 529 10783
+ 2034 10888
+ 688 10800
+ 9752 10890
= 10891 9883
= 10890 1
+ 529 10782
+ 2034 10894
+ 688 10799
+ 9752 10896
= 10897 9883
= 10896 1
+ 529 10781
+ 2034 10900
+ 688 10798
+ 9752 10902
= 10903 9883
+ 688 9883
+ 9752 4254
= 10905 10906
+ 3161 8
+ 3161 1
+ 5 10909
= 10908 10910
all 10911
spec 34 529 1797
spec 10912 2034 10913
spec 10907 10716 10914
refl 10901
law 10916
subst 10904 10900 10718 10915 10917
spec 10907 10781 10914
subst 10899 10901 10719 10918 10919
refl 10895
law 10921
subst 10898 10894 10719 10920 10922
spec 10907 10782 10914
subst 10893 10895 10720 10923 10924
refl 10889
law 10926
subst 10892 10888 10720 10925 10927
spec 10907 10783 10914
subst 10887 10889 10721 10928 10929
refl 10883
law 10931
subst 10886 10882 10721 10930 10932
spec 10907 10784 10914
subst 10881 10883 10722 10933 10934
refl 10877
law 10936
subst 10880 10876 10722 10935 10937
spec 10907 10785 10914
subst 10875 10877 10723 10938 10939
refl 10871
law 10941
subst 10874 10870 10723 10940 10942
spec 10907 10786 10914
subst 10869 10871 10724 10943 10944
refl 10865
law 10946
subst 10868 10864 10724 10945 10947
spec 10907 10787 10914
subst 10863 10865 10725 10948 10949
refl 10859
law 10951
subst 10862 10858 10725 10950 10952
+ 688 4526
+ 726 4254
= 10954 10955
spec 10912 260 10913
spec 10956 10788 10957
subst 10857 10859 10726 10953 10958
refl 10853
law 10960
subst 10856 10852 10726 10959 10961
spec 10956 10789 10957
subst 10851 10853 10727 10962 10963
refl 10847
law 10965
subst 10850 10846 10727 10964 10966
spec 10956 10790 10957
subst 10845 10847 10728 10967 10968
refl 10841
law 10970
subst 10844 10840 10728 10969 10971
spec 10956 10791 10957
subst 10839 10841 10729 10972 10973
refl 10835
law 10975
subst 10838 10834 10729 10974 10976
+ 688 143
+ 142 4254
= 10978 10979
spec 10912 127 10913
spec 10980 10792 10981
subst 10833 10835 10730 10977 10982
refl 10829
law 10984
subst 10832 10828 10730 10983 10985
spec 10980 10793 10981
subst 10827 10829 10731 10986 10987
refl 10823
law 10989
subst 10826 10822 10731 10988 10990
spec 10980 10794 10981
subst 10821 10823 10732 10991 10992
refl 10817
law 10994
subst 10820 10816 10732 10993 10995
spec 10980 10795 10981
subst 10815 10817 10733 10996 10997
+ 10716 10751
+ 529 10999
+ 10758 10772
+ 688 11001
= 11002 4254
= 11001 1
+ 2034 10715
+ 2034 11005
+ 2034 11006
+ 2034 11007
+ 2034 11008
+ 2034 11009
+ 2034 11010
+ 2034 11011
+ 260 11012
+ 260 11013
+ 260 11014
+ 260 11015
+ 127 11016
+ 127 11017
+ 127 11018
+ 127 11019
+ 529 11020
+ 9752 10757
+ 9752 11022
+ 9752 11023
+ 9752 11024
+ 9752 11025
+ 9752 11026
+ 9752 11027
+ 9752 11028
+ 726 11029
+ 726 11030
+ 726 11031
+ 726 11032
+ 142 11033
+ 142 11034
+ 142 11035
+ 142 11036
+ 688 11037
= 11038 1
+ 529 11019
+ 127 11040
+ 688 11036
+ 142 11042
= 11043 143
= 11042 1
+ 529 11018
+ 127 11046
+ 688 11035
+ 142 11048
= 11049 143
= 11048 1
+ 529 11017
+ 127 11052
+ 688 11034
+ 142 11054
= 11055 143
= 11054 1
+ 529 11016
+ 127 11058
+ 688 11033
+ 142 11060
= 11061 143
= 11060 1
+ 529 11015
+ 260 11064
+ 688 11032
+ 726 11066
= 11067 4526
= 11066 1
+ 529 11014
+ 260 11070
+ 688 11031
+ 726 11072
= 11073 4526
= 11072 1
+ 529 11013
+ 260 11076
+ 688 11030
+ 726 11078
= 11079 4526
= 11078 1
+ 529 11012
+ 260 11082
+ 688 11029
+ 726 11084
= 11085 4526
= 11084 1
+ 529 11011
+ 2034 11088
+ 688 11028
+ 9752 11090
= 11091 9883
= 11090 1
+ 529 11010
+ 2034 11094
+ 688 11027
+ 9752 11096
= 11097 9883
= 11096 1
+ 529 11009
+ 2034 11100
+ 688 11026
+ 9752 11102
= 11103 9883
= 11102 1
+ 529 11008
+ 2034 11106
+ 688 11025
+ 9752 11108
= 11109 9883
= 11108 1
+ 529 11007
+ 2034 11112
+ 688 11024
+ 9752 11114
= 11115 9883
= 11114 1
+ 529 11006
+ 2034 11118
+ 688 11023
+ 9752 11120
= 11121 9883
= 11120 1
+ 529 11005
+ 2034 11124
+ 688 11022
+ 9752 11126
= 11127 9883
spec 10907 10715 10914
refl 11125
law 11130
subst 11128 11124 10781 11129 11131
spec 10907 11005 10914
subst 11123 11125 10782 11132 11133
refl 11119
law 11135
subst 11122 11118 10782 11134 11136
spec 10907 11006 10914
subst 11117 11119 10783 11137 11138
refl 11113
law 11140
subst 11116 11112 10783 11139 11141
spec 10907 11007 10914
subst 11111 11113 10784 11142 11143
refl 11107
law 11145
subst 11110 11106 10784 11144 11146
spec 10907 11008 10914
subst 11105 11107 10785 11147 11148
refl 11101
law 11150
subst 11104 11100 10785 11149 11151
spec 10907 11009 10914
subst 11099 11101 10786 11152 11153
refl 11095
law 11155
subst 11098 11094 10786 11154 11156
spec 10907 11010 10914
subst 11093 11095 10787 11157 11158
refl 11089
law 11160
subst 11092 11088 10787 11159 11161
spec 10907 11011 10914
subst 11087 11089 10788 11162 11163
refl 11083
law 11165
subst 11086 11082 10788 11164 11166
spec 10956 11012 10957
subst 11081 11083 10789 11167 11168
refl 11077
law 11170
subst 11080 11076 10789 11169 11171
spec 10956 11013 10957
subst 11075 11077 10790 11172 11173
refl 11071
law 11175
subst 11074 11070 10790 11174 11176
spec 10956 11014 10957
subst 11069 11071 10791 11177 11178
refl 11065
law 11180
subst 11068 11064 10791 11179 11181
spec 10956 11015 10957
subst 11063 11065 10792 11182 11183
refl 11059
law 11185
subst 11062 11058 10792 11184 11186
spec 10980 11016 10981
subst 11057 11059 10793 11187 11188
refl 11053
law 11190
subst 11056 11052 10793 11189 11191
spec 10980 11017 10981
subst 11051 11053 10794 11192 11193
refl 11047
law 11195
subst 11050 11046 10794 11194 11196
spec 10980 11018 10981
subst 11045 11047 10795 11197 11198
refl 11041
law 11200
subst 11044 11040 10795 11199 11201
spec 10980 11019 10981
subst 11039 11041 10796 11202 11203
+ 10715 10751
+ 529 11205
+ 10757 10772
+ 688 11207
= 11208 4254
= 11207 1
+ 2034 10714
+ 2034 11211
+ 2034 11212
+ 2034 11213
+ 2034 11214
+ 2034 11215
+ 2034 11216
+ 2034 11217
+ 260 11218
+ 260 11219
+ 260 11220
+ 260 11221
+ 127 11222
+ 127 11223
+ 127 11224
+ 127 11225
+ 529 11226
+ 9752 10756
+ 9752 11228
+ 9752 11229
+ 9752 11230
+ 9752 11231
+ 9752 11232
+ 9752 11233
+ 9752 11234
+ 726 11235
+ 726 11236
+ 726 11237
+ 726 11238
+ 142 11239
+ 142 11240
+ 142 11241
+ 142 11242
+ 688 11243
= 11244 1
+ 529 11225
+ 127 11246
+ 688 11242
+ 142 11248
= 11249 143
= 11248 1
+ 529 11224
+ 127 11252
+ 688 11241
+ 142 11254
= 11255 143
= 11254 1
+ 529 11223
+ 127 11258
+ 688 11240
+ 142 11260
= 11261 143
= 11260 1
+ 529 11222
+ 127 11264
+ 688 11239
+ 142 11266
= 11267 143
= 11266 1
+ 529 11221
+ 260 11270
+ 688 11238
+ 726 11272
= 11273 4526
= 11272 1
+ 529 11220
+ 260 11276
+ 688 11237
+ 726 11278
= 11279 4526
= 11278 1
+ 529 11219
+ 260 11282
+ 688 11236
+ 726 11284
= 11285 4526
= 11284 1
+ 529 11218
+ 260 11288
+ 688 11235
+ 726 11290
= 11291 4526
= 11290 1
+ 529 11217
+ 2034 11294
+ 688 11234
+ 9752 11296
= 11297 9883
= 11296 1
+ 529 11216
+ 2034 11300
+ 688 11233
+ 9752 11302
= 11303 9883
= 11302 1
+ 529 11215
+ 2034 11306
+ 688 11232
+ 9752 11308
= 11309 9883
= 11308 1
+ 529 11214
+ 2034 11312
+ 688 11231
+ 9752 11314
= 11315 9883
= 11314 1
+ 529 11213
+ 2034 11318
+ 688 11230
+ 9752 11320
= 11321 9883
= 11320 1
+ 529 11212
+ 2034 11324
+ 688 11229
+ 9752 11326
= 11327 9883
= 11326 1
+ 529 11211
+ 2034 11330
+ 688 11228
+ 9752 11332
= 11333 9883
spec 10907 10714 10914
refl 11331
law 11336
subst 11334 11330 11005 11335 11337
spec 10907 11211 10914
subst 11329 11331 11006 11338 11339
refl 11325
law 11341
subst 11328 11324 11006 11340 11342
spec 10907 11212 10914
subst 11323 11325 11007 11343 11344
refl 11319
law 11346
subst 11322 11318 11007 11345 11347
spec 10907 11213 10914
subst 11317 11319 11008 11348 11349
refl 11313
law 11351
subst 11316 11312 11008 11350 11352
spec 10907 11214 10914
subst 11311 11313 11009 11353 11354
refl 11307
law 11356
subst 11310 11306 11009 11355 11357
spec 10907 11215 10914
subst 11305 11307 11010 11358 11359
refl 11301
law 11361
subst 11304 11300 11010 11360 11362
spec 10907 11216 10914
subst 11299 11301 11011 11363 11364
refl 11295
law 11366
subst 11298 11294 11011 11365 11367
spec 10907 11217 10914
subst 11293 11295 11012 11368 11369
refl 11289
law 11371
subst 11292 11288 11012 11370 11372
spec 10956 11218 10957
subst 11287 11289 11013 11373 11374
refl 11283
law 11376
subst 11286 11282 11013 11375 11377
spec 10956 11219 10957
subst 11281 11283 11014 11378 11379
refl 11277
law 11381
subst 11280 11276 11014 11380 11382
spec 10956 11220 10957
subst 11275 11277 11015 11383 11384
refl 11271
law 11386
subst 11274 11270 11015 11385 11387
spec 10956 11221 10957
subst 11269 11271 11016 11388 11389
refl 11265
law 11391
subst 11268 11264 11016 11390 11392
spec 10980 11222 10981
subst 11263 11265 11017 11393 11394
refl 11259
law 11396
subst 11262 11258 11017 11395 11397
spec 10980 11223 10981
subst 11257 11259 11018 11398 11399
refl 11253
law 11401
subst 11256 11252 11018 11400 11402
spec 10980 11224 10981
subst 11251 11253 11019 11403 11404
refl 11247
law 11406
subst 11250 11246 11019 11405 11407
spec 10980 11225 10981
subst 11245 11247 11020 11408 11409
+ 10714 10751
+ 529 11411
+ 10756 10772
+ 688 11413
= 11414 4254
= 11413 1
+ 2034 10713
+ 2034 11417
+ 2034 11418
+ 2034 11419
+ 2034 11420
+ 2034 11421
+ 2034 11422
+ 2034 11423
+ 260 11424
+ 260 11425
+ 260 11426
+ 260 11427
+ 127 11428
+ 127 11429
+ 127 11430
+ 127 11431
+ 529 11432
+ 9752 10755
+ 9752 11434
+ 9752 11435
+ 9752 11436
+ 9752 11437
+ 9752 11438
+ 9752 11439
+ 9752 11440
+ 726 11441
+ 726 11442
+ 726 11443
+ 726 11444
+ 142 11445
+ 142 11446
+ 142 11447
+ 142 11448
+ 688 11449
= 11450 1
+ 529 11431
+ 127 11452
+ 688 11448
+ 142 11454
= 11455 143
= 11454 1
+ 529 11430
+ 127 11458
+ 688 11447
+ 142 11460
= 11461 143
= 11460 1
+ 529 11429
+ 127 11464
+ 688 11446
+ 142 11466
= 11467 143
= 11466 1
+ 529 11428
+ 127 11470
+ 688 11445
+ 142 11472
= 11473 143
= 11472 1
+ 529 11427
+ 260 11476
+ 688 11444
+ 726 11478
= 11479 4526
= 11478 1
+ 529 11426
+ 260 11482
+ 688 11443
+ 726 11484
= 11485 4526
= 11484 1
+ 529 11425
+ 260 11488
+ 688 11442
+ 726 11490
= 11491 4526
= 11490 1
+ 529 11424
+ 260 11494
+ 688 11441
+ 726 11496
= 11497 4526
= 11496 1
+ 529 11423
+ 2034 11500
+ 688 11440
+ 9752 11502
= 11503 9883
= 11502 1
+ 529 11422
+ 2034 11506
+ 688 11439
+ 9752 11508
= 11509 9883
= 11508 1
+ 529 11421
+ 2034 11512
+ 688 11438
+ 9752 11514
= 11515 9883
= 11514 1
+ 529 11420
+ 2034 11518
+ 688 11437
+ 9752 11520
= 11521 9883
= 11520 1
+ 529 11419
+ 2034 11524
+ 688 11436
+ 9752 11526
= 11527 9883
= 11526 1
+ 529 11418
+ 2034 11530
+ 688 11435
+ 9752 11532
= 11533 9883
= 11532 1
+ 529 11417
+ 2034 11536
+ 688 11434
+ 9752 11538
= 11539 9883
spec 10907 10713 10914
refl 11537
law 11542
subst 11540 11536 11211 11541 11543
spec 10907 11417 10914
subst 11535 11537 11212 11544 11545
refl 11531
law 11547
subst 11534 11530 11212 11546 11548
spec 10907 11418 10914
subst 11529 11531 11213 11549 11550
refl 11525
law 11552
subst 11528 11524 11213 11551 11553
spec 10907 11419 10914
subst 11523 11525 11214 11554 11555
refl 11519
law 11557
subst 11522 11518 11214 11556 11558
spec 10907 11420 10914
subst 11517 11519 11215 11559 11560
refl 11513
law 11562
subst 11516 11512 11215 11561 11563
spec 10907 11421 10914
subst 11511 11513 11216 11564 11565
refl 11507
law 11567
subst 11510 11506 11216 11566 11568
spec 10907 11422 10914
subst 11505 11507 11217 11569 11570
refl 11501
law 11572
subst 11504 11500 11217 11571 11573
spec 10907 11423 10914
subst 11499 11501 11218 11574 11575
refl 11495
law 11577
subst 11498 11494 11218 11576 11578
spec 10956 11424 10957
subst 11493 11495 11219 11579 11580
refl 11489
law 11582
subst 11492 11488 11219 11581 11583
spec 10956 11425 10957
subst 11487 11489 11220 11584 11585
refl 11483
law 11587
subst 11486 11482 11220 11586 11588
spec 10956 11426 10957
subst 11481 11483 11221 11589 11590
refl 11477
law 11592
subst 11480 11476 11221 11591 11593
spec 10956 11427 10957
subst 11475 11477 11222 11594 11595
refl 11471
law 11597
subst 11474 11470 11222 11596 11598
spec 10980 11428 10981
subst 11469 11471 11223 11599 11600
refl 11465
law 11602
subst 11468 11464 11223 11601 11603
spec 10980 11429 10981
subst 11463 11465 11224 11604 11605
refl 11459
law 11607
subst 11462 11458 11224 11606 11608
spec 10980 11430 10981
subst 11457 11459 11225 11609 11610
refl 11453
law 11612
subst 11456 11452 11225 11611 11613
spec 10980 11431 10981
subst 11451 11453 11226 11614 11615
+ 10713 10751
+ 529 11617
+ 10755 10772
+ 688 11619
= 11620 4254
= 11619 1
+ 2034 10712
+ 2034 11623
+ 2034 11624
+ 2034 11625
+ 2034 11626
+ 2034 11627
+ 2034 11628
+ 2034 11629
+ 260 11630
+ 260 11631
+ 260 11632
+ 260 11633
+ 127 11634
+ 127 11635
+ 127 11636
+ 127 11637
+ 3442 11638
+ 9752 10754
+ 9752 11640
+ 9752 11641
+ 9752 11642
+ 9752 11643
+ 9752 11644
+ 9752 11645
+ 9752 11646
+ 726 11647
+ 726 11648
+ 726 11649
+ 726 11650
+ 142 11651
+ 142 11652
+ 142 11653
+ 142 11654
+ 3508 11655
= 11656 1
+ 3442 11637
+ 127 11658
+ 3508 11654
+ 142 11660
= 11661 143
= 11660 1
+ 3442 11636
+ 127 11664
+ 3508 11653
+ 142 11666
= 11667 143
= 11666 1
+ 3442 11635
+ 127 11670
+ 3508 11652
+ 142 11672
= 11673 143
= 11672 1
+ 3442 11634
+ 127 11676
+ 3508 11651
+ 142 11678
= 11679 143
= 11678 1
+ 3442 11633
+ 260 11682
+ 3508 11650
+ 726 11684
= 11685 4526
= 11684 1
+ 3442 11632
+ 260 11688
+ 3508 11649
+ 726 11690
= 11691 4526
= 11690 1
+ 3442 11631
+ 260 11694
+ 3508 11648
+ 726 11696
= 11697 4526
= 11696 1
+ 3442 11630
+ 260 11700
+ 3508 11647
+ 726 11702
= 11703 4526
= 11702 1
+ 3442 11629
+ 2034 11706
+ 3508 11646
+ 9752 11708
= 11709 9883
= 11708 1
+ 3442 11628
+ 2034 11712
+ 3508 11645
+ 9752 11714
= 11715 9883
= 11714 1
+ 3442 11627
+ 2034 11718
+ 3508 11644
+ 9752 11720
= 11721 9883
= 11720 1
+ 3442 11626
+ 2034 11724
+ 3508 11643
+ 9752 11726
= 11727 9883
= 11726 1
+ 3442 11625
+ 2034 11730
+ 3508 11642
+ 9752 11732
= 11733 9883
= 11732 1
+ 3442 11624
+ 2034 11736
+ 3508 11641
+ 9752 11738
= 11739 9883
= 11738 1
+ 3442 11623
+ 2034 11742
+ 3508 11640
+ 9752 11744
= 11745 9883
+ 3508 9883
+ 9752 4544
= 11747 11748
+ 3555 8
+ 5 4613
= 11750 11751
all 11752
spec 34 3442 1797
spec 11753 2034 11754
spec 11749 10712 11755
refl 11743
law 11757
subst 11746 11742 11417 11756 11758
spec 11749 11623 11755
subst 11741 11743 11418 11759 11760
refl 11737
law 11762
subst 11740 11736 11418 11761 11763
spec 11749 11624 11755
subst 11735 11737 11419 11764 11765
refl 11731
law 11767
subst 11734 11730 11419 11766 11768
spec 11749 11625 11755
subst 11729 11731 11420 11769 11770
refl 11725
law 11772
subst 11728 11724 11420 11771 11773
spec 11749 11626 11755
subst 11723 11725 11421 11774 11775
refl 11719
law 11777
subst 11722 11718 11421 11776 11778
spec 11749 11627 11755
subst 11717 11719 11422 11779 11780
refl 11713
law 11782
subst 11716 11712 11422 11781 11783
spec 11749 11628 11755
subst 11711 11713 11423 11784 11785
refl 11707
law 11787
subst 11710 11706 11423 11786 11788
spec 11749 11629 11755
subst 11705 11707 11424 11789 11790
refl 11701
law 11792
subst 11704 11700 11424 11791 11793
+ 3508 4526
+ 726 4544
= 11795 11796
spec 11753 260 11754
spec 11797 11630 11798
subst 11699 11701 11425 11794 11799
refl 11695
law 11801
subst 11698 11694 11425 11800 11802
spec 11797 11631 11798
subst 11693 11695 11426 11803 11804
refl 11689
law 11806
subst 11692 11688 11426 11805 11807
spec 11797 11632 11798
subst 11687 11689 11427 11808 11809
refl 11683
law 11811
subst 11686 11682 11427 11810 11812
spec 11797 11633 11798
subst 11681 11683 11428 11813 11814
refl 11677
law 11816
subst 11680 11676 11428 11815 11817
+ 3508 143
+ 142 4544
= 11819 11820
spec 11753 127 11754
spec 11821 11634 11822
subst 11675 11677 11429 11818 11823
refl 11671
law 11825
subst 11674 11670 11429 11824 11826
spec 11821 11635 11822
subst 11669 11671 11430 11827 11828
refl 11665
law 11830
subst 11668 11664 11430 11829 11831
spec 11821 11636 11822
subst 11663 11665 11431 11832 11833
refl 11659
law 11835
subst 11662 11658 11431 11834 11836
spec 11821 11637 11822
subst 11657 11659 11432 11837 11838
+ 10712 10751
+ 3442 11840
+ 10754 10772
+ 3508 11842
= 11843 4544
= 11842 1
+ 2034 9326
+ 2034 11846
+ 2034 11847
+ 2034 11848
+ 2034 11849
+ 2034 11850
+ 2034 11851
+ 2034 11852
+ 260 11853
+ 260 11854
+ 260 11855
+ 260 11856
+ 127 11857
+ 127 11858
+ 127 11859
+ 127 11860
+ 3442 11861
+ 9752 10753
+ 9752 11863
+ 9752 11864
+ 9752 11865
+ 9752 11866
+ 9752 11867
+ 9752 11868
+ 9752 11869
+ 726 11870
+ 726 11871
+ 726 11872
+ 726 11873
+ 142 11874
+ 142 11875
+ 142 11876
+ 142 11877
+ 3508 11878
= 11879 1
+ 3442 11860
+ 127 11881
+ 3508 11877
+ 142 11883
= 11884 143
= 11883 1
+ 3442 11859
+ 127 11887
+ 3508 11876
+ 142 11889
= 11890 143
= 11889 1
+ 3442 11858
+ 127 11893
+ 3508 11875
+ 142 11895
= 11896 143
= 11895 1
+ 3442 11857
+ 127 11899
+ 3508 11874
+ 142 11901
= 11902 143
= 11901 1
+ 3442 11856
+ 260 11905
+ 3508 11873
+ 726 11907
= 11908 4526
= 11907 1
+ 3442 11855
+ 260 11911
+ 3508 11872
+ 726 11913
= 11914 4526
= 11913 1
+ 3442 11854
+ 260 11917
+ 3508 11871
+ 726 11919
= 11920 4526
= 11919 1
+ 3442 11853
+ 260 11923
+ 3508 11870
+ 726 11925
= 11926 4526
= 11925 1
+ 3442 11852
+ 2034 11929
+ 3508 11869
+ 9752 11931
= 11932 9883
= 11931 1
+ 3442 11851
+ 2034 11935
+ 3508 11868
+ 9752 11937
= 11938 9883
= 11937 1
+ 3442 11850
+ 2034 11941
+ 3508 11867
+ 9752 11943
= 11944 9883
= 11943 1
+ 3442 11849
+ 2034 11947
+ 3508 11866
+ 9752 11949
= 11950 9883
= 11949 1
+ 3442 11848
+ 2034 11953
+ 3508 11865
+ 9752 11955
= 11956 9883
= 11955 1
+ 3442 11847
+ 2034 11959
+ 3508 11864
+ 9752 11961
= 11962 9883
= 11961 1
+ 3442 11846
+ 2034 11965
+ 3508 11863
+ 9752 11967
= 11968 9883
spec 11749 9326 11755
refl 11966
law 11971
subst 11969 11965 11623 11970 11972
spec 11749 11846 11755
subst 11964 11966 11624 11973 11974
refl 11960
law 11976
subst 11963 11959 11624 11975 11977
spec 11749 11847 11755
subst 11958 11960 11625 11978 11979
refl 11954
law 11981
subst 11957 11953 11625 11980 11982
spec 11749 11848 11755
subst 11952 11954 11626 11983 11984
refl 11948
law 11986
subst 11951 11947 11626 11985 11987
spec 11749 11849 11755
subst 11946 11948 11627 11988 11989
refl 11942
law 11991
subst 11945 11941 11627 11990 11992
spec 11749 11850 11755
subst 11940 11942 11628 11993 11994
refl 11936
law 11996
subst 11939 11935 11628 11995 11997
spec 11749 11851 11755
subst 11934 11936 11629 11998 11999
refl 11930
law 12001
subst 11933 11929 11629 12000 12002
spec 11749 11852 11755
subst 11928 11930 11630 12003 12004
refl 11924
law 12006
subst 11927 11923 11630 12005 12007
spec 11797 11853 11798
subst 11922 11924 11631 12008 12009
refl 11918
law 12011
subst 11921 11917 11631 12010 12012
spec 11797 11854 11798
subst 11916 11918 11632 12013 12014
refl 11912
law 12016
subst 11915 11911 11632 12015 12017
spec 11797 11855 11798
subst 11910 11912 11633 12018 12019
refl 11906
law 12021
subst 11909 11905 11633 12020 12022
spec 11797 11856 11798
subst 11904 11906 11634 12023 12024
refl 11900
law 12026
subst 11903 11899 11634 12025 12027
spec 11821 11857 11822
subst 11898 11900 11635 12028 12029
refl 11894
law 12031
subst 11897 11893 11635 12030 12032
spec 11821 11858 11822
subst 11892 11894 11636 12033 12034
refl 11888
law 12036
subst 11891 11887 11636 12035 12037
spec 11821 11859 11822
subst 11886 11888 11637 12038 12039
refl 11882
law 12041
subst 11885 11881 11637 12040 12042
spec 11821 11860 11822
subst 11880 11882 11638 12043 12044
+ 9326 10751
+ 3442 12046
+ 10753 10772
+ 3508 12048
= 12049 4544
= 12048 1
+ 2034 3442
+ 2034 12052
+ 2034 12053
+ 2034 12054
+ 2034 12055
+ 2034 12056
+ 2034 12057
+ 2034 12058
+ 260 12059
+ 260 12060
+ 260 12061
+ 260 12062
+ 127 12063
+ 127 12064
+ 127 12065
+ 127 12066
+ 3442 12067
+ 9752 3508
+ 9752 12069
+ 9752 12070
+ 9752 12071
+ 9752 12072
+ 9752 12073
+ 9752 12074
+ 9752 12075
+ 726 12076
+ 726 12077
+ 726 12078
+ 726 12079
+ 142 12080
+ 142 12081
+ 142 12082
+ 142 12083
+ 3508 12084
= 12085 1
+ 3442 12066
+ 127 12087
+ 3508 12083
+ 142 12089
= 12090 143
= 12089 1
+ 3442 12065
+ 127 12093
+ 3508 12082
+ 142 12095
= 12096 143
= 12095 1
+ 3442 12064
+ 127 12099
+ 3508 12081
+ 142 12101
= 12102 143
= 12101 1
+ 3442 12063
+ 127 12105
+ 3508 12080
+ 142 12107
= 12108 143
= 12107 1
+ 3442 12062
+ 260 12111
+ 3508 12079
+ 726 12113
= 12114 4526
= 12113 1
+ 3442 12061
+ 260 12117
+ 3508 12078
+ 726 12119
= 12120 4526
= 12119 1
+ 3442 12060
+ 260 12123
+ 3508 12077
+ 726 12125
= 12126 4526
= 12125 1
+ 3442 12059
+ 260 12129
+ 3508 12076
+ 726 12131
= 12132 4526
= 12131 1
+ 3442 12058
+ 2034 12135
+ 3508 12075
+ 9752 12137
= 12138 9883
= 12137 1
+ 3442 12057
+ 2034 12141
+ 3508 12074
+ 9752 12143
= 12144 9883
= 12143 1
+ 3442 12056
+ 2034 12147
+ 3508 12073
+ 9752 12149
= 12150 9883
= 12149 1
+ 3442 12055
+ 2034 12153
+ 3508 12072
+ 9752 12155
= 12156 9883
= 12155 1
+ 3442 12054
+ 2034 12159
+ 3508 12071
+ 9752 12161
= 12162 9883
= 12161 1
+ 3442 12053
+ 2034 12165
+ 3508 12070
+ 9752 12167
= 12168 9883
= 12167 1
+ 3442 12052
+ 2034 12171
+ 3508 12069
+ 9752 12173
= 12174 9883
spec 11749 3442 11755
refl 12172
law 12177
subst 12175 12171 11846 12176 12178
spec 11749 12052 11755
subst 12170 12172 11847 12179 12180
refl 12166
law 12182
subst 12169 12165 11847 12181 12183
spec 11749 12053 11755
subst 12164 12166 11848 12184 12185
refl 12160
law 12187
subst 12163 12159 11848 12186 12188
spec 11749 12054 11755
subst 12158 12160 11849 12189 12190
refl 12154
law 12192
subst 12157 12153 11849 12191 12193
spec 11749 12055 11755
subst 12152 12154 11850 12194 12195
refl 12148
law 12197
subst 12151 12147 11850 12196 12198
spec 11749 12056 11755
subst 12146 12148 11851 12199 12200
refl 12142
law 12202
subst 12145 12141 11851 12201 12203
spec 11749 12057 11755
subst 12140 12142 11852 12204 12205
refl 12136
law 12207
subst 12139 12135 11852 12206 12208
spec 11749 12058 11755
subst 12134 12136 11853 12209 12210
refl 12130
law 12212
subst 12133 12129 11853 12211 12213
spec 11797 12059 11798
subst 12128 12130 11854 12214 12215
refl 12124
law 12217
subst 12127 12123 11854 12216 12218
spec 11797 12060 11798
subst 12122 12124 11855 12219 12220
refl 12118
law 12222
subst 12121 12117 11855 12221 12223
spec 11797 12061 11798
subst 12116 12118 11856 12224 12225
refl 12112
law 12227
subst 12115 12111 11856 12226 12228
spec 11797 12062 11798
subst 12110 12112 11857 12229 12230
refl 12106
law 12232
subst 12109 12105 11857 12231 12233
spec 11821 12063 11822
subst 12104 12106 11858 12234 12235
refl 12100
law 12237
subst 12103 12099 11858 12236 12238
spec 11821 12064 11822
subst 12098 12100 11859 12239 12240
refl 12094
law 12242
subst 12097 12093 11859 12241 12243
spec 11821 12065 11822
subst 12092 12094 11860 12244 12245
refl 12088
law 12247
subst 12091 12087 11860 12246 12248
spec 11821 12066 11822
subst 12086 12088 11861 12249 12250
+ 3442 10751
+ 3442 12252
+ 3508 10772
+ 3508 12254
= 12255 4544
= 12254 1
+ 3442 10750
+ 127 12258
+ 3508 10771
+ 142 12260
= 12261 143
= 12260 1
+ 3442 10749
+ 127 12264
+ 3508 10770
+ 142 12266
= 12267 143
= 12266 1
+ 3442 10748
+ 127 12270
+ 3508 10769
+ 142 12272
= 12273 143
= 12272 1
+ 3442 10747
+ 127 12276
+ 3508 10768
+ 142 12278
= 12279 143
= 12278 1
+ 3442 10746
+ 260 12282
+ 3508 10767
+ 726 12284
= 12285 4526
= 12284 1
+ 3442 10745
+ 260 12288
+ 3508 10766
+ 726 12290
= 12291 4526
= 12290 1
+ 3442 10744
+ 260 12294
+ 3508 10765
+ 726 12296
= 12297 4526
= 12296 1
+ 3442 10743
+ 260 12300
+ 3508 10764
+ 726 12302
= 12303 4526
= 12302 1
+ 3442 10742
+ 2034 12306
+ 3508 10763
+ 9752 12308
= 12309 9883
= 12308 1
+ 3442 10741
+ 2034 12312
+ 3508 10762
+ 9752 12314
= 12315 9883
= 12314 1
+ 3442 10740
+ 2034 12318
+ 3508 10761
+ 9752 12320
= 12321 9883
= 12320 1
+ 3442 9736
+ 2034 12324
+ 3508 9764
+ 9752 12326
= 12327 9883
= 12326 1
+ 3442 9735
+ 2034 12330
+ 3508 9763
+ 9752 12332
= 12333 9883
= 12332 1
+ 3442 9734
+ 2034 12336
+ 3508 9762
+ 9752 12338
= 12339 9883
= 12338 1
+ 3442 2034
+ 2034 12342
+ 3508 9752
+ 9752 12344
= 12345 9883
spec 4634 2034 4635
refl 12343
law 12348
subst 12346 12342 12052 12347 12349
spec 11749 2034 11755
subst 12341 12343 12053 12350 12351
refl 12337
law 12353
subst 12340 12336 12053 12352 12354
spec 11749 9734 11755
subst 12335 12337 12054 12355 12356
refl 12331
law 12358
subst 12334 12330 12054 12357 12359
spec 11749 9735 11755
subst 12329 12331 12055 12360 12361
refl 12325
law 12363
subst 12328 12324 12055 12362 12364
spec 11749 9736 11755
subst 12323 12325 12056 12365 12366
refl 12319
law 12368
subst 12322 12318 12056 12367 12369
spec 11749 10740 11755
subst 12317 12319 12057 12370 12371
refl 12313
law 12373
subst 12316 12312 12057 12372 12374
spec 11749 10741 11755
subst 12311 12313 12058 12375 12376
refl 12307
law 12378
subst 12310 12306 12058 12377 12379
spec 11749 10742 11755
subst 12305 12307 12059 12380 12381
refl 12301
law 12383
subst 12304 12300 12059 12382 12384
spec 11797 10743 11798
subst 12299 12301 12060 12385 12386
refl 12295
law 12388
subst 12298 12294 12060 12387 12389
spec 11797 10744 11798
subst 12293 12295 12061 12390 12391
refl 12289
law 12393
subst 12292 12288 12061 12392 12394
spec 11797 10745 11798
subst 12287 12289 12062 12395 12396
refl 12283
law 12398
subst 12286 12282 12062 12397 12399
spec 11797 10746 11798
subst 12281 12283 12063 12400 12401
refl 12277
law 12403
subst 12280 12276 12063 12402 12404
spec 11821 10747 11822
subst 12275 12277 12064 12405 12406
refl 12271
law 12408
subst 12274 12270 12064 12407 12409
spec 11821 10748 11822
subst 12269 12271 12065 12410 12411
refl 12265
law 12413
subst 12268 12264 12065 12412 12414
spec 11821 10749 11822
subst 12263 12265 12066 12415 12416
refl 12259
law 12418
subst 12262 12258 12066 12417 12419
spec 11821 10750 11822
subst 12257 12259 12067 12420 12421
refl 12253
law 12423
subst 12256 12252 12067 12422 12424
+ 10753 1
+ 3508 4544
= 12426 12427
+ 3555 5
+ 12429 1
= 12430 11750
all 12431
spec 23 3442 1797
spec 12432 3442 12433
spec 12428 10751 12434
subst 12051 12253 12068 12425 12435
subst 12051 12068 11861 12251 12436
refl 12047
law 12438
subst 12050 12046 11861 12437 12439
+ 10754 1
+ 3508 12426
= 12441 12442
spec 12432 9326 12433
spec 12443 10751 12444
subst 11845 12047 11862 12440 12445
subst 11845 11862 11638 12045 12446
refl 11841
law 12448
subst 11844 11840 11638 12447 12449
+ 10755 1
+ 3508 12441
= 12451 12452
spec 12432 10712 12433
spec 12453 10751 12454
subst 11622 11841 11639 12450 12455
subst 11622 11639 11432 11839 12456
refl 11618
law 12458
subst 11621 11617 11432 12457 12459
+ 10756 1
+ 688 12451
= 12461 12462
+ 3161 5
+ 12464 1
= 12465 10908
all 12466
spec 23 529 1797
spec 12467 10713 12468
spec 12463 10751 12469
subst 11416 11618 11433 12460 12470
subst 11416 11433 11226 11616 12471
refl 11412
law 12473
subst 11415 11411 11226 12472 12474
+ 10757 1
+ 688 12461
= 12476 12477
spec 12467 10714 12468
spec 12478 10751 12479
subst 11210 11412 11227 12475 12480
subst 11210 11227 11020 11410 12481
refl 11206
law 12483
subst 11209 11205 11020 12482 12484
+ 10758 1
+ 688 12476
= 12486 12487
spec 12467 10715 12468
spec 12488 10751 12489
subst 11004 11206 11021 12485 12490
subst 11004 11021 10796 11204 12491
refl 11000
law 12493
subst 11003 10999 10796 12492 12494
+ 10759 1
+ 688 12486
= 12496 12497
spec 12467 10716 12468
spec 12498 10751 12499
subst 10780 11000 10797 12495 12500
subst 10780 10797 10733 10998 12501
refl 10776
law 12503
subst 10779 10775 10733 12502 12504
+ 10760 1
+ 51 12496
= 12506 12507
spec 2396 10717 2397
spec 12508 10751 12509
subst 10774 10776 10734 12505 12510
+ 10739 10685
+ 10760 10690
= 12513 12506
= 10690 1
+ 260 9734
+ 127 12516
* 2200 12517
+ 726 9762
+ 142 12519
* 2200 12520
= 12521 1
+ 260 10741
+ 260 12523
+ 260 12524
+ 127 12525
+ 127 12526
+ 127 12527
+ 12517 12528
+ 726 10762
+ 726 12530
+ 726 12531
+ 142 12532
+ 142 12533
+ 142 12534
+ 12520 12535
= 12536 1
+ 12516 12528
+ 127 12538
+ 12519 12535
+ 142 12540
= 12541 143
= 12540 1
+ 127 10746
+ 127 12544
+ 127 12545
+ 260 12546
+ 142 10767
+ 142 12548
+ 142 12549
+ 726 12550
= 12551 1
+ 260 12545
+ 127 12553
+ 726 12549
+ 142 12555
= 12556 143
= 12555 1
+ 260 12544
+ 127 12559
+ 726 12548
+ 142 12561
= 12562 143
spec 8324 10746 8325
refl 12560
law 12565
subst 12563 12559 10748 12564 12566
spec 8324 12544 8325
subst 12558 12560 10749 12567 12568
refl 12554
law 12570
subst 12557 12553 10749 12569 12571
spec 8324 12545 8325
subst 12552 12554 10750 12572 12573
+ 9734 12528
+ 260 12575
+ 9762 12535
+ 726 12577
= 12578 4526
= 12577 1
+ 260 10742
+ 260 12581
+ 260 12582
+ 127 12583
+ 127 12584
+ 127 12585
+ 2034 12586
+ 726 10763
+ 726 12588
+ 726 12589
+ 142 12590
+ 142 12591
+ 142 12592
+ 9752 12593
= 12594 1
+ 2034 12585
+ 127 12596
+ 9752 12592
+ 142 12598
= 12599 143
= 12598 1
+ 2034 12584
+ 127 12602
+ 9752 12591
+ 142 12604
= 12605 143
= 12604 1
+ 2034 12583
+ 127 12608
+ 9752 12590
+ 142 12610
= 12611 143
= 12610 1
+ 2034 12582
+ 260 12614
+ 9752 12589
+ 726 12616
= 12617 4526
= 12616 1
+ 2034 12581
+ 260 12620
+ 9752 12588
+ 726 12622
= 12623 4526
+ 9752 4526
+ 726 9883
= 12625 12626
spec 10344 260 10345
spec 12627 10742 12628
refl 12621
law 12630
subst 12624 12620 10744 12629 12631
spec 12627 12581 12628
subst 12619 12621 10745 12632 12633
refl 12615
law 12635
subst 12618 12614 10745 12634 12636
spec 12627 12582 12628
subst 12613 12615 10746 12637 12638
refl 12609
law 12640
subst 12612 12608 10746 12639 12641
spec 10363 12583 10364
subst 12607 12609 12544 12642 12643
refl 12603
law 12645
subst 12606 12602 12544 12644 12646
spec 10363 12584 10364
subst 12601 12603 12545 12647 12648
refl 12597
law 12650
subst 12600 12596 12545 12649 12651
spec 10363 12585 10364
subst 12595 12597 12546 12652 12653
+ 2034 12528
+ 2034 12655
+ 9752 12535
+ 9752 12657
= 12658 9883
= 12657 1
+ 2034 12527
+ 127 12661
+ 9752 12534
+ 142 12663
= 12664 143
= 12663 1
+ 2034 12526
+ 127 12667
+ 9752 12533
+ 142 12669
= 12670 143
= 12669 1
+ 2034 12525
+ 127 12673
+ 9752 12532
+ 142 12675
= 12676 143
= 12675 1
+ 2034 12524
+ 260 12679
+ 9752 12531
+ 726 12681
= 12682 4526
= 12681 1
+ 2034 12523
+ 260 12685
+ 9752 12530
+ 726 12687
= 12688 4526
spec 12627 10741 12628
refl 12686
law 12691
subst 12689 12685 12581 12690 12692
spec 12627 12523 12628
subst 12684 12686 12582 12693 12694
refl 12680
law 12696
subst 12683 12679 12582 12695 12697
spec 12627 12524 12628
subst 12678 12680 12583 12698 12699
refl 12674
law 12701
subst 12677 12673 12583 12700 12702
spec 10363 12525 10364
subst 12672 12674 12584 12703 12704
refl 12668
law 12706
subst 12671 12667 12584 12705 12707
spec 10363 12526 10364
subst 12666 12668 12585 12708 12709
refl 12662
law 12711
subst 12665 12661 12585 12710 12712
spec 10363 12527 10364
subst 12660 12662 12586 12713 12714
refl 12656
law 12716
subst 12659 12655 12586 12715 12717
+ 9762 1
+ 9752 9883
= 12719 12720
+ 9915 5
+ 12722 1
= 12723 10340
all 12724
spec 23 2034 1797
spec 12725 2034 12726
spec 12721 12528 12727
subst 12580 12656 12587 12718 12728
subst 12580 12587 12546 12654 12729
refl 12576
law 12731
subst 12579 12575 12546 12730 12732
+ 12519 1
+ 726 12719
= 12734 12735
spec 7454 9734 7455
spec 12736 12528 12737
subst 12543 12576 12547 12733 12738
subst 12543 12547 10750 12574 12739
refl 12539
law 12741
subst 12542 12538 10750 12740 12742
+ 12520 1
+ 142 12734
= 12744 12745
spec 7489 12516 7490
spec 12746 12528 12747
subst 12537 12539 10751 12743 12748
* 51 12517
* 2199 12517
+ 12750 12751
* 51 12520
* 2199 12520
+ 12753 12754
= 12755 1
+ 12517 12751
+ 12520 12754
= 12758 12744
= 12754 1
+ 260 9736
+ 260 12761
+ 127 12762
+ 127 12763
+ 12517 12764
+ 726 9764
+ 726 12766
+ 142 12767
+ 142 12768
+ 12520 12769
= 12770 1
+ 12516 12764
+ 127 12772
+ 12519 12769
+ 142 12774
= 12775 143
= 12774 1
+ 127 12524
+ 127 12778
+ 260 12779
+ 142 12531
+ 142 12781
+ 726 12782
= 12783 1
+ 260 12778
+ 127 12785
+ 726 12781
+ 142 12787
= 12788 143
spec 8324 12524 8325
refl 12786
law 12791
subst 12789 12785 12526 12790 12792
spec 8324 12778 8325
subst 12784 12786 12527 12793 12794
+ 9734 12764
+ 260 12796
+ 9762 12769
+ 726 12798
= 12799 4526
= 12798 1
+ 260 10740
+ 260 12802
+ 127 12803
+ 127 12804
+ 2034 12805
+ 726 10761
+ 726 12807
+ 142 12808
+ 142 12809
+ 9752 12810
= 12811 1
+ 2034 12804
+ 127 12813
+ 9752 12809
+ 142 12815
= 12816 143
= 12815 1
+ 2034 12803
+ 127 12819
+ 9752 12808
+ 142 12821
= 12822 143
= 12821 1
+ 2034 12802
+ 260 12825
+ 9752 12807
+ 726 12827
= 12828 4526
spec 12627 10740 12628
refl 12826
law 12831
subst 12829 12825 12523 12830 12832
spec 12627 12802 12628
subst 12824 12826 12524 12833 12834
refl 12820
law 12836
subst 12823 12819 12524 12835 12837
spec 10363 12803 10364
subst 12818 12820 12778 12838 12839
refl 12814
law 12841
subst 12817 12813 12778 12840 12842
spec 10363 12804 10364
subst 12812 12814 12779 12843 12844
+ 2034 12764
+ 2034 12846
+ 9752 12769
+ 9752 12848
= 12849 9883
= 12848 1
+ 2034 12763
+ 127 12852
+ 9752 12768
+ 142 12854
= 12855 143
= 12854 1
+ 2034 12762
+ 127 12858
+ 9752 12767
+ 142 12860
= 12861 143
= 12860 1
+ 2034 12761
+ 260 12864
+ 9752 12766
+ 726 12866
= 12867 4526
spec 12627 9736 12628
refl 12865
law 12870
subst 12868 12864 12802 12869 12871
spec 12627 12761 12628
subst 12863 12865 12803 12872 12873
refl 12859
law 12875
subst 12862 12858 12803 12874 12876
spec 10363 12762 10364
subst 12857 12859 12804 12877 12878
refl 12853
law 12880
subst 12856 12852 12804 12879 12881
spec 10363 12763 10364
subst 12851 12853 12805 12882 12883
refl 12847
law 12885
subst 12850 12846 12805 12884 12886
spec 12721 12764 12727
subst 12801 12847 12806 12887 12888
subst 12801 12806 12779 12845 12889
refl 12797
law 12891
subst 12800 12796 12779 12890 12892
spec 12736 12764 12737
subst 12777 12797 12780 12893 12894
subst 12777 12780 12527 12795 12895
refl 12773
law 12897
subst 12776 12772 12527 12896 12898
spec 12746 12764 12747
subst 12771 12773 12528 12899 12900
* 2198 12517
+ 12750 12902
* 2198 12520
+ 12753 12904
= 12905 1
+ 12517 12902
+ 12520 12904
= 12908 12744
= 12904 1
+ 12517 12517
+ 12520 12520
= 12912 1
+ 12516 12517
+ 127 12914
+ 12519 12520
+ 142 12916
= 12917 143
= 12916 1
+ 127 12761
+ 260 12920
spec 8324 12761 8325
+ 9734 12517
+ 260 12923
+ 9762 12520
+ 726 12925
= 12926 4526
= 12925 1
+ 260 9735
+ 127 12929
+ 2034 12930
+ 726 9763
+ 142 12932
+ 9752 12933
= 12934 1
+ 2034 12929
+ 127 12936
+ 9752 12932
+ 142 12938
= 12939 143
spec 12627 9735 12628
refl 12937
law 12942
subst 12940 12936 12761 12941 12943
spec 10363 12929 10364
subst 12935 12937 12920 12944 12945
+ 2034 12517
+ 2034 12947
+ 9752 12520
+ 9752 12949
= 12950 9883
= 12949 1
+ 2034 12516
+ 127 12953
+ 9752 12519
+ 142 12955
= 12956 143
spec 12627 9734 12628
refl 12954
law 12959
subst 12957 12953 12929 12958 12960
spec 10363 12516 10364
subst 12952 12954 12930 12961 12962
refl 12948
law 12964
subst 12951 12947 12930 12963 12965
spec 12721 12517 12727
subst 12928 12948 12931 12966 12967
subst 12928 12931 12920 12946 12968
refl 12924
law 12970
subst 12927 12923 12920 12969 12971
spec 12736 12517 12737
subst 12919 12924 12921 12972 12973
subst 12919 12921 12763 12922 12974
refl 12915
law 12976
subst 12918 12914 12763 12975 12977
spec 12746 12517 12747
subst 12913 12915 12764 12978 12979
+ 12750 12750
+ 12753 12753
= 12982 1
+ 12517 12750
+ 12520 12753
= 12985 12744
= 12753 1
* 51 12516
+ 8417 12988
* 51 12519
+ 8419 12990
= 12991 1
+ 127 12988
+ 142 12990
= 12994 143
= 12990 1
* 51 260
* 51 9734
+ 12997 12998
* 51 9762
+ 9254 13000
= 13001 1
+ 260 12998
+ 726 13000
= 13004 4526
= 13000 1
+ 10557 10557
+ 10560 10560
= 13008 1
+ 2034 10557
+ 9752 10560
= 13011 9883
refl 13010
law 13013
subst 13012 10557 2034 10566 13014
= 13008 10570
refl 13007
law 13017
subst 13016 10557 2034 10566 13018
subst 13009 13010 9734 13015 13019
* 51 9883
+ 10560 55
= 13021 13022
spec 3026 2034 3027
spec 13023 2034 13024
subst 13006 13007 9734 13020 13025
refl 13003
law 13027
subst 13005 12998 9734 13026 13028
+ 1 13000
= 13001 13030
spec 56 260 1797
refl 12999
law 13033
subst 13031 12997 260 13032 13034
subst 13002 13003 12516 13029 13035
* 51 4526
+ 9254 55
= 13037 13038
spec 3026 260 3027
spec 13039 9734 13040
subst 12996 12999 12516 13036 13041
refl 12993
law 13043
subst 12995 12988 12516 13042 13044
+ 1 12990
= 12991 13046
refl 12989
law 13048
subst 13047 8417 127 8425 13049
subst 12992 12993 12517 13045 13050
spec 8437 12516 8438
subst 12987 12989 12517 13051 13052
refl 12984
law 13054
subst 12986 12750 12517 13053 13055
+ 1 12753
= 12982 13057
refl 12981
law 13059
subst 13058 12750 12517 13053 13060
subst 12983 12984 12911 13056 13061
spec 2245 12517 2252
subst 12910 12981 12911 13062 13063
subst 12910 12911 12764 12980 13064
refl 12907
law 13066
subst 12909 12902 12764 13065 13067
+ 1 12904
= 12905 13069
refl 12903
law 13071
subst 13070 12750 12517 13053 13072
subst 12906 12907 12765 13068 13073
spec 2266 12517 2267
subst 12760 12903 12765 13074 13075
subst 12760 12765 12528 12901 13076
refl 12757
law 13078
subst 12759 12751 12528 13077 13079
+ 1 12754
= 12755 13081
refl 12752
law 13083
subst 13082 12750 12517 13053 13084
subst 12756 12757 12529 13080 13085
spec 2281 12517 2282
subst 12522 12752 12529 13086 13087
subst 12522 12529 10751 12749 13088
* 2200 10684
* 2200 10689
= 13091 2279
= 10689 1
+ 127 9322
+ 51 13094
* 13095 127
+ 688 688
+ 142 13097
+ 51 13098
* 13099 142
= 13100 1
* 13094 127
+ 8417 13102
* 13098 142
+ 8419 13104
= 13105 1
+ 127 13102
+ 142 13104
= 13108 143
= 13104 1
* 9322 127
+ 260 13111
* 13097 142
+ 726 13113
= 13114 4526
= 13113 1
+ 1419 1419
+ 10142 10142
= 13118 1
+ 2034 1419
+ 9752 10142
= 13121 9883
refl 13120
law 13123
subst 13122 1419 2034 10148 13124
= 13118 10152
refl 13117
law 13127
subst 13126 1419 2034 10148 13128
subst 13119 13120 9734 13125 13129
* 13097 1
+ 691 691
= 13131 13132
* 12464 1
+ 3970 59
= 13134 13135
all 13136
spec 80 529 1797
spec 13137 529 13138
spec 13133 127 13139
subst 13116 13117 9734 13130 13140
refl 13112
law 13142
subst 13115 13111 9734 13141 13143
* 13098 1
+ 558 13131
= 13145 13146
spec 8162 9322 8163
spec 13147 127 13148
subst 13110 13112 12516 13144 13149
refl 13107
law 13151
subst 13109 13102 12516 13150 13152
+ 1 13104
= 13105 13154
refl 13103
law 13156
subst 13155 8417 127 8425 13157
subst 13106 13107 12517 13153 13158
* 13099 1
+ 55 13145
= 13160 13161
spec 2250 13094 2251
spec 13162 127 13163
subst 13101 13103 12517 13159 13164
= 10689 2072
= 10688 1
+ 13094 51
+ 13098 51
= 13169 1
+ 51 9322
+ 127 13171
spec 8216 9322 8217
+ 9322 51
+ 127 13174
+ 13097 51
+ 142 13176
= 13177 143
= 13176 1
+ 529 10187
+ 688 275
+ 51 4254
= 13181 13182
spec 10912 51 10913
spec 13183 529 13184
+ 529 10199
+ 688 10201
= 13187 4254
refl 13186
law 13189
subst 13188 10199 10187 10207 13190
+ 13097 1
+ 688 4254
= 13192 13193
spec 12467 529 12468
spec 13194 51 13195
subst 13179 13186 13180 13191 13196
subst 13179 13180 13171 13185 13197
refl 13175
law 13199
subst 13178 13174 13171 13198 13200
+ 13098 1
+ 142 13192
= 13202 13203
spec 7489 9322 7490
spec 13204 51 13205
subst 13170 13175 13172 13201 13206
subst 13170 13172 13095 13173 13207
= 10688 5251
= 10687 1
+ 529 4094
spec 10980 529 10981
= 10687 4254
spec 10205 127 10206
refl 10682
law 13215
subst 13213 709 4094 13214 13216
subst 13210 13211 13094 13212 13217
refl 10683
law 13219
subst 13209 10682 13094 13218 13220
subst 13167 13168 13095 13208 13221
refl 10684
law 13223
subst 13166 10683 13095 13222 13224
subst 13093 13096 12517 13165 13225
refl 13090
law 13227
subst 13092 10684 12517 13226 13228
* 1 10689
= 10690 13230
refl 10685
law 13232
subst 13231 367 2200 2470 13233
subst 12515 13090 12518 13229 13234
subst 12515 12518 10751 13089 13235
refl 12512
law 13237
subst 12514 10685 10751 13236 13238
+ 1 10690
= 10736 13240
= 10735 1
* 13171 13171
+ 51 13097
* 13244 13244
= 13245 1
+ 13171 10715
+ 13244 10757
= 13248 1
+ 9322 10715
+ 51 13250
+ 13097 10757
+ 51 13252
= 13253 275
spec 13194 10715 13195
refl 13251
law 13256
subst 13254 13250 10717 13255 13257
+ 13244 1
+ 51 13192
= 13259 13260
spec 2396 9322 2397
spec 13261 10715 13262
subst 13249 13251 10739 13258 13263
* 51 13171
* 9322 13171
+ 13265 13266
* 51 13244
* 13097 13244
+ 13268 13269
= 13270 1
+ 13171 13266
+ 13244 13269
= 13273 13259
= 13269 1
+ 529 9326
+ 13276 13276
+ 688 10753
+ 13278 13278
= 13279 1
+ 9326 13276
+ 529 13281
+ 10753 13278
+ 688 13283
= 13284 4254
= 13283 1
+ 529 10712
+ 3442 13287
+ 3508 4254
+ 688 4544
= 13289 13290
spec 11753 529 11754
spec 13291 10712 13292
+ 3442 13276
+ 3442 13294
+ 3508 13278
+ 3508 13296
= 13297 4544
spec 13291 9326 13292
refl 13295
law 13300
subst 13298 13294 13287 13299 13301
spec 12428 13276 12434
subst 13286 13295 13288 13302 13303
subst 13286 13288 10714 13293 13304
refl 13282
law 13306
subst 13285 13281 10714 13305 13307
+ 13278 1
+ 688 12426
= 13309 13310
spec 12467 9326 12468
spec 13311 13276 13312
subst 13280 13282 10715 13308 13313
* 529 13171
+ 13315 13315
* 688 13244
+ 13317 13317
= 13318 1
+ 13276 13315
+ 13278 13317
= 13321 13309
= 13317 1
* 529 51
+ 13324 9339
* 688 51
* 688 13097
+ 13326 13327
= 13328 1
+ 529 9339
+ 688 13327
= 13331 4254
* 688 4254
+ 3508 691
= 13333 13334
* 3161 8
+ 3968 3970
= 13336 13337
all 13338
spec 74 529 1797
spec 13339 529 13340
spec 13335 529 13341
refl 13330
law 13343
subst 13332 9339 9326 13342 13344
+ 1 13327
= 13328 13346
spec 53 529 1797
refl 13325
law 13349
subst 13347 13324 529 13348 13350
subst 13329 13330 13276 13345 13351
* 688 275
+ 13326 691
= 13353 13354
spec 13339 51 13340
spec 13355 9322 13356
subst 13323 13325 13276 13352 13357
refl 13320
law 13359
subst 13322 13315 13276 13358 13360
+ 1 13317
= 13318 13362
refl 13316
law 13364
subst 13363 13315 13276 13358 13365
subst 13319 13320 13277 13361 13366
spec 13133 13171 13139
subst 13275 13316 13277 13367 13368
subst 13275 13277 10715 13314 13369
refl 13272
law 13371
subst 13274 13266 10715 13370 13372
+ 1 13269
= 13270 13374
= 13268 1
* 51 9322
+ 861 13377
* 51 13097
+ 861 13379
= 13380 1
+ 51 13377
+ 51 13379
= 13383 275
= 13379 1
* 51 688
+ 13386 13386
= 13387 1
+ 688 13386
= 13389 4254
spec 56 529 1797
refl 9391
law 13392
subst 13390 9388 529 13391 13393
+ 1 13386
= 13387 13395
refl 9389
law 13397
subst 13396 9388 529 13391 13398
subst 13388 9391 9322 13394 13399
* 51 4254
+ 13386 55
= 13401 13402
spec 3026 529 3027
spec 13403 529 13404
subst 13385 9389 9322 13400 13405
refl 13382
law 13407
subst 13384 13377 9322 13406 13408
+ 1 13379
= 13380 13410
refl 13378
law 13412
subst 13411 861 51 8446 13413
subst 13381 13382 13171 13409 13414
spec 8453 9322 8454
subst 13376 13378 13171 13415 13416
refl 13267
law 13418
subst 13375 13265 13171 13417 13419
subst 13271 13272 13247 13373 13420
* 13244 1
+ 55 13131
= 13422 13423
spec 2250 9322 2251
spec 13424 13171 13425
subst 13246 13267 13247 13421 13426
subst 13246 13247 10739 13264 13427
* 13171 10671
* 13244 10694
= 13430 13422
= 10694 1
= 10694 5251
= 9596 1
* 2198 688
= 13435 1
spec 2245 529 2252
subst 13436 9389 9322 13400 13437
= 9596 4039
refl 9247
law 13440
subst 13439 338 2198 2460 13441
subst 13434 9386 9322 13438 13442
subst 13433 9247 9322 13443 10697
subst 13432 13174 13171 13198 13444
refl 13429
law 13446
subst 13431 10671 13171 13445 13447
* 1 10694
= 10735 13449
refl 10672
law 13451
subst 13450 10671 13171 13445 13452
subst 13242 13429 13243 13448 13453
subst 13242 13243 10739 13428 13454
refl 10686
law 13456
subst 13241 10672 10739 13455 13457
subst 10738 12512 10752 13239 13458
subst 10738 10752 10734 12511 13459
subst 10737 10686 10734 13460 13457
+ 127 13094
+ 51 13462
* 13463 13463
+ 142 13098
+ 51 13465
* 13466 13466
= 13467 1
+ 13463 11018
+ 13466 11035
= 13470 1
+ 13462 11018
+ 51 13472
+ 13465 11035
+ 51 13474
= 13475 275
= 13474 1
+ 13094 11018
+ 127 13478
+ 13098 11035
+ 142 13480
= 13481 143
= 13480 1
+ 9322 11018
+ 127 13484
+ 13097 11035
+ 142 13486
= 13487 143
= 13486 1
+ 529 11046
+ 688 11048
= 13491 4254
refl 13490
law 13493
subst 13492 11046 10794 11194 13494
spec 13194 11018 13195
subst 13489 13490 10822 13495 13496
subst 13489 10822 10731 10988 13497
refl 13485
law 13499
subst 13488 13484 10731 13498 13500
spec 13204 11018 13205
subst 13483 13485 10732 13501 13502
refl 13479
law 13504
subst 13482 13478 10732 13503 13505
+ 13465 1
+ 142 13202
= 13507 13508
spec 7489 13094 7490
spec 13509 11018 13510
subst 13477 13479 10733 13506 13511
refl 13473
law 13513
subst 13476 13472 10733 13512 13514
+ 13466 1
+ 51 13507
= 13516 13517
spec 2396 13462 2397
spec 13518 11018 13519
subst 13471 13473 10734 13515 13520
* 51 13463
* 13462 13463
+ 13522 13523
* 51 13466
* 13465 13466
+ 13525 13526
= 13527 1
+ 13463 13523
+ 13466 13526
= 13530 13516
= 13526 1
+ 260 12516
+ 127 13533
+ 260 11010
+ 260 13535
+ 127 13536
+ 13534 13537
+ 726 12519
+ 142 13539
+ 726 11027
+ 726 13541
+ 142 13542
+ 13540 13543
= 13544 1
+ 13533 13537
+ 127 13546
+ 13539 13543
+ 142 13548
= 13549 143
= 13548 1
+ 127 11015
+ 260 13552
spec 8324 11015 8325
+ 12516 13537
+ 260 13555
+ 12519 13543
+ 726 13557
= 13558 4526
= 13557 1
+ 127 11014
+ 260 13561
spec 8324 11014 8325
+ 9734 13537
+ 260 13564
+ 9762 13543
+ 726 13566
= 13567 4526
= 13566 1
+ 260 11011
+ 260 13570
+ 127 13571
+ 2034 13572
+ 726 11028
+ 726 13574
+ 142 13575
+ 9752 13576
= 13577 1
+ 2034 13571
+ 127 13579
+ 9752 13575
+ 142 13581
= 13582 143
= 13581 1
+ 2034 13570
+ 260 13585
+ 9752 13574
+ 726 13587
= 13588 4526
spec 12627 11011 12628
refl 13586
law 13591
subst 13589 13585 11013 13590 13592
spec 12627 13570 12628
subst 13584 13586 11014 13593 13594
refl 13580
law 13596
subst 13583 13579 11014 13595 13597
spec 10363 13571 10364
subst 13578 13580 13561 13598 13599
+ 2034 13537
+ 2034 13601
+ 9752 13543
+ 9752 13603
= 13604 9883
= 13603 1
+ 2034 13536
+ 127 13607
+ 9752 13542
+ 142 13609
= 13610 143
= 13609 1
+ 2034 13535
+ 260 13613
+ 9752 13541
+ 726 13615
= 13616 4526
spec 12627 11010 12628
refl 13614
law 13619
subst 13617 13613 13570 13618 13620
spec 12627 13535 12628
subst 13612 13614 13571 13621 13622
refl 13608
law 13624
subst 13611 13607 13571 13623 13625
spec 10363 13536 10364
subst 13606 13608 13572 13626 13627
refl 13602
law 13629
subst 13605 13601 13572 13628 13630
spec 12721 13537 12727
subst 13569 13602 13573 13631 13632
subst 13569 13573 13561 13600 13633
refl 13565
law 13635
subst 13568 13564 13561 13634 13636
spec 12736 13537 12737
subst 13560 13565 13562 13637 13638
subst 13560 13562 13552 13563 13639
refl 13556
law 13641
subst 13559 13555 13552 13640 13642
+ 13539 1
+ 726 12734
= 13644 13645
spec 7454 12516 7455
spec 13646 13537 13647
subst 13551 13556 13553 13643 13648
subst 13551 13553 11017 13554 13649
refl 13547
law 13651
subst 13550 13546 11017 13650 13652
+ 13540 1
+ 142 13644
= 13654 13655
spec 7489 13533 7490
spec 13656 13537 13657
subst 13545 13547 11018 13653 13658
* 127 13463
* 13094 13463
+ 13660 13661
* 142 13466
* 13098 13466
+ 13663 13664
= 13665 1
+ 13534 13661
+ 13540 13664
= 13668 13654
= 13664 1
+ 13534 11008
+ 13540 11025
= 13672 1
+ 13533 11008
+ 127 13674
+ 13539 11025
+ 142 13676
= 13677 143
= 13676 1
+ 12516 11008
+ 260 13680
+ 12519 11025
+ 726 13682
= 13683 4526
= 13682 1
+ 9734 11008
+ 260 13686
+ 9762 11025
+ 726 13688
= 13689 4526
spec 12721 11008 12727
refl 13687
law 13692
subst 13690 13686 11010 13691 13693
spec 12736 11008 12737
subst 13685 13687 13535 13694 13695
refl 13681
law 13697
subst 13684 13680 13535 13696 13698
spec 13646 11008 13647
subst 13679 13681 13536 13699 13700
refl 13675
law 13702
subst 13678 13674 13536 13701 13703
spec 13656 11008 13657
subst 13673 13675 13537 13704 13705
* 9322 13463
+ 13660 13707
* 13097 13466
+ 13663 13709
= 13710 1
+ 13534 13707
+ 13540 13709
= 13713 13654
= 13709 1
+ 2034 13276
+ 2034 13716
+ 13717 13717
+ 9752 13278
+ 9752 13719
+ 13720 13720
= 13721 1
+ 13716 13717
+ 2034 13723
+ 13719 13720
+ 9752 13725
= 13726 9883
= 13725 1
+ 13276 13717
+ 2034 13729
+ 13278 13720
+ 9752 13731
= 13732 9883
= 13731 1
+ 9326 13717
+ 529 13735
+ 10753 13720
+ 688 13737
= 13738 4254
= 13737 1
+ 2034 13287
+ 2034 13741
+ 3442 13742
+ 688 10754
+ 9752 13744
+ 9752 13745
+ 3508 13746
= 13747 1
+ 3442 13741
+ 2034 13749
+ 3508 13745
+ 9752 13751
= 13752 9883
= 13751 1
+ 2034 13288
+ 3508 13744
+ 9752 13756
= 13757 9883
refl 13755
law 13759
subst 13758 13288 10714 13293 13760
spec 11749 13287 11755
subst 13754 13755 11211 13761 13762
refl 13750
law 13764
subst 13753 13749 11211 13763 13765
spec 11749 13741 11755
subst 13748 13750 11212 13766 13767
+ 3442 13717
+ 3442 13769
+ 3508 13720
+ 3508 13771
= 13772 4544
= 13771 1
+ 3442 13716
+ 2034 13775
+ 3508 13719
+ 9752 13777
= 13778 9883
= 13777 1
+ 2034 13294
+ 9752 13296
= 13782 9883
refl 13781
law 13784
subst 13783 13294 13287 13299 13785
spec 11749 13276 11755
subst 13780 13781 13741 13786 13787
refl 13776
law 13789
subst 13779 13775 13741 13788 13790
spec 11749 13716 11755
subst 13774 13776 13742 13791 13792
refl 13770
law 13794
subst 13773 13769 13742 13793 13795
spec 12428 13717 12434
subst 13740 13770 13743 13796 13797
subst 13740 13743 11212 13768 13798
refl 13736
law 13800
subst 13739 13735 11212 13799 13801
spec 13311 13717 13312
subst 13734 13736 11324 13802 13803
subst 13734 11324 11006 11340 13804
refl 13730
law 13806
subst 13733 13729 11006 13805 13807
+ 13719 1
+ 9752 13309
= 13809 13810
spec 12725 13276 12726
spec 13811 13717 13812
subst 13728 13730 11007 13808 13813
refl 13724
law 13815
subst 13727 13723 11007 13814 13816
+ 13720 1
+ 9752 13809
= 13818 13819
spec 12725 13716 12726
spec 13820 13717 13821
subst 13722 13724 11008 13817 13822
* 529 13463
+ 13824 13824
* 688 13466
+ 13826 13826
= 13827 1
+ 13717 13824
+ 13720 13826
= 13830 13818
= 13826 1
+ 529 11847
+ 688 11864
= 13834 1
+ 529 11846
+ 2034 13836
+ 688 11863
+ 9752 13838
= 13839 9883
spec 10907 9326 10914
refl 13837
law 13842
subst 13840 13836 13716 13841 13843
spec 10907 11846 10914
subst 13835 13837 13717 13844 13845
* 529 13462
+ 13324 13847
* 688 13465
+ 13326 13849
= 13850 1
+ 529 13847
+ 688 13849
= 13853 4254
= 13849 1
* 529 13094
+ 1419 13856
* 688 13098
+ 10142 13858
= 13859 1
+ 2034 13856
+ 9752 13858
= 13862 9883
= 13858 1
+ 1419 9339
+ 10142 13327
= 13866 1
+ 2034 9339
+ 9752 13327
= 13869 9883
refl 13868
law 13871
subst 13870 9339 9326 13342 13872
= 13866 13346
refl 13865
law 13875
subst 13874 1419 2034 10148 13876
subst 13867 13868 11846 13873 13877
* 688 143
+ 10142 691
= 13879 13880
spec 13339 127 13340
spec 13881 9322 13882
subst 13864 13865 11846 13878 13883
refl 13861
law 13885
subst 13863 13856 11846 13884 13886
+ 1 13858
= 13859 13888
refl 13857
law 13890
subst 13889 1419 2034 10148 13891
subst 13860 13861 11847 13887 13892
spec 13881 13094 13882
subst 13855 13857 11847 13893 13894
refl 13852
law 13896
subst 13854 13847 11847 13895 13897
+ 1 13849
= 13850 13899
refl 13848
law 13901
subst 13900 13324 529 13348 13902
subst 13851 13852 13833 13898 13903
spec 13355 13462 13356
subst 13832 13848 13833 13904 13905
subst 13832 13833 13717 13846 13906
refl 13829
law 13908
subst 13831 13824 13717 13907 13909
+ 1 13826
= 13827 13911
refl 13825
law 13913
subst 13912 13824 13717 13907 13914
subst 13828 13829 13718 13910 13915
spec 13133 13463 13139
subst 13715 13825 13718 13916 13917
subst 13715 13718 11008 13823 13918
refl 13712
law 13920
subst 13714 13707 11008 13919 13921
+ 1 13709
= 13710 13923
= 13663 1
* 127 13462
+ 3147 13926
* 142 13465
+ 3113 13928
= 13929 1
+ 127 13926
+ 142 13928
= 13932 143
= 13928 1
* 127 13094
+ 260 13935
* 142 13098
+ 726 13937
= 13938 4526
= 13937 1
* 127 9322
+ 260 13941
* 142 13097
+ 726 13943
= 13944 4526
* 142 4254
+ 9752 558
= 13946 13947
spec 8371 529 8372
spec 13948 529 13949
refl 13942
law 13951
subst 13945 13941 9734 13950 13952
spec 8367 9322 8373
subst 13940 13942 12516 13953 13954
refl 13936
law 13956
subst 13939 13935 12516 13955 13957
spec 8367 13094 8373
subst 13934 13936 13533 13958 13959
refl 13931
law 13961
subst 13933 13926 13533 13960 13962
+ 1 13928
= 13929 13964
refl 13927
law 13966
subst 13965 3147 127 3149 13967
subst 13930 13931 13534 13963 13968
spec 8386 13462 8387
subst 13925 13927 13534 13969 13970
refl 13708
law 13972
subst 13924 13660 13534 13971 13973
subst 13711 13712 13671 13922 13974
spec 13147 13463 13148
subst 13670 13708 13671 13975 13976
subst 13670 13671 13537 13706 13977
refl 13667
law 13979
subst 13669 13661 13537 13978 13980
+ 1 13664
= 13665 13982
refl 13662
law 13984
subst 13983 13660 13534 13971 13985
subst 13666 13667 13538 13981 13986
* 13465 1
+ 558 13145
= 13988 13989
spec 8162 13094 8163
spec 13990 13463 13991
subst 13532 13662 13538 13987 13992
subst 13532 13538 11018 13659 13993
refl 13529
law 13995
subst 13531 13523 11018 13994 13996
+ 1 13526
= 13527 13998
= 13525 1
* 51 13462
+ 861 14001
* 51 13465
+ 861 14003
= 14004 1
+ 51 14001
+ 51 14003
= 14007 275
= 14003 1
* 51 13094
+ 8417 14010
* 51 13098
+ 8419 14012
= 14013 1
+ 127 14010
+ 142 14012
= 14016 143
= 14012 1
+ 8417 13377
+ 8419 13379
= 14020 1
+ 127 13377
+ 142 13379
= 14023 143
refl 14022
law 14025
subst 14024 13377 9322 13406 14026
= 14020 13410
refl 14019
law 14029
subst 14028 8417 127 8425 14030
subst 14021 14022 13094 14027 14031
spec 8437 9322 8438
subst 14018 14019 13094 14032 14033
refl 14015
law 14035
subst 14017 14010 13094 14034 14036
+ 1 14012
= 14013 14038
refl 14011
law 14040
subst 14039 8417 127 8425 14041
subst 14014 14015 13462 14037 14042
spec 8437 13094 8438
subst 14009 14011 13462 14043 14044
refl 14006
law 14046
subst 14008 14001 13462 14045 14047
+ 1 14003
= 14004 14049
refl 14002
law 14051
subst 14050 861 51 8446 14052
subst 14005 14006 13463 14048 14053
spec 8453 13462 8454
subst 14000 14002 13463 14054 14055
refl 13524
law 14057
subst 13999 13522 13463 14056 14058
subst 13528 13529 13469 13997 14059
* 13466 1
+ 55 13988
= 14061 14062
spec 2250 13462 2251
spec 14063 13463 14064
subst 13468 13524 13469 14060 14065
subst 13468 13469 10734 13521 14066
* 13463 10675
* 13466 10679
= 14069 14061
= 10679 1
+ 13462 51
+ 13465 51
= 14073 1
+ 127 13095
spec 8216 13094 8217
+ 127 13168
+ 142 13169
= 14078 143
refl 14077
law 14080
subst 14079 13168 13095 13208 14081
spec 13509 51 13510
subst 14074 14077 14075 14082 14083
subst 14074 14075 13463 14076 14084
= 10679 5251
= 10678 1
* 2198 4094
+ 142 688
* 2198 14089
= 14090 1
+ 4094 4094
+ 14089 14089
= 14093 1
+ 127 13211
+ 688 14089
+ 142 14096
= 14097 143
refl 14095
law 14099
subst 14098 13211 13094 13212 14100
+ 14089 1
= 14102 10979
spec 7489 529 7490
spec 14103 4094 14104
subst 14094 14095 13462 14101 14105
* 51 4094
+ 14107 14107
* 51 14089
+ 14109 14109
= 14110 1
+ 4094 14107
+ 14089 14109
= 14113 14102
= 14109 1
+ 8417 9388
+ 8419 13386
= 14117 1
+ 127 9388
+ 142 13386
= 14120 143
refl 14119
law 14122
subst 14121 9388 529 13391 14123
= 14117 13395
refl 14116
law 14126
subst 14125 8417 127 8425 14127
subst 14118 14119 4094 14124 14128
spec 8437 529 8438
subst 14115 14116 4094 14129 14130
refl 14112
law 14132
subst 14114 14107 4094 14131 14133
+ 1 14109
= 14110 14135
refl 14108
law 14137
subst 14136 14107 4094 14131 14138
subst 14111 14112 14092 14134 14139
spec 2245 4094 2252
subst 14091 14108 14092 14140 14141
subst 14091 14092 13462 14106 14142
* 2198 709
* 2198 10677
= 14145 2243
refl 14144
law 14147
subst 14146 709 4094 13214 14148
* 1 10677
= 10678 14150
refl 10674
law 14152
subst 14151 338 2198 2460 14153
subst 14087 14144 14088 14149 14154
subst 14087 14088 13462 14143 14155
refl 10675
law 14157
subst 14086 10674 13462 14156 14158
subst 14071 14072 13463 14085 14159
refl 14068
law 14161
subst 14070 10675 13463 14160 14162
* 1 10679
= 10680 14164
refl 10676
law 14166
subst 14165 10675 13463 14160 14167
subst 10681 14068 13464 14163 14168
subst 10681 13464 10734 14067 14169
subst 10681 10734 10686 13461 14170
subst 10681 10686 10645 10711 14171
= 9212 10680
refl 142
law 14174
subst 3616 142 709 10707 14175
subst 14173 709 142 14176 14167
subst 10673 10676 10645 14172 14177
= 252 10672
= 1 10671
refl 5713
law 14181
subst 14180 5713 3161 1797 14182
subst 9426 3161 5713 14183 9430
refl 5755
law 14185
subst 14179 5713 3161 14184 14186
subst 9244 5755 10645 14178 14187
subst 10670 3555 10645 14188 1797
= 1 10669
+ 10665 1
+ 1 10665
= 14191 14192
spec 15 10661 1797
spec 14193 3581 14194
refl 10668
law 14196
subst 14190 10668 10664 14195 14197
subst 10667 10668 10645 14189 14198
+ 10661 1
= 14200 10666
= 1 9729
= 1 10665
= 10665 1
* 9597 9597
* 338 3161
+ 14206 0
* 14207 14207
= 14208 1
* 2200 3508
* 2200 3555
= 14211 1
* 51 3508
* 2199 3508
+ 14213 14214
* 51 3555
* 2199 3555
+ 14216 14217
= 14218 1
+ 3508 14214
+ 3555 14217
= 14221 4613
= 14217 1
* 2198 3508
+ 14213 14224
* 2198 3555
+ 14216 14226
= 14227 1
+ 3508 14224
+ 3555 14226
= 14230 4613
= 14226 1
+ 14213 14213
+ 14216 14216
= 14234 1
+ 3508 14213
+ 3555 14216
= 14237 4613
spec 56 3508 1797
refl 14236
law 14240
subst 14238 14213 3508 14239 14241
+ 1 14216
= 14234 14243
refl 14233
law 14245
subst 14244 14213 3508 14239 14246
subst 14235 14236 10753 14242 14247
spec 2245 3508 2252
subst 14232 14233 10753 14248 14249
refl 14229
law 14251
subst 14231 14224 10753 14250 14252
+ 1 14226
= 14227 14254
refl 14225
law 14256
subst 14255 14213 3508 14239 14257
subst 14228 14229 10754 14253 14258
spec 2266 3508 2267
subst 14223 14225 10754 14259 14260
refl 14220
law 14262
subst 14222 14214 10754 14261 14263
+ 1 14217
= 14218 14265
refl 14215
law 14267
subst 14266 14213 3508 14239 14268
subst 14219 14220 10755 14264 14269
spec 2281 3508 2282
subst 14212 14215 10755 14270 14271
* 1 3555
= 9729 14273
refl 5673
law 14275
subst 14274 367 2200 2470 14276
subst 9730 14210 10755 14272 14277
subst 14202 5673 10755 14278 14276
* 13097 13097
+ 3161 3161
* 14281 14281
= 14282 1
+ 10753 10753
+ 3555 3555
+ 14285 1
+ 3555 4613
= 14286 14287
+ 3581 5
+ 14289 1
+ 3581 8
= 14290 14291
all 14292
spec 23 3508 1797
spec 14293 3508 14294
spec 14288 10753 14295
+ 13327 13327
* 3161 14281
+ 14298 14298
= 14299 1
+ 10753 13327
+ 14285 14298
= 14302 14286
* 3161 10909
+ 3555 3970
= 14304 14305
* 3580 8
* 3580 5
* 3580 1
+ 14308 14309
= 14307 14310
all 14311
spec 74 688 1797
spec 14312 688 14313
spec 14306 688 14314
refl 14301
law 14316
subst 14303 13327 10753 14315 14317
+ 1 14298
= 14299 14319
refl 14297
law 14321
subst 14320 13327 10753 14315 14322
subst 14300 14301 14284 14318 14323
* 14281 1
+ 3970 3970
= 14325 14326
+ 3580 5
* 14328 1
+ 14309 59
= 14329 14330
all 14331
spec 80 688 1797
spec 14332 688 14333
spec 14327 13097 14334
subst 14283 14297 14284 14324 14335
subst 14283 14284 10755 14296 14336
* 13097 9597
* 14281 14207
= 14339 14325
= 14207 1
+ 13097 0
add0 13097
law 14343
= 14207 3750
= 14206 1
* 2198 3161
= 14347 1
* 51 3161
+ 14349 14349
= 14350 1
+ 3161 14349
= 14352 10909
spec 56 688 1797
refl 13389
law 14355
subst 14353 13386 688 14354 14356
+ 1 14349
= 14350 14358
refl 13387
law 14360
subst 14359 13386 688 14354 14361
subst 14351 13389 13097 14357 14362
spec 2245 688 2252
subst 14348 13387 13097 14363 14364
* 1 3161
= 14206 14366
refl 9596
law 14368
subst 14367 338 2198 2460 14369
subst 14346 13435 13097 14365 14370
refl 9597
law 14372
subst 14345 9596 13097 14371 14373
subst 14341 14342 13097 14344 14374
refl 14338
law 14376
subst 14340 9597 13097 14375 14377
* 1 14207
= 14208 14379
refl 14205
law 14381
subst 14380 9597 13097 14375 14382
subst 14209 14338 14280 14378 14383
subst 14209 14280 10755 14337 14384
subst 14209 10755 5673 14279 14385
= 252 14208
= 1 9557
= 1 14207
subst 14389 9597 9538 1797 14373
refl 9538
law 14391
subst 14388 9538 9597 14390 14392
subst 14387 9597 9538 14393 14382
subst 14204 14205 5673 14386 14394
refl 10661
law 14396
subst 14203 10661 5673 14395 14397
subst 14202 5673 10661 14398 14276
refl 10664
law 14400
subst 14201 10661 5673 14399 14401
subst 10663 10664 10645 14199 14402
mp 10646 10660 14403
subst 9730 9731 9728 10643 14404
* 3508 2200
* 3555 2200
= 14407 1
* 3508 51
* 3508 2199
+ 14409 14410
* 3555 51
* 3555 2199
+ 14412 14413
= 14414 1
+ 3508 14410
+ 3555 14413
= 14417 4613
= 14413 1
* 3508 2198
+ 14409 14420
* 3555 2198
+ 14412 14422
= 14423 1
+ 3508 14420
+ 3555 14422
= 14426 4613
= 14422 1
+ 14409 14409
+ 14412 14412
= 14430 1
+ 3508 14409
+ 3555 14412
= 14433 4613
spec 53 3508 1797
refl 14432
law 14436
subst 14434 14409 3508 14435 14437
+ 1 14412
= 14430 14439
refl 14429
law 14441
subst 14440 14409 3508 14435 14442
subst 14431 14432 10753 14438 14443
* 3555 275
+ 14412 9723
= 14445 14446
* 3581 8
* 3581 5
* 3581 1
+ 14449 14450
= 14448 14451
all 14452
spec 74 3508 1797
spec 14453 51 14454
spec 14447 51 14455
subst 14428 14429 10753 14444 14456
refl 14425
law 14458
subst 14427 14420 10753 14457 14459
+ 1 14422
= 14423 14461
refl 14421
law 14463
subst 14462 14409 3508 14435 14464
subst 14424 14425 10754 14460 14465
spec 14447 2198 14455
subst 14419 14421 10754 14466 14467
refl 14416
law 14469
subst 14418 14410 10754 14468 14470
+ 1 14413
= 14414 14472
refl 14411
law 14474
subst 14473 14409 3508 14435 14475
subst 14415 14416 10755 14471 14476
spec 14447 2199 14455
subst 14408 14411 10755 14477 14478
= 9726 9723
* 3508 367
refl 14481
law 14482
subst 14480 367 2200 2470 14483
subst 9727 14406 10755 14479 14484
subst 9727 10755 5673 14279 14485
subst 9727 5673 9728 14405 14486
subst 9725 367 208 1797 14487
mp 9708 9722 14488
mp 9706 1797 14489
intro 14490
gen 14491
mp 4745 4772 14492
intro 14493
dne 14494
refl 3442
law 14496
subst 9704 3442 4778 14495 14497
* 4696 1
= 14499 9705
= 1 250
subst 450 17 252 1797 3101
refl 252
law 14503
subst 14501 252 17 14502 14504
refl 4778
law 14506
subst 14500 17 252 14505 14507
subst 9703 4778 3442 14498 14508
= 2189 9702
= 1 4696
refl 4675
law 14512
subst 14511 4675 250 1797 14513
subst 1978 250 4675 14514 1980
refl 9701
law 14516
subst 14510 4675 250 14515 14517
subst 2288 9701 3442 14509 14518
= 1 2194
refl 1700
law 14521
subst 14520 1700 2190 2378 14522
* 64 59
* 1994 69
= 14525 2301
refl 14524
law 14527
subst 14526 59 64 2312 14528
= 9613 2593
refl 9699
law 14531
subst 14530 59 64 2312 14532
subst 9700 14524 268 14529 14533
subst 9700 268 2190 2514 14534
subst 9700 2190 1700 14523 14535
subst 9700 1700 3442 14519 14536
spec 888 59 1797
subst 9698 9699 3442 14537 14538
mp 9627 9687 14539
spec 888 529 1797
mp 9612 14540 14541
refl 59
law 14543
subst 9600 59 529 14542 14544
subst 9218 529 59 14545 9224
subst 9599 59 529 14546 2596
= 1 9596
subst 14548 9247 9322 13443 13441
+ 9322 0
add0 9322
law 14551
= 9597 3750
refl 9248
law 14554
subst 14553 9247 9322 13443 14555
subst 9598 14550 9322 14552 14556
subst 9598 9322 9247 14549 14557
subst 9598 9247 1633 14547 14558
= 1 9597
subst 14560 9248 3580 1797 14555
subst 9595 9248 1633 14559 14561
mp 4657 1797 14562
+ 3580 250
= 14564 1
+ 3161 17
+ 3580 127
= 14567 1
+ 17 3161
+ 127 3580
= 14570 1
+ 17 5713
+ 127 10671
= 14573 1
+ 4111 51
= 14575 4696
= 1 709
refl 148
law 14578
subst 14577 148 127 1797 14579
subst 14576 127 148 14580 14513
= 1 10683
= 10683 1
= 13168 1
+ 17 8277
spec 5236 8122 5237
= 13175 128
= 13174 1
+ 51 142
+ 142 14589
spec 10191 142 10197
= 13186 4111
spec 4113 51 4114
refl 8220
law 14594
subst 14592 5241 14589 14593 14595
+ 9322 1
+ 529 4111
= 14597 14598
spec 10216 142 10217
spec 14599 51 14600
subst 14588 8220 14590 14596 14601
subst 14588 14590 8277 14591 14602
refl 8210
law 14604
subst 14587 8209 8277 14603 14605
+ 13094 1
+ 127 14597
= 14607 14608
spec 4069 8122 4070
spec 14609 51 14610
subst 14584 8210 14585 14606 14611
subst 14584 14585 8124 14586 14612
= 10683 5251
= 10682 1
+ 529 128
= 14616 4120
spec 10195 17 10196
spec 14617 142 14618
= 10682 4111
refl 5706
law 14621
subst 14620 148 528 4134 14622
subst 14615 9135 8123 14619 14623
refl 5707
law 14625
subst 14614 5706 8123 14624 14626
subst 14583 8194 8124 14613 14627
subst 14582 5707 8124 14628 14626
= 14573 128
= 10671 1
= 10671 5251
subst 14632 4316 8122 9409 14182
subst 14631 8209 8277 14603 14633
refl 14572
law 14635
subst 14630 5713 8277 14634 14636
subst 14574 14585 8124 14586 14637
subst 14574 8124 5707 14629 14638
subst 14574 5707 4675 14581 14639
= 128 14573
subst 14641 5713 3161 14184 14636
subst 14571 14572 4675 14640 14642
subst 14571 4675 250 1797 14643
+ 3580 1
+ 1 3580
= 14645 14646
spec 15 3161 1797
spec 14647 17 14648
subst 14568 14569 250 14644 14649
= 14645 14567
refl 14566
law 14652
subst 14651 17 252 14505 14653
subst 14565 14566 250 14650 14654
mp 4659 1797 14655
= 3161 1
+ 4675 17
+ 1 127
= 14659 251
= 971 251
refl 304
law 14662
subst 14661 252 17 14502 14663
subst 14660 250 4675 14514 14664
+ 4696 127
= 1 14666
= 14666 1
+ 5707 17
+ 10683 127
= 14670 1
= 10675 1
= 388 5713
subst 14673 127 148 14580 5716
subst 14672 5691 688 1797 14674
= 1 10675
= 14072 1
+ 17 8124
spec 5236 8123 5237
= 14077 128
refl 9118
law 14681
subst 14680 8194 8124 14613 14682
+ 13462 1
+ 127 14607
= 14684 14685
spec 4069 8123 4070
spec 14686 51 14687
subst 14677 9118 14678 14683 14688
subst 14677 14678 8506 14679 14689
= 10675 5251
= 10674 1
= 14088 1
= 14092 1
= 14095 128
refl 9136
law 14696
subst 14695 9135 8123 14619 14697
spec 4121 528 4122
subst 14694 9136 8505 14698 14699
= 14108 1
= 14112 4119
= 14107 1
= 14116 1
= 14119 128
refl 9159
law 14706
subst 14705 8419 142 9393 14707
= 14116 9397
spec 56 17 1797
refl 9156
law 14711
subst 14709 4432 17 14710 14712
subst 14704 9159 528 14708 14713
* 51 128
+ 8417 55
= 14715 14716
spec 3026 17 3027
spec 14717 142 14718
subst 14703 9156 528 14714 14719
refl 9152
law 14721
subst 14702 9148 528 14720 14722
+ 1 14107
= 14108 14724
refl 9149
law 14726
subst 14725 9148 528 14720 14727
subst 14701 9152 9132 14723 14728
spec 2245 528 2252
subst 14693 9149 9132 14729 14730
subst 14693 9132 8505 14700 14731
= 14144 2243
refl 9184
law 14734
subst 14733 148 528 4134 14735
* 1 709
= 10674 14737
refl 5697
law 14739
subst 14738 338 2198 2460 14740
subst 14692 9184 9129 14736 14741
subst 14692 9129 8505 14732 14742
refl 5698
law 14744
subst 14691 5697 8505 14743 14745
subst 14672 9113 8506 14690 14746
subst 14676 5698 8506 14747 14745
+ 8124 17
+ 13095 127
= 14750 1
+ 8123 17
+ 51 14752
+ 13094 127
+ 51 14754
= 14755 275
= 14754 1
+ 8122 17
+ 17 14758
+ 9322 127
+ 127 14760
= 14761 128
= 14760 1
spec 14599 17 14600
subst 14763 5706 9135 14623 14764
subst 14763 9135 8123 14619 14765
refl 14759
law 14767
subst 14762 14758 8123 14766 14768
spec 14609 17 14610
subst 14757 14759 8505 14769 14770
refl 14753
law 14772
subst 14756 14752 8505 14771 14773
+ 13095 1
+ 51 14607
= 14775 14776
spec 2396 8123 2397
spec 14777 17 14778
subst 14751 14753 8506 14774 14779
= 14670 14659
refl 14669
law 14782
subst 14781 5707 8124 14628 14783
subst 14671 14749 8506 14780 14784
subst 14671 8506 5698 14748 14785
subst 14671 5698 688 14675 14786
+ 14575 127
= 14788 14670
refl 127
law 14790
subst 3666 127 148 14580 14791
subst 14789 148 127 14792 14783
subst 14668 14669 688 14787 14793
refl 14658
law 14795
subst 14667 14658 688 14794 14796
subst 14657 14658 304 14665 14797
mp 4660 1797 14798
+ 3161 688
+ 14800 51
= 59 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 737
spec 14806 1 1797
= 1 4718
subst 14808 4696 249 1797 10225
= 70 142
imp 14810 89
all 14811
imp 14812 89
= 70 556
imp 14814 89
all 14815
imp 14816 89
imp 14813 14817
spec 1047 1 1797
spec 1046 17 14819
spec 14818 17 14820
mp 329 14821 1797
subst 484 249 4696 14809 14822
mp 4722 14807 14823
subst 3666 127 250 1797 14791
imp 1681 89
all 14826
imp 14827 89
= 70 163
imp 14829 89
all 14830
imp 14831 89
imp 14828 14832
spec 1046 5 14819
spec 14833 5 14834
mp 806 14835 1797
subst 484 250 127 14825 14836
mp 325 14824 14837
intro 14838
intro 14839
gen 14840
mp 1352 14799 14841
intro 14842
mp 4662 14656 14843
intro 14844
mp 4665 14563 14845
intro 14846
mp 4668 9594 14847
intro 14848
mp 9592 9593 14849
intro 14850
intro 14851
mp 4683 1797 1797
intro 14853
intro 14854
mp 4685 1797 14855
intro 14856
dne 14857
mp 4683 14852 14858
intro 14859
mp 4682 1797 1797
intro 14861
intro 14862
mp 4685 1797 14863
intro 14864
dne 14865
mp 4682 14860 14866
intro 14867
mp 4686 14868 1797
mp 9575 1797 14869
intro 14870
gen 14871
mp 4688 1797 14872
intro 14873
dne 14874
mp 9556 1797 14875
intro 14876
gen 14877
mp 4691 9537 14878
intro 14879
dne 14880
intro 14881
= 59 3580
imp 14883 89
all 14884
imp 14885 89
imp 3165 317
imp 14886 14887
spec 14888 1 1797
= 59 14569
imp 14890 89
all 14891
imp 14892 89
= 70 150
imp 14894 89
all 14895
imp 14896 89
imp 14897 484
imp 14828 14898
spec 509 1 1797
spec 508 5 14900
spec 14899 688 14901
mp 806 14902 1797
+ 5 688
= 1 14569
= 14569 1
+ 5 5691
= 14572 1
= 5718 4675
subst 14909 17 150 5726 5254
= 1 5707
subst 14911 5702 8120 8255 8253
= 14572 25
refl 14907
law 14914
subst 14913 5691 8196 8485 14915
subst 14908 8197 8120 8206 14916
subst 14908 8120 5702 14912 14917
subst 14908 5702 4703 14910 14918
= 25 14572
= 1 3161
refl 688
law 14922
subst 14921 688 5691 5717 14923
subst 14920 5691 688 14924 14915
subst 14906 14907 4703 14919 14925
refl 14904
law 14927
subst 14905 14904 4703 14926 14928
subst 484 4703 14904 14929 1797
mp 14893 14903 14930
mp 3165 14889 14931
+ 4703 5
= 14658 1
+ 5702 5
= 14669 1
= 388 5691
subst 14937 17 150 5726 9221
subst 9111 4286 529 1797 14938
= 1 5698
subst 14940 5695 8503 9199 9197
+ 8120 5
= 14749 1
+ 8119 5
+ 51 14944
= 14753 275
= 14752 1
+ 8118 5
+ 5 14948
= 14759 25
= 14758 1
spec 8227 5 8228
subst 14951 5701 8244 8250 14952
subst 14951 8244 8119 8245 14953
refl 14949
law 14955
subst 14950 14948 8119 14954 14956
spec 8237 5 8238
subst 14947 14949 8502 14957 14958
refl 14945
law 14960
subst 14946 14944 8502 14959 14961
+ 8124 1
+ 51 8235
= 14963 14964
spec 2396 8119 2397
spec 14965 5 14966
subst 14943 14945 8503 14962 14967
= 14669 42
refl 14935
law 14970
subst 14969 5702 8120 8255 14971
subst 14936 14942 8503 14968 14972
subst 14936 8503 5695 14941 14973
subst 14936 5695 529 14939 14974
+ 5718 17
= 14976 14669
subst 14977 150 17 9214 14971
subst 14934 14935 529 14975 14978
= 70 4696
imp 14980 89
all 14981
imp 14982 89
+ 4696 5
= 70 14984
imp 14985 89
all 14986
imp 14987 89
imp 484 14988
imp 14983 14989
spec 1406 1 1797
spec 1405 4703 14991
spec 14990 5 14992
mp 4679 14993 1797
mp 806 14994 1797
subst 484 14933 529 14979 14995
mp 732 14932 14996
intro 14997
intro 14998
gen 14999
mp 4681 14882 15000
mp 4674 1797 15001
intro 15002
gen 15003
mp 122 4656 15004
intro 15005
dne 15006
intro 15007
imp 732 317
imp 3165 15009
all 15010
= 4587 252
all 14888
imp 3165 1350
all 15014
imp 15013 15015
imp 15012 15016
+ 3555 250
= 15018 252
= 59 9538
imp 15020 89
all 15021
imp 15022 89
imp 15023 330
all 15024
imp 15025 1352
imp 15019 15026
all 15027
spec 1417 529 1797
spec 15028 142 15029
spec 15017 127 15030
mp 4643 15031 1797
mp 15011 15032 1797
mp 739 15008 15033
intro 15034
mp 387 1797 1797
mp 1563 15036 1797
intro 15037
mp 4217 15035 15038
mp 4235 1797 15039
intro 15040
gen 15041
mp 1565 1797 15042
intro 15043
dne 15044
intro 15045
mp 1566 1797 1797
intro 15047
intro 15048
mp 1568 1797 15049
intro 15050
dne 15051
mp 1566 15046 15052
intro 15053
intro 15036
intro 15055
mp 1568 1797 15056
intro 15057
dne 15058
mp 387 15054 15059
intro 15060
mp 1570 1797 1797
intro 15062
intro 15063
mp 1572 1797 15064
intro 15065
dne 15066
mp 352 15067 3744
mp 1569 15061 15068
intro 15069
mp 4217 15070 15038
mp 4215 1797 15071
intro 15072
gen 15073
mp 1565 1797 15074
intro 15075
dne 15076
intro 15077
mp 1566 15078 15052
intro 15079
mp 387 15080 15059
intro 15081
mp 1569 15082 15068
intro 15083
mp 352 1797 1797
mp 1609 15085 1797
intro 15086
mp 4197 15084 15087
mp 4195 1797 15088
intro 15089
gen 15090
mp 1611 1797 15091
intro 15092
dne 15093
intro 15094
mp 1612 1797 1797
intro 15096
intro 15097
mp 1614 1797 15098
intro 15099
dne 15100
mp 1612 15095 15101
intro 15102
intro 15085
intro 15104
mp 1614 1797 15105
intro 15106
dne 15107
mp 352 15103 15108
intro 15109
mp 1616 1797 1797
intro 15111
intro 15112
mp 1618 1797 15113
intro 15114
dne 15115
mp 352 15116 3744
mp 1615 15110 15117
intro 15118
imp 1534 89
all 15120
spec 1075 1 1797
spec 1074 338 15122
imp 346 1011
= 759 127
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 342 15129
imp 15130 89
imp 352 15131
imp 15132 89
imp 15124 15133
imp 15134 89
imp 15135 317
imp 3665 15136
imp 3828 15137
imp 728 15138
= 4625 250
= 0 529
imp 346 15141
= 354 688
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 352 15147
imp 15148 89
imp 352 15149
imp 15150 89
imp 15142 15151
imp 15152 89
imp 3615 1574
imp 15153 15154
imp 15140 15155
all 15156
+ 3508 249
= 15158 250
= 0 688
imp 346 15160
= 354 3161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 352 15166
imp 15167 89
imp 352 15168
imp 15169 89
imp 15161 15170
imp 15171 89
imp 15172 1575
imp 15159 15173
all 15174
all 15175
spec 1580 127 1797
spec 15176 17 15177
spec 15157 5 15178
spec 15139 1 15179
mp 262 15180 1797
mp 1560 15181 1797
mp 1573 15182 1797
mp 1534 15183 1797
subst 15135 1 51 15184 1797
mp 1632 1797 15185
intro 15186
gen 15187
mp 15121 15123 15188
intro 15189
dne 15190
mp 399 15119 15191
intro 15192
intro 15193
intro 15194
intro 15195
gen 15196
gen 15197
gen 15198
mp 1659 4177 15199
intro 15200
= 1907 142
imp 15202 89
all 15203
imp 15204 89
= 881 142
imp 15206 89
all 15207
imp 15208 89
= 940 875
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15209 15214
imp 15215 89
imp 15216 136
imp 15205 15217
= 971 529
imp 15219 89
all 15220
imp 15221 89
= 881 529
imp 15223 89
all 15224
imp 15225 89
= 4249 875
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15226 15231
imp 15232 89
imp 15233 123
imp 15222 15234
all 15235
spec 991 17 1797
spec 15236 5 15237
spec 15218 1 15238
mp 975 1797 1797
intro 15240
intro 15241
mp 1600 1797 15242
intro 15243
dne 15244
mp 975 15239 15245
mp 987 15246 1797
mp 123 3241 15247
= 971 142
imp 15249 89
all 15250
imp 15251 89
imp 15216 123
imp 15252 15253
spec 15236 1 15237
spec 15254 5 15255
mp 979 1797 1797
intro 15257
intro 15258
mp 986 1797 15259
intro 15260
dne 15261
mp 979 15256 15262
mp 1601 15263 1797
mp 219 15248 15264
intro 15265
intro 15266
gen 15267
gen 15268
gen 15269
mp 1606 15201 15270
intro 15271
+ 939 17
+ 15273 1
= 15274 150
imp 15275 89
all 15276
imp 15277 89
= 1583 15273
imp 15279 89
all 15280
imp 15281 89
s 709
+ 15283 1
+ 1165 127
= 15284 15285
imp 15286 89
all 15287
imp 15288 89
+ 15285 1
= 15290 5
imp 15291 89
all 15292
imp 15293 89
= 15284 5
imp 15295 89
all 15296
imp 15297 89
imp 15294 15298
imp 15289 15299
s 10677
+ 15301 1
= 15302 17
imp 15303 89
all 15304
imp 15305 89
= 15302 5
imp 15307 89
all 15308
imp 15309 89
imp 123 15310
imp 15306 15311
all 15312
+ 412 5
s 150
spec 140 15315 1797
spec 15313 15314 15316
spec 15300 25 15317
= 15315 15314
= 1582 1
imp 15320 15298
spec 125 15315 1797
spec 15321 15314 15322
= 1 15273
s 143
= 940 15325
spec 11 127 1797
spec 15326 5 15327
refl 15314
law 15329
subst 15324 15314 15315 15328 15330
mp 15319 15323 15331
mp 15282 15318 15332
= 4249 142
imp 15334 89
all 15335
imp 15336 89
= 15290 4066
imp 15338 89
all 15339
imp 15340 89
imp 136 15341
imp 15337 15342
= 4266 529
imp 15344 89
all 15345
imp 15346 89
+ 4265 17
+ 15348 1
= 15349 7486
imp 15350 89
all 15351
imp 15352 89
imp 123 15353
imp 15347 15354
all 15355
s 3161
+ 15357 1
= 15358 127
imp 15359 89
all 15360
imp 15361 89
+ 15357 17
+ 15363 1
= 15364 150
imp 15365 89
all 15366
imp 15367 89
imp 123 15368
imp 15362 15369
all 15370
all 15371
spec 159 412 1797
spec 15372 17 15373
spec 15356 5 15374
spec 15343 1 15375
mp 944 15376 1797
mp 123 15377 1797
mp 15278 15333 15378
intro 15379
intro 15380
gen 15381
gen 15382
gen 15383
gen 15384
mp 1593 15272 15385
intro 15386
spec 3342 1 3343
spec 3341 51 15388
= 1536 3313
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
+ 260 353
= 3421 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
+ 726 353
= 3331 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
+ 726 1535
= 15413 1537
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 15420 3338
imp 15412 15421
spec 3408 1 3409
spec 3407 250 15423
spec 15422 51 15424
= 3421 15405
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15420 15432
spec 3438 250 3439
spec 15433 1 15434
imp 15135 15420
spec 1546 5 1797
spec 15436 1 15437
mp 1534 15438 1797
mp 1544 15435 15439
mp 15404 15425 15440
+ 4587 1535
= 15442 1537
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
+ 0 51
spec 3 51 1797
= 15413 3313
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
= 3635 1537
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
= 15442 3457
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15465 15472
imp 3804 15473
+ 3555 127
+ 15475 1535
= 15476 3457
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 3338 15483
imp 3811 15484
all 15485
= 3582 3354
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
+ 3581 127
+ 15494 1535
+ 148 353
= 15495 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 3338 15503
imp 15493 15504
all 15505
all 15506
= 3370 3354
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
+ 709 1535
= 15515 15496
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 3338 15522
imp 15514 15523
all 15524
all 15525
all 15526
spec 724 338 1797
spec 15527 260 15528
spec 15507 0 15529
spec 15486 249 15530
spec 15474 51 15531
mp 1560 3841 1797
mp 3839 15532 15533
imp 770 15465
spec 1546 17 1797
spec 15535 51 15536
mp 1573 15537 1797
mp 15458 15534 15538
subst 15449 15450 51 15451 15539
subst 3704 261 250 1797 15540
mp 15396 15441 15541
mp 3704 15389 15542
mp 1531 1797 1797
intro 15544
intro 15545
mp 1533 1797 15546
intro 15547
dne 15548
mp 352 15549 3744
mp 1529 15550 3895
intro 15551
dne 15552
mp 342 15543 15553
mp 387 15554 3758
intro 15555
intro 15556
intro 15557
intro 15558
gen 15559
gen 15560
gen 15561
gen 15562
mp 1581 15387 15563
intro 15564
= 861 1
subst 807 1 51 1797 3270
subst 15566 51 1 15567 8446
+ 249 353
= 15413 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
+ 1137 353
= 15413 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 3404 15584
imp 3397 15585
+ 1419 1535
+ 161 353
= 15587 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 3338 15595
imp 15514 15596
all 15597
= 3483 3354
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
* 688 127
+ 15606 1535
= 15607 15588
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 3338 15614
imp 15605 15615
all 15616
all 15617
all 15598
all 15619
spec 1521 338 1797
spec 15620 5 15621
spec 15618 1 15622
spec 15598 5 15623
spec 15586 1 15624
spec 3438 1 3439
spec 3437 5 15626
= 3421 3354
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15135 15634
imp 306 450
= 1060 142
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 618 15641
imp 15642 89
imp 279 15643
imp 15644 89
imp 15636 15645
imp 15646 89
+ 529 456
= 516 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15647 15655
all 15656
spec 1240 5 1797
spec 15657 338 15658
spec 15635 1 15659
mp 1534 15660 1797
mp 3436 15627 15661
mp 3338 15625 15662
mp 3338 15663 15662
subst 15576 1 51 1797 15664
subst 15420 861 1 15568 15665
intro 15666
spec 344 1 1797
mp 342 15668 15553
mp 207 15669 1797
mp 317 15667 15670
mp 1544 1797 15671
intro 15672
= 246 1
mul0 0
law 15675
subst 15674 0 1 3279 15676
subst 15576 1 0 1797 15664
subst 15420 246 1 15677 15678
mp 1544 1797 15679
intro 15680
mp 207 15673 15681
intro 15682
dne 15683
intro 15684
gen 15685
gen 15686
mp 1547 15565 15687
intro 15688
+ 1189 689
= 15690 1508
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
+ 1189 691
= 1507 15698
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
+ 10142 3968
+ 10141 3970
= 15706 15707
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
+ 10141 3968
+ 17 3970
= 15715 15716
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
= 15706 15716
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15723 15730
imp 15714 15731
* 3161 529
+ 15733 14308
+ 127 14309
= 15734 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
+ 127 14308
+ 17 14309
= 15743 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
= 15734 15744
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15751 15758
imp 15742 15759
all 15760
* 9538 5
+ 142 15762
* 9538 1
+ 127 15764
= 15763 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
+ 127 15762
+ 17 15764
= 15773 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
= 15763 15774
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15781 15788
imp 15772 15789
all 15790
all 15791
spec 662 142 1797
spec 15792 163 15793
spec 15761 69 15794
spec 15732 70 15795
+ 3130 3968
+ 1422 3970
= 15797 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 3978 15805
+ 3161 14308
= 15807 15735
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
* 3161 17
+ 15815 14308
+ 1137 14309
= 15816 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15814 15824
all 15825
+ 161 15762
+ 1137 15764
= 15827 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15772 15835
all 15836
all 15837
spec 1491 142 1797
spec 15838 127 15839
spec 15826 17 15840
spec 15806 5 15841
mp 699 15842 1797
mp 15705 15796 15843
+ 142 3968
+ 127 3970
= 15845 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
+ 1329 3968
+ 1334 3970
= 15854 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15853 15862
+ 529 14308
= 15864 15735
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
+ 1324 14308
+ 1334 14309
= 15872 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15871 15880
all 15881
+ 1329 15762
+ 1334 15764
= 15883 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15772 15891
all 15892
all 15893
spec 1505 142 1797
spec 15894 5 15895
spec 15882 1 15896
spec 15863 17 15897
mp 708 15898 1797
mp 15697 15844 15899
intro 15900
intro 15901
gen 15902
gen 15903
gen 15904
gen 15905
gen 15906
mp 1522 15689 15907
intro 15908
+ 2034 689
+ 2142 691
= 15910 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
+ 9752 3968
+ 9751 3970
= 15919 15920
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
* 688 1137
+ 2034 15928
= 15929 15911
imp 15930 89
all 15931
imp 15932 89
spec 15925 69 1797
* 529 69
+ 1329 15935
* 529 70
+ 1334 15937
= 15936 15938
spec 15931 70 1797
= 15929 1
* 17 542
* 127 3979
= 15943 1
* 17 543
* 127 3990
= 15946 1
* 1 1324
+ 15948 1334
* 688 163
+ 2142 15950
= 1 15951
= 15951 1
+ 1334 15948
+ 1 2142
= 2144 15955
spec 15 1334 1797
spec 15956 15948 15957
= 15951 2144
= 15950 1
* 529 265
* 688 1995
= 15962 1
* 1 1422
* 5 15606
= 15965 59
spec 4040 17 4041
refl 15964
law 15968
subst 15966 1422 1324 15967 15969
* 4012 17
* 4019 1
* 5 691
= 15972 15973
spec 85 529 2304
spec 15974 17 15975
* 533 17
* 689 127
= 15978 263
refl 15977
law 15980
subst 15979 533 4012 4042 15981
= 1 15978
* 689 1
* 688 59
= 15984 15985
* 3968 1
* 3161 59
= 15987 15988
all 15989
spec 86 529 1797
spec 15990 1 15991
spec 15986 17 15992
subst 15983 15977 15961 15993 15981
subst 15963 15977 15971 15982 15994
subst 15963 15971 15964 15976 15995
subst 15963 15964 15948 15970 15996
= 15950 691
refl 15937
law 15999
subst 15998 70 265 2100 16000
subst 15960 15961 15948 15997 16001
refl 15938
law 16003
subst 15959 15937 15948 16002 16004
subst 15953 15954 15949 15958 16005
subst 15952 15938 15949 16006 16004
* 17 4017
+ 4019 142
* 127 16009
= 16010 1
* 17 4012
+ 16012 1334
* 127 4019
+ 16014 2142
= 16015 15955
= 16014 1
* 265 529
* 1995 1
* 5 456
= 16019 16020
spec 85 17 2304
spec 16021 529 16022
* 70 529
* 163 688
= 16025 4039
refl 16024
law 16027
subst 16026 70 265 2100 16028
= 1 16025
* 142 59
= 3112 16031
all 16032
spec 86 17 1797
spec 16033 1 16034
spec 2319 529 16035
subst 16030 16024 16012 16036 16028
subst 16017 16024 16018 16029 16037
subst 16017 16018 15948 16023 16038
refl 16013
law 16040
subst 16016 16012 15948 16039 16041
* 127 4020
+ 16014 456
= 16043 16044
* 142 8
+ 556 558
= 16046 16047
all 16048
spec 74 17 1797
spec 16049 4012 16050
spec 16045 127 16051
subst 16011 16013 15949 16042 16052
= 15946 456
refl 15945
law 16055
subst 16054 543 4017 4046 16056
subst 15947 16008 15949 16053 16057
subst 15947 15949 15938 16007 16058
= 15943 456
refl 15942
law 16061
subst 16060 542 543 1797 16062
subst 15944 15945 15938 16059 16063
* 5 1324
+ 16065 1329
= 1 15943
* 17 4098
+ 4095 529
* 127 16069
= 16070 1
* 17 4090
+ 16072 1329
* 127 4095
+ 16074 2034
+ 1 2034
= 16075 16076
= 16074 1
* 1994 529
* 17 456
= 2530 16080
spec 2320 17 2321
spec 16081 529 16082
* 69 529
* 1137 688
= 16085 4039
refl 16084
law 16087
subst 16086 69 1994 2083 16088
= 1 16085
* 127 70
= 1292 16091
spec 16033 5 16034
spec 16092 529 16093
subst 16090 16084 16072 16094 16088
subst 16078 16084 16079 16089 16095
subst 16078 16079 16065 16083 16096
refl 16073
law 16098
subst 16077 16072 16065 16097 16099
* 127 4100
+ 16074 456
= 16101 16102
spec 16049 4090 16050
spec 16103 142 16104
subst 16071 16073 16066 16100 16105
subst 16060 542 4098 4147 16062
subst 15944 16068 16066 16106 16107
subst 16067 15942 16066 16108 16062
+ 1329 16065
= 2036 16076
spec 15 1329 1797
spec 16111 16065 16112
= 15929 2036
= 15928 1
* 529 1994
* 688 1334
= 16117 1
* 5 1422
* 17 15606
= 16120 70
refl 16119
law 16122
subst 16121 1422 1324 15967 16123
* 4090 17
* 4095 1
* 17 691
= 16126 16127
spec 2320 529 2321
spec 16128 17 16129
* 530 17
* 3130 127
= 16132 263
refl 16131
law 16134
subst 16133 530 4090 4128 16135
= 1 16132
* 688 70
= 3131 16138
spec 15990 5 15991
spec 16139 17 16140
subst 16137 16131 16116 16141 16135
subst 16118 16131 16125 16136 16142
subst 16118 16125 16119 16130 16143
subst 16118 16119 16065 16124 16144
= 15928 691
refl 15935
law 16147
subst 16146 69 1994 2083 16148
subst 16115 16116 16065 16145 16149
refl 15936
law 16151
subst 16114 15935 16065 16150 16152
subst 15941 16110 16066 16113 16153
subst 15941 16066 15942 16109 16154
subst 15941 15942 15938 16064 16155
mp 15939 15940 16156
intro 16157
mp 15933 15934 16158
intro 16159
mp 15927 1797 16160
intro 16161
gen 16162
mp 546 1797 16163
intro 16164
dne 16165
mp 15918 1797 16166
intro 16167
gen 16168
mp 549 1797 16169
intro 16170
dne 16171
intro 16172
gen 16173
gen 16174
gen 16175
gen 16176
mp 1506 15909 16177
intro 16178
+ 1419 15928
= 16180 15698
imp 16181 89
all 16182
imp 16183 89
spec 15712 69 1797
+ 161 15935
+ 1137 15937
= 16186 16187
spec 16182 70 1797
= 16180 1
* 542 17
* 3979 127
= 16192 1
* 543 17
* 3990 127
= 16195 1
+ 1189 15950
= 1 16197
= 16197 1
+ 1 15950
= 16197 16200
spec 2073 17 2074
refl 16187
law 16203
subst 16201 1137 1334 16202 16204
subst 16199 15938 15954 16005 16205
subst 16199 15954 15949 15958 16206
subst 16198 16187 15949 16207 16204
* 4017 17
* 16009 127
= 16210 1
+ 15971 1137
* 4019 127
+ 16213 1189
= 16214 1
+ 15948 1137
* 127 688
* 5 16217
+ 16218 1189
+ 16218 1
= 16219 16220
refl 16216
law 16222
subst 16221 1137 1334 16202 16223
+ 1 1189
= 16214 16225
= 16213 1
subst 16227 15964 15948 15970 15976
refl 16212
law 16229
subst 16226 15971 15948 16228 16230
subst 16215 16216 15949 16224 16231
* 16009 1
+ 15972 558
= 16233 16234
* 17 3161
+ 16236 5
* 16237 1
* 16236 1
+ 16239 59
= 16238 16240
all 16241
spec 80 4012 1797
spec 16242 127 16243
spec 16235 17 16244
subst 16211 16212 15949 16232 16245
= 16195 263
refl 16194
law 16248
subst 16247 543 4017 4046 16249
subst 16196 16209 15949 16246 16250
subst 16196 15949 16187 16208 16251
= 16192 263
refl 16191
law 16254
subst 16253 542 543 1797 16255
subst 16193 16194 16187 16252 16256
= 1 16192
* 4098 17
* 16069 127
= 16260 1
+ 16125 161
* 4095 127
+ 16263 1419
= 16264 1
+ 16065 161
* 17 16217
+ 16267 1419
+ 16267 1
= 16268 16269
spec 10154 17 10155
refl 16266
law 16272
subst 16270 161 1329 16271 16273
+ 1 1419
= 16264 16275
= 16263 1
subst 16277 16119 16065 16124 16130
refl 16262
law 16279
subst 16276 16125 16065 16278 16280
subst 16265 16266 16066 16274 16281
* 16069 1
+ 16126 533
= 16283 16284
* 127 3161
+ 16286 5
* 16287 1
* 16286 1
+ 16289 59
= 16288 16290
all 16291
spec 80 4090 1797
spec 16292 142 16293
spec 16285 17 16294
subst 16261 16262 16066 16282 16295
subst 16253 542 4098 4147 16255
subst 16193 16259 16066 16296 16297
subst 16258 16191 16066 16298 16255
+ 1 15928
= 16180 16300
refl 16186
law 16302
subst 16301 161 1329 16271 16303
subst 16190 15936 16110 16153 16304
subst 16190 16110 16066 16113 16305
subst 16190 16066 16191 16299 16306
subst 16190 16191 16187 16257 16307
mp 16188 16189 16308
intro 16309
mp 16184 16185 16310
intro 16311
mp 15714 1797 16312
intro 16313
gen 16314
mp 546 1797 16315
intro 16316
dne 16317
mp 15705 1797 16318
intro 16319
gen 16320
mp 549 1797 16321
intro 16322
dne 16323
intro 16324
gen 16325
gen 16326
gen 16327
gen 16328
mp 1492 16179 16329
intro 16330
imp 618 1477
all 16332
all 16333
= 7 6
imp 16335 89
all 16336
imp 16337 89
= 7 183
imp 16339 89
all 16340
imp 16341 89
imp 16342 1477
spec 16333 208 1797
spec 16343 1 16344
spec 107 208 1797
mp 16338 16345 16346
gen 16347
intro 16348
all 16343
imp 16333 16350
all 16351
= 7 0
imp 16353 89
all 16354
imp 16355 89
imp 16356 1477
all 16357
ind 16333
spec 196 1 1797
= 184 0
imp 16361 89
all 16362
imp 16363 89
imp 112 201
imp 16364 16365
= 980 17
imp 16367 89
all 16368
imp 16369 89
= 980 5
imp 16371 89
all 16372
imp 16373 89
imp 123 16374
imp 16370 16375
all 16376
spec 140 208 1797
spec 16377 0 16378
spec 16366 1 16379
mp 16356 16380 1797
spec 112 1 1797
mp 112 16381 16382
mp 195 16360 16383
intro 16384
dne 16385
intro 16386
gen 16387
mp 16358 16359 16388
imp 3911 89
imp 325 89
imp 813 16391
imp 16392 89
imp 16393 89
all 16394
spec 1039 17 1797
mp 16390 16396 1797
= 529 250
= 142 252
imp 16399 89
imp 16398 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
= 688 250
= 529 252
imp 16410 89
imp 16409 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
= 3161 250
= 688 252
imp 16421 89
imp 16420 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
= 3580 250
= 3161 252
imp 16432 89
imp 16431 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
= 17 250
imp 16442 16433
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
= 4012 250
imp 806 14887
all 16451
imp 14886 317
imp 329 16453
all 16454
= 4019 252
= 127 250
= 3580 252
imp 16458 89
imp 16457 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 16456 16467
imp 16455 16468
= 7 3161
imp 16470 89
all 16471
imp 16472 89
= 7 3580
imp 16474 89
all 16475
imp 16476 89
imp 16477 1477
spec 16478 1 1797
= 128 3161
imp 16480 89
all 16481
imp 16482 89
= 143 5
imp 16484 89
all 16485
imp 16486 89
imp 16487 201
imp 1252 16488
spec 16377 17 16378
spec 16489 688 16490
= 7 1422
imp 16492 89
all 16493
imp 16494 89
= 383 142
imp 16496 89
all 16497
imp 16498 89
= 383 529
imp 16500 89
all 16501
imp 16502 89
s 4432
+ 16504 1
= 16505 530
imp 16506 89
all 16507
imp 16508 89
imp 123 16509
imp 279 16510
imp 16503 16511
= 383 688
imp 16513 89
all 16514
imp 16515 89
= 16505 689
imp 16517 89
all 16518
imp 16519 89
imp 123 16520
imp 279 16521
imp 16516 16522
all 16523
= 383 127
imp 16525 89
all 16526
imp 16527 89
= 16505 163
imp 16529 89
all 16530
imp 16531 89
imp 123 16532
imp 279 16533
imp 16528 16534
all 16535
all 16536
spec 956 51 1797
spec 16537 127 16538
spec 16524 1 16539
spec 16512 1 16540
imp 771 3666
imp 736 16542
all 16543
imp 16544 89
imp 16499 16545
mp 16499 1797 1797
intro 16547
intro 16548
mp 16546 1797 16549
intro 16550
dne 16551
mp 16499 16541 16552
imp 3303 283
imp 112 16554
spec 225 0 1797
spec 16555 1 16556
mp 112 16557 16382
= 688 0
= 1189 1
* 127 456
* 142 556
= 16562 1
* 127 0
* 127 16564
* 142 0
* 142 16566
= 16567 1
mul0 127
law 16569
= 16567 558
refl 16565
law 16572
subst 16571 16564 0 16570 16573
subst 16568 16564 0 16570 16574
* 142 558
= 16576 16567
subst 16577 0 1 3279 16573
subst 16563 16565 0 16575 16578
= 558 16562
= 1 556
refl 456
law 16582
subst 16581 456 17 1797 16583
subst 450 17 456 16584 3101
refl 16561
law 16586
subst 16580 456 17 16585 16587
subst 16560 16561 0 16579 16588
= 1 1189
refl 1137
law 16591
subst 16590 1137 688 1797 16592
subst 14657 1137 0 16589 16593
mp 16559 1797 16594
intro 16595
refl 0
law 16597
subst 206 0 1 1797 16598
mp 206 16596 16599
intro 16600
mp 3303 16558 16601
mp 283 16553 16602
spec 107 1 1797
mp 107 16603 16604
subst 16495 55 1 4370 16605
subst 201 456 17 1797 16606
mp 434 16491 16607
+ 8417 1
= 16609 1189
imp 16610 89
all 16611
imp 16612 89
= 128 8417
imp 16614 89
all 16615
imp 16616 89
= 143 8419
imp 16618 89
all 16619
imp 16620 89
+ 8419 1
= 16622 5
imp 16623 89
all 16624
imp 16625 89
imp 16626 16487
imp 16621 16627
= 4111 17
imp 16629 89
all 16630
imp 16631 89
= 4111 5
imp 16633 89
all 16634
imp 16635 89
imp 123 16636
imp 16632 16637
all 16638
spec 140 17 1797
spec 16639 4432 16640
spec 16628 1137 16641
= 17 4432
= 127 1
imp 16644 16487
spec 125 17 1797
spec 16645 4432 16646
= 1 8417
refl 4432
law 16649
subst 16648 4432 17 14710 16650
mp 16643 16647 16651
mp 16617 16642 16652
+ 1189 1
= 16654 1189
imp 16655 89
all 16656
imp 16657 89
= 16622 10141
imp 16659 89
all 16660
imp 16661 89
+ 10141 1
= 16663 5
imp 16664 89
all 16665
imp 16666 89
imp 16667 16626
imp 16662 16668
+ 9388 1
= 16670 17
imp 16671 89
all 16672
imp 16673 89
= 16670 5
imp 16675 89
all 16676
imp 16677 89
imp 123 16678
imp 16674 16679
all 16680
spec 140 4432 1797
spec 16681 1137 16682
spec 16669 1137 16683
= 128 127
imp 16685 89
all 16686
imp 16687 89
= 275 529
imp 16689 89
all 16690
imp 16691 89
= 16622 530
imp 16693 89
all 16694
imp 16695 89
imp 16487 16696
imp 16692 16697
= 275 688
imp 16699 89
all 16700
imp 16701 89
+ 4432 1
= 16703 689
imp 16704 89
all 16705
imp 16706 89
imp 123 16707
imp 16702 16708
all 16709
= 16703 163
imp 16711 89
all 16712
imp 16713 89
imp 123 16714
imp 455 16715
all 16716
all 16717
spec 172 51 1797
spec 16718 127 16719
spec 16710 17 16720
spec 16698 17 16721
imp 802 283
imp 352 16723
imp 123 283
imp 279 16725
all 16726
spec 140 51 1797
spec 16727 338 16728
spec 16724 127 16729
spec 117 51 1797
mp 352 16730 16731
mp 16499 16732 16552
mp 1248 16722 16733
spec 107 17 1797
mp 16688 16734 16735
mp 16613 16684 16736
= 1137 1137
imp 16560 16667
spec 125 1137 1797
spec 16739 1137 16740
mp 16738 16741 16592
mp 16658 16737 16742
mp 16613 16653 16743
subst 16487 1137 688 1797 16744
mp 16483 16608 16745
mp 16473 16479 16746
spec 1476 529 16747
spec 16469 5 16748
= 70 3580
imp 16750 89
all 16751
imp 16752 89
imp 15023 1350
all 16754
imp 16755 1352
imp 16753 16756
spec 1460 1 1797
spec 1459 688 16758
spec 16757 529 16759
* 1 260
= 16761 688
spec 3163 260 1797
* 5 726
= 16764 1
= 558 1189
subst 16766 17 456 16584 16592
subst 16563 1137 688 1797 16767
= 1 16562
* 127 263
* 142 2006
= 16771 1
* 263 127
* 2006 1
* 5 558
= 16774 16775
spec 85 127 2304
spec 16776 127 16777
* 456 127
* 556 142
= 16780 2072
refl 16779
law 16782
subst 16781 456 263 2075 16783
= 1 16780
* 530 1
* 529 59
= 16786 16787
all 16788
spec 86 127 1797
spec 16789 1 16790
spec 16032 127 16791
subst 16785 16779 16770 16792 16783
subst 16772 16779 16773 16784 16793
subst 16772 16773 16761 16778 16794
= 16562 558
subst 16796 456 263 2075 16587
subst 16563 16770 16761 16795 16797
subst 16769 16561 16761 16798 16587
subst 16765 16561 688 16768 16799
mp 16762 16763 16800
intro 16801
mp 3165 16760 16802
mp 15013 16803 1797
mp 16452 16749 16804
= 142 208
imp 16806 89
all 16807
spec 213 127 1797
spec 3304 127 3305
imp 283 283
imp 3302 16811
spec 16727 51 16728
spec 16812 127 16813
mp 3302 16814 3310
mp 1248 16815 16733
mp 1248 16810 16816
subst 3666 127 0 1797 14791
mp 1548 16817 16818
intro 16819
mp 3118 16809 16820
= 4019 249
* 4019 208
* 249 208
= 16823 16824
* 16236 208
* 260 208
= 16826 16827
= 16236 260
imp 16828 16829
* 127 3580
* 16831 208
= 16832 236
= 16831 5
imp 16833 16834
all 16835
spec 244 4019 1797
spec 16836 249 16837
spec 16830 1 16838
* 260 1
= 16239 16840
* 16236 529
= 16842 1
* 556 688
* 249 142
* 1422 3161
= 16846 1
* 142 3161
= 16848 1
* 142 249
* 529 260
= 16851 1
* 17 1329
* 260 529
= 1 16854
= 16840 16561
spec 16033 17 16034
spec 16856 142 16857
refl 16845
law 16859
subst 16855 16845 16853 16858 16860
* 17 161
* 127 1419
= 16863 456
refl 16862
law 16865
subst 16864 161 1329 16271 16866
* 1329 17
* 127 533
= 4986 16869
spec 16033 142 16034
spec 16870 17 16871
* 161 17
* 1419 127
= 16874 263
refl 16873
law 16876
subst 16875 161 1329 16271 16877
= 1 16874
* 1419 1
* 529 456
= 16880 16881
all 15986
spec 86 142 1797
spec 16883 17 16884
spec 16882 17 16885
subst 16879 16873 16850 16886 16877
subst 16852 16873 16868 16878 16887
subst 16852 16868 16862 16872 16888
subst 16852 16862 16853 16867 16889
subst 16852 16853 16845 16861 16890
= 529 208
imp 16892 89
all 16893
spec 213 142 1797
spec 3304 142 3305
spec 16812 142 16813
mp 3302 16897 3310
spec 16724 142 16729
mp 352 16899 16731
imp 771 3616
imp 732 16901
all 16902
imp 16903 89
imp 16503 16904
mp 16503 1797 1797
intro 16906
intro 16907
mp 16905 1797 16908
intro 16909
dne 16910
mp 16503 16900 16911
mp 16692 16898 16912
mp 16692 16896 16913
subst 3616 142 0 1797 14175
mp 3816 16914 16915
intro 16916
mp 3120 16895 16917
= 16848 16851
* 16848 208
* 16851 208
= 16920 16921
* 529 3580
* 16923 208
* 688 726
* 16925 208
= 16924 16926
= 16923 16925
imp 16927 16928
* 688 9538
* 16930 208
= 16931 236
= 16930 5
imp 16932 16933
all 16934
spec 244 16848 1797
spec 16935 16851 16936
spec 16929 1 16937
* 16923 1
* 16925 1
= 16939 16940
* 16923 688
= 16942 1
* 10141 3161
* 16851 529
* 688 529
* 16946 3580
= 16947 1
* 3580 3161
* 9538 3580
= 16950 1
= 3555 1
* 1419 1419
* 10142 10142
= 16954 1
* 127 3442
* 127 16956
* 16925 688
= 1 16958
= 16958 1
* 127 2034
* 16961 529
* 142 9752
* 16963 688
= 16964 1
* 2034 529
* 127 16966
* 9752 688
* 142 16968
= 16969 558
* 142 691
= 9912 16971
spec 16789 529 16790
spec 16972 529 16973
refl 16967
law 16975
subst 16970 16966 16956 16974 16976
* 16963 1
* 142 9912
= 16978 16979
spec 16789 2034 16790
spec 16980 529 16981
subst 16965 16967 16957 16977 16982
= 16958 4039
= 16925 1
* 142 10142
= 16986 558
refl 16863
law 16988
subst 16987 1419 2034 10148 16989
* 2034 127
spec 16972 127 16973
* 10142 142
= 16993 2072
refl 16874
law 16995
subst 16994 1419 2034 10148 16996
= 1 16993
* 10142 1
* 688 558
= 16999 17000
spec 15990 127 15991
spec 17001 127 17002
subst 16998 16874 16851 17003 16996
subst 16985 16874 16991 16997 17004
subst 16985 16991 16863 16992 17005
subst 16985 16863 16961 16990 17006
refl 16945
law 17008
subst 16984 16851 16961 17007 17009
subst 16960 16962 16957 16983 17010
subst 16959 16945 16957 17011 17009
* 2034 2034
* 9752 9752
= 17014 1
* 529 2034
* 127 17016
* 688 9752
* 142 17018
= 17019 558
= 17018 1
* 1419 529
* 10142 688
= 17023 4039
refl 17022
law 17025
subst 17024 1419 2034 10148 17026
= 1 17023
spec 17001 529 17002
subst 17028 17022 17016 17029 17026
subst 17021 17022 16966 17027 17030
subst 17021 16966 16956 16974 17031
refl 17017
law 17033
subst 17020 17016 16956 17032 17034
spec 16972 2034 16973
subst 17015 17017 16957 17035 17036
* 2034 1419
* 9752 10142
= 17039 9912
refl 17038
law 17041
subst 17040 1419 2034 10148 17042
* 1 10142
= 16954 17044
refl 16953
law 17046
subst 17045 1419 2034 10148 17047
subst 16955 17038 17013 17043 17048
subst 16955 17013 16957 17037 17049
subst 16955 16957 16945 17012 17050
= 252 16954
= 1 10142
refl 1419
law 17054
subst 17053 1419 688 1797 17055
subst 14921 688 1419 17056 14923
subst 17052 1419 688 17057 17047
subst 16952 16953 16945 17051 17058
subst 16951 3508 16945 17059 1797
* 1 3580
= 17061 16950
= 1 16946
refl 10141
law 17064
subst 17063 10141 3580 1797 17065
refl 16949
law 17067
subst 17062 3580 10141 17066 17068
subst 16948 16949 16945 17060 17069
* 142 9915
= 1 16947
* 9751 3161
* 529 691
= 9996 17074
spec 16883 529 16884
spec 17075 3161 17076
= 16947 17061
spec 4040 142 4041
refl 16944
law 17080
subst 17078 10141 9751 17079 17081
subst 16948 17073 17071 17077 17082
subst 17072 16944 17071 17083 17081
* 142 15733
* 3580 688
* 529 17086
= 17087 533
= 14309 17061
spec 66 3161 1797
spec 17089 529 17090
refl 17085
law 17092
subst 17088 15733 9915 17091 17093
* 529 14309
= 16939 17095
spec 16883 3161 16884
spec 17096 529 17097
subst 16943 17085 17071 17094 17098
subst 16943 17071 16944 17084 17099
subst 16943 16944 16945 17070 17100
subst 16941 529 208 1797 17101
mp 16922 16938 17102
mp 16919 1797 17103
intro 17104
gen 17105
mp 16894 16918 17106
intro 17107
dne 17108
subst 16849 16850 16845 16891 17109
= 14366 16848
= 1 1422
refl 556
law 17113
subst 17112 556 127 1797 17114
refl 16217
law 17116
subst 17111 127 556 17115 17117
subst 16847 16217 16845 17110 17118
* 5 9752
= 1 16846
* 2006 688
* 1324 1
* 17 533
= 17123 17124
spec 2320 142 2321
spec 17125 688 17126
= 16846 14366
spec 10154 5 10155
refl 16844
law 17130
subst 17128 556 2006 17129 17131
subst 16847 17122 17120 17127 17132
subst 17121 16844 17120 17133 17131
* 5 10142
* 17 15733
= 17136 70
= 3970 14366
spec 66 688 1797
spec 17138 142 17139
refl 17135
law 17141
subst 17137 10142 9752 17140 17142
* 17 3970
= 16239 17144
spec 2320 688 2321
spec 17145 142 17146
subst 16843 17135 17120 17143 17147
subst 16843 17120 16844 17134 17148
subst 16843 16844 16845 17119 17149
subst 16841 142 208 1797 17150
mp 16825 16839 17151
mp 16822 1797 17152
intro 17153
gen 17154
mp 16808 16821 17155
intro 17156
dne 17157
mp 16450 16805 17158
= 9538 250
imp 17160 16459
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
= 9557 250
= 9538 252
imp 17170 89
imp 17169 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
* 3130 3130
= 9538 17180
imp 17181 16459
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
spec 17177 530 1797
* 530 530
= 3580 17188
imp 17189 16433
imp 17190 89
spec 17184 1 1797
= 16946 1
* 529 1422
* 688 15606
= 17195 1
* 529 250
* 529 17197
* 688 249
* 688 17199
= 17200 1
* 5 3442
* 5 17202
= 1 17180
= 17180 1
* 4090 4090
* 4095 4095
= 17207 1
* 529 4090
* 5 17209
* 688 4095
* 17 17211
= 17212 70
= 17211 1
* 4090 529
spec 16128 529 16129
* 530 529
* 3130 688
= 17218 4039
refl 17217
law 17220
subst 17219 530 4090 4128 17221
= 1 17218
spec 16139 529 16140
subst 17223 17217 17209 17224 17221
subst 17214 17217 17215 17222 17225
subst 17214 17215 17202 17216 17226
refl 17210
law 17228
subst 17213 17209 17202 17227 17229
spec 16128 4090 16129
subst 17208 17210 17203 17230 17231
* 4090 530
* 4095 3130
= 17234 16126
refl 17233
law 17236
subst 17235 530 4090 4128 17237
* 1 3130
= 17180 17239
refl 17188
law 17241
subst 17240 530 4090 4128 17242
subst 17205 17233 17206 17238 17243
subst 17205 17206 17203 17232 17244
subst 17204 17188 17203 17245 17242
* 5 4090
* 529 17247
* 17 4095
* 688 17249
= 17250 1
* 530 4090
* 3130 4095
* 1 4095
= 17253 17254
refl 17252
law 17256
subst 17255 530 4090 4128 17257
= 1 17253
spec 16139 4090 16140
subst 17259 17252 17248 17260 17257
subst 17251 17252 17206 17258 17261
subst 17251 17206 17210 17231 17262
subst 17251 17210 17203 17230 17263
= 17200 691
= 17199 1
* 5 530
* 17 3130
= 17268 70
refl 17267
law 17270
subst 17269 530 4090 4128 17271
* 4090 5
spec 16128 5 16129
* 530 5
* 3130 17
= 17276 265
refl 17275
law 17278
subst 17277 530 4090 4128 17279
= 1 17276
spec 16139 5 16140
subst 17281 17275 17197 17282 17279
subst 17266 17275 17273 17280 17283
subst 17266 17273 17267 17274 17284
subst 17266 17267 17247 17272 17285
refl 17198
law 17287
subst 17265 17197 17247 17286 17288
subst 17201 17248 17203 17264 17289
subst 17201 17203 17188 17246 17290
* 688 691
= 17292 17200
subst 450 17 250 1797 3101
subst 17293 250 17 17294 17288
subst 17196 17198 17188 17291 17295
= 691 17195
= 1 15606
refl 1422
law 17299
subst 17298 1422 142 1797 17300
subst 3616 142 1422 17301 14175
refl 17194
law 17303
subst 17297 1422 142 17302 17304
subst 17193 17194 17188 17296 17305
subst 9595 10141 17188 17306 17066
mp 17189 1797 17307
mp 16432 17308 1797
intro 17309
mp 17191 17192 17310
intro 17311
mp 17186 17187 17312
intro 17313
intro 17314
mp 16432 1797 1797
intro 17316
intro 17317
mp 16443 1797 17318
intro 17319
dne 17320
mp 16432 17315 17321
intro 17322
mp 16442 1797 1797
intro 17324
intro 17325
mp 16443 1797 17326
intro 17327
dne 17328
mp 16442 17323 17329
intro 17330
mp 16444 17331 1797
mp 17179 1797 17332
intro 17333
gen 17334
mp 16446 1797 17335
intro 17336
dne 17337
mp 17168 1797 17338
intro 17339
gen 17340
mp 16449 17159 17341
intro 17342
dne 17343
mp 16441 1797 17344
intro 17345
gen 17346
mp 496 1797 17347
intro 17348
dne 17349
intro 17350
= 456 1324
imp 17352 89
all 17353
imp 17354 89
imp 497 89
imp 381 89
imp 802 17357
spec 204 51 1797
spec 17358 17 17359
imp 771 450
imp 325 17361
all 17362
imp 17363 89
imp 16528 17364
mp 16528 1797 1797
intro 17366
intro 17367
mp 17365 1797 17368
intro 17369
dne 17370
mp 16528 17360 17371
subst 450 17 51 1797 3101
mp 1561 17372 17373
intro 17374
= 456 688
imp 17376 89
all 17377
imp 17378 89
spec 15010 17 1797
mp 17379 17380 1797
mp 1310 17381 1797
mp 3911 17375 17382
intro 17383
imp 17355 1310
imp 1310 17355
imp 17386 89
imp 17385 17387
= 59 16217
imp 17389 89
all 17390
imp 17391 89
imp 17392 732
imp 732 17392
imp 17394 89
imp 17393 17395
imp 17396 89
imp 1390 17397
imp 806 737
all 17399
= 59 161
imp 17401 89
all 17402
imp 17403 89
imp 17404 806
imp 806 17404
imp 17406 89
imp 17405 17407
imp 17408 89
imp 17400 17409
all 17410
spec 1398 5 1797
spec 17411 142 17412
spec 17398 17 17413
mp 16544 1797 1797
intro 17415
intro 17416
mp 16546 1797 17417
intro 17418
dne 17419
spec 16543 1 17420
mp 325 17421 1797
mp 771 17422 1797
subst 325 1 127 17423 1797
mp 1102 1797 17424
intro 17425
dne 17426
intro 17427
intro 17428
gen 17429
mp 332 17414 17430
mp 17385 1797 1797
intro 17432
intro 17433
mp 17388 17431 17434
intro 17435
dne 17436
mp 17355 17437 1797
mp 1310 17384 17438
intro 17439
dne 17440
mp 497 1797 17441
intro 17442
mp 497 1797 1797
intro 17444
mp 17356 17443 17445
intro 17446
dne 17447
intro 17448
* 17 252
= 17450 2006
spec 17353 252 1797
= 1 1324
= 127 208
imp 17454 89
all 17455
spec 213 17 1797
spec 3304 17 3305
spec 16812 17 16813
mp 3302 17459 3310
spec 16724 17 16729
mp 352 17461 16731
mp 16528 17462 17371
mp 455 17460 17463
mp 455 17458 17464
subst 450 17 0 1797 3101
mp 1607 17465 17466
intro 17467
mp 1301 17457 17468
* 127 250
= 1324 17470
* 1324 208
* 17470 208
= 17472 17473
* 16217 208
* 16850 208
= 17475 17476
= 16217 16850
imp 17477 17478
= 16920 236
= 16848 5
imp 17480 17481
all 17482
spec 244 1324 1797
spec 17483 17470 17484
spec 17479 1 17485
* 16217 1
* 16850 1
= 17487 17488
* 16217 142
= 17490 1
* 1137 529
* 17470 127
* 1189 688
= 17494 1
* 3161 688
= 17496 1
= 3442 1
* 163 163
* 161 161
= 17500 1
* 5 260
* 5 17502
* 16850 142
= 1 17504
= 17504 1
* 5 1995
* 17507 127
* 16853 142
= 17509 1
* 1995 127
* 5 17511
* 1329 142
* 17 17513
= 17514 70
* 17 558
= 4981 17516
spec 2320 127 2321
spec 17517 127 17518
refl 17512
law 17520
subst 17515 17511 17502 17519 17521
* 16853 1
* 17 4981
= 17523 17524
spec 2320 1995 2321
spec 17525 127 17526
subst 17510 17512 17503 17522 17527
= 17504 2072
= 16850 1
* 5 163
= 16862 70
refl 17531
law 17533
subst 17532 163 1995 2106 17534
* 1995 5
spec 17517 5 17518
* 163 5
= 16873 265
refl 17538
law 17540
subst 17539 163 1995 2106 17541
= 1 16873
* 161 1
* 142 70
= 17544 17545
spec 16789 5 16790
spec 17546 5 17547
subst 17543 17538 17470 17548 17541
subst 17530 17538 17536 17542 17549
subst 17530 17536 17531 17537 17550
subst 17530 17531 17507 17535 17551
refl 17493
law 17553
subst 17529 17470 17507 17552 17554
subst 17506 17508 17503 17528 17555
subst 17505 17493 17503 17556 17554
* 1995 1995
* 1329 1329
= 17559 1
* 127 1995
* 5 17561
* 142 1329
* 17 17563
= 17564 70
= 17563 1
* 163 127
* 161 142
= 17568 2072
refl 17567
law 17570
subst 17569 163 1995 2106 17571
= 1 17568
spec 17546 127 17547
subst 17573 17567 17561 17574 17571
subst 17566 17567 17511 17572 17575
subst 17566 17511 17502 17519 17576
refl 17562
law 17578
subst 17565 17561 17502 17577 17579
spec 17517 1995 17518
subst 17560 17562 17503 17580 17581
* 1995 163
* 1329 161
= 17584 4981
refl 17583
law 17586
subst 17585 163 1995 2106 17587
* 1 161
= 17500 17589
refl 17499
law 17591
subst 17590 163 1995 2106 17592
subst 17501 17583 17558 17588 17593
subst 17501 17558 17503 17582 17594
subst 17501 17503 17493 17557 17595
= 252 17500
= 1 161
refl 163
law 17599
subst 17598 163 142 1797 17600
subst 3616 142 163 17601 14175
subst 17597 163 142 17602 17592
subst 17498 17499 17493 17596 17603
subst 17497 726 17493 17604 1797
= 4039 17496
refl 16946
law 17607
subst 17606 688 1137 16593 17608
subst 17495 16946 17493 17605 17609
* 17 2034
= 1 17494
* 1334 529
* 127 558
= 5063 17614
spec 16033 127 16034
spec 17615 529 17616
= 17494 4039
refl 17492
law 17619
subst 17618 1137 1334 16202 17620
subst 17495 17613 17611 17617 17621
subst 17612 17492 17611 17622 17620
* 17 1419
* 127 10142
= 17625 456
refl 17624
law 17627
subst 17626 1419 2034 10148 17628
* 127 691
= 17487 17630
spec 16033 529 16034
spec 17631 127 17632
subst 17491 17624 17611 17629 17633
subst 17491 17611 17492 17623 17634
subst 17491 17492 17493 17610 17635
subst 17489 127 208 1797 17636
mp 17474 17486 17637
mp 17471 1797 17638
intro 17639
gen 17640
mp 17456 17469 17641
intro 17642
dne 17643
refl 2006
law 17645
subst 17453 2006 17450 17644 17646
mp 17451 17452 17647
intro 17648
mp 17355 17449 17649
mp 497 17351 17650
mp 16430 1797 17651
intro 17652
gen 17653
mp 14827 1797 17654
intro 17655
dne 17656
intro 17657
= 70 260
imp 17659 89
all 17660
imp 17661 89
imp 14828 89
imp 17662 14828
imp 14828 17662
imp 17665 89
imp 17664 17666
imp 329 1388
all 17668
= 59 726
imp 17670 89
all 17671
imp 17672 89
imp 17673 325
imp 325 17673
imp 17675 89
imp 17674 17676
imp 17677 89
imp 17400 17678
imp 806 15009
all 17680
= 59 1422
imp 17682 89
all 17683
imp 17684 89
imp 17685 806
imp 806 17685
imp 17687 89
imp 17686 17688
imp 17689 89
imp 17681 17690
all 17691
spec 1398 17 1797
spec 17692 17 17693
spec 17679 5 17694
mp 17363 1797 1797
intro 17696
intro 17697
mp 17365 1797 17698
intro 17699
dne 17700
spec 17362 1 17701
mp 329 17702 1797
mp 771 17703 1797
subst 736 1 17 17704 1797
mp 1314 1797 17705
intro 17706
dne 17707
intro 17708
intro 17709
gen 17710
mp 17669 17695 17711
mp 17664 1797 1797
intro 17713
intro 17714
mp 17667 17712 17715
intro 17716
dne 17717
mp 17662 17718 1797
mp 14828 1797 17719
intro 17720
mp 14828 1797 1797
intro 17722
mp 17663 17721 17723
intro 17724
dne 17725
intro 17726
= 70 529
imp 17728 89
all 17729
imp 17730 89
= 456 689
imp 17732 89
all 17733
imp 17734 89
imp 17379 17735
= 558 17
imp 17737 89
all 17738
imp 17739 89
= 558 69
imp 17741 89
all 17742
imp 17743 89
imp 17740 17744
all 17745
spec 1047 5 1797
spec 17746 142 17747
spec 17736 127 17748
mp 17731 17749 1797
subst 505 1189 249 1797 17750
mp 17662 17727 17751
mp 14828 17658 17752
mp 16419 1797 17753
intro 17754
gen 17755
mp 324 1797 17756
intro 17757
dne 17758
intro 17759
mp 325 1797 1797
intro 17761
intro 17762
mp 16392 1797 17763
intro 17764
dne 17765
mp 325 17760 17766
intro 17767
mp 813 1797 1797
intro 17769
intro 17770
mp 16392 1797 17771
intro 17772
dne 17773
mp 813 17768 17774
intro 17775
mp 16393 17776 1797
mp 16408 1797 17777
intro 17778
gen 17779
mp 16395 16397 17780
intro 17781
dne 17782
mp 1473 1797 17783
intro 17784
= 127 861
imp 17786 4684
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
spec 1471 51 1797
= 17 861
= 5 252
imp 17794 89
imp 17793 17795
imp 17796 89
spec 17789 1 1797
= 1 861
refl 861
law 17800
subst 17799 861 51 8446 17801
subst 16644 51 861 17802 1797
mp 17793 1797 17803
= 17 265
= 1 4432
refl 1446
law 17807
subst 17806 1446 5 4437 17808
subst 17805 51 17 17373 17809
subst 1205 69 252 1797 17810
mp 17794 17804 17811
intro 17812
mp 17797 17798 17813
intro 17814
mp 17791 17792 17815
intro 17816
mp 1473 1797 17817
intro 17818
mp 16390 17785 17819
intro 17820
dne 17821
mp 1473 1797 17822
intro 17823
= 127 246
imp 17825 4684
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
spec 1471 0 1797
= 17 246
= 5 861
imp 17833 89
imp 17832 17834
imp 17835 89
spec 17828 51 1797
= 1 246
refl 246
law 17839
subst 17838 246 0 15676 17840
subst 16644 0 246 17841 1797
mp 17832 1797 17842
= 70 17
imp 17844 89
all 17845
imp 17846 89
spec 331 5 1797
spec 102 5 1797
subst 505 0 17 17466 17849
mp 14828 17848 17850
spec 92 5 1797
mp 17847 17851 17852
subst 1205 51 861 17802 17853
mp 17833 17843 17854
intro 17855
mp 17836 17837 17856
intro 17857
mp 17830 17831 17858
intro 17859
mp 1473 1797 17860
intro 17861
mp 1301 17824 17862
intro 17863
dne 17864
intro 17865
intro 17866
gen 17867
gen 17868
intro 17869
imp 1136 1477
spec 17871 1 1797
imp 136 201
imp 635 17873
spec 16377 5 16378
spec 17874 17 17875
mp 618 17876 1797
= 184 412
imp 17878 89
all 17879
imp 17880 89
= 980 6
imp 17882 89
all 17883
imp 17884 89
imp 17885 136
spec 797 5 1797
spec 17886 17 17887
mp 17881 17888 1797
mp 1282 17877 17889
mp 434 17872 17890
intro 17891
gen 17892
mp 16333 17870 17893
intro 17894
gen 17895
intro 17896
gen 17897
mp 16352 16389 17898
mp 16334 16349 17899
mp 1478 16331 17900
intro 17901
spec 331 1 1797
= 533 5
imp 17904 89
all 17905
imp 17906 89
imp 17907 484
imp 17731 17908
spec 854 1 1797
spec 853 127 17910
spec 17909 17 17911
mp 325 17912 1797
mp 1102 17913 1797
mp 329 17903 17914
mp 806 17915 1797
intro 17916
intro 17917
gen 17918
intro 17919
intro 17920
gen 17921
gen 17922
gen 17923
mp 1461 17902 17924
intro 17925
+ 4432 1449
+ 17927 5
= 17928 1
* 0 17
+ 17930 1446
+ 17931 17
= 1 17932
= 17932 42
= 17931 1
spec 3 1 1797
+ 0 55
+ 0 1446
= 17938 2
refl 17937
law 17940
subst 17939 55 1 4370 17941
= 17931 4374
spec 49 5 1797
refl 1450
law 17945
subst 17943 1449 0 17944 17946
subst 17935 17937 2 17942 17947
subst 17935 2 1 17936 17948
refl 1451
law 17950
subst 17934 1450 1 17949 17951
subst 17933 1451 13 17952 17951
= 17928 13
= 17927 1
+ 5 0
add0 5
law 17957
+ 5 48
+ 17 1449
= 17960 25
spec 49 1 1797
refl 17959
law 17963
subst 17961 48 0 17962 17964
+ 1 1449
= 17927 17966
refl 1447
law 17968
subst 17967 1446 5 4437 17969
subst 17955 17959 17956 17965 17970
subst 17955 17956 5 17958 17971
refl 1448
law 17973
subst 17954 1447 5 17972 17974
subst 17929 8 13 2872 17975
subst 17929 13 1451 17953 17976
gen 17977
gen 17978
mp 1454 17926 17979
intro 17980
+ 10142 1419
* 17982 17
+ 10141 15606
* 17984 5
+ 17983 17985
* 529 1991
* 688 1990
+ 17987 17988
+ 17986 17989
= 17990 1
* 1 1329
* 1 2142
* 1 2034
* 5 1329
* 5 2142
* 5 2034
+ 17996 17997
+ 16065 17998
+ 17995 17999
+ 17994 18000
+ 17993 18001
+ 15948 18002
+ 17992 18003
* 17984 17
* 17982 5
+ 18005 18006
* 688 1991
* 529 1990
+ 18008 18009
+ 18007 18010
= 1 18011
= 18011 1
+ 16065 17996
+ 17994 18014
+ 17992 18015
+ 17995 17997
+ 17993 18017
+ 15948 18018
+ 18016 18019
* 17 9751
+ 16267 18021
+ 17120 18022
+ 17997 18023
* 5 9751
* 17 9752
+ 17611 18026
+ 18025 18027
+ 16218 18028
+ 18024 18029
= 18030 1
+ 18015 18019
+ 17992 18032
+ 18023 18029
+ 17997 18034
+ 17997 1
= 18035 18036
= 18034 1
+ 17993 18000
+ 15948 18039
+ 17994 18040
+ 18021 18026
+ 16267 18042
+ 17611 18043
+ 18025 18044
+ 16218 18045
+ 17120 18046
= 18047 1
+ 17994 18039
+ 15948 18049
+ 17120 18045
+ 16218 18051
= 18052 16220
+ 18025 1
+ 17120 18054
+ 17120 1
+ 18025 18056
= 18055 18057
* 17 9915
+ 18059 8
+ 18059 1
+ 5 18061
= 18060 18062
all 18063
spec 34 17994 1797
spec 18064 17993 18065
spec 18058 18000 18066
refl 18050
law 18068
subst 18053 18049 18002 18067 18069
+ 17120 16220
+ 16218 18056
= 18071 18072
spec 18064 15948 18065
spec 18073 18039 18074
subst 18048 18050 18003 18070 18075
+ 18014 18019
+ 17994 18077
+ 18022 18029
+ 17120 18079
= 18080 18056
= 18079 1
+ 17995 17998
+ 17993 18083
+ 15948 18084
+ 16065 18085
+ 17611 18042
+ 18025 18087
+ 16218 18088
+ 16267 18089
= 18090 1
+ 16065 18084
+ 15948 18092
+ 16267 18088
+ 16218 18094
= 18095 16220
= 18094 1
+ 16065 18083
+ 17993 18098
+ 16267 18087
+ 18025 18100
= 18101 18054
+ 17611 1
+ 16267 18103
+ 17611 16269
= 18104 18105
* 127 16848
+ 18107 8
+ 18107 1
+ 5 18109
= 18108 18110
all 18111
spec 34 16065 1797
spec 18112 17995 18113
spec 18106 17998 18114
refl 18099
law 18116
subst 18102 18098 18000 18115 18117
+ 16267 18054
+ 18025 16269
= 18119 18120
spec 18112 17993 18113
spec 18121 18083 18122
subst 18097 18099 18039 18118 18123
refl 18093
law 18125
subst 18096 18092 18039 18124 18126
+ 16267 16220
+ 16218 16269
= 18128 18129
spec 18112 15948 18113
spec 18130 18084 18131
subst 18091 18093 18040 18127 18132
+ 17996 18019
+ 16065 18134
+ 18021 18029
+ 16267 18136
= 18137 16269
= 18136 1
+ 17996 18018
+ 15948 18140
+ 18021 18028
+ 16218 18142
= 18143 16220
= 18142 1
+ 17996 18017
+ 17993 18146
+ 18021 18027
+ 18025 18148
= 18149 18054
+ 18021 18103
+ 18021 1
+ 17611 18152
= 18151 18153
* 127 9836
+ 18155 8
+ 18155 1
+ 5 18157
= 18156 18158
all 18159
spec 34 17996 1797
spec 18160 17995 18161
spec 18154 17997 18162
refl 18147
law 18164
subst 18150 18146 18083 18163 18165
+ 18021 18054
+ 18025 18152
= 18167 18168
spec 18160 17993 18161
spec 18169 18017 18170
subst 18145 18147 18084 18166 18171
refl 18141
law 18173
subst 18144 18140 18084 18172 18174
+ 18021 16220
+ 16218 18152
= 18176 18177
spec 18160 15948 18161
spec 18178 18018 18179
subst 18139 18141 18085 18175 18180
refl 18135
law 18182
subst 18138 18134 18085 18181 18183
+ 18022 1
+ 16267 18152
= 18185 18186
+ 18107 5
+ 18188 1
= 18189 18108
all 18190
spec 23 16065 1797
spec 18191 17996 18192
spec 18187 18019 18193
subst 18082 18135 18086 18184 18194
subst 18082 18086 18040 18133 18195
refl 18078
law 18197
subst 18081 18077 18040 18196 18198
+ 18023 1
+ 17120 18185
= 18200 18201
+ 18059 5
+ 18203 1
= 18204 18060
all 18205
spec 23 17994 1797
spec 18206 18014 18207
spec 18202 18019 18208
subst 18038 18078 18041 18199 18209
subst 18038 18041 18003 18076 18210
refl 18033
law 18212
subst 18037 18032 18003 18211 18213
+ 18024 1
+ 17997 18200
= 18215 18216
+ 18026 5
+ 18218 1
+ 18026 8
= 18219 18220
all 18221
spec 23 17992 1797
spec 18222 18015 18223
spec 18217 18019 18224
subst 18031 18033 18004 18214 18225
+ 18016 1437
+ 18024 18010
= 18228 18215
= 18010 1
+ 15948 17997
+ 17993 17995
+ 18231 18232
+ 16218 18026
+ 18025 17611
+ 18234 18235
= 18236 1
+ 17997 18232
+ 15948 18238
+ 18026 18235
+ 16218 18240
= 18241 16220
= 18240 1
+ 17997 17995
+ 17993 18244
+ 18026 17611
+ 18025 18246
= 18247 18054
+ 18026 1
+ 1 18026
= 18249 18250
spec 15 17997 1797
spec 18251 17995 18252
refl 18245
law 18254
subst 18248 18244 18017 18253 18255
+ 18026 18054
+ 18025 18249
= 18257 18258
* 127 9915
+ 18260 8
+ 18260 1
+ 5 18262
= 18261 18263
all 18264
spec 34 17997 1797
spec 18265 17993 18266
spec 18259 17995 18267
subst 18243 18245 18018 18256 18268
refl 18239
law 18270
subst 18242 18238 18018 18269 18271
+ 18234 1
+ 16218 18249
= 18273 18274
* 17 16848
+ 18276 5
+ 18277 1
+ 18276 8
= 18278 18279
all 18280
spec 23 15948 1797
spec 18281 17997 18282
spec 18275 18232 18283
subst 18237 18239 18019 18272 18284
+ 18231 1436
+ 18234 18009
= 18287 18273
= 18009 1
* 142 2003
* 529 2007
= 18291 1
* 142 263
* 142 1994
+ 18293 18294
* 529 2006
* 529 1334
+ 18296 18297
= 18298 1
+ 17993 18294
+ 18025 18297
= 18301 18054
= 18297 1
* 5 161
= 17624 70
refl 18304
law 18306
subst 18305 161 1329 16271 18307
* 2006 17
spec 17125 17 17126
* 556 17
* 1422 127
= 18312 263
refl 18311
law 18314
subst 18313 556 2006 17129 18315
= 1 18312
= 3121 15937
spec 16883 5 16884
spec 18318 17 18319
subst 18317 18311 18294 18320 18315
subst 18303 18311 18309 18316 18321
subst 18303 18309 18304 18310 18322
subst 18303 18304 17995 18308 18323
refl 18300
law 18325
subst 18302 18294 17995 18324 18326
+ 1 18297
= 18298 18328
= 18296 1
* 1 1189
* 5 10141
= 18332 59
refl 18331
law 18334
subst 18333 1189 2142 10156 18335
* 2072 127
* 4090 1
* 5 533
= 18338 18339
spec 85 142 2304
spec 18340 127 18341
* 558 127
* 530 142
= 18344 2072
spec 10154 1 10155
refl 18343
law 18347
subst 18345 558 2072 18346 18348
= 1 18344
spec 16883 1 16884
spec 16788 127 18351
subst 18350 18343 18293 18352 18348
subst 18330 18343 18337 18349 18353
subst 18330 18337 18331 18342 18354
subst 18330 18331 17993 18336 18355
refl 18295
law 18357
subst 18329 18293 17993 18356 18358
subst 18299 18300 18232 18327 18359
* 529 2021
+ 18296 533
= 18361 18362
spec 9351 263 9352
spec 18363 1994 18364
subst 18292 18295 18232 18360 18365
= 18009 533
refl 1436
law 18368
subst 18367 1428 2003 2088 18369
subst 18289 18290 18232 18366 18370
refl 18286
law 18372
subst 18288 1436 18232 18371 18373
+ 1 18009
= 18010 18375
= 18008 1
* 529 2002
* 688 2005
= 18379 1
* 529 1995
+ 15961 18381
* 688 1329
+ 15962 18383
= 18384 1
+ 15948 18381
+ 16218 18383
= 18387 16220
= 18383 1
* 5 1419
* 17 10142
= 18391 70
refl 18390
law 18393
subst 18392 1419 2034 10148 18394
* 4090 127
spec 16128 127 16129
* 530 127
* 3130 142
= 18399 2072
refl 18398
law 18401
subst 18400 530 4090 4128 18402
= 1 18399
spec 16139 127 16140
subst 18404 18398 18381 18405 18402
subst 18389 18398 18396 18403 18406
subst 18389 18396 18390 18397 18407
subst 18389 18390 17997 18395 18408
refl 18386
law 18410
subst 18388 18381 17997 18409 18411
+ 1 18383
= 18384 18413
refl 18382
law 18415
subst 18414 15961 15948 15997 18416
subst 18385 18386 18231 18412 18417
* 688 2014
+ 15962 691
= 18419 18420
spec 13339 265 13340
spec 18421 1995 18422
subst 18380 18382 18231 18418 18423
= 18008 691
refl 1435
law 18426
subst 18425 1426 2002 2111 18427
subst 18377 18378 18231 18424 18428
refl 1437
law 18430
subst 18376 1435 18231 18429 18431
subst 18230 18286 18233 18374 18432
subst 18230 18233 18019 18285 18433
refl 18227
law 18435
subst 18229 1437 18019 18434 18436
+ 1 18010
= 18011 18438
= 18007 1
+ 17992 17994
+ 18014 18441
+ 17997 17120
+ 18022 18443
= 18444 1
+ 17994 17996
+ 17992 18446
+ 16065 18447
+ 17120 18021
+ 17997 18449
+ 16267 18450
= 18451 1
+ 16065 18446
+ 17992 18453
+ 16267 18449
+ 17997 18455
= 18456 18036
+ 16267 18056
+ 17120 16269
= 18458 18459
spec 18112 17994 18113
spec 18460 17996 18461
refl 18454
law 18463
subst 18457 18453 18015 18462 18464
+ 16267 18036
+ 17997 16269
= 18466 18467
spec 18112 17992 18113
spec 18468 18446 18469
subst 18452 18454 18016 18465 18470
+ 17996 18441
+ 16065 18472
+ 18021 18443
+ 16267 18474
= 18475 16269
= 18474 1
+ 17996 17994
+ 17992 18478
+ 18021 17120
+ 17997 18480
= 18481 18036
+ 1 18021
= 18152 18483
spec 15 17996 1797
spec 18484 17994 18485
refl 18479
law 18487
subst 18482 18478 18446 18486 18488
+ 18021 18036
+ 17997 18152
= 18490 18491
spec 18160 17992 18161
spec 18492 17994 18493
subst 18477 18479 18447 18489 18494
refl 18473
law 18496
subst 18476 18472 18447 18495 18497
spec 18187 18441 18193
subst 18445 18473 18448 18498 18499
subst 18445 18448 18016 18471 18500
+ 18014 1433
+ 18022 18006
= 18503 18185
= 18006 1
+ 1329 2034
* 18506 1
+ 2034 9752
* 18508 5
= 18509 1
+ 4981 4986
* 9752 5
+ 4985 18512
= 18513 1
+ 17992 4986
+ 17997 18512
= 18516 18036
= 18512 1
* 127 4012
* 142 4019
= 18520 1
* 263 529
spec 16776 529 16777
* 456 529
= 16844 4039
refl 18524
law 18526
subst 18525 456 263 2075 18527
= 1 16844
spec 16032 529 16791
subst 18529 18524 18519 18530 18527
subst 18521 18524 18522 18528 18531
subst 18521 18522 17994 18523 18532
* 142 689
= 18534 558
refl 16869
law 18536
subst 18535 533 4012 4042 18537
spec 16972 1 16973
subst 18518 16869 18519 18538 18539
subst 18518 18519 17994 18533 18540
refl 18515
law 18542
subst 18517 4986 17994 18541 18543
+ 1 18512
= 18513 18545
= 4985 1
* 17 2072
* 127 4090
= 18549 1
* 265 142
spec 16021 142 16022
* 70 142
* 163 529
= 18554 4012
refl 18553
law 18556
subst 18555 70 265 2100 18557
= 1 18554
spec 2319 142 16035
subst 18559 18553 18548 18560 18557
subst 18550 18553 18551 18558 18561
subst 18550 18551 17992 18552 18562
* 127 530
= 18564 456
refl 17516
law 18566
subst 18565 558 2072 18346 18567
spec 16870 1 16871
subst 18547 17516 18548 18568 18569
subst 18547 18548 17992 18563 18570
refl 18511
law 18572
subst 18546 4981 17992 18571 18573
subst 18514 18515 18441 18544 18574
* 18508 1
+ 4986 9912
= 18576 18577
+ 9752 5
* 18579 1
+ 9912 59
= 18580 18581
all 18582
spec 80 1329 1797
spec 18583 2034 18584
spec 18578 1 18585
subst 18510 18511 18441 18575 18586
= 18006 64
= 17982 1
+ 2034 1329
+ 1 9752
= 9883 18591
spec 15 2034 1797
spec 18592 1329 18593
+ 2034 161
+ 9752 1419
= 18596 9883
refl 18595
law 18598
subst 18597 161 1329 16271 18599
= 17982 16275
refl 1420
law 18602
subst 18601 1419 2034 10148 18603
subst 18589 18595 18590 18600 18604
subst 18589 18590 18506 18594 18605
refl 1433
law 18607
subst 18588 1420 18506 18606 18608
subst 18505 18507 18441 18587 18609
refl 18502
law 18611
subst 18504 1433 18441 18610 18612
+ 1 18006
= 18007 18614
= 18005 1
+ 1324 2142
* 18617 5
+ 16217 9751
* 18619 17
= 18620 1
* 1324 5
+ 18622 5062
* 16217 17
* 9751 17
+ 18624 18625
= 18626 1
+ 16065 5062
+ 16267 18625
= 18629 16269
= 18625 1
* 127 2006
* 142 1324
= 18633 1
* 1995 142
spec 17517 142 17518
* 163 142
* 161 529
= 18638 4012
refl 18637
law 18640
subst 18639 163 1995 2106 18641
= 1 18638
spec 17546 142 17547
subst 18643 18637 18632 18644 18641
subst 18634 18637 18635 18642 18645
subst 18634 18635 17996 18636 18646
* 127 556
* 142 1422
= 18649 558
refl 18648
law 18651
subst 18650 556 2006 17129 18652
* 142 533
= 9991 18654
spec 16789 142 16790
spec 18655 5 18656
subst 18631 18648 18632 18653 18657
subst 18631 18632 17996 18647 18658
refl 18628
law 18660
subst 18630 5062 17996 18659 18661
+ 1 18625
= 18626 18663
= 18624 1
* 17 530
* 127 3130
= 18667 456
refl 18666
law 18669
subst 18668 530 4090 4128 18670
spec 17631 5 17632
subst 18665 18666 16072 18671 18672
subst 18665 16072 16065 16097 18673
refl 18623
law 18675
subst 18664 18622 16065 18674 18676
subst 18627 18628 18014 18662 18677
* 18619 1
+ 17487 9991
= 18679 18680
+ 16848 5
* 18682 1
* 16848 1
+ 18684 59
= 18683 18685
all 18686
spec 80 1324 1797
spec 18687 2142 18688
spec 18681 5 18689
subst 18621 18623 18014 18678 18690
= 18005 265
= 17984 1
+ 2142 1324
+ 1 9751
= 9825 18695
spec 15 2142 1797
spec 18696 1324 18697
+ 2142 1422
+ 9751 15606
= 18700 9825
refl 18699
law 18702
subst 18701 1422 1324 15967 18703
+ 1 15606
= 17984 18705
refl 1423
law 18707
subst 18706 1189 2142 10156 18708
subst 18693 18699 18694 18704 18709
subst 18693 18694 18617 18698 18710
refl 1432
law 18712
subst 18692 1423 18617 18711 18713
subst 18616 18618 18014 18691 18714
refl 1434
law 18716
subst 18615 1432 18014 18715 18717
subst 18440 18502 18442 18613 18718
subst 18440 18442 18016 18501 18719
refl 1438
law 18721
subst 18439 1434 18016 18720 18722
subst 18013 18227 18020 18437 18723
subst 18013 18020 18004 18226 18724
subst 18012 1438 18004 18725 18722
+ 18019 18016
+ 18029 18024
= 18728 1
+ 17992 18002
+ 15948 18730
+ 16218 18036
+ 17997 16220
= 18732 18733
+ 18276 1
+ 5 18735
= 18279 18736
all 18737
spec 34 15948 1797
spec 18738 17992 18739
spec 18734 18002 18740
+ 18018 18016
+ 15948 18742
+ 18028 18024
+ 16218 18744
= 18745 16220
= 18744 1
+ 17992 18001
+ 17993 18748
+ 18025 18036
+ 17997 18054
= 18750 18751
* 17 9836
+ 18753 8
+ 18753 1
+ 5 18755
= 18754 18756
all 18757
spec 34 17993 1797
spec 18758 17992 18759
spec 18752 18001 18760
+ 18017 18016
+ 17993 18762
+ 18027 18024
+ 18025 18764
= 18765 18054
= 18764 1
+ 17994 17999
+ 17992 18768
+ 17995 18769
+ 17120 18043
+ 17997 18771
+ 17611 18772
= 18773 1
+ 17995 18768
+ 17992 18775
+ 17611 18771
+ 17997 18777
= 18778 18036
+ 17611 18056
+ 17120 18103
= 18780 18781
* 127 9752
+ 18783 8
+ 18783 1
+ 5 18785
= 18784 18786
all 18787
spec 34 17995 1797
spec 18788 17994 18789
spec 18782 17999 18790
refl 18776
law 18792
subst 18779 18775 18001 18791 18793
+ 17611 18036
+ 17997 18103
= 18795 18796
spec 18788 17992 18789
spec 18797 18768 18798
subst 18774 18776 18748 18794 18799
+ 17997 18016
+ 17995 18801
+ 18026 18024
+ 17611 18803
= 18804 18103
= 18803 1
+ 17997 18015
+ 17992 18807
+ 18026 18023
+ 17997 18809
= 18810 18036
= 18809 1
+ 17997 18014
+ 17994 18813
+ 18026 18022
+ 17120 18815
= 18816 18056
= 18815 1
+ 17997 17996
+ 16065 18819
+ 18026 18021
+ 16267 18821
= 18822 16269
spec 18251 17996 18252
refl 18820
law 18825
subst 18823 18819 17998 18824 18826
+ 18026 16269
+ 16267 18249
= 18828 18829
spec 18265 16065 18266
spec 18830 17996 18831
subst 18818 18820 17999 18827 18832
refl 18814
law 18834
subst 18817 18813 17999 18833 18835
+ 18026 18056
+ 17120 18249
= 18837 18838
spec 18265 17994 18266
spec 18839 18014 18840
subst 18812 18814 18768 18836 18841
refl 18808
law 18843
subst 18811 18807 18768 18842 18844
+ 18026 18036
+ 17997 18249
= 18846 18847
spec 18265 17992 18266
spec 18848 18015 18849
subst 18806 18808 18769 18845 18850
refl 18802
law 18852
subst 18805 18801 18769 18851 18853
+ 18027 1
+ 17611 18249
= 18855 18856
+ 18783 5
+ 18858 1
= 18859 18784
all 18860
spec 23 17995 1797
spec 18861 17997 18862
spec 18857 18016 18863
subst 18767 18802 18770 18854 18864
subst 18767 18770 18748 18800 18865
refl 18763
law 18867
subst 18766 18762 18748 18866 18868
+ 18028 1
+ 18025 18855
= 18870 18871
+ 18753 5
+ 18873 1
= 18874 18754
all 18875
spec 23 17993 1797
spec 18876 18017 18877
spec 18872 18016 18878
subst 18747 18763 18749 18869 18879
subst 18747 18749 18730 18761 18880
refl 18743
law 18882
subst 18746 18742 18730 18881 18883
+ 18029 1
+ 16218 18870
= 18885 18886
spec 18281 18018 18282
spec 18887 18016 18888
subst 18729 18743 18731 18884 18889
subst 18729 18731 18004 18741 18890
+ 18019 1430
+ 18029 17989
= 18893 18885
= 17989 1
+ 17992 17996
+ 17994 16065
+ 18896 18897
+ 17997 18021
+ 17120 16267
+ 18899 18900
= 18901 1
+ 17996 18897
+ 17992 18903
+ 18021 18900
+ 17997 18905
= 18906 18036
= 18905 1
+ 17996 16065
+ 17994 18909
+ 18021 16267
+ 17120 18911
= 18912 18056
spec 18484 16065 18485
refl 18910
law 18915
subst 18913 18909 18014 18914 18916
+ 18021 18056
+ 17120 18152
= 18918 18919
spec 18160 17994 18161
spec 18920 16065 18921
subst 18908 18910 18015 18917 18922
refl 18904
law 18924
subst 18907 18903 18015 18923 18925
+ 18899 1
= 18927 18491
spec 18222 17996 18223
spec 18928 18897 18929
subst 18902 18904 18016 18926 18930
+ 18896 1429
+ 18899 17988
= 18933 18927
= 17988 1
* 529 2003
* 688 2007
= 18937 1
* 529 263
+ 18939 16116
* 688 2006
+ 18941 16117
= 18942 1
+ 17994 16116
+ 17120 16117
= 18945 18056
refl 18944
law 18947
subst 18946 16116 16065 16145 18948
+ 1 16117
= 18942 18950
= 18941 1
* 1 1419
= 17135 59
refl 18953
law 18955
subst 18954 1419 2034 10148 18956
* 4012 127
spec 15974 127 15975
* 533 127
* 689 142
= 18961 2072
refl 18960
law 18963
subst 18962 533 4012 4042 18964
= 1 18961
spec 15986 127 15992
subst 18966 18960 18939 18967 18964
subst 18952 18960 18958 18965 18968
subst 18952 18958 18953 18959 18969
subst 18952 18953 17994 18957 18970
refl 18940
law 18972
subst 18951 18939 17994 18971 18973
subst 18943 18944 18897 18949 18974
* 688 2021
+ 18941 691
= 18976 18977
spec 13339 263 13340
spec 18978 1994 18979
subst 18938 18940 18897 18975 18980
= 17988 691
refl 1429
law 18983
subst 18982 1428 2003 2088 18984
subst 18935 18936 18897 18981 18985
refl 18932
law 18987
subst 18934 1429 18897 18986 18988
+ 1 17988
= 17989 18990
= 17987 1
* 142 2002
* 529 2005
= 18994 1
* 142 265
* 142 1995
+ 18996 18997
* 529 1329
+ 18381 18999
= 19000 1
+ 17992 18997
+ 17997 18999
= 19003 18036
= 18999 1
* 5 1189
* 17 10141
= 19007 70
refl 19006
law 19009
subst 19008 1189 2142 10156 19010
* 2006 127
spec 17125 127 17126
* 556 127
* 1422 142
= 19015 2072
refl 19014
law 19017
subst 19016 556 2006 17129 19018
= 1 19015
spec 18318 127 18319
subst 19020 19014 18997 19021 19018
subst 19005 19014 19012 19019 19022
subst 19005 19012 19006 19013 19023
subst 19005 19006 17996 19011 19024
refl 19002
law 19026
subst 19004 18997 17996 19025 19027
+ 1 18999
= 19000 19029
= 18381 1
= 18390 59
refl 17589
law 19033
subst 19032 161 1329 16271 19034
* 2072 17
spec 18340 17 18341
* 558 17
= 18398 263
refl 19038
law 19040
subst 19039 558 2072 18346 19041
= 1 18398
spec 16788 17 18351
subst 19043 19038 18996 19044 19041
subst 19031 19038 19036 19042 19045
subst 19031 19036 17589 19037 19046
subst 19031 17589 17992 19035 19047
refl 18998
law 19049
subst 19030 18996 17992 19048 19050
subst 19001 19002 18896 19028 19051
* 529 2014
+ 18381 533
= 19053 19054
spec 9351 265 9352
spec 19055 1995 19056
subst 18995 18998 18896 19052 19057
= 17987 533
refl 1427
law 19060
subst 19059 1426 2002 2111 19061
subst 18992 18993 18896 19058 19062
refl 1430
law 19064
subst 18991 1427 18896 19063 19065
subst 18895 18932 18898 18989 19066
subst 18895 18898 18016 18931 19067
refl 18892
law 19069
subst 18894 1430 18016 19068 19070
+ 1 17989
= 17990 19072
= 17986 1
+ 15948 17993
+ 18017 19075
+ 16218 18025
+ 18027 19077
= 19078 1
+ 17993 17997
+ 15948 19080
+ 17995 19081
+ 18025 18026
+ 16218 19083
+ 17611 19084
= 19085 1
+ 17995 19080
+ 15948 19087
+ 17611 19083
+ 16218 19089
= 19090 16220
+ 17611 18054
+ 18025 18103
= 19092 19093
spec 18788 17993 18789
spec 19094 17997 19095
refl 19088
law 19097
subst 19091 19087 18018 19096 19098
+ 17611 16220
+ 16218 18103
= 19100 19101
spec 18788 15948 18789
spec 19102 19080 19103
subst 19086 19088 18019 19099 19104
+ 17997 19075
+ 17995 19106
+ 18026 19077
+ 17611 19108
= 19109 18103
= 19108 1
+ 17997 17993
+ 15948 19112
+ 18026 18025
+ 16218 19114
= 19115 16220
spec 18251 17993 18252
refl 19113
law 19118
subst 19116 19112 19080 19117 19119
+ 18026 16220
= 19121 18274
spec 18265 15948 18266
spec 19122 17993 19123
subst 19111 19113 19081 19120 19124
refl 19107
law 19126
subst 19110 19106 19081 19125 19127
spec 18857 19075 18863
subst 19079 19107 19082 19128 19129
subst 19079 19082 18019 19105 19130
+ 18017 1424
+ 18027 17985
= 19133 18855
= 17985 1
* 18617 1
* 18619 5
= 19137 1
+ 17123 5063
* 16217 5
* 9751 5
+ 19140 19141
= 19142 1
+ 15948 5063
+ 16218 19141
= 19145 16220
= 19141 1
* 127 2072
* 142 4090
= 19149 1
* 263 142
spec 16776 142 16777
* 456 142
* 556 529
= 19154 4012
refl 19153
law 19156
subst 19155 456 263 2075 19157
= 1 19154
spec 16032 142 16791
subst 19159 19153 19148 19160 19157
subst 19150 19153 19151 19158 19161
subst 19150 19151 17993 19152 19162
* 142 530
= 19164 558
refl 17614
law 19166
subst 19165 558 2072 18346 19167
spec 18655 1 18656
subst 19147 17614 19148 19168 19169
subst 19147 19148 17993 19163 19170
refl 19144
law 19172
subst 19146 5063 17993 19171 19173
+ 1 19141
= 19142 19175
= 19140 1
* 127 689
= 19178 456
refl 17124
law 19180
subst 19179 533 4012 4042 19181
spec 17631 1 17632
subst 19177 17124 16012 19182 19183
subst 19177 16012 15948 16039 19184
refl 19139
law 19186
subst 19176 17123 15948 19185 19187
subst 19143 19144 19075 19174 19188
spec 18681 1 18689
subst 19138 19139 19075 19189 19190
= 17985 64
refl 1424
law 19193
subst 19192 1423 18617 18711 19194
subst 19135 19136 19075 19191 19195
refl 19132
law 19197
subst 19134 1424 19075 19196 19198
+ 1 17985
= 17986 19200
= 17983 1
* 18506 5
* 18508 17
= 19204 1
* 1329 5
+ 19206 4985
* 2034 17
* 9752 17
+ 19208 19209
= 19210 1
+ 17995 4985
+ 17611 19209
= 19213 18103
= 19209 1
* 142 4095
= 19216 1
* 1995 529
spec 17517 529 17518
* 161 688
= 19220 4039
refl 18554
law 19222
subst 19221 163 1995 2106 19223
= 1 19220
spec 17546 529 17547
subst 19225 18554 18549 19226 19223
subst 19217 18554 19218 19224 19227
subst 19217 19218 17997 19219 19228
* 142 3130
= 19230 558
refl 18564
law 19232
subst 19231 530 4090 4128 19233
spec 16972 5 16973
subst 19215 18564 18549 19234 19235
subst 19215 18549 17997 19229 19236
refl 19212
law 19238
subst 19214 4985 17997 19237 19239
+ 1 19209
= 19210 19241
= 19208 1
* 17 2006
* 127 1324
= 19245 1
* 1994 142
spec 16081 142 16082
* 69 142
= 17492 4012
refl 19249
law 19251
subst 19250 69 1994 2083 19252
= 1 17492
spec 16092 142 16093
subst 19254 19249 19244 19255 19252
subst 19246 19249 19247 19253 19256
subst 19246 19247 17995 19248 19257
* 17 556
* 127 1422
= 19260 456
refl 19259
law 19262
subst 19261 556 2006 17129 19263
spec 16870 5 16871
subst 19243 19259 19244 19264 19265
subst 19243 19244 17995 19258 19266
refl 19207
law 19268
subst 19242 19206 17995 19267 19269
subst 19211 19212 18017 19240 19270
spec 18578 5 18585
subst 19205 19207 18017 19271 19272
= 17983 265
refl 1421
law 19275
subst 19274 1420 18506 18606 19276
subst 19202 19203 18017 19273 19277
refl 1425
law 19279
subst 19201 1421 18017 19278 19280
subst 19074 19132 19076 19199 19281
subst 19074 19076 18019 19131 19282
refl 1431
law 19284
subst 19073 1425 18019 19283 19285
subst 17991 18892 18727 19071 19286
subst 17991 18727 18004 18891 19287
subst 17991 18004 1438 18726 19288
gen 19289
gen 19290
gen 19291
gen 19292
gen 19293
gen 19294
mp 1445 17981 19295
intro 19296
imp 736 1388
spec 19298 1 1797
* 250 1
= 19300 726
imp 19301 89
all 19302
imp 19303 89
spec 1401 1 1797
spec 1400 127 19305
= 19300 727
imp 19307 89
all 19308
imp 19309 89
= 19300 260
imp 19311 89
all 19312
imp 19313 89
= 788 5
imp 19315 89
all 19316
imp 19317 89
= 788 7451
imp 19319 89
all 19320
imp 19321 89
= 788 3442
imp 19323 89
all 19324
imp 19325 89
imp 19322 19326
imp 19318 19327
= 16840 5
imp 19329 89
all 19330
imp 19331 89
= 16840 18
imp 19333 89
all 19334
imp 19335 89
= 16840 17
imp 19337 89
all 19338
imp 19339 89
imp 19336 19340
imp 19332 19341
all 19342
spec 514 252 1797
spec 19343 260 19344
spec 19328 249 19345
spec 794 1 1797
spec 793 17 19347
mp 329 19348 1797
mp 19314 19346 19349
= 1 727
refl 261
law 19352
subst 19351 261 250 1797 19353
spec 793 5 19347
mp 806 19355 1797
subst 19318 250 261 19354 19356
mp 19310 19350 19357
mp 19304 19306 19358
mp 325 19299 19359
mp 329 19360 1797
intro 19361
intro 19362
gen 19363
intro 19364
intro 19365
gen 19366
gen 19367
gen 19368
mp 1418 19297 19369
intro 19370
= 19300 249
imp 19372 89
all 19373
imp 19374 89
spec 1400 5 19305
imp 19318 19322
imp 19326 19377
imp 19332 19336
imp 19340 19379
all 19380
spec 1406 252 1797
spec 19381 260 19382
spec 19378 249 19383
spec 793 127 19347
mp 1271 1797 17763
intro 19386
dne 19387
mp 325 19385 19388
mp 19304 19384 19389
mp 1269 1797 1797
intro 19391
intro 19392
mp 1271 1797 19393
intro 19394
dne 19395
mp 329 1797 1797
intro 19397
intro 19398
mp 1268 19396 19399
intro 19400
dne 19401
mp 329 19348 19402
mp 19314 19390 19403
subst 19318 261 250 1797 19404
mp 19375 19376 19405
intro 19406
intro 19407
gen 19408
gen 19409
gen 19410
gen 19411
mp 1413 19371 19412
intro 19413
= 558 588
imp 19415 89
all 19416
imp 19417 89
= 533 4009
imp 19419 89
all 19420
imp 19421 89
= 16046 588
spec 19420 8 1797
* 529 18
= 19425 1
+ 1422 530
= 19427 1
= 542 143
refl 568
law 19430
subst 19429 558 17 1797 19431
+ 1 530
= 19427 19433
refl 16047
law 19435
subst 19434 556 127 1797 19436
subst 19428 568 588 19432 19437
* 529 25
+ 1422 533
= 19439 19440
spec 9351 5 9352
spec 19441 1 19442
subst 19426 16047 588 19438 19443
mp 19423 19424 19444
intro 19445
mp 19422 1797 19446
intro 19447
gen 19448
mp 17739 1797 19449
intro 19450
dne 19451
mp 19418 1797 19452
intro 19453
gen 19454
mp 496 1797 19455
intro 19456
dne 19457
intro 19458
intro 19459
gen 19460
gen 19461
gen 19462
mp 1407 19414 19463
intro 19464
imp 618 1401
all 19466
all 19467
imp 16342 1401
spec 19467 208 1797
spec 19469 1 19470
mp 16338 19471 16346
gen 19472
intro 19473
all 19469
imp 19467 19475
all 19476
imp 16356 1401
all 19478
ind 19467
mp 19479 19480 16388
imp 813 1007
imp 19482 89
imp 19483 89
all 19484
spec 1039 5 1797
mp 924 19486 1797
= 533 142
imp 19488 89
all 19489
imp 19490 89
= 691 5
imp 19492 89
all 19493
imp 19494 89
* 1189 1
= 19496 556
imp 19497 89
all 19498
imp 19499 89
imp 505 19500
all 3195
spec 1299 17 1797
spec 19502 5 19503
spec 19501 1 19504
= 16840 250
imp 19506 89
all 19507
imp 19508 89
imp 19509 505
= 184 529
imp 19511 89
all 19512
imp 19513 89
imp 4284 1401
spec 19515 5 1797
= 7 1189
imp 19517 89
all 19518
imp 19519 89
= 25 17
imp 19521 89
all 19522
imp 19523 89
s 8417
+ 19525 1
= 19526 556
imp 19527 89
all 19528
imp 19529 89
imp 136 19530
imp 455 19531
imp 16499 19532
all 16512
spec 16537 17 16538
spec 19534 5 19535
spec 19533 5 19536
mp 16528 19537 17371
= 0 5
imp 19539 89
= 2 17
imp 19541 89
all 19542
imp 19543 89
spec 16555 5 16556
spec 112 5 1797
mp 19544 19545 19546
= 529 1
= 1137 1
* 17 0
mul0 17
law 19551
= 456 16564
refl 19550
law 19554
subst 19553 0 5 3258 19555
subst 19549 19550 0 19552 19556
= 1 1137
refl 69
law 19559
subst 19558 69 142 1797 19560
subst 19548 69 0 19557 19561
mp 3119 1797 19562
intro 19563
subst 206 0 5 1797 16598
mp 306 19564 19565
intro 19566
mp 19540 19547 19567
mp 279 19538 19568
spec 107 5 1797
mp 19524 19569 19570
subst 19520 1446 5 4437 19571
subst 16374 69 142 1797 19572
mp 19514 19516 19573
spec 19510 1 19574
* 260 249
* 19576 1
* 260 250
= 19577 19578
imp 19579 89
all 19580
imp 19581 89
= 249 0
imp 19583 89
= 260 0
imp 19585 89
* 726 260
* 19587 1
* 726 5
= 19588 19589
imp 19590 89
all 19591
imp 19592 89
imp 19593 19332
imp 19586 19594
= 726 0
imp 19596 89
* 3442 17
* 19598 1
* 3442 5
= 19599 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 484
imp 19597 19605
all 19606
spec 1305 249 1797
spec 19607 250 19608
spec 19595 252 19609
spec 294 17 1797
mp 1301 19611 17468
mp 19584 19610 19612
= 19588 5
imp 19614 89
all 19615
imp 19616 89
* 249 252
= 726 1
* 70 70
= 17499 1
* 1 249
* 1 19622
= 1 19578
= 19578 1
* 1 265
* 17 19626
* 127 17507
= 19628 1
* 17 265
* 1 19630
= 17562 59
= 17561 1
* 265 17
spec 16021 17 16022
* 70 17
= 17567 263
refl 19636
law 19638
subst 19637 70 265 2100 19639
= 1 17567
spec 2319 17 16035
subst 19641 19636 19630 19642 19639
subst 19633 19636 19634 19640 19643
subst 19633 19634 19622 19635 19644
refl 19631
law 19646
subst 19632 19630 19622 19645 19647
spec 16021 265 16022
* 70 265
* 163 1995
* 1 1995
= 19651 19652
refl 19650
law 19654
subst 19653 70 265 2100 19655
= 1 19651
spec 2319 265 16035
subst 19657 19650 19627 19658 19655
subst 19629 19650 266 19656 19659
subst 19629 266 19631 19649 19660
subst 19629 19631 19623 19648 19661
* 17 17450
* 127 17470
= 19664 456
= 17470 1
* 1 70
= 17531 59
refl 19667
law 19669
subst 19668 70 265 2100 19670
* 265 1
spec 16021 1 16022
* 70 1
= 17538 64
refl 19674
law 19676
subst 19675 70 265 2100 19677
= 1 17538
spec 2319 1 16035
subst 19679 19674 17450 19680 19677
subst 19666 19674 19672 19678 19681
subst 19666 19672 19667 19673 19682
subst 19666 19667 19626 19671 19683
refl 19663
law 19685
subst 19665 17450 19626 19684 19686
spec 16856 252 16857
subst 19625 19663 19627 19687 19688
subst 19625 19627 19623 19662 19689
refl 19618
law 19691
subst 19624 19618 19623 19690 19692
= 17558 1
subst 19694 19631 19623 19648 19649
* 265 70
= 17583 16019
refl 19696
law 19698
subst 19697 70 265 2100 19699
* 1 163
= 17499 19701
refl 19620
law 19703
subst 19702 70 265 2100 19704
subst 19621 19696 266 19700 19705
subst 19621 266 19623 19695 19706
subst 19621 19623 19618 19693 19707
= 252 17499
= 1 163
refl 70
law 19711
subst 19710 70 127 1797 19712
subst 3666 127 70 19713 14791
subst 19709 70 127 19714 19704
subst 19619 19620 19618 19708 19715
= 59 3442
imp 19717 89
all 19718
imp 19719 89
= 9628 1
= 1 19576
= 19576 1
* 17 1334
* 127 19724
= 19725 1
* 127 1334
* 17 19727
= 19728 70
= 19727 1
* 1994 17
spec 16081 17 16082
* 1137 127
= 19733 263
refl 2308
law 19735
subst 19734 69 1994 2083 19736
= 1 19733
spec 16092 17 16093
subst 19738 2308 2296 19739 19736
subst 19730 2308 19731 19737 19740
subst 19730 19731 2202 19732 19741
refl 2297
law 19743
subst 19729 2296 2202 19742 19744
spec 16081 1994 16082
* 1137 1334
* 1 1334
= 19747 19748
refl 2332
law 19750
subst 19749 69 1994 2083 19751
= 1 19747
spec 16092 1994 16093
subst 19753 2332 2292 19754 19751
subst 19726 2332 2507 19752 19755
subst 19726 2507 2297 19746 19756
subst 19726 2297 2203 19745 19757
* 127 249
* 127 19759
= 19760 456
= 19759 1
* 17 1137
= 19763 70
refl 2351
law 19765
subst 19764 69 1994 2083 19766
* 1994 5
spec 16081 5 16082
* 1137 17
= 19770 265
refl 2359
law 19772
subst 19771 69 1994 2083 19773
= 1 19770
spec 16092 5 16093
subst 19775 2359 2346 19776 19773
subst 19762 2359 19768 19774 19777
subst 19762 19768 2351 19769 19778
subst 19762 2351 2291 19767 19779
refl 2347
law 19781
subst 19761 2346 2291 19780 19782
spec 16856 250 16857
subst 19723 2347 2292 19783 19784
subst 19723 2292 2203 19758 19785
refl 2194
law 19787
subst 19722 2194 2203 19786 19788
* 1334 1334
= 19790 1
subst 19791 2297 2203 19745 19746
* 1334 1137
= 19793 2530
refl 14525
law 19795
subst 19794 69 1994 2083 19796
* 1 1137
= 9628 19798
refl 9613
law 19800
subst 19799 69 1994 2083 19801
subst 19721 14525 2507 19797 19802
subst 19721 2507 2203 19792 19803
subst 19721 2203 2194 19789 19804
= 252 9628
subst 3616 142 69 19561 14175
subst 19806 69 142 19807 19801
subst 17498 9613 2194 19805 19808
subst 19720 726 2194 19809 1797
subst 19617 260 19618 19716 19810
mp 19582 19613 19811
mp 792 19575 19812
mp 484 19505 19813
subst 17404 69 142 1797 19814
subst 19495 70 127 1797 19815
mp 19491 1797 19816
intro 19817
gen 19818
mp 14827 1797 19819
intro 19820
dne 19821
intro 19822
* 726 1
= 19824 260
imp 19825 89
all 19826
imp 19827 89
= 70 726
imp 19829 89
all 19830
imp 19831 89
= 456 3442
imp 19833 89
all 19834
imp 19835 89
= 4791 5
imp 19837 89
all 19838
imp 19839 89
imp 19840 505
imp 19836 19841
= 558 5
imp 19843 89
all 19844
imp 19845 89
imp 484 19846
imp 17740 19847
all 19848
spec 854 5 1797
spec 19849 260 19850
spec 19842 249 19851
= 456 530
imp 19853 89
all 19854
imp 19855 89
imp 1310 19856
spec 17746 127 17747
spec 19857 127 19858
mp 14813 19859 1797
mp 19832 19852 19860
mp 19828 19861 1797
mp 17662 17727 19862
mp 14828 19823 19863
mp 1102 1797 19864
intro 19865
gen 19866
mp 328 1797 19867
intro 19868
dne 19869
intro 19870
mp 19482 1797 19399
intro 19872
dne 19873
mp 329 19871 19874
intro 19875
mp 19482 1797 17771
intro 19877
dne 19878
mp 813 19876 19879
intro 19880
mp 19483 19881 1797
mp 497 1797 19882
intro 19883
gen 19884
mp 19485 19487 19885
intro 19886
dne 19887
mp 484 1797 19888
intro 19889
subst 1011 5 51 1797 3257
subst 806 51 5 19891 3228
mp 484 1797 19892
intro 19893
mp 924 19890 19894
intro 19895
dne 19896
mp 484 1797 19897
intro 19898
= 48 250
imp 19900 89
all 19901
imp 19902 89
* 5 0
= 19904 1
spec 482 0 1797
= 19550 1
spec 302 1 1797
mp 292 19908 1797
subst 807 1 0 19909 3270
mul0 5
law 19911
subst 19907 0 1 19910 19912
mp 19905 19906 19913
intro 19914
intro 19915
spec 832 252 1797
mp 19903 19917 1797
mp 292 19916 19918
intro 19919
= 59 249
imp 19921 89
all 19922
imp 19923 89
= 249 1
= 252 246
subst 19926 0 5 3258 17840
subst 19925 246 0 15676 19927
subst 19924 250 0 19928 1797
mp 19903 19920 19929
mp 484 1797 19930
intro 19931
mp 834 19899 19932
intro 19933
dne 19934
intro 19935
gen 19936
intro 19937
imp 1136 1401
spec 19939 1 1797
mp 434 19940 17890
intro 19941
gen 19942
mp 19467 19938 19943
intro 19944
gen 19945
intro 19946
gen 19947
mp 19477 19481 19948
mp 19468 19474 19949
mp 1402 19465 19950
intro 19951
imp 1338 806
imp 806 1338
imp 19954 89
imp 19953 19955
= 59 2142
imp 19957 89
all 19958
imp 19959 89
imp 19960 329
imp 329 19960
imp 19962 89
imp 19961 19963
imp 19964 89
imp 17400 19965
imp 17404 325
imp 325 17404
imp 19968 89
imp 19967 19969
imp 19970 89
imp 1374 19971
all 19972
spec 1386 5 1797
spec 19973 17 19974
spec 19966 1 19975
mp 1390 19976 1797
mp 19953 1797 1797
intro 19978
intro 19979
mp 19956 19977 19980
intro 19981
dne 19982
subst 484 69 1994 2083 1797
mp 1338 19983 19984
intro 19985
mp 1391 1797 19986
subst 19558 69 1994 2083 19560
spec 14833 17 14834
mp 806 19989 1797
subst 484 1994 69 19988 19990
intro 19991
mp 1392 19987 19992
intro 19993
intro 19994
gen 19995
gen 19996
gen 19997
mp 1399 19952 19998
intro 19999
spec 53 17 1797
= 59 163
imp 20002 89
all 20003
imp 20004 89
imp 329 1360
imp 806 20006
all 20007
imp 20008 89
imp 1356 20009
imp 20010 89
imp 20011 89
imp 97 20012
imp 20013 89
= 55 127
imp 20015 89
all 20016
imp 20017 89
imp 325 1360
imp 329 20019
all 20020
imp 20021 89
imp 20018 20022
imp 20023 89
imp 20024 89
imp 1356 20025
imp 20026 89
= 59 1189
imp 20028 89
all 20029
imp 20030 89
= 59 3113
imp 20032 89
all 20033
imp 20034 89
imp 20031 20035
imp 17404 20036
imp 20027 20037
= 55 142
imp 20039 89
all 20040
imp 20041 89
imp 736 1360
imp 325 20043
all 20044
imp 20045 89
imp 20042 20046
imp 20047 89
imp 20048 89
imp 20018 20049
imp 20050 89
= 59 4457
imp 20052 89
all 20053
imp 20054 89
imp 1333 20055
imp 1338 20056
imp 20051 20057
all 20058
imp 732 325
imp 736 20060
all 20061
imp 20062 89
imp 1310 20063
imp 20064 89
imp 20065 89
imp 1314 20066
imp 20067 89
imp 1328 1338
imp 1333 20069
imp 20068 20070
all 20071
all 20072
spec 1345 1 1797
spec 1344 5 20074
spec 20073 51 20075
spec 20059 17 20076
spec 20038 1 20077
spec 1371 1 1797
spec 1370 5 20079
mp 1374 20080 1797
mp 20014 20078 20081
= 265 70
spec 20003 17 1797
subst 19710 70 265 2100 19712
mp 20083 20084 20085
intro 20086
mp 20005 20082 20087
mp 1378 20088 1797
subst 484 4457 17 20001 20089
intro 20090
mp 1379 1797 20091
spec 14818 5 14820
mp 329 20093 1797
intro 20094
mp 1380 20092 20095
intro 20096
intro 20097
gen 20098
gen 20099
gen 20100
mp 1387 20000 20101
intro 20102
spec 97 5 1797
mp 1356 1797 20104
mp 97 1797 3228
spec 1348 1 1797
spec 1347 51 20107
mp 329 17903 1797
mp 806 20109 1797
mp 317 20108 20110
intro 20111
intro 20112
gen 20113
mp 1363 20106 20114
intro 20115
mp 1366 20105 20116
intro 20117
intro 20118
gen 20119
gen 20120
mp 1372 20103 20121
intro 20122
subst 505 5 1 1797 17852
intro 20124
gen 20125
gen 20126
mp 1349 20123 20127
intro 20128
= 59 2034
imp 20130 89
all 20131
imp 20132 89
= 59 16848
imp 20134 89
all 20135
imp 20136 89
= 59 9752
imp 20138 89
all 20139
imp 20140 89
imp 20141 806
imp 20137 20142
all 20143
imp 20144 89
imp 20133 20145
imp 20146 89
imp 20147 89
imp 17392 20148
imp 20149 89
imp 20150 89
all 20151
= 59 16923
imp 20153 89
all 20154
imp 20155 89
imp 20156 1077
all 20157
imp 20158 89
imp 806 20159
imp 20160 89
imp 20161 89
imp 20137 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
spec 1290 2006 1797
spec 20167 1995 20168
= 70 2142
imp 20170 89
all 20171
imp 20172 89
= 456 2034
imp 20174 89
all 20175
imp 20176 89
= 456 16217
imp 20178 89
all 20179
imp 20180 89
mp 20147 1797 1797
intro 20182
intro 20183
mp 20149 1797 20184
intro 20185
dne 20186
mp 20144 1797 1797
intro 20188
intro 20189
mp 20146 20187 20190
intro 20191
dne 20192
spec 20143 17 20193
= 1324 1324
spec 20179 529 1797
refl 1324
law 20197
mp 20195 20196 20198
intro 20199
mp 20181 20194 20200
= 1329 1329
spec 20175 142 1797
refl 1329
law 20204
mp 20202 20203 20205
intro 20206
mp 20177 20201 20207
= 456 9751
imp 20209 89
all 20210
imp 20211 89
= 70 9751
imp 20213 89
all 20214
imp 20215 89
imp 505 19846
imp 1102 20217
= 533 17
imp 20219 89
all 20220
imp 20221 89
imp 484 17907
imp 20222 20223
all 20224
spec 854 17 1797
spec 20225 5 20226
spec 20218 2142 20227
= 456 9752
imp 20229 89
all 20230
imp 20231 89
= 456 16848
imp 20233 89
all 20234
imp 20235 89
= 59 9915
imp 20237 89
all 20238
imp 20239 89
imp 20240 329
imp 20156 20241
= 70 9752
imp 20243 89
all 20244
imp 20245 89
all 20242
imp 20247 89
imp 20246 20248
= 70 16848
imp 20250 89
all 20251
imp 20252 89
imp 20249 89
imp 20254 89
imp 20253 20255
mp 20254 1797 1797
intro 20257
intro 20258
mp 20256 1797 20259
intro 20260
dne 20261
mp 20247 1797 1797
intro 20263
intro 20264
mp 20249 20262 20265
intro 20266
dne 20267
spec 20242 17 20268
mp 20236 20269 1797
mp 20232 20270 1797
mp 497 20228 20271
= 59 9836
imp 20273 89
all 20274
imp 20275 89
spec 3195 142 3199
imp 3165 732
imp 14886 20278
= 533 688
imp 20280 89
all 20281
imp 20282 89
all 20279
imp 20284 89
imp 20283 20285
= 533 3161
imp 20287 89
all 20288
imp 20289 89
imp 20286 89
imp 20291 89
imp 20290 20292
mp 20291 1797 1797
intro 20294
intro 20295
mp 20293 1797 20296
intro 20297
dne 20298
mp 20284 1797 1797
intro 20300
intro 20301
mp 20286 20299 20302
intro 20303
dne 20304
spec 20279 1 20305
= 3112 16848
imp 20307 89
all 20308
imp 20309 89
spec 3127 688 3140
mp 3118 20311 1797
subst 16581 456 5 1797 16583
mp 20253 1797 1797
intro 20314
intro 20315
mp 20256 1797 20316
intro 20317
dne 20318
subst 20156 5 456 20313 20319
mp 20310 20312 20320
mp 3165 20306 20321
= 3112 9752
imp 20323 89
all 20324
imp 20325 89
spec 3127 529 3140
mp 3118 20327 1797
mp 20246 1797 1797
intro 20329
intro 20330
mp 20249 20262 20331
intro 20332
dne 20333
subst 20240 5 456 20313 20334
mp 20326 20328 20335
mp 732 20322 20336
mp 736 20277 20337
subst 20276 456 5 1797 20338
mp 20216 20272 20339
mp 20212 1797 20340
intro 20341
gen 20342
mp 504 20208 20343
intro 20344
dne 20345
mp 20173 1797 20346
intro 20347
gen 20348
mp 20152 20169 20349
intro 20350
dne 20351
mp 1338 1797 20352
intro 20353
= 1 1334
= 263 0
spec 49 17 1797
subst 20356 0 5 3258 20357
refl 1994
law 20359
subst 20355 1994 0 20358 20360
spec 102 1 1797
subst 484 0 1994 20361 20362
mp 1338 1797 20363
intro 20364
mp 834 20354 20365
intro 20366
dne 20367
intro 20368
intro 20369
intro 20370
gen 20371
gen 20372
gen 20373
gen 20374
gen 20375
mp 1346 20129 20376
intro 20377
spec 495 1 1797
mp 3118 16809 1797
= 163 17
* 163 208
= 20382 235
* 161 208
* 127 208
= 20384 20385
= 161 127
imp 20386 20387
* 1419 208
= 20389 236
= 1419 5
imp 20390 20391
all 20392
spec 244 163 1797
spec 20393 17 20394
spec 20388 1 20395
= 17544 456
= 18638 1
* 1189 5
* 10141 17
= 20400 1
subst 20401 161 1329 16271 1797
= 1 20400
= 20400 265
refl 20399
law 20405
subst 20404 1189 2142 10156 20406
subst 20401 5062 17996 18659 20407
subst 20403 20399 17996 20408 20406
subst 20398 18635 17996 18636 18642
subst 20398 17996 20399 20409 20410
subst 20398 20399 1329 20402 20411
subst 20397 142 208 1797 20412
mp 20383 20396 20413
mp 20381 1797 20414
intro 20415
gen 20416
mp 16808 20380 20417
intro 20418
dne 20419
mp 481 20379 20420
intro 20421
mp 497 1797 20422
intro 20423
gen 20424
mp 1295 1797 20425
intro 20426
dne 20427
intro 20428
intro 20429
gen 20430
gen 20431
gen 20432
mp 1306 20378 20433
intro 20434
= 19496 161
imp 20436 89
all 20437
imp 20438 89
spec 20437 1 1797
= 20399 1
* 142 163
= 20442 558
refl 16091
law 20444
subst 20443 70 5 1797 20445
= 1 20442
= 20442 1
* 127 265
= 18997 1
= 19006 59
refl 19798
law 20452
subst 20451 1137 1334 16202 20453
* 263 17
spec 16776 17 16777
* 456 17
= 19014 263
refl 20457
law 20459
subst 20458 456 263 2075 20460
= 1 19014
spec 16032 17 16791
subst 20462 20457 20449 20463 20460
subst 20450 20457 20455 20461 20464
subst 20450 20455 19798 20456 20465
subst 20450 19798 19748 20454 20466
subst 20443 70 265 2100 20445
subst 20448 20449 19748 20467 20468
subst 20447 16091 19748 20469 20445
= 5062 1
* 17 263
= 18632 1
* 265 127
spec 16021 127 16022
* 70 127
= 18637 2072
refl 20476
law 20478
subst 20477 70 265 2100 20479
= 1 18637
spec 2319 127 16035
subst 20481 20476 20472 20482 20479
subst 20473 20476 20474 20480 20483
subst 20473 20474 19748 20475 20484
= 18648 456
refl 16080
law 20487
subst 20486 456 263 2075 20488
spec 17615 1 17616
subst 20471 16080 20472 20489 20490
subst 20471 20472 19748 20485 20491
= 20399 64
refl 1292
law 20494
subst 20493 1137 1334 16202 20495
subst 20441 2530 19748 20492 20496
subst 20441 19748 16091 20470 20497
subst 20441 16091 163 20446 20498
mp 1293 20440 20499
intro 20500
mp 20439 1797 20501
intro 20502
gen 20503
mp 483 1797 20504
intro 20505
dne 20506
intro 20507
gen 20508
gen 20509
gen 20510
mp 1300 20435 20511
intro 20512
imp 736 1077
all 20514
imp 20515 89
imp 806 20516
imp 20517 89
imp 20518 89
imp 325 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 16688 20524
= 25 142
imp 20526 89
all 20527
imp 20528 89
imp 20529 1285
all 20530
spec 1288 5 1797
spec 20531 5 20532
spec 20525 1 20533
mp 19524 20534 19570
gen 20535
gen 20536
mp 1291 20513 20537
intro 20538
= 25 412
imp 20540 89
all 20541
imp 20542 89
imp 20543 1285
all 20544
all 20545
imp 1288 20546
all 20547
= 25 0
imp 20549 89
all 20550
imp 20551 89
imp 20552 1285
all 20553
all 20554
ind 1288
imp 329 1049
all 20557
imp 20558 89
imp 92 20559
imp 20560 89
imp 20561 89
imp 806 20562
imp 20563 89
spec 1283 1 1797
imp 329 329
imp 806 20566
all 20567
imp 20568 89
imp 17847 20569
imp 20570 89
imp 20571 89
imp 484 20572
imp 20573 89
spec 492 5 1797
mp 20552 20575 1797
subst 1011 5 0 20576 3257
spec 1057 1 1797
subst 20574 0 5 20577 20578
mp 20564 20565 20579
intro 20580
intro 20581
gen 20582
gen 20583
mp 20555 20556 20584
imp 449 807
= 457 17
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 434 20591
imp 20592 89
imp 455 20593
imp 20594 89
imp 20586 20595
imp 20596 89
imp 20597 89
all 20598
spec 1074 5 15122
imp 1272 89
all 20601
imp 20602 89
imp 1125 89
all 20604
= 8 142
imp 20606 89
all 20607
imp 20608 89
= 25 529
imp 20610 89
all 20611
imp 20612 89
imp 20613 1285
= 25 688
imp 20615 89
all 20616
imp 20617 89
imp 20618 1285
all 20619
spec 20620 1 1797
spec 20614 17 20621
= 7 939
imp 20623 89
all 20624
imp 20625 89
spec 797 1 1797
spec 796 127 20627
= 128 939
imp 20629 89
all 20630
imp 20631 89
spec 16489 412 16490
mp 20594 1797 1797
intro 20634
intro 20635
mp 20596 1797 20636
intro 20637
dne 20638
imp 1607 89
= 2 127
imp 20641 89
all 20642
imp 20643 89
spec 16555 17 16556
spec 112 17 1797
mp 20644 20645 20646
subst 206 0 17 1797 16598
mp 449 1797 20648
intro 20649
mp 20640 20647 20650
mp 455 20639 20651
mp 434 1797 1797
intro 20653
intro 20654
mp 20592 20652 20655
intro 20656
dne 20657
mp 434 20633 20658
mp 20632 20659 1797
mp 20626 20628 20660
mp 20609 20622 20661
imp 732 1109
all 20663
imp 20664 89
imp 325 20665
imp 20666 89
imp 20667 89
imp 736 20668
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
spec 20671 1 1797
= 17 127
imp 3119 20675
+ 533 127
= 20677 142
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 1188 20682
imp 20683 89
imp 16692 20684
imp 20685 89
imp 20676 20686
imp 20687 89
imp 732 806
imp 325 20689
all 20690
imp 20691 89
imp 736 20692
imp 20693 89
imp 20694 89
imp 329 20695
imp 20696 89
imp 20697 20670
imp 20688 20698
imp 3128 740
= 184 688
imp 20701 89
all 20702
imp 20703 89
+ 691 17
= 20705 529
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 20704 20710
imp 20711 89
imp 16702 20712
imp 20713 89
imp 20700 20714
imp 20715 89
imp 3165 806
imp 329 20717
all 20718
imp 20719 89
imp 732 20720
imp 20721 89
imp 20722 89
imp 806 20723
imp 20724 89
imp 3165 20689
all 20726
imp 20727 89
imp 736 20728
imp 20729 89
imp 20730 89
imp 732 20731
imp 20732 89
imp 20725 20733
imp 20716 20734
all 20735
imp 16559 1243
= 275 3161
imp 20738 89
all 20739
imp 20740 89
= 184 3161
imp 20742 89
all 20743
imp 20744 89
+ 3970 17
= 20746 127
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
imp 20745 20751
imp 20752 89
imp 20741 20753
imp 20754 89
imp 20737 20755
imp 20756 89
imp 14886 806
imp 329 20758
all 20759
imp 20760 89
imp 3165 20761
imp 20762 89
imp 20763 89
imp 806 20764
imp 20765 89
imp 14886 1086
all 20767
imp 20768 89
imp 329 20769
imp 20770 89
imp 20771 89
imp 3165 20772
imp 20773 89
imp 20766 20774
imp 20757 20775
all 20776
all 20777
spec 1277 127 1797
spec 20778 17 20779
spec 20736 5 20780
spec 20699 1 20781
mp 1264 20782 1797
mp 1125 20783 1797
mp 1272 20674 20784
intro 20785
mp 20673 1797 20786
intro 20787
gen 20788
mp 20605 20662 20789
intro 20790
dne 20791
mp 20603 1797 20792
intro 20793
gen 20794
mp 20599 20600 20795
intro 20796
dne 20797
mp 1285 1797 20798
intro 20799
subst 20574 0 5 3258 20578
mp 20564 20565 20801
intro 20802
mp 1285 1797 20803
intro 20804
mp 834 20800 20805
intro 20806
dne 20807
intro 20808
gen 20809
gen 20810
intro 20811
gen 20812
mp 20548 20585 20813
mp 1289 20539 20814
intro 20815
imp 736 20689
all 20817
imp 20818 89
imp 736 20819
imp 20820 89
imp 20821 89
imp 325 20822
imp 20823 89
imp 20824 20670
imp 732 1077
all 20826
imp 20827 89
imp 806 20828
imp 20829 89
imp 20830 89
imp 736 20831
imp 20832 89
imp 329 20689
all 20834
imp 20835 89
imp 736 20836
imp 20837 89
imp 20838 89
imp 806 20839
imp 20840 89
imp 20833 20841
all 20842
spec 1097 17 1797
spec 20843 127 20844
spec 20825 1 20845
+ 142 533
= 642 20847
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
+ 529 691
= 3990 20855
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20697 20824
imp 20862 20863
+ 529 3968
= 20865 15846
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 736 20717
all 20873
imp 20874 89
imp 732 20875
imp 20876 89
imp 20877 89
imp 325 20878
imp 20879 89
imp 20880 20725
imp 20872 20881
all 20882
+ 142 14308
= 20884 15735
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 325 20758
all 20892
imp 20893 89
imp 3165 20894
imp 20895 89
imp 20896 89
imp 329 20897
imp 20898 89
imp 20899 20766
imp 20891 20900
all 20901
all 20902
spec 1130 127 1797
spec 20903 5 20904
spec 20883 17 20905
spec 20864 1 20906
imp 3119 450
+ 533 5
= 20909 142
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 1198 20914
imp 20915 89
imp 16692 20916
imp 20917 89
imp 20908 20918
imp 20919 89
+ 17 689
= 20921 20855
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 20920 20928
spec 3730 127 3731
spec 20929 5 20930
mp 1264 20931 1797
mp 20854 20907 20932
mp 1125 20933 1797
mp 1117 20846 20934
intro 20935
intro 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 1278 20816 20941
intro 20942
imp 449 206
+ 163 1
= 20945 142
imp 20946 89
imp 1136 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 455 20952
imp 20953 89
imp 20944 20954
imp 20955 89
imp 20956 89
all 20957
= 435 529
imp 20959 89
imp 434 20960
imp 20961 89
imp 20962 89
all 20963
imp 20964 89
imp 279 20965
imp 20966 89
imp 1155 20967
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
spec 1163 17 1797
spec 20972 5 20973
+ 529 558
= 557 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
spec 20980 1 1797
+ 5 70
+ 127 19550
= 20984 20985
spec 1232 0 1797
= 516 1
+ 163 17
= 20989 1
+ 142 16564
= 1 20991
= 20991 1
+ 127 0
add0 127
law 20995
= 20991 143
refl 20985
law 20998
subst 20997 19550 0 19552 20999
subst 20993 20994 127 20996 21000
subst 20992 20985 127 21001 20999
= 5 127
imp 449 21003
+ 456 17
= 21005 142
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
imp 635 21010
imp 21011 89
imp 455 21012
imp 21013 89
imp 21004 21014
imp 21015 89
imp 1242 306
= 162 529
imp 21018 89
imp 1198 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 1248 21024
imp 21025 89
imp 21017 21026
imp 21027 89
imp 1242 3666
+ 558 5
= 21030 529
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
imp 1136 21035
imp 21036 89
imp 1248 21037
imp 21038 89
imp 21029 21039
imp 21040 89
imp 21041 20946
imp 21028 21042
imp 3119 306
+ 1422 1
= 21045 688
imp 21046 89
imp 4284 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 16692 21052
imp 21053 89
imp 21044 21054
imp 21055 89
imp 3119 3616
= 20909 688
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 1198 21062
imp 21063 89
imp 16692 21064
imp 21065 89
imp 21057 21066
imp 21067 89
imp 21068 1200
imp 21056 21069
all 21070
= 1138 3161
imp 21072 89
imp 1136 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 455 21078
imp 21079 89
imp 1132 21080
imp 21081 89
imp 449 9218
= 457 3161
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 434 21088
imp 21089 89
imp 455 21090
imp 21091 89
imp 21083 21092
imp 21093 89
= 435 688
imp 21094 21095
imp 21082 21096
all 21097
all 21098
spec 1228 127 1797
spec 21099 17 21100
spec 21071 1 21101
spec 21043 5 21102
mp 20956 21103 1797
mp 21016 21104 1797
subst 20990 127 20985 21002 21105
+ 265 5
= 1 20989
= 20989 42
refl 1060
law 21110
subst 21109 70 265 2100 21111
subst 21108 1060 21107 21112 21111
+ 5 265
spec 2870 265 2871
= 516 25
refl 20984
law 21117
subst 21116 70 265 2100 21118
subst 20988 21114 21107 21115 21119
subst 20988 21107 1060 21113 21120
subst 20988 1060 20985 21106 21121
mp 20986 20987 21122
intro 21123
mp 1234 20983 21124
intro 21125
mp 20982 1797 21126
intro 21127
gen 21128
mp 20958 20974 21129
intro 21130
dne 21131
intro 21132
gen 21133
gen 21134
gen 21135
mp 1241 20943 21136
intro 21137
imp 1242 449
= 16654 529
imp 21140 89
imp 1198 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 1248 21146
imp 21147 89
imp 21139 21148
imp 21149 89
imp 21041 1142
imp 21150 21151
imp 1248 21152
imp 21068 1203
imp 21056 21154
imp 16692 21155
all 21156
imp 21095 89
imp 434 21158
imp 21159 89
imp 21094 21160
imp 21082 21161
imp 455 21162
all 21163
all 21164
spec 1222 127 1797
spec 21165 17 21166
spec 21157 5 21167
spec 21153 1 21168
mp 455 21169 20651
mp 1149 21170 1797
mp 468 21171 1797
mp 436 1797 1797
intro 21173
intro 21174
mp 438 21172 21175
intro 21176
dne 21177
mp 436 1797 21178
intro 21179
+ 1137 5
= 21181 1
mp 451 1797 1797
intro 21183
intro 21184
mp 467 1797 21185
intro 21186
dne 21187
mp 449 21188 1797
= 21181 13
= 1137 265
subst 21191 17 0 1797 19560
subst 19549 1449 0 17944 21192
refl 435
law 21194
subst 21190 69 0 21193 21195
subst 21182 2 1 17936 21196
subst 21182 1 127 21189 21197
mp 436 1797 21198
intro 21199
mp 1301 21180 21200
intro 21201
dne 21202
intro 21203
intro 21204
gen 21205
gen 21206
gen 21207
gen 21208
mp 1229 21138 21209
intro 21210
mp 1146 1797 1797
intro 21212
intro 21213
mp 1148 1797 21214
intro 21215
dne 21216
mp 455 21217 1797
= 21181 142
imp 21219 89
imp 1252 21220
imp 21221 89
= 1253 529
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 1252 21227
imp 21228 89
imp 1188 21224
imp 21230 89
= 16663 688
imp 21232 89
imp 4284 21233
imp 21234 89
imp 1243 89
imp 16644 21236
+ 1189 5
= 21238 529
imp 21239 89
imp 19514 21240
imp 21241 89
= 980 688
imp 21243 89
all 21244
imp 21245 89
+ 10141 17
= 21247 688
imp 21248 89
imp 21246 21249
imp 21250 89
+ 530 1
= 21252 688
imp 21253 89
imp 4284 21254
imp 21255 89
= 142 5
imp 21257 1206
imp 21258 89
imp 21256 21259
imp 21251 21260
= 940 3161
imp 21262 89
all 21263
imp 21264 89
+ 16946 127
= 21266 3161
imp 21267 89
imp 21265 21268
imp 21269 89
+ 689 1
= 21271 3161
imp 21272 89
imp 16473 21273
imp 21274 89
= 529 5
imp 16644 89
imp 21276 21277
imp 21278 89
imp 21275 21279
imp 21270 21280
all 21281
= 980 3580
imp 21283 89
all 21284
imp 21285 89
+ 17496 17
= 21287 3580
imp 21288 89
imp 21286 21289
imp 21290 89
+ 3968 1
= 21292 3580
imp 21293 89
imp 16477 21294
imp 21295 89
= 688 5
imp 21297 1206
imp 21298 89
imp 21296 21299
imp 21291 21300
all 21301
all 21302
= 980 9538
imp 21304 89
all 21305
imp 21306 89
* 3580 127
+ 21308 17
= 21309 9538
imp 21310 89
imp 21307 21311
imp 21312 89
= 7 9538
imp 21314 89
all 21315
imp 21316 89
+ 14308 1
= 21318 9538
imp 21319 89
imp 21317 21320
imp 21321 89
imp 21322 1208
imp 21313 21323
all 21324
all 21325
all 21326
= 1190 9557
imp 21328 89
imp 1188 21329
imp 21330 89
= 1199 9557
imp 21332 89
imp 1198 21333
imp 21334 89
imp 21335 1208
imp 21331 21336
all 21337
all 21338
all 21339
all 21340
spec 1215 529 1797
spec 21341 142 21342
spec 21327 127 21343
spec 21303 5 21344
spec 21282 1 21345
spec 21261 17 21346
mp 21242 21347 1797
mp 21231 21348 1797
mp 1243 1797 1797
intro 21350
intro 21351
mp 21237 21349 21352
intro 21353
dne 21354
subst 21235 5 17 21355 1797
intro 21356
mp 1188 1797 1797
mp 21223 21358 1797
intro 21359
mp 21231 21357 21360
mp 1194 1797 21361
intro 21362
gen 21363
mp 21225 1797 21364
intro 21365
dne 21366
intro 21367
mp 21226 1797 1797
intro 21369
intro 21370
mp 21228 1797 21371
intro 21372
dne 21373
mp 21226 21368 21374
intro 21375
mp 1252 1797 1797
intro 21377
intro 21378
mp 21228 1797 21379
intro 21380
dne 21381
mp 1252 21376 21382
intro 21383
imp 1242 740
imp 1248 21229
imp 21386 89
imp 21385 21387
mp 21386 1797 1797
intro 21389
intro 21390
mp 21388 1797 21391
intro 21392
dne 21393
mp 1248 21394 1797
mp 21229 21384 21395
intro 21396
mp 1139 1797 1797
intro 21398
intro 21399
mp 1141 1797 21400
intro 21401
dne 21402
mp 1139 21397 21403
intro 21404
mp 1136 1797 1797
intro 21406
intro 21407
mp 1141 1797 21408
intro 21409
dne 21410
mp 1136 21405 21411
intro 21412
mp 1142 21413 1797
mp 21222 1797 21414
intro 21415
gen 21416
mp 1144 21218 21417
intro 21418
dne 21419
intro 21420
intro 21421
intro 21422
gen 21423
gen 21424
gen 21425
gen 21426
mp 1223 21211 21427
intro 21428
spec 410 142 1797
= 275 412
imp 21431 89
all 21432
imp 21433 89
= 275 939
imp 21435 89
all 21436
imp 21437 89
= 940 5
imp 21439 89
all 21440
imp 21441 89
imp 21442 283
imp 21438 21443
spec 16727 183 16728
spec 21444 142 21445
imp 112 315
spec 190 0 1797
spec 21447 17 21448
mp 20644 21449 20646
mp 21434 21446 21450
intro 21358
intro 21452
mp 1193 1797 21453
intro 21454
dne 21455
mp 1188 21451 21456
mp 16692 21430 21457
= 142 17
imp 1204 89
imp 21459 21460
imp 21461 89
= 940 6
imp 21463 89
all 21464
imp 21465 89
* 208 142
+ 21467 127
= 21468 688
imp 21469 89
imp 21466 21470
imp 21471 89
* 208 17
+ 21473 5
= 21474 688
imp 21475 89
imp 188 21476
imp 21477 89
= 128 529
imp 21479 89
all 21480
imp 21481 89
= 4111 127
imp 21483 89
all 21484
imp 21485 89
= 8 688
imp 21487 89
all 21488
imp 21489 89
imp 21490 19548
imp 4258 21491
spec 229 142 1797
spec 21492 17 21493
= 980 183
imp 21495 89
all 21496
imp 21497 89
* 6 127
+ 21499 17
= 21500 3161
+ 58 142
= 21502 3161
imp 21503 20609
imp 21501 21504
imp 21498 21505
= 940 412
imp 21507 89
all 21508
imp 21509 89
* 183 5
+ 21511 127
= 21512 3580
* 183 1
+ 21514 529
= 21515 3580
imp 21516 219
imp 21513 21517
imp 21510 21518
all 21519
= 4249 939
imp 21521 89
all 21522
imp 21523 89
* 412 5
+ 21525 142
= 21526 9538
+ 417 17
= 21528 9538
imp 21529 219
imp 21527 21530
imp 21524 21531
all 21532
all 21533
= 1171 9557
= 1174 9557
imp 21536 219
imp 21535 21537
imp 1169 21538
all 21539
all 21540
all 21541
v n11
= 1171 21543
= 1174 21543
imp 21545 219
imp 21544 21546
imp 1169 21547
all 21548
all 21549
all 21550
all 21551
spec 1183 688 1797
spec 21552 1 21553
spec 21542 5 21554
spec 21534 127 21555
spec 21520 17 21556
spec 21506 142 21557
mp 188 21558 1797
mp 21475 21559 1797
mp 21469 21560 1797
mp 21486 21494 21561
= 4249 183
imp 21563 89
all 21564
imp 21565 89
* 6 529
+ 21567 142
= 21568 3161
+ 58 17
= 21570 3161
imp 21571 21490
imp 21569 21572
imp 21566 21573
= 4266 412
imp 21575 89
all 21576
imp 21577 89
+ 21511 529
= 21579 3580
+ 21514 127
= 21581 3580
imp 21582 219
imp 21580 21583
imp 21578 21584
all 21585
= 15358 939
imp 21587 89
all 21588
imp 21589 89
+ 21525 688
= 21591 9538
imp 21592 21530
imp 21590 21593
all 21594
all 21595
spec 21542 127 21554
spec 21596 5 21597
spec 21586 142 21598
spec 21574 17 21599
mp 21466 21600 1797
mp 21469 21601 1797
mp 21475 21602 1797
mp 21482 21562 21603
mp 21459 1797 21604
+ 21467 5
= 21468 21606
= 4034 42
imp 21608 21459
= 4112 13
imp 21610 21276
all 21611
spec 46 127 1797
spec 21612 5 21613
spec 21609 21467 21614
= 21568 1
= 21500 21570
subst 3616 142 17 21604 14175
refl 21474
law 21619
subst 21617 17 142 21618 21620
= 1 21500
subst 21622 21474 688 1797 21620
subst 14657 21474 21606 21621 21623
subst 21616 688 21606 21624 1797
mp 21607 21615 21625
mp 1204 21605 21626
intro 21627
intro 21628
mp 21475 1797 1797
intro 21630
intro 21631
mp 21477 1797 21632
intro 21633
dne 21634
mp 21475 21629 21635
intro 21636
mp 188 1797 1797
intro 21638
intro 21639
mp 21477 1797 21640
intro 21641
dne 21642
mp 188 21637 21643
intro 21644
+ 263 17
= 21646 3161
imp 21647 89
imp 16374 21648
imp 21649 89
subst 21650 529 208 1797 1797
mp 21478 21645 21651
intro 21652
mp 21469 1797 1797
intro 21654
intro 21655
mp 21471 1797 21656
intro 21657
dne 21658
mp 21469 21653 21659
intro 21660
mp 21466 1797 1797
intro 21662
intro 21663
mp 21471 1797 21664
intro 21665
dne 21666
mp 21466 21661 21667
intro 21668
+ 4012 142
= 21670 3161
imp 21671 89
imp 4262 21672
imp 21673 89
subst 21674 529 208 1797 1797
mp 21472 21669 21675
mp 21462 1797 21676
intro 21677
gen 21678
mp 16894 21458 21679
intro 21680
dne 21681
intro 21682
intro 21683
gen 21684
gen 21685
gen 21686
gen 21687
gen 21688
gen 21689
mp 1216 21429 21690
intro 21691
* 1165 17
+ 21693 142
s 21694
+ 21695 1
= 21696 21694
imp 21697 89
all 21698
imp 21699 89
spec 196 1171 1797
* 1165 5
+ 21702 127
+ 21703 1
= 21704 21694
imp 21705 89
all 21706
imp 21707 89
= 21696 21703
imp 21709 89
all 21710
imp 21711 89
* 4265 127
+ 21713 529
s 21714
+ 21715 1
* 4265 17
+ 21717 142
= 21716 21718
imp 21719 89
all 21720
imp 21721 89
+ 21718 1
= 21723 5
imp 21724 89
all 21725
imp 21726 89
= 21716 5
imp 21728 89
all 21729
imp 21730 89
imp 21727 21731
imp 21722 21732
* 15357 142
+ 21734 688
s 21735
+ 21736 1
= 21737 17
imp 21738 89
all 21739
imp 21740 89
= 21737 5
imp 21742 89
all 21743
imp 21744 89
imp 123 21745
imp 21741 21746
all 21747
s 1171
spec 140 21749 1797
spec 21748 1174 21750
spec 21733 1171 21751
+ 21693 1165
+ 21753 1
= 21754 21703
imp 21755 89
all 21756
imp 21757 89
= 21696 21753
imp 21759 89
all 21760
imp 21761 89
+ 21713 4265
= 21716 21763
imp 21764 89
all 21765
imp 21766 89
+ 21763 1
= 21768 5
imp 21769 89
all 21770
imp 21771 89
imp 21772 21731
imp 21767 21773
+ 1170 939
spec 21748 21775 21750
spec 21774 1174 21776
+ 21693 939
+ 21778 1
= 21779 21753
imp 21780 89
all 21781
imp 21782 89
= 21696 21778
imp 21784 89
all 21785
imp 21786 89
+ 21713 1165
= 21716 21788
imp 21789 89
all 21790
imp 21791 89
+ 21788 1
= 21793 5
imp 21794 89
all 21795
imp 21796 89
imp 21797 21731
imp 21792 21798
+ 1170 412
spec 21748 21800 21750
spec 21799 21775 21801
= 21749 21800
= 21695 1
imp 21804 21731
spec 125 21749 1797
spec 21805 21800 21806
= 1 21778
addS 1170 127
law 21809
refl 21800
law 21811
subst 21808 21800 21749 21810 21812
mp 21803 21807 21813
mp 21787 21802 21814
+ 21693 1
= 21816 21693
imp 21817 89
all 21818
imp 21819 89
+ 21713 1
= 21821 21713
imp 21822 89
all 21823
imp 21824 89
+ 21713 5
= 21793 21826
imp 21827 89
all 21828
imp 21829 89
imp 4262 21830
imp 21825 21831
+ 21734 1
= 21833 21734
imp 21834 89
all 21835
imp 21836 89
+ 21734 17
+ 21838 1
+ 21734 5
= 21839 21840
imp 21841 89
all 21842
imp 21843 89
imp 123 21844
imp 21837 21845
all 21846
s 3580
* 21848 529
+ 21849 1
= 21850 127
imp 21851 89
all 21852
imp 21853 89
+ 21849 17
+ 21855 1
= 21856 150
imp 21857 89
all 21858
imp 21859 89
imp 123 21860
imp 21854 21861
all 21862
all 21863
spec 159 1170 1797
spec 21864 1170 21865
spec 21847 412 21866
spec 21832 939 21867
spec 107 1170 1797
mp 21820 21868 21869
mp 1169 21870 1797
mp 21783 21815 21871
mp 21762 21777 21872
+ 21702 1
= 21874 21703
imp 21875 89
all 21876
imp 21877 89
= 21754 21702
imp 21879 89
all 21880
imp 21881 89
= 21768 21717
imp 21883 89
all 21884
imp 21885 89
+ 21717 1
= 21887 5
imp 21888 89
all 21889
imp 21890 89
imp 21891 21772
imp 21886 21892
+ 21734 15357
+ 21894 1
= 21895 17
imp 21896 89
all 21897
imp 21898 89
= 21895 5
imp 21900 89
all 21901
imp 21902 89
imp 123 21903
imp 21899 21904
all 21905
spec 140 21775 1797
spec 21906 1173 21907
spec 21893 1174 21908
* 1165 183
+ 21910 1
= 21911 21702
imp 21912 89
all 21913
imp 21914 89
= 21754 21910
imp 21916 89
all 21917
imp 21918 89
* 4265 412
= 21768 21920
imp 21921 89
all 21922
imp 21923 89
+ 21920 1
= 21925 5
imp 21926 89
all 21927
imp 21928 89
imp 21929 21772
imp 21924 21930
* 939 6
spec 21906 21932 21907
spec 21931 1173 21933
= 21775 21932
= 21753 1
imp 21936 21772
spec 125 21775 1797
spec 21937 21932 21938
= 1 21910
mulS 939 5
law 21941
refl 21932
law 21943
subst 21940 21932 21775 21942 21944
mp 21935 21939 21945
mp 21919 21934 21946
= 4249 1165
imp 21948 89
all 21949
imp 21950 89
= 4266 4265
imp 21952 89
all 21953
imp 21954 89
* 4265 5
= 21925 21956
imp 21957 89
all 21958
imp 21959 89
imp 16374 21960
imp 21955 21961
= 15358 15357
imp 21963 89
all 21964
imp 21965 89
* 15357 17
+ 21967 1
* 15357 5
= 21968 21969
imp 21970 89
all 21971
imp 21972 89
imp 123 21973
imp 21966 21974
all 21975
+ 21848 1
= 21977 127
imp 21978 89
all 21979
imp 21980 89
* 21848 17
+ 21982 1
= 21983 163
imp 21984 89
all 21985
imp 21986 89
imp 123 21987
imp 21981 21988
all 21989
all 21990
spec 172 939 1797
spec 21991 939 21992
spec 21976 6 21993
spec 21962 1 21994
spec 107 939 1797
mp 21951 21995 21996
mp 201 21997 1797
mp 21915 21947 21998
mp 21882 21909 21999
= 1174 1174
spec 21876 17 1797
refl 1174
law 22003
mp 22001 22002 22004
intro 22005
mp 21878 22000 22006
mp 21758 21873 22007
mp 21712 21752 22008
= 1174 1171
= 21703 1
imp 22011 21727
spec 125 1174 1797
spec 22012 1171 22013
= 1 21694
refl 1171
law 22016
subst 22015 1171 529 1797 22017
subst 22011 529 1171 22018 1797
mp 22010 22014 22019
mp 21708 22009 22020
mp 21700 21701 22021
intro 22022
imp 219 89
spec 620 1 1797
spec 619 5 22025
mp 22024 22026 1797
mp 201 22023 22027
intro 22028
dne 22029
intro 22030
intro 22031
intro 22032
gen 22033
gen 22034
gen 22035
gen 22036
gen 22037
gen 22038
mp 1184 21692 22039
intro 22040
= 435 142
imp 22042 89
imp 434 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 283 22051
spec 447 5 1797
spec 22052 1 22053
mp 206 1797 16599
intro 22055
mp 3303 16558 22056
mp 283 22054 22057
imp 20958 89
imp 1242 206
imp 1203 89
all 22061
imp 22062 89
imp 1248 22063
imp 22064 89
imp 22060 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
spec 22068 5 1797
imp 1142 21150
imp 1203 21056
all 22073
imp 21160 21082
all 22075
all 22076
spec 1153 127 1797
spec 22077 17 22078
spec 22074 5 22079
spec 22072 1 22080
mp 439 22081 1797
mp 1149 22071 22082
intro 22083
mp 22070 1797 22084
intro 22085
gen 22086
mp 441 1797 22087
intro 22088
dne 22089
mp 22059 1797 22090
intro 22091
gen 22092
mp 444 22058 22093
intro 22094
dne 22095
mp 1162 1797 22096
intro 22097
= 0 0
imp 206 22099
+ 19904 1
= 22101 17
imp 22102 89
imp 618 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
imp 283 22108
imp 22109 89
imp 22100 22110
imp 22111 89
spec 1160 0 1797
intro 16598
mp 22100 1797 22114
spec 3304 1 3305
mp 283 22116 1797
mp 347 22117 3279
intro 22118
dne 22119
intro 22120
mp 22109 22115 22121
intro 22122
mp 22112 22113 22123
intro 22124
mp 1162 1797 22125
intro 22126
mp 207 22098 22127
intro 22128
dne 22129
gen 22130
gen 22131
mp 1164 22041 22132
intro 22133
= 275 183
imp 22135 89
all 22136
imp 22137 89
imp 201 283
imp 22138 22139
spec 16727 208 16728
spec 22140 17 22141
spec 21447 1 21448
mp 112 22143 16382
mp 315 22142 22144
mp 438 1797 20655
intro 22146
dne 22147
mp 434 22145 22148
mp 455 17458 22149
mp 1607 22150 17466
intro 22151
dne 22152
intro 22153
mp 1132 1797 22154
spec 1143 1 1797
mp 439 22156 1797
intro 22157
intro 22158
mp 1146 22155 22159
intro 22160
intro 22161
gen 22162
gen 22163
gen 22164
gen 22165
mp 1154 22134 22166
intro 22167
+ 127 69
+ 0 70
= 22169 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
spec 526 1 1797
spec 525 5 22178
+ 142 69
= 22180 22170
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
+ 142 70
= 22169 22188
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
+ 142 163
= 22196 15648
imp 22197 89
all 22198
imp 22199 89
imp 22200 89
all 22201
imp 22202 89
+ 529 163
+ 17 456
= 22204 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
= 22196 22205
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 22212 22219
imp 22203 22220
+ 529 556
= 22222 568
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
= 22222 559
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 566 22236
imp 22229 22237
all 22238
spec 662 1 1797
spec 661 5 22240
spec 22239 17 22241
spec 22221 0 22242
+ 127 70
= 22180 22244
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22212 15655
spec 578 1 1797
spec 577 17 22253
spec 22252 5 22254
= 690 701
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 22262 22212
imp 17731 22263
+ 127 3968
= 22265 15716
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 566
imp 17379 22273
all 22274
spec 1107 1 1797
spec 1106 127 22276
spec 22275 17 22277
spec 22264 5 22278
mp 1114 1797 1797
intro 22280
intro 22281
mp 1116 1797 22282
intro 22283
dne 22284
mp 1113 22285 17763
intro 22286
dne 22287
mp 325 22279 22288
mp 550 22289 1797
mp 22251 22255 22290
mp 22195 22243 22291
spec 586 1 1797
spec 585 17 22293
mp 1116 1797 19399
intro 22295
dne 22296
mp 329 22294 22297
mp 22187 22292 22298
mp 22177 22179 22299
mp 806 1797 22300
mp 325 1797 22288
imp 732 329
imp 736 22303
all 22304
imp 22305 89
imp 17731 22306
imp 22307 89
imp 22308 89
imp 14813 22309
mp 22308 1797 1797
intro 22311
intro 22312
mp 22310 1797 22313
intro 22314
dne 22315
mp 22305 1797 1797
intro 22317
intro 22318
mp 22307 22316 22319
intro 22320
dne 22321
spec 22304 1 22322
+ 529 69
= 22324 22170
imp 22325 89
all 22326
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
spec 525 127 22178
= 22324 22188
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
+ 688 163
= 22340 15648
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
= 22340 22205
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22212 22354
imp 22347 22355
+ 3161 556
= 22357 568
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
= 22357 559
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 566 22371
imp 22364 22372
all 22373
spec 661 127 22240
spec 22374 17 22375
spec 22356 0 22376
+ 529 70
= 22180 22378
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
spec 22252 127 22254
= 70 688
imp 22387 89
all 22388
imp 22389 89
= 20865 15716
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 22212
imp 22390 22398
= 456 3161
imp 22400 89
all 22401
imp 22402 89
imp 15751 566
imp 22403 22404
all 22405
spec 1106 142 22276
spec 22406 17 22407
spec 22399 127 22408
mp 736 22409 1797
= 3969 15716
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
+ 17 3968
+ 688 3970
= 22418 22419
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22417 22426
+ 17 14308
= 22428 15735
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 15751 22435
all 22436
spec 578 142 1797
spec 22437 127 22438
spec 22427 17 22439
mp 699 22440 1797
mp 20862 22410 22441
mp 22385 22386 22442
mp 22339 22377 22443
mp 329 22294 1797
mp 22187 22444 22445
mp 22331 22332 22446
mp 325 22323 22447
mp 736 22448 1797
intro 22449
intro 22450
gen 22451
mp 1119 22302 22452
intro 22453
mp 1122 22301 22454
intro 22455
intro 22456
intro 22457
gen 22458
gen 22459
gen 22460
gen 22461
mp 1131 22168 22462
intro 22463
+ 127 691
= 3990 22465
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
+ 142 3970
= 20865 22473
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
+ 688 14308
+ 529 14309
= 22481 22482
imp 22483 89
all 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
* 3161 1137
+ 529 22490
= 22491 22473
imp 22492 89
all 22493
imp 22494 89
spec 22487 69 1797
* 688 69
+ 142 22497
+ 127 16138
= 22498 22499
spec 22493 70 1797
= 22491 1
* 3130 5
+ 142 22503
* 3995 17
+ 529 22505
= 22506 1
+ 127 3131
* 3995 5
+ 142 22509
= 22510 1
+ 17254 127
* 3161 163
+ 142 22513
= 1 22514
= 22514 1
+ 127 17254
spec 4035 17254 4036
= 22514 143
= 22513 1
* 688 265
* 3161 1995
= 22522 1
* 5 3995
= 22524 59
spec 17138 17 17139
refl 17239
law 22527
subst 22525 3130 4095 22526 22528
* 4039 17
* 5 3161
* 22531 1
* 5 3970
= 22532 22533
spec 85 688 2304
spec 22534 17 22535
* 691 17
* 3968 127
= 22538 263
spec 17138 1 17139
refl 22537
law 22541
subst 22539 691 4039 22540 22542
= 1 22538
* 14308 1
* 3580 59
= 22545 22546
all 22547
spec 86 688 1797
spec 22548 1 22549
spec 15989 17 22550
subst 22544 22537 22521 22551 22542
subst 22523 22537 22530 22543 22552
subst 22523 22530 17239 22536 22553
subst 22523 17239 17254 22529 22554
= 22513 3970
refl 16138
law 22557
subst 22556 70 265 2100 22558
subst 22520 22521 17254 22555 22559
refl 22499
law 22561
subst 22519 16138 17254 22560 22562
subst 22516 22517 22512 22518 22563
subst 22515 22499 22512 22564 22562
= 22510 143
= 22509 1
* 16286 5
= 22568 1
* 17 4039
* 127 22531
= 22571 1
* 265 688
spec 16021 688 16022
* 70 688
* 163 3161
= 22576 14366
refl 22575
law 22578
subst 22577 70 265 2100 22579
= 1 22576
spec 2319 688 16035
subst 22581 22575 22570 22582 22579
subst 22572 22575 22573 22580 22583
subst 22572 22573 17254 22574 22584
* 127 3968
= 22586 456
refl 16127
law 22588
subst 22587 691 4039 22540 22589
* 127 3970
= 16289 22591
spec 16033 688 16034
spec 22592 1 22593
subst 22569 16127 22570 22590 22594
subst 22569 22570 17254 22585 22595
= 22509 64
refl 3131
law 22598
subst 22597 3130 4095 22526 22599
subst 22567 16126 17254 22596 22600
refl 22508
law 22602
subst 22566 3131 17254 22601 22603
subst 22511 22517 22512 22518 22604
subst 22511 22512 22499 22565 22605
+ 142 64
= 3990 22607
= 1 3995
refl 3130
law 22610
subst 22609 3130 529 1797 22611
subst 22608 529 3130 22612 4044
subst 4032 22508 22499 22606 22613
subst 4142 543 22499 22614 1797
+ 529 265
= 22506 22616
refl 22504
law 22618
subst 22617 3130 529 1797 22619
subst 22507 542 22499 22615 22620
* 5 4095
+ 22622 142
= 1 22506
+ 142 22622
spec 4113 22622 4114
= 22506 4111
= 22505 1
* 4095 5
* 16286 17
= 22630 1
* 17 4019
* 127 16236
= 22633 1
* 1994 688
spec 16081 688 16082
* 69 688
* 1137 3161
= 22638 14366
refl 22637
law 22640
subst 22639 69 1994 2083 22641
= 1 22638
spec 16092 688 16093
subst 22643 22637 22632 22644 22641
subst 22634 22637 22635 22642 22645
subst 22634 22635 22622 22636 22646
* 17 689
* 127 15815
= 22649 456
spec 17138 5 17139
refl 22648
law 22652
subst 22650 689 4019 22651 22653
spec 22592 5 22593
subst 22631 22648 22632 22654 22655
subst 22631 22632 22622 22647 22656
= 22505 265
refl 22503
law 22659
subst 22658 3130 4095 22526 22660
subst 22628 22629 22622 22657 22661
subst 22627 22503 22622 22662 22619
subst 22507 22625 22623 22626 22663
subst 22624 22504 22623 22664 22619
= 22491 4111
= 22490 1
* 688 1994
* 3161 1334
= 22669 1
* 5 3130
* 17 3995
= 22672 70
refl 22671
law 22674
subst 22673 3130 4095 22526 22675
* 4019 17
spec 17145 17 17146
* 689 17
* 15815 127
= 22680 263
refl 22679
law 22682
subst 22681 689 4019 22651 22683
= 1 22680
* 15815 1
* 3161 70
= 22686 22687
spec 22548 5 22549
spec 22688 17 22689
subst 22685 22679 22668 22690 22683
subst 22670 22679 22677 22684 22691
subst 22670 22677 22671 22678 22692
subst 22670 22671 22622 22676 22693
= 22490 3970
refl 22497
law 22696
subst 22695 69 1994 2083 22697
subst 22667 22668 22622 22694 22698
refl 22498
law 22700
subst 22666 22497 22622 22699 22701
subst 22502 22625 22623 22626 22702
subst 22502 22623 22504 22665 22703
subst 22502 22504 22499 22621 22704
mp 22500 22501 22705
intro 22706
mp 22495 22496 22707
intro 22708
mp 22489 1797 22709
intro 22710
gen 22711
mp 546 1797 22712
intro 22713
dne 22714
mp 22480 1797 22715
intro 22716
gen 22717
mp 549 1797 22718
intro 22719
dne 22720
mp 22472 1797 22721
intro 22722
gen 22723
mp 1101 1797 22724
intro 22725
dne 22726
intro 22727
intro 22728
gen 22729
gen 22730
gen 22731
gen 22732
mp 1108 22464 22733
intro 22734
mp 1082 1797 1797
intro 22736
intro 22737
mp 1084 1797 22738
intro 22739
dne 22740
mp 806 1797 1797
intro 22742
intro 22743
mp 1081 22741 22744
intro 22745
dne 22746
mp 806 1797 22747
mp 1084 1797 19399
intro 22749
dne 22750
mp 329 1797 22751
imp 325 329
imp 736 22753
all 22754
imp 22755 89
imp 14828 22756
imp 22757 89
imp 22758 89
imp 14813 22759
mp 22758 1797 1797
intro 22761
intro 22762
mp 22760 1797 22763
intro 22764
dne 22765
mp 22755 1797 1797
intro 22767
intro 22768
mp 22757 22766 22769
intro 22770
dne 22771
spec 22754 1 22772
mp 325 22773 1797
mp 329 22774 1797
intro 22775
intro 22776
gen 22777
mp 1088 22752 22778
intro 22779
mp 1091 22748 22780
intro 22781
intro 22782
gen 22783
gen 22784
gen 22785
mp 1098 22735 22786
intro 22787
imp 468 89
all 22789
imp 22790 89
imp 21041 89
all 22792
imp 22793 89
spec 22792 1 1797
imp 1142 21041
imp 1203 21068
all 22797
imp 21160 21094
all 22799
all 22800
spec 472 127 1797
spec 22801 17 22802
spec 22798 5 22803
spec 22796 1 22804
mp 439 22805 1797
mp 468 22795 22806
intro 22807
mp 22794 1797 22808
intro 22809
gen 22810
mp 441 1797 22811
intro 22812
dne 22813
mp 22791 1797 22814
intro 22815
gen 22816
mp 444 22058 22817
intro 22818
dne 22819
mp 1074 1797 22820
intro 22821
= 5 5
imp 206 22823
+ 59 17
= 22825 17
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
imp 201 22830
imp 22831 89
imp 283 22832
imp 22833 89
imp 22824 22834
imp 22835 89
spec 1072 5 1797
intro 3257
mp 22824 1797 22838
mp 22833 22839 22121
intro 22840
mp 22836 22837 22841
intro 22842
mp 1074 1797 22843
intro 22844
mp 207 22822 22845
intro 22846
dne 22847
gen 22848
gen 22849
mp 1076 22788 22850
intro 22851
mp 102 1797 20362
spec 92 1 1797
mp 92 1797 22854
intro 1797
intro 22856
gen 22857
mp 1051 22855 22858
intro 22859
mp 1054 22853 22860
intro 22861
gen 22862
mp 1058 22852 22863
intro 22864
= 558 1137
imp 22866 89
all 22867
imp 22868 89
* 127 64
= 22870 69
spec 22867 64 1797
= 18294 1
* 456 5
= 18311 265
refl 22874
law 22876
subst 22875 456 17 1797 22877
= 1 18311
spec 16032 5 16791
subst 22879 22874 22870 22880 22877
subst 22873 22874 69 22878 22881
mp 22871 22872 22882
intro 22883
mp 22869 1797 22884
intro 22885
gen 22886
mp 496 1797 22887
intro 22888
dne 22889
intro 22890
gen 22891
gen 22892
gen 22893
mp 1048 22865 22894
intro 22895
imp 618 1039
all 22897
all 22898
imp 16342 1039
spec 22898 208 1797
spec 22900 1 22901
mp 16338 22902 16346
gen 22903
intro 22904
all 22900
imp 22898 22906
all 22907
imp 16356 1039
all 22909
ind 22898
mp 22910 22911 16388
spec 849 1 1797
imp 17357 802
imp 283 22914
spec 225 51 1797
spec 22915 1 22916
mp 283 22917 22057
refl 51
law 22919
subst 317 51 1 1797 22920
mp 317 1797 22921
intro 22922
mp 17357 22918 22923
mp 802 22913 22924
mp 814 22925 1797
imp 19485 89
imp 434 1039
spec 22928 1 1797
mp 618 22929 1797
spec 17358 1 17359
mp 802 22931 1797
mp 381 22932 15567
intro 22933
mp 771 22930 22934
imp 16395 89
spec 16394 1 1797
imp 505 484
imp 14828 22938
spec 853 5 17910
spec 22939 17 22940
mp 806 22941 1797
mp 14828 22942 1797
mp 329 17769 22943
intro 22944
mp 19483 22937 22945
intro 22946
intro 22947
mp 1034 1797 22744
intro 22949
dne 22950
mp 806 22948 22951
intro 22952
mp 1034 1797 17771
intro 22954
dne 22955
mp 813 22953 22956
intro 22957
mp 1035 22958 1797
mp 22936 1797 22959
intro 22960
gen 22961
mp 1037 22935 22962
intro 22963
dne 22964
intro 22965
mp 618 1797 1797
intro 22967
intro 22968
mp 840 1797 22969
intro 22970
dne 22971
mp 618 22966 22972
intro 22973
mp 802 1797 1797
intro 22975
intro 22976
mp 840 1797 22977
intro 22978
dne 22979
mp 802 22974 22980
intro 22981
mp 841 1797 1797
intro 22983
intro 22984
mp 843 1797 22985
intro 22986
dne 22987
mp 841 22982 22988
intro 22989
mp 843 1797 22744
intro 22991
dne 22992
mp 806 22990 22993
intro 22994
mp 844 22995 1797
mp 22927 1797 22996
intro 22997
gen 22998
mp 846 22926 22999
intro 23000
dne 23001
mp 1038 1797 23002
intro 23003
imp 92 89
imp 813 23005
imp 23006 89
spec 1036 1 1797
mp 92 17769 22854
intro 23009
mp 23007 23008 23010
intro 23011
mp 1038 1797 23012
intro 23013
mp 814 23004 23014
intro 23015
dne 23016
mp 1038 1797 23017
intro 23018
= 353 5
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
imp 1033 23024
imp 23025 89
spec 1036 338 1797
mp 1033 1797 1797
spec 102 338 1797
subst 23023 0 1 3279 23029
mp 23023 23028 23030
intro 23031
mp 23026 23027 23032
intro 23033
mp 1038 1797 23034
intro 23035
mp 207 23019 23036
intro 23037
dne 23038
intro 23039
intro 23040
imp 1136 1039
spec 23042 1 1797
mp 434 23043 17890
intro 23044
gen 23045
mp 22898 23041 23046
intro 23047
gen 23048
intro 23049
gen 23050
mp 22908 22912 23051
mp 22899 22905 23052
mp 1040 22896 23053
intro 23054
= 8 51
imp 23056 89
all 23057
imp 23058 89
imp 1026 89
imp 23059 23060
imp 802 23061
all 23062
+ 366 1
* 338 338
= 23064 23065
imp 23066 89
all 23067
imp 23068 89
= 23064 875
imp 23070 89
all 23071
imp 23072 89
imp 219 23060
imp 802 23074
all 23075
imp 23076 1033
imp 23073 23077
imp 387 23078
spec 1021 338 1797
spec 23079 51 23080
mp 387 23081 3758
+ 366 51
= 23083 23065
spec 23067 51 1797
= 23083 1
= 1 23065
= 23065 1
* 2198 2198
= 23089 1
+ 2198 2198
spec 2392 2198 2398
* 51 2198
+ 23093 23093
= 23094 1
+ 2198 23093
= 23096 2390
= 23093 1
+ 861 861
= 23099 1
+ 51 861
= 23101 275
refl 23101
law 23103
subst 23102 861 51 8446 23104
+ 1 861
= 23099 23106
refl 23099
law 23108
subst 23107 861 51 8446 23109
subst 23100 23101 2198 23105 23110
spec 8453 51 8454
subst 23098 23099 2198 23111 23112
refl 23096
law 23114
subst 23097 23093 2198 23113 23115
+ 1 23093
= 23094 23117
refl 23094
law 23119
subst 23118 23093 2198 23113 23120
subst 23095 23096 23091 23116 23121
spec 2245 2198 2252
subst 23090 23094 23091 23122 23123
subst 23090 23091 2200 23092 23124
* 2198 338
= 23126 2243
refl 23126
law 23128
subst 23127 338 2198 2460 23129
= 23065 4357
refl 23065
law 23132
subst 23131 338 2198 2460 23133
subst 23088 23126 23089 23130 23134
subst 23088 23089 2200 23125 23135
subst 23087 23065 2200 23136 23133
= 23083 5251
refl 23083
law 23139
subst 23138 366 2199 2465 23140
subst 23086 2385 2200 2408 23141
subst 23086 2200 23065 23137 23142
mp 23084 23085 23143
intro 23144
mp 23069 23082 23145
= 383 51
imp 23147 89
all 23148
imp 23149 89
spec 196 51 1797
imp 123 802
imp 933 23152
all 23153
spec 140 338 1797
spec 23154 1 23155
spec 23153 51 23156
mp 802 23157 1797
mp 23059 23158 1797
mp 23150 23151 23159
intro 23160
intro 23161
intro 23162
gen 23163
mp 23063 23146 23164
mp 1033 23055 23165
intro 23166
all 15253
imp 23168 1007
imp 802 23169
all 23170
imp 23171 89
imp 933 23172
imp 23173 89
imp 1017 23174
imp 23174 1017
imp 23176 89
imp 23175 23177
spec 1005 5 1797
mp 23176 1797 1797
intro 23180
intro 23181
mp 23178 23179 23182
intro 23183
dne 23184
mp 933 1797 1797
imp 3237 16391
imp 802 23187
spec 23188 1 1797
mp 802 23189 1797
imp 16374 89
imp 23191 3237
spec 871 5 1797
spec 23192 1 23193
imp 15216 89
all 23195
spec 922 17 1797
+ 1914 1
= 23198 142
imp 23199 89
all 23200
imp 23201 89
= 940 1914
imp 23203 89
all 23204
imp 23205 89
= 4249 4531
imp 23207 89
all 23208
imp 23209 89
+ 4531 1
= 23211 5
imp 23212 89
all 23213
imp 23214 89
imp 23215 4262
imp 23210 23216
spec 4277 1594 4278
spec 23217 127 23218
mp 23206 23219 1797
= 23198 250
imp 23221 89
all 23222
imp 23223 89
= 23211 249
imp 23225 89
all 23226
imp 23227 89
imp 1970 23215
imp 23228 23229
* 1165 1165
+ 23231 1
= 23232 17
imp 23233 89
all 23234
imp 23235 89
= 23232 5
imp 23237 89
all 23238
imp 23239 89
imp 123 23240
imp 23236 23241
all 23242
spec 140 1594 1797
spec 23243 252 23244
spec 23230 127 23245
= 940 17
imp 23247 89
all 23248
imp 23249 89
= 23211 69
imp 23251 89
all 23252
imp 23253 89
imp 21442 23254
imp 23250 23255
= 4249 127
imp 23257 89
all 23258
imp 23259 89
= 21816 163
imp 23261 89
all 23262
imp 23263 89
imp 123 23264
imp 23260 23265
all 23266
= 4266 127
imp 23268 89
all 23269
imp 23270 89
= 21887 163
imp 23272 89
all 23273
imp 23274 89
imp 123 23275
imp 23271 23276
all 23277
all 23278
spec 172 183 1797
spec 23279 1 23280
spec 23267 183 23281
spec 23256 1 23282
imp 136 21442
imp 944 23284
= 4249 17
imp 23286 89
all 23287
imp 23288 89
imp 123 4262
imp 23289 23290
all 23291
spec 140 183 1797
spec 23292 5 23293
spec 23285 1 23294
mp 16370 23295 1797
imp 15233 136
spec 23297 1 1797
mp 15216 23298 1797
mp 123 23296 23299
mp 16374 23283 23300
mp 16374 23301 23300
mp 23224 23246 23302
mp 15209 1797 1797
intro 23304
intro 23305
mp 15215 1797 23306
intro 23307
dne 23308
mp 15209 23303 23309
mp 23202 23220 23310
mp 4239 4240 23311
mp 89 1797 23312
intro 23313
gen 23314
mp 23196 23197 23315
intro 23316
dne 23317
intro 23318
mp 869 23194 23319
mp 219 23190 23320
mp 329 23321 1797
intro 23322
intro 23323
intro 23324
gen 23325
mp 23171 23186 23326
intro 23327
mp 23174 23185 23328
intro 23329
intro 23330
intro 23331
gen 23332
gen 23333
mp 1022 23167 23334
intro 23335
mp 812 1797 22977
intro 23337
dne 23338
mp 802 1797 23339
imp 987 89
all 23341
spec 922 5 1797
imp 17365 89
imp 16374 814
imp 16528 23345
imp 505 23346
spec 937 5 1797
spec 23347 17 23348
mp 14828 23349 1797
mp 933 23350 1797
imp 201 16374
imp 21498 23352
imp 123 21442
imp 23250 23354
all 23355
spec 140 6 1797
spec 23356 208 23357
spec 23353 17 23358
imp 136 17885
spec 190 5 1797
spec 23360 1 23361
spec 15217 1 1797
mp 987 23363 1797
mp 123 23362 23364
mp 188 23359 23365
imp 15216 1136
spec 969 17 1797
mp 16528 23368 17371
spec 23367 1 23369
mp 987 23370 1797
mp 434 23366 23371
mp 635 23351 23372
mp 23344 23373 1797
mp 89 1797 23374
intro 23375
gen 23376
mp 23342 23343 23377
intro 23378
dne 23379
intro 23380
intro 23381
intro 23382
gen 23383
mp 997 23340 23384
intro 23385
intro 23386
mp 1001 1797 23387
mp 802 22913 1797
mp 814 23389 1797
all 15234
imp 23391 16391
imp 802 23392
spec 23393 1 1797
spec 837 1 1797
spec 836 17 23395
= 64 17
spec 327 5 1797
= 1994 1
subst 9600 59 64 2312 14544
subst 23399 59 17 1797 23400
mp 23397 23398 23401
intro 23402
mp 329 23396 23403
mp 16528 17462 1797
mp 455 17458 23405
mp 1607 23406 17466
intro 23407
mp 1301 23404 23408
mp 206 23409 16599
intro 23410
mp 3303 16558 23411
mp 283 22917 23412
imp 16374 1206
spec 204 5 1797
spec 23414 17 23415
mp 635 23416 1797
subst 17844 51 1 15567 4462
subst 9600 59 5 23418 14544
subst 1205 59 17 1797 23419
mp 1243 23417 23420
intro 23421
mp 317 23422 22921
intro 23423
mp 17357 23413 23424
mp 802 23394 23425
= 1907 529
imp 23427 89
all 23428
imp 23429 89
imp 23430 23297
= 971 688
imp 23432 89
all 23433
imp 23434 89
= 881 688
imp 23436 89
all 23437
imp 23438 89
= 4266 875
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 23439 23444
imp 23445 89
imp 23446 123
imp 23435 23447
all 23448
spec 991 127 1797
spec 23449 5 23450
spec 23431 1 23451
all 1140
imp 23453 89
= 971 1137
imp 23455 89
all 23456
imp 23457 89
= 1907 1189
imp 23459 89
all 23460
imp 23461 89
= 16654 5
imp 23463 89
all 23464
imp 23465 89
= 1907 5
imp 23467 89
all 23468
imp 23469 89
imp 23466 23470
imp 23462 23471
= 4526 17
imp 23473 89
all 23474
imp 23475 89
= 4526 5
imp 23477 89
all 23478
imp 23479 89
imp 123 23480
imp 23476 23481
all 23482
spec 140 250 1797
spec 23483 69 23484
spec 23472 127 23485
= 128 142
imp 23487 89
all 23488
imp 23489 89
= 1907 556
imp 23491 89
all 23492
imp 23493 89
imp 136 23494
imp 23490 23495
= 143 529
imp 23497 89
all 23498
imp 23499 89
= 162 530
imp 23501 89
all 23502
imp 23503 89
imp 123 23504
imp 23500 23505
all 23506
= 21045 163
imp 23508 89
all 23509
imp 23510 89
imp 123 23511
imp 21486 23512
all 23513
all 23514
spec 172 5 1797
spec 23515 17 23516
spec 23507 5 23517
spec 23496 5 23518
imp 132 89
imp 16487 89
imp 23521 20609
spec 221 17 1797
spec 23522 5 23523
mp 23520 23524 1797
mp 1282 23519 23525
mp 19524 23526 19570
mp 23458 23486 23527
= 69 127
imp 19549 23466
spec 125 69 1797
spec 23530 127 23531
mp 23529 23532 1797
mp 23454 23528 23533
mp 15252 23452 23534
mp 15216 23535 1797
intro 23536
gen 23537
mp 23168 23426 23538
mp 329 23539 23403
mp 89 1797 23540
intro 23541
all 15217
spec 23393 5 1797
mp 933 23544 1797
= 4526 529
imp 23546 89
all 23547
imp 23548 89
imp 15233 16487
imp 23549 23550
spec 23449 17 23450
spec 23551 1 23552
= 1907 1137
imp 23554 89
all 23555
imp 23556 89
= 4526 1189
imp 23558 89
all 23559
imp 23560 89
imp 23466 23480
imp 23561 23562
= 4539 17
imp 23564 89
all 23565
imp 23566 89
= 4539 5
imp 23568 89
all 23569
imp 23570 89
imp 123 23571
imp 23567 23572
all 23573
spec 140 249 1797
spec 23574 69 23575
spec 23563 127 23576
= 143 142
imp 23578 89
all 23579
imp 23580 89
= 4526 556
imp 23582 89
all 23583
imp 23584 89
imp 16487 23585
imp 23581 23586
= 4111 529
imp 23588 89
all 23589
imp 23590 89
= 21045 530
imp 23592 89
all 23593
imp 23594 89
imp 123 23595
imp 23591 23596
all 23597
= 4254 127
imp 23599 89
all 23600
imp 23601 89
+ 3130 1
= 23603 163
imp 23604 89
all 23605
imp 23606 89
imp 123 23607
imp 23602 23608
all 23609
all 23610
spec 172 17 1797
spec 23611 17 23612
spec 23598 17 23613
spec 23587 5 23614
mp 16688 23615 16735
mp 132 23616 1797
mp 23557 23577 23617
mp 23454 23618 23533
mp 15205 23553 23619
mp 15216 23620 1797
intro 23621
gen 23622
mp 23543 23545 23623
mp 14828 23624 1797
mp 89 1797 23625
intro 23626
mp 215 23542 23627
intro 23628
dne 23629
mp 89 1797 23630
intro 23631
gen 23632
mp 805 1797 23633
intro 23634
dne 23635
intro 23636
mp 618 23637 22972
intro 23638
mp 802 23639 22980
intro 23640
mp 841 23641 22988
intro 23642
mp 806 23643 22993
intro 23644
mp 844 23645 1797
mp 89 1797 23646
intro 23647
gen 23648
mp 846 23390 23649
intro 23650
dne 23651
intro 23652
dne 23653
intro 23654
mp 997 1797 1797
intro 23656
intro 23657
mp 999 1797 23658
intro 23659
dne 23660
mp 997 23655 23661
intro 23662
mp 999 1797 22977
intro 23664
dne 23665
mp 802 23663 23666
intro 23667
mp 1000 23668 1797
intro 23669
mp 1002 23388 23670
intro 23671
gen 23672
mp 1006 23336 23673
intro 23674
spec 871 1 1797
spec 870 5 23676
= 980 127
imp 23678 89
all 23679
imp 23680 89
spec 196 17 1797
+ 875 1
= 23683 127
imp 23684 89
all 23685
imp 23686 89
= 940 1594
imp 23688 89
all 23689
imp 23690 89
+ 1594 1
= 23692 5
imp 23693 89
all 23694
imp 23695 89
imp 23696 21442
imp 23691 23697
* 208 208
spec 23292 23699 23293
spec 23698 17 23700
mp 984 1797 1797
intro 23702
intro 23703
mp 986 1797 23704
intro 23705
dne 23706
mp 984 23701 23707
= 23683 249
imp 23709 89
all 23710
imp 23711 89
= 23692 260
imp 23713 89
all 23714
imp 23715 89
imp 23470 23696
imp 23716 23717
= 23198 17
imp 23719 89
all 23720
imp 23721 89
= 23198 5
imp 23723 89
all 23724
imp 23725 89
imp 123 23726
imp 23722 23727
all 23728
spec 140 23699 1797
spec 23729 250 23730
spec 23718 17 23731
= 23692 163
imp 23733 89
all 23734
imp 23735 89
imp 201 23736
imp 635 23737
* 412 17
+ 23739 1
= 23740 556
imp 23741 89
all 23742
imp 23743 89
imp 123 23744
imp 4494 23745
all 23746
* 939 17
+ 23748 1
= 23749 163
imp 23750 89
all 23751
imp 23752 89
imp 123 23753
imp 944 23754
all 23755
all 23756
spec 172 208 1797
spec 23757 5 23758
spec 23747 208 23759
spec 23738 5 23760
mp 618 23761 1797
mp 618 23762 1797
mp 23712 23732 23763
mp 975 23764 1797
mp 23687 23708 23765
mp 23681 23682 23766
intro 23767
mp 839 23677 23768
intro 23769
intro 23770
gen 23771
gen 23772
gen 23773
mp 992 23675 23774
intro 23775
imp 987 434
imp 16528 23777
spec 966 5 1797
spec 23778 1 23779
mp 933 23780 1797
mp 900 23781 1797
intro 23782
gen 23783
intro 23784
gen 23785
mp 970 23776 23786
intro 23787
= 184 17
imp 23789 89
all 23790
imp 23791 89
spec 196 5 1797
= 971 17
imp 23794 89
all 23795
imp 23796 89
= 184 249
imp 23798 89
all 23799
imp 23800 89
= 980 260
imp 23802 89
all 23803
imp 23804 89
imp 23470 16374
imp 23805 23806
spec 23356 250 23357
spec 23807 5 23808
spec 962 5 1797
mp 933 23810 1797
mp 23801 23809 23811
= 971 250
imp 23813 89
all 23814
imp 23815 89
= 1907 249
imp 23817 89
all 23818
imp 23819 89
imp 1970 23470
imp 23820 23821
spec 23483 252 23484
spec 23822 5 23823
= 1907 69
imp 23825 89
all 23826
imp 23827 89
imp 136 23828
imp 132 23829
spec 23515 1 23516
spec 170 5 23831
spec 23830 1 23832
mp 123 23833 1797
mp 123 23834 1797
mp 23816 23824 23835
mp 893 1797 1797
intro 23837
intro 23838
mp 899 1797 23839
intro 23840
dne 23841
mp 893 23836 23842
mp 23797 23812 23843
mp 23792 23793 23844
intro 23845
mp 215 4512 23846
intro 23847
intro 23848
gen 23849
gen 23850
mp 967 23788 23851
intro 23852
s 1446
+ 23854 1
= 23855 250
imp 23856 89
all 23857
imp 23858 89
= 7 23854
imp 23860 89
all 23861
imp 23862 89
= 184 16504
imp 23864 89
all 23865
imp 23866 89
= 16505 5
imp 23868 89
all 23869
imp 23870 89
imp 23871 201
imp 23867 23872
s 55
spec 16377 23874 16378
spec 23873 252 23875
= 208 23874
= 6 1
imp 23878 201
spec 125 208 1797
spec 23879 23874 23880
= 1 23854
= 23854 1
spec 15 1 1797
spec 14 51 23884
+ 5 51
= 1 23886
= 23886 1
s 3750
s 17956
= 23890 208
add0 1
law 23892
refl 23889
law 23894
subst 23891 3750 1 23893 23895
addS 1 0
law 23897
subst 23888 23889 208 23896 23898
refl 5251
law 23900
subst 23887 5251 208 23899 23901
= 23854 208
refl 23874
law 23904
subst 23903 55 1 4370 23905
subst 23883 208 5251 23902 23906
subst 23883 5251 275 23885 23907
subst 23882 23874 275 23908 23905
subst 23878 5251 275 23885 23902
subst 23878 275 23874 23909 23910
mp 23877 23881 23911
mp 23863 23876 23912
= 16505 249
imp 23914 89
all 23915
imp 23916 89
imp 1970 23871
imp 23917 23918
= 19526 17
imp 23920 89
all 23921
imp 23922 89
= 19526 5
imp 23924 89
all 23925
imp 23926 89
imp 123 23927
imp 23923 23928
all 23929
spec 140 23874 1797
spec 23930 252 23931
spec 23919 252 23932
= 16505 69
imp 23934 89
all 23935
imp 23936 89
imp 123 23937
imp 279 23938
imp 933 23939
spec 16537 1 16538
spec 16536 1 23941
spec 23940 1 23942
mp 802 23943 1797
spec 16724 1 16729
mp 352 23945 16731
mp 802 23946 1797
mp 283 23944 23947
mp 107 23948 16604
mp 23859 23933 23949
= 252 252
= 250 1
imp 23952 1970
spec 125 252 1797
spec 23953 252 23954
mp 23951 23955 14504
mp 885 23950 23956
mp 23859 23913 23957
intro 23958
gen 23959
mp 963 23853 23960
intro 23961
= 946 23748
imp 23963 89
all 23964
imp 23965 89
s 1419
+ 23967 1
* 1165 127
= 23968 23969
imp 23970 89
all 23971
imp 23972 89
+ 23969 1
= 23974 5
imp 23975 89
all 23976
imp 23977 89
= 23968 5
imp 23979 89
all 23980
imp 23981 89
imp 23978 23982
imp 23973 23983
s 10142
+ 23985 1
= 23986 17
imp 23987 89
all 23988
imp 23989 89
= 23986 5
imp 23991 89
all 23992
imp 23993 89
imp 123 23994
imp 23990 23995
all 23996
s 163
spec 140 23998 1797
spec 23997 21525 23999
spec 23984 70 24000
+ 161 51
+ 24002 1
= 24003 23748
imp 24004 89
all 24005
imp 24006 89
= 946 24002
imp 24008 89
all 24009
imp 24010 89
+ 1419 51
= 23968 24012
imp 24013 89
all 24014
imp 24015 89
+ 24012 1
= 24017 5
imp 24018 89
all 24019
imp 24020 89
imp 24021 23982
imp 24016 24022
+ 163 51
spec 23997 24024 23999
spec 24023 21525 24025
= 23998 24024
= 945 1
imp 24028 23982
spec 125 23998 1797
spec 24029 24024 24030
+ 51 1995
= 1 24002
= 24002 1
+ 1995 51
spec 2025 51 2026
= 24002 5251
refl 24024
law 24038
subst 24037 163 1995 2106 24039
subst 24034 24035 24032 24036 24040
subst 24033 24024 24032 24041 24039
s 1995
+ 1329 51
= 1 24044
= 24044 1
+ 1995 0
s 24047
+ 1329 0
s 24049
= 24050 208
add0 1995
law 24052
refl 24048
law 24054
subst 24051 24047 1995 24053 24055
addS 1995 0
law 24057
subst 24046 24048 24043 24056 24058
refl 24035
law 24060
subst 24045 24035 24043 24059 24061
= 945 208
refl 23998
law 24064
subst 24063 163 1995 2106 24065
subst 24028 24043 24035 24062 24066
subst 24028 24035 24032 24036 24067
subst 24028 24032 24024 24042 24068
mp 24027 24031 24069
mp 24011 24026 24070
+ 161 17
+ 24072 1
= 24073 23748
imp 24074 89
all 24075
imp 24076 89
= 24003 24072
imp 24078 89
all 24079
imp 24080 89
+ 1419 127
= 24017 24082
imp 24083 89
all 24084
imp 24085 89
+ 24082 1
= 24087 5
imp 24088 89
all 24089
imp 24090 89
imp 24091 24021
imp 24086 24092
+ 10142 51
+ 24094 1
= 24095 17
imp 24096 89
all 24097
imp 24098 89
= 24095 5
imp 24100 89
all 24101
imp 24102 89
imp 123 24103
imp 24099 24104
all 24105
+ 163 5
spec 140 24024 1797
spec 24106 24107 24108
spec 24093 21525 24109
= 162 161
imp 24111 89
all 24112
imp 24113 89
+ 1419 1
= 24115 1419
imp 24116 89
all 24117
imp 24118 89
+ 1419 5
= 24017 24120
imp 24121 89
all 24122
imp 24123 89
imp 283 24124
imp 24119 24125
+ 10142 1
= 24127 10142
imp 24128 89
all 24129
imp 24130 89
+ 10142 17
+ 24132 1
+ 10142 5
= 24133 24134
imp 24135 89
all 24136
imp 24137 89
imp 123 24138
imp 24131 24139
all 24140
+ 15733 1
= 24142 127
imp 24143 89
all 24144
imp 24145 89
+ 15733 17
+ 24147 1
= 24148 150
imp 24149 89
all 24150
imp 24151 89
imp 123 24152
imp 24146 24153
all 24154
all 24155
spec 159 163 1797
spec 24156 163 24157
spec 24141 51 24158
spec 24126 5 24159
spec 107 163 1797
mp 24114 24160 24161
mp 279 24162 1797
mp 24081 24110 24163
= 24107 21525
= 24072 1
imp 24166 24091
spec 125 24107 1797
spec 24167 21525 24168
+ 5 1995
= 1 23748
= 23748 1
* 5232 5
* 14589 17
= 24174 1
+ 1446 163
+ 4432 161
= 24177 1
+ 5 163
+ 17 161
= 24180 25
refl 24179
law 24182
subst 24181 163 1995 2106 24183
= 24177 5195
refl 24176
law 24186
subst 24185 1446 5 4437 24187
subst 24178 24179 24170 24184 24188
* 14589 1
+ 55 558
= 24190 24191
spec 2250 127 2251
spec 24192 5 24193
subst 24175 24176 24170 24189 24194
= 23748 265
= 939 1
= 1 5241
= 5241 1
s 20994
+ 142 0
s 24201
= 24202 208
refl 24200
law 24204
subst 24203 20994 127 20996 24205
addS 127 0
law 24207
subst 24199 24200 412 24206 24208
refl 5239
law 24210
subst 24198 5239 412 24209 24211
subst 24197 5239 5232 5244 24212
refl 21525
law 24214
subst 24196 412 5232 24213 24215
subst 24172 24173 24170 24195 24216
subst 24171 21525 24170 24217 24215
+ 1995 5
spec 2025 5 2026
= 24072 42
refl 24107
law 24222
subst 24221 163 1995 2106 24223
subst 24166 24219 24170 24220 24224
subst 24166 24170 21525 24218 24225
mp 24165 24169 24226
mp 24077 24164 24227
mp 24007 24071 24228
mp 23966 24001 24229
= 23974 556
imp 24231 89
all 24232
imp 24233 89
imp 136 24234
imp 15337 24235
= 21887 530
imp 24237 89
all 24238
imp 24239 89
imp 123 24240
imp 15347 24241
all 24242
= 21968 163
imp 24244 89
all 24245
imp 24246 89
imp 123 24247
imp 15362 24248
all 24249
all 24250
spec 172 412 1797
spec 24251 17 24252
spec 24243 5 24253
spec 24236 1 24254
mp 944 24255 1797
mp 123 24256 1797
mp 23753 24230 24257
intro 24258
intro 24259
intro 24260
gen 24261
gen 24262
gen 24263
gen 24264
mp 957 23962 24265
intro 24266
imp 1206 814
imp 16390 24268
imp 505 24269
spec 928 5 1797
spec 24270 1 24271
mp 484 24272 1797
spec 17358 5 17359
mp 933 24274 1797
mp 1620 24275 19891
intro 24276
mp 924 24273 24277
spec 23414 1 23415
mp 201 24279 1797
mp 202 24278 24280
intro 24281
intro 24282
intro 24283
gen 24284
gen 24285
mp 938 24267 24286
intro 24287
mp 810 1797 1797
intro 24289
intro 24290
mp 812 1797 24291
intro 24292
dne 24293
spec 809 5 24294
mp 484 24295 1797
mp 924 24296 1797
mp 119 1797 24297
intro 24298
intro 24299
intro 24300
intro 24301
gen 24302
gen 24303
mp 929 24288 24304
intro 24305
= 881 183
imp 24307 89
all 24308
imp 24309 89
s 183
+ 24311 1
= 24312 875
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
imp 24310 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
imp 922 24322
all 24323
= 881 0
imp 24325 89
all 24326
imp 24327 89
= 275 875
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
imp 24328 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
ind 922
spec 24336 0 1797
mp 868 24340 1797
intro 24341
mp 24338 24339 24342
= 881 939
imp 24344 89
all 24345
imp 24346 89
s 939
+ 24348 1
= 24349 875
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
imp 24347 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 987 24359
spec 918 5 1797
spec 24360 1 24361
mp 900 24362 1797
mp 916 1797 24363
intro 24364
gen 24365
mp 921 1797 24366
intro 24367
dne 24368
intro 24369
gen 24370
mp 24324 24343 24371
mp 923 24306 24372
intro 24373
= 23683 183
imp 24375 89
all 24376
imp 24377 89
s 6
* 24379 24379
= 24312 24380
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
imp 24378 24385
imp 24386 89
spec 914 208 1797
* 24311 24311
= 7 24389
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 23696 24394
imp 24395 89
= 8 1594
imp 24397 89
all 24398
imp 24399 89
= 875 1
imp 24400 24401
imp 23696 24402
spec 229 23699 1797
spec 24403 6 24404
= 906 5
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
= 8 412
imp 24411 89
all 24412
imp 24413 89
imp 24410 24414
spec 871 6 1797
spec 24415 23699 24416
mp 24317 24417 1797
mp 24378 24405 24418
mp 897 1797 1797
intro 24420
intro 24421
mp 899 1797 24422
intro 24423
dne 24424
mp 897 24419 24425
spec 888 208 1797
subst 24396 23699 6 24426 24427
mp 24387 24388 24428
intro 24429
mp 916 1797 24430
intro 24431
spec 914 1 1797
= 25 183
imp 24434 89
all 24435
imp 24436 89
imp 136 1970
imp 975 24438
= 1907 17
imp 24440 89
all 24441
imp 24442 89
imp 123 23470
imp 24443 24444
all 24445
spec 140 252 1797
spec 24446 5 24447
spec 24439 6 24448
mp 893 24449 23842
spec 117 5 1797
mp 24437 24450 24451
mp 24310 1797 24452
mp 24316 24453 1797
intro 24454
mp 24319 24433 24455
intro 24456
mp 916 1797 24457
intro 24458
mp 24317 24432 24459
intro 24460
dne 24461
intro 24462
gen 24463
gen 24464
mp 919 24374 24465
intro 24466
spec 107 252 1797
mp 885 1797 24468
spec 879 1 1797
mp 879 24469 24470
intro 24471
gen 24472
mp 889 24467 24473
intro 24474
s 252
+ 24476 4360
= 24477 23699
spec 877 4360 1797
+ 873 2649
= 24480 1
+ 1 252
+ 1 24482
+ 51 24483
= 1 875
* 275 275
* 2246 2246
= 24487 1
+ 275 24482
spec 2396 1 2397
spec 2395 24482 24490
* 1 275
+ 8451 24492
* 51 2246
* 5 2246
+ 24494 24495
= 24496 1
+ 275 24492
+ 2246 24495
= 24499 2393
= 24495 1
+ 52 252
+ 4392 250
+ 1 250
= 24503 24504
refl 24502
law 24506
subst 24505 52 1 4398 24507
spec 4410 1 4411
subst 24501 24502 24482 24508 24509
refl 24498
law 24511
subst 24500 24492 24482 24510 24512
+ 1 24495
= 24496 24514
= 24494 1
+ 861 1446
= 24517 1
+ 51 55
+ 51 1446
= 24520 275
refl 24519
law 24522
subst 24521 55 1 4370 24523
= 24517 4374
refl 8452
law 24526
subst 24525 861 51 8446 24527
subst 24518 24519 275 24524 24528
spec 8453 1 8454
subst 24516 8452 275 24529 24530
refl 24493
law 24532
subst 24515 8451 275 24531 24533
subst 24497 24498 24489 24513 24534
spec 2250 1 2251
spec 2249 275 24536
subst 24488 24493 24489 24535 24537
subst 24488 24489 24484 24491 24538
* 275 208
* 2246 6
= 24541 2247
refl 24540
law 24543
subst 24542 208 275 23910 24544
* 1 6
= 875 24546
refl 23699
law 24548
subst 24547 208 275 23910 24549
subst 24401 24540 24486 24545 24550
subst 24401 24486 24484 24539 24551
subst 24485 23699 24484 24552 24549
+ 51 252
+ 24554 4360
+ 51 250
+ 24556 2649
= 24557 1
+ 252 4360
+ 51 24559
+ 250 2649
+ 51 24561
= 24562 275
= 24561 1
+ 252 1
+ 1 24565
+ 250 5
+ 5 24567
= 24568 8
= 881 24504
spec 15 252 1797
spec 24570 1 24571
refl 24566
law 24573
subst 24569 24565 24482 24572 24574
+ 250 8
+ 5 881
= 24576 24577
+ 5 971
= 2689 24579
all 24580
spec 34 252 1797
spec 24581 1 24582
spec 24578 1 24583
subst 24564 24566 24483 24575 24584
refl 24560
law 24586
subst 24563 24559 24483 24585 24587
+ 24556 1
+ 51 881
= 24589 24590
spec 2396 252 2397
spec 24591 4360 24592
subst 24558 24560 24484 24588 24593
= 24480 2650
= 873 1
+ 252 51
spec 24570 51 24571
+ 250 51
= 1 24599
= 24599 1
+ 252 0
s 24602
+ 250 0
s 24604
= 24605 208
add0 252
law 24607
refl 24603
law 24609
subst 24606 24602 252 24608 24610
addS 252 0
law 24612
subst 24601 24603 24476 24611 24613
refl 24597
law 24615
subst 24600 24597 24476 24614 24616
subst 24596 24597 24554 24598 24617
refl 24477
law 24619
subst 24595 24476 24554 24618 24620
subst 24481 24555 24484 24594 24621
subst 24481 24484 23699 24553 24622
mp 24478 24479 24623
intro 24624
gen 24625
mp 880 24475 24626
intro 24627
mp 201 1797 22027
intro 24629
dne 24630
intro 24631
gen 24632
gen 24633
mp 872 24628 24634
intro 24635
+ 246 0
= 24637 0
spec 858 0 1797
= 24637 1
+ 0 0
add0 0
law 24642
= 24637 3750
refl 24637
law 24645
subst 24644 246 0 15676 24646
subst 24640 24641 0 24643 24647
mp 24638 24639 24648
intro 24649
mp 860 1797 24650
= 2447 861
spec 863 0 1797
= 2447 1
subst 24654 51 861 17802 2451
mp 24652 24653 24655
intro 24656
mp 865 24651 24657
intro 24658
mp 868 24636 24659
intro 24660
= 533 127
imp 24662 89
all 24663
imp 24664 89
= 16031 17
spec 24663 59 1797
= 15935 1
* 1422 5
= 24669 1
= 24669 64
refl 3112
law 24672
subst 24671 556 127 1797 24673
subst 24670 456 17 1797 24674
= 1 24669
spec 18318 1 18319
subst 24676 3112 16031 24677 24673
subst 24668 3112 17 24675 24678
mp 24666 24667 24679
intro 24680
mp 24665 1797 24681
intro 24682
gen 24683
mp 496 1797 24684
intro 24685
dne 24686
mp 17740 1797 24687
intro 24688
gen 24689
mp 496 1797 24690
intro 24691
dne 24692
intro 24693
intro 24694
gen 24695
gen 24696
gen 24697
mp 855 24661 24698
intro 24699
spec 826 1 1797
mp 802 24701 1797
mp 814 24702 1797
imp 434 89
imp 802 24704
imp 24705 89
imp 24706 89
imp 329 24707
imp 24708 89
imp 24709 89
all 24710
imp 24711 89
spec 24710 1 1797
spec 836 5 23395
mp 806 24714 1797
spec 3304 5 3305
spec 16724 5 16729
mp 352 24717 16731
mp 933 24718 1797
mp 279 24716 24719
mp 19539 24720 3258
intro 24721
mp 834 24715 24722
mp 206 24723 16599
intro 24724
mp 3303 16558 24725
mp 283 22917 24726
mp 17357 24727 22923
mp 802 1797 24728
spec 225 1 1797
spec 224 5 24730
mp 834 3251 24722
mp 219 24731 24732
mp 815 24733 1797
mp 618 24729 24734
intro 24735
mp 841 22742 24736
intro 24737
mp 844 24713 24738
intro 24739
intro 24740
mp 815 1797 1797
intro 24742
intro 24743
mp 817 1797 24744
intro 24745
dne 24746
mp 815 24741 24747
intro 24748
mp 771 1797 1797
intro 24750
intro 24751
mp 817 1797 24752
intro 24753
dne 24754
mp 771 24749 24755
intro 24756
mp 818 1797 1797
intro 24758
intro 24759
mp 820 1797 24760
intro 24761
dne 24762
mp 818 24757 24763
intro 24764
mp 820 1797 22744
intro 24766
dne 24767
mp 806 24765 24768
intro 24769
mp 821 24770 1797
mp 24712 1797 24771
intro 24772
gen 24773
mp 823 24703 24774
intro 24775
dne 24776
intro 24777
intro 24778
gen 24779
mp 850 24700 24780
intro 24781
mp 206 1797 3284
intro 24783
intro 24784
intro 24785
gen 24786
gen 24787
mp 838 24782 24788
intro 24789
= 1 1449
refl 48
law 24792
subst 24791 48 5 1797 24793
subst 1205 48 0 17962 24794
mp 306 1797 24795
intro 24796
gen 24797
mp 830 1797 24798
intro 24799
dne 24800
intro 24801
gen 24802
mp 833 24790 24803
intro 24804
imp 1011 89
imp 24806 89
imp 771 24807
imp 24808 89
imp 24809 89
imp 329 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
spec 24813 1 1797
mp 815 24750 1797
intro 24817
mp 818 22742 24818
intro 24819
mp 821 24816 24820
intro 24821
mp 24815 1797 24822
intro 24823
dne 24824
intro 24825
intro 24826
gen 24827
mp 810 22975 24828
intro 24829
mp 813 1797 24830
intro 24831
dne 24832
intro 24833
intro 24834
gen 24835
mp 827 24805 24836
intro 24837
+ 17 51
+ 24839 1
= 24840 23886
imp 24841 89
all 24842
imp 24843 89
= 4067 18
imp 24845 89
all 24846
imp 24847 89
= 143 17
imp 24849 89
all 24850
imp 24851 89
imp 24848 24852
all 24853
spec 181 5 1797
spec 24854 1 24855
spec 179 51 24856
= 184 23886
imp 24858 89
all 24859
imp 24860 89
= 24840 183
imp 24862 89
all 24863
imp 24864 89
+ 5239 1
= 24866 412
imp 24867 89
all 24868
imp 24869 89
= 24866 5
imp 24871 89
all 24872
imp 24873 89
imp 16374 24874
imp 24870 24875
+ 5241 1
= 24877 17
imp 24878 89
all 24879
imp 24880 89
= 24877 5
imp 24882 89
all 24883
imp 24884 89
imp 123 24885
imp 24881 24886
all 24887
spec 140 23886 1797
spec 24888 6 24889
spec 24876 5251 24890
= 23886 6
= 24839 1
imp 24893 24874
spec 125 23886 1797
spec 24894 6 24895
= 1 183
= 183 1
spec 2870 51 2871
= 1 24839
+ 17 0
s 24901
= 24902 208
refl 23890
law 24904
subst 24903 17956 5 17958 24905
addS 5 0
law 24907
subst 24893 23890 6 24906 24908
refl 23886
law 24910
subst 24900 23886 6 24909 24911
subst 24898 23886 2246 24899 24912
refl 6
law 24914
subst 24897 6 2246 24913 24915
subst 24893 2246 6 24916 24899
mp 24892 24896 24917
mp 24865 24891 24918
= 7 23886
imp 24920 89
all 24921
imp 24922 89
spec 23353 5251 23358
mp 188 24924 1797
= 208 5251
spec 23879 5251 23880
subst 23887 5251 275 23885 23901
subst 23878 275 5251 24928 23910
mp 24926 24927 24929
mp 24923 24925 24930
mp 24861 24919 24931
mp 24844 24857 24932
intro 24933
gen 24934
gen 24935
mp 798 24838 24936
intro 24937
= 16840 249
imp 24939 89
all 24940
imp 24941 89
= 19618 250
spec 24940 252 1797
= 252 249
subst 19710 70 5 1797 19712
subst 24945 5 70 24946 1980
= 1 17499
subst 24948 19620 19623 19707 19704
subst 19625 19623 19620 24949 19690
subst 19625 19620 250 24947 24950
mp 24943 24944 24951
intro 24952
mp 24942 1797 24953
intro 24954
gen 24955
mp 483 1797 24956
intro 24957
dne 24958
intro 24959
gen 24960
gen 24961
mp 795 24938 24962
intro 24963
+ 726 368
= 24965 664
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
all 24970
imp 24971 89
spec 672 17 1797
+ 17 368
= 24974 664
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
all 24979
imp 24980 89
+ 4597 368
+ 17 370
= 24982 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
+ 3442 368
= 24991 400
imp 24992 89
all 24993
imp 24994 89
imp 24995 89
all 24996
imp 24997 89
+ 3508 368
= 24999 400
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
all 25004
imp 25005 89
+ 3555 368
= 25007 400
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
= 24999 24983
imp 25015 89
all 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
+ 51 17
+ 25022 370
= 24982 25023
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
all 25028
imp 25029 89
imp 25021 25030
imp 25014 25031
+ 3581 368
= 25033 400
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
+ 127 368
= 25041 24983
imp 25042 89
all 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
+ 15494 368
= 25049 25023
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
all 25054
imp 25055 89
imp 25048 25056
imp 25040 25057
all 25058
+ 10661 368
+ 142 370
= 25060 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
all 25066
imp 25067 89
+ 10661 127
+ 25069 368
+ 148 370
= 25070 25071
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 25048 25078
imp 25068 25079
all 25080
all 25081
+ 529 368
= 25083 25061
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
all 25088
imp 25089 89
+ 709 368
= 25091 25071
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
all 25096
imp 25097 89
imp 25048 25098
imp 25090 25099
all 25100
all 25101
all 25102
spec 724 367 1797
spec 25103 726 25104
spec 25082 51 25105
spec 25059 260 25106
spec 25032 51 25107
spec 408 142 1797
mp 3615 25109 1797
mp 25006 25108 25110
spec 408 127 1797
mp 3665 25112 1797
mp 24998 25111 25113
subst 24990 2198 338 3742 25114
subst 24981 727 249 1797 25115
mp 24972 24973 25116
intro 25117
mp 3665 25118 3682
intro 25119
mp 3615 25120 3632
intro 25121
dne 25122
intro 25123
mp 317 25124 3764
mp 778 1797 25125
intro 25126
mp 207 25127 3773
intro 25128
dne 25129
intro 25130
mp 775 25131 3778
mp 778 1797 25132
intro 25133
= 51 338
spec 17358 338 17359
mp 387 25136 3758
= 353 142
imp 25138 89
all 25139
imp 25140 89
= 353 529
imp 25142 89
all 25143
imp 25144 89
spec 738 338 1797
= 353 688
imp 25147 89
all 25148
imp 25149 89
imp 352 3819
imp 25151 89
spec 25148 1 1797
+ 1535 0
= 1 25154
= 25154 1
+ 4360 0
add0 4360
law 25158
= 25154 3750
refl 354
law 25161
subst 25160 353 4360 4386 25162
subst 25156 25157 4360 25159 25163
subst 25155 354 4360 25164 25162
subst 4362 4360 354 25165 4386
subst 4362 354 529 1797 25166
mp 25142 25153 25167
intro 25168
intro 25169
mp 3818 15085 1797
intro 25171
mp 25152 25170 25172
mp 25150 1797 25173
intro 25174
gen 25175
mp 3820 1797 25176
intro 25177
dne 25178
intro 25179
mp 3821 1797 1797
intro 25181
intro 25182
mp 3823 1797 25183
intro 25184
dne 25185
mp 3821 25180 25186
intro 25187
mp 3823 1797 15105
intro 25189
dne 25190
mp 352 25188 25191
intro 25192
mp 3825 1797 1797
intro 25194
intro 25195
mp 3827 1797 25196
intro 25197
dne 25198
mp 352 25199 3744
mp 3824 25193 25200
mp 25145 25146 25201
imp 352 1551
imp 25203 89
spec 25143 1 1797
subst 4362 354 142 1797 25166
mp 25138 25205 25206
intro 25207
intro 25208
mp 1550 15085 1797
intro 25210
mp 25204 25209 25211
mp 25145 1797 25212
intro 25213
gen 25214
mp 1552 1797 25215
intro 25216
dne 25217
intro 25218
mp 1553 1797 1797
intro 25220
intro 25221
mp 1555 1797 25222
intro 25223
dne 25224
mp 1553 25219 25225
intro 25226
mp 1555 1797 15105
intro 25228
dne 25229
mp 352 25227 25230
intro 25231
mp 1557 1797 1797
intro 25233
intro 25234
mp 1559 1797 25235
intro 25236
dne 25237
mp 352 25238 3744
mp 1556 25232 25239
mp 25141 25202 25240
subst 1027 338 51 25241 3741
mp 25135 25137 25242
intro 25243
mp 1560 25244 3842
intro 25245
mp 3828 25246 3830
intro 25247
dne 25248
mp 778 1797 25249
intro 25250
mp 207 3790 25251
intro 25252
dne 25253
mp 778 1797 25254
intro 25255
mp 834 25134 25256
intro 25257
dne 25258
intro 25259
mp 343 25260 3908
intro 25261
mp 3297 25262 3955
intro 25263
intro 25264
intro 25265
intro 25266
gen 25267
gen 25268
gen 25269
gen 25270
gen 25271
mp 787 24964 25272
intro 25273
= 4010 711
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
all 25279
imp 25280 89
+ 4009 691
= 710 25282
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
all 25287
imp 25288 89
+ 10677 3968
+ 4695 3970
= 25290 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 89
all 25296
imp 25297 89
+ 4695 3968
= 25299 15716
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
all 25304
imp 25305 89
= 25290 15716
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25306 25313
imp 25298 25314
+ 3161 529
+ 25316 14308
= 25317 15735
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
= 25317 15744
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
imp 15751 25331
imp 25324 25332
all 25333
spec 15792 150 15793
spec 25334 18 25335
spec 25315 25 25336
+ 3473 3968
+ 3454 3970
= 25338 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 3978 25346
+ 14566 14308
+ 588 14309
= 25348 25349
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 15814 25356
all 25357
+ 148 15762
+ 588 15764
= 25359 25360
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 15772 25367
all 25368
all 25369
spec 686 142 1797
spec 25370 127 25371
spec 25358 17 25372
spec 25347 5 25373
mp 699 25374 1797
mp 25289 25337 25375
+ 528 3968
+ 532 3970
= 25377 25378
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 15853 25385
+ 17 529
+ 25387 14308
+ 532 14309
= 25388 25389
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
all 25394
imp 25395 89
imp 15871 25396
all 25397
+ 528 15762
+ 532 15764
= 25399 25400
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
all 25405
imp 25406 89
imp 15772 25407
all 25408
all 25409
spec 583 142 1797
spec 25410 5 25411
spec 25398 1 25412
spec 25386 17 25413
mp 708 25414 1797
mp 25281 25376 25415
intro 25416
intro 25417
gen 25418
gen 25419
gen 25420
gen 25421
gen 25422
mp 725 25274 25423
intro 25424
= 4007 25282
imp 25426 89
all 25427
imp 25428 89
spec 25296 5 1797
spec 25427 1 1797
+ 542 17
+ 3979 127
= 25433 1
+ 543 17
+ 3990 127
= 25436 1
= 1 4010
subst 25438 675 4013 4087 4084
+ 4017 17
+ 16009 127
= 25441 1
+ 4012 588
+ 4019 4009
= 25444 4020
refl 25443
law 25446
subst 25445 588 532 4082 25447
+ 16009 1
+ 4019 143
= 25449 25450
+ 16237 1
+ 16236 8
= 25452 25453
all 25454
spec 23 4012 1797
spec 25455 127 25456
spec 25451 17 25457
subst 25442 25443 4013 25448 25458
= 25436 14659
refl 25435
law 25461
subst 25460 543 4017 4046 25462
subst 25437 25440 4013 25459 25463
subst 25437 4013 675 25439 25464
= 25433 14659
refl 25432
law 25467
subst 25466 542 543 1797 25468
subst 25434 25435 675 25465 25469
= 1 25433
+ 4098 17
+ 16069 127
= 25473 1
+ 4090 148
+ 4095 709
= 25476 4100
refl 25475
law 25478
subst 25477 148 528 4134 25479
+ 16069 1
+ 4095 4111
= 25481 25482
+ 16287 1
+ 16286 8
= 25484 25485
all 25486
spec 23 4090 1797
spec 25487 142 25488
spec 25483 17 25489
subst 25474 25475 4091 25480 25490
subst 25466 542 4098 4147 25468
subst 25434 25472 4091 25491 25492
subst 25471 25432 4091 25493 25468
subst 4008 4091 25432 25494 4139
subst 4008 25432 675 25470 25495
mp 676 25431 25496
intro 25497
mp 25429 25430 25498
intro 25499
mp 25298 1797 25500
intro 25501
gen 25502
mp 546 1797 25503
intro 25504
dne 25505
mp 25289 1797 25506
intro 25507
gen 25508
mp 549 1797 25509
intro 25510
dne 25511
intro 25512
gen 25513
gen 25514
gen 25515
gen 25516
mp 687 25425 25517
intro 25518
+ 1535 1
= 25520 17
imp 25521 89
imp 342 25522
imp 25523 89
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
all 25528
spec 447 1 1797
spec 446 338 25530
mp 352 25531 3744
= 23064 367
imp 25533 89
all 25534
imp 25535 89
= 383 367
imp 25537 89
all 25538
imp 25539 89
+ 51 368
= 25541 664
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
all 25546
imp 25547 89
= 25541 24983
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
= 7 367
imp 25556 89
all 25557
imp 25558 89
imp 25559 381
imp 25540 25560
imp 25555 25561
= 184 367
imp 25563 89
all 25564
imp 25565 89
imp 25559 119
imp 25566 25567
imp 25048 25568
all 25569
spec 640 367 1797
spec 25570 51 25571
spec 25562 338 25572
+ 726 370
= 25541 25574
imp 25575 89
all 25576
imp 25577 89
imp 25578 89
all 25579
imp 25580 89
+ 3442 370
= 25541 25582
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
all 25587
imp 25588 89
= 24991 24983
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
imp 25596 25555
imp 25589 25597
+ 127 370
= 25541 25599
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
all 25604
imp 25605 89
imp 25048 25555
imp 25606 25607
all 25608
+ 142 368
= 25610 25599
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
= 25610 24983
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
all 25622
imp 25623 89
imp 25048 25624
imp 25617 25625
all 25626
all 25627
spec 662 367 1797
spec 25628 51 25629
spec 25609 249 25630
spec 25598 338 25631
= 24965 400
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
= 24974 25582
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
imp 25596 25646
= 24974 25599
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
all 25652
imp 25653 89
imp 25048 25654
all 25655
spec 578 367 1797
spec 25656 249 25657
spec 25647 51 25658
spec 408 17 1797
mp 1573 25660 1797
mp 25639 25659 25661
mp 25581 25632 25662
mp 24972 25663 1797
mp 25548 25573 25664
+ 338 338
= 25666 367
spec 25538 338 1797
= 25666 1
+ 2198 338
= 25670 2390
refl 25670
law 25672
subst 25671 338 2198 2460 25673
+ 1 338
= 25666 25675
refl 25666
law 25677
subst 25676 338 2198 2460 25678
subst 25669 25670 23091 25674 25679
subst 25669 23091 2200 23092 25680
subst 25669 2200 367 4760 25681
mp 25667 25668 25682
intro 25683
mp 25540 25665 25684
= 23083 367
spec 25534 51 1797
subst 23086 2200 367 4760 23142
mp 25686 25687 25688
intro 25689
mp 25536 25685 25690
mp 25135 25137 25691
intro 25692
+ 4285 1
= 25694 127
imp 25695 89
imp 342 25696
imp 25697 89
imp 25698 770
= 25520 142
imp 25700 89
imp 342 25701
imp 25702 89
imp 25703 3678
all 25704
imp 449 3616
= 457 688
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
imp 434 25711
imp 25712 89
imp 455 25713
imp 25714 89
imp 25706 25715
imp 25716 89
imp 20962 25717
all 25718
all 25719
spec 472 17 1797
spec 25720 338 25721
spec 25705 5 25722
spec 25699 1 25723
mp 25524 25724 1797
subst 770 1 51 1797 25725
mp 1573 25693 25726
intro 25727
mp 342 15668 1797
mp 207 25729 1797
mp 317 25728 25730
mp 89 1797 25731
intro 25732
= 0 338
spec 3304 338 3305
mp 352 25735 3744
+ 0 368
= 25737 664
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
= 25737 24983
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25559 347
imp 4753 25752
imp 25751 25753
spec 25570 0 25571
spec 25754 338 25755
= 25737 25574
imp 25757 89
all 25758
imp 25759 89
imp 25760 89
all 25761
imp 25762 89
= 25737 25582
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
imp 25596 25751
imp 25770 25771
= 25737 25599
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25048 25751
imp 25779 25780
all 25781
spec 25628 0 25629
spec 25782 249 25783
spec 25772 338 25784
= 24965 371
imp 25786 89
all 25787
imp 25788 89
imp 25789 89
all 25790
imp 25791 89
spec 25647 0 25658
spec 379 17 1797
mp 1619 25794 1797
mp 25792 25793 25795
mp 25763 25785 25796
mp 24972 25797 1797
mp 25744 25756 25798
mp 4753 25799 4767
mp 25536 25800 25690
mp 25734 25736 25801
intro 25802
subst 770 1 0 1797 25725
mp 1619 25803 25804
mp 89 1797 25805
intro 25806
mp 207 25733 25807
intro 25808
dne 25809
intro 25810
mp 25521 1797 1797
intro 25812
intro 25813
mp 25523 1797 25814
intro 25815
dne 25816
mp 25521 25811 25817
intro 25818
mp 25523 1797 3895
intro 25820
dne 25821
mp 342 25819 25822
intro 25823
mp 25524 25824 1797
mp 89 1797 25825
intro 25826
gen 25827
mp 25526 1797 25828
intro 25829
dne 25830
mp 89 1797 25831
intro 25832
gen 25833
mp 25529 25532 25834
intro 25835
dne 25836
intro 25837
gen 25838
mp 673 25519 25839
intro 25840
= 690 22465
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
= 3969 22473
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
= 15807 22482
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
all 25860
imp 25861 89
+ 3580 15762
+ 688 15764
= 25863 25864
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
all 25869
imp 25870 89
* 3580 148
+ 3161 25872
= 25873 22482
imp 25874 89
all 25875
imp 25876 89
spec 25869 150 1797
* 3161 150
+ 688 25879
* 3161 25
+ 142 25881
= 25880 25882
spec 25875 25 1797
= 25873 1
+ 3996 3968
* 3580 142
+ 3161 25887
* 3580 17
+ 25888 25889
= 25890 1
+ 529 15815
+ 25892 3968
+ 688 21308
+ 25894 25889
= 25895 1
+ 20865 15815
+ 688 25889
+ 25898 21308
= 25899 1
+ 22473 15815
+ 15864 21308
= 25902 1
+ 16236 142
+ 14366 25904
* 3580 150
+ 529 25906
= 1 25907
= 25907 1
+ 14366 16236
+ 142 25910
* 5 3580
+ 25912 16831
+ 529 25913
= 25914 1
+ 142 16236
+ 14366 25916
+ 529 16831
+ 25912 25918
+ 25912 1
= 25919 25920
spec 4113 16236 4114
refl 25917
law 25923
subst 25921 25916 25904 25922 25924
+ 529 25920
+ 25912 4111
= 25926 25927
spec 10195 14366 10196
spec 25928 16236 25929
subst 25915 25917 25905 25925 25930
= 25907 4111
= 25906 1
* 3161 42
* 3580 622
= 25935 1
+ 3970 15815
+ 14308 21308
= 25938 1
+ 14366 15815
+ 25912 21308
= 25941 25920
spec 17089 17 17090
refl 25940
law 25944
subst 25942 15815 16236 25943 25945
+ 1 21308
= 25938 25947
spec 17089 1 17090
refl 25937
law 25950
subst 25948 3970 14366 25949 25951
subst 25939 25940 25910 25946 25952
* 9538 8
+ 15762 15764
= 25954 25955
all 25956
spec 74 3161 1797
spec 25957 1 25958
spec 14311 17 25959
subst 25936 25937 25910 25953 25960
= 25906 14309
= 128 14659
spec 15 17 1797
spec 25963 1 25964
refl 25881
law 25966
subst 25962 25 42 25965 25967
subst 25933 25934 25910 25961 25968
refl 25882
law 25970
subst 25932 25881 25910 25969 25971
subst 25909 25911 25905 25931 25972
subst 25908 25882 25905 25973 25971
+ 14366 142
+ 25975 16236
+ 25912 529
+ 25977 16831
= 25978 1
+ 25977 1
= 25980 25927
* 17 9538
+ 25982 5
+ 25983 1
+ 25982 8
= 25984 25985
all 25986
spec 23 14366 1797
spec 25987 142 25988
spec 25981 16236 25989
subst 25979 25917 25905 25925 25990
+ 25975 15815
+ 25977 21308
= 25993 25980
refl 25992
law 25995
subst 25994 15815 16236 25943 25996
= 25902 25947
= 15864 1
+ 142 14366
spec 4113 14366 4114
= 15864 4111
refl 22473
law 26003
subst 26002 3970 14366 25949 26004
subst 25999 26000 25975 26001 26005
refl 25901
law 26007
subst 25998 22473 25975 26006 26008
subst 25903 25992 25976 25997 26009
subst 25903 25976 25905 25991 26010
subst 25903 25905 25882 25974 26011
= 25899 25947
refl 25897
law 26014
subst 26013 20865 22473 1797 26015
subst 25900 25901 25882 26012 26016
+ 16236 529
+ 22531 26018
= 1 25899
+ 22531 529
+ 26021 16236
* 17 3580
+ 26023 688
+ 26024 16831
= 26025 1
+ 529 16236
+ 22531 26027
+ 688 16831
+ 26023 26029
+ 26023 1
= 26030 26031
spec 10205 16236 10206
refl 26028
law 26034
subst 26032 26027 26018 26033 26035
+ 26024 1
+ 26023 4254
= 26037 26038
* 127 9538
+ 26040 5
+ 26041 1
+ 26040 8
= 26042 26043
all 26044
spec 23 22531 1797
spec 26045 529 26046
spec 26039 16236 26047
subst 26026 26028 26019 26036 26048
+ 26021 15815
+ 26024 21308
= 26051 26037
refl 26050
law 26053
subst 26052 15815 16236 25943 26054
= 25898 1
+ 529 22531
spec 10205 22531 10206
= 25898 4254
spec 17089 5 17090
refl 20865
law 26061
subst 26059 3968 22531 26060 26062
subst 26056 26057 26021 26058 26063
subst 26013 20865 26021 26064 26015
subst 25900 26050 26022 26055 26065
subst 25900 26022 26019 26049 26066
subst 26020 25897 26019 26067 26015
+ 26018 22531
+ 16831 688
+ 26070 26023
= 26071 1
+ 16236 26021
+ 16831 26031
+ 16831 1
+ 26023 26075
= 26074 26076
* 142 9538
+ 26078 8
+ 26078 1
+ 5 26080
= 26079 26081
all 26082
spec 34 16236 1797
spec 26083 22531 26084
spec 26077 529 26085
+ 16236 26057
+ 688 26023
+ 16831 26088
= 26089 26075
refl 26087
law 26091
subst 26090 26057 26021 26058 26092
+ 26070 1
+ 16831 4254
= 26094 26095
+ 26078 5
+ 26097 1
= 26098 26079
all 26099
spec 23 16236 1797
spec 26100 529 26101
spec 26096 22531 26102
subst 26072 26087 26073 26093 26103
subst 26072 26073 26019 26086 26104
+ 26018 3968
+ 26070 25889
= 26107 26094
refl 26106
law 26109
subst 26108 3968 22531 26060 26110
+ 1 25889
= 25895 26112
= 25894 1
= 25894 4254
refl 25892
law 26116
subst 26115 15815 16236 25943 26117
subst 26114 26027 26018 26033 26118
refl 25893
law 26120
subst 26113 25892 26018 26119 26121
subst 25896 26106 26069 26111 26122
subst 25896 26069 26019 26105 26123
subst 25896 26019 25897 26068 26124
subst 25896 25897 25882 26017 26125
= 25890 26112
refl 25886
law 26128
subst 26127 3996 25892 1797 26129
subst 25891 25893 25882 26126 26130
+ 16286 688
+ 22531 26132
= 1 25890
+ 26132 22531
* 142 3580
+ 26136 3161
+ 26137 26023
= 26138 1
+ 22531 688
+ 16286 26140
+ 26136 26031
+ 26136 1
+ 26023 26143
= 26142 26144
* 529 9538
+ 26146 8
+ 26146 1
+ 5 26148
= 26147 26149
all 26150
spec 34 16286 1797
spec 26151 22531 26152
spec 26145 688 26153
+ 688 22531
+ 16286 26155
+ 3161 26023
+ 26136 26157
= 26158 26143
+ 1 3161
= 10909 26160
spec 15 688 1797
spec 26161 22531 26162
refl 26156
law 26164
subst 26159 26155 26140 26163 26165
+ 26137 1
+ 26136 10909
= 26167 26168
+ 26146 5
+ 26170 1
= 26171 26147
all 26172
spec 23 16286 1797
spec 26173 688 26174
spec 26169 22531 26175
subst 26139 26156 26141 26166 26176
subst 26139 26141 26133 26154 26177
+ 26132 3968
+ 26137 25889
= 26180 26167
refl 26179
law 26182
subst 26181 3968 22531 26060 26183
= 25888 1
+ 688 16286
spec 26161 16286 26162
= 25888 10909
spec 17089 127 17090
refl 3996
law 26190
subst 26188 3995 16286 26189 26191
subst 26185 26186 26132 26187 26192
subst 26127 3996 26132 26193 26129
subst 25891 26179 26135 26184 26194
subst 25891 26135 26133 26178 26195
subst 26134 25886 26133 26196 26129
+ 22531 16286
+ 688 26198
+ 26023 26136
+ 3161 26200
= 26201 1
+ 22531 26186
+ 3161 26136
+ 26023 26204
= 26205 26031
refl 26203
law 26207
subst 26206 26186 26132 26187 26208
+ 3161 26031
+ 26023 10909
= 26210 26211
+ 3580 8
+ 5 14645
= 26213 26214
all 26215
spec 34 688 1797
spec 26216 22531 26217
spec 26212 16286 26218
subst 26202 26203 26133 26209 26219
= 25873 10909
= 25872 1
* 3161 622
* 3580 528
= 26224 1
+ 3968 3995
+ 25889 25887
= 26227 1
+ 22531 3995
+ 26023 25887
= 26230 26031
refl 26229
law 26232
subst 26231 3995 16286 26189 26233
+ 1 25887
= 26227 26235
refl 26226
law 26237
subst 26236 3968 22531 26060 26238
subst 26228 26229 26198 26234 26239
* 3580 25
+ 25889 14309
= 26241 26242
spec 25957 5 25958
spec 26243 127 26244
subst 26225 26226 26198 26240 26245
= 25872 14309
refl 25879
law 26248
subst 26247 150 622 8247 26249
subst 26222 26223 26198 26246 26250
refl 25880
law 26252
subst 26221 25879 26198 26251 26253
subst 25885 26199 26133 26220 26254
subst 25885 26133 25886 26197 26255
subst 25885 25886 25882 26131 26256
mp 25883 25884 26257
intro 26258
mp 25877 25878 26259
intro 26260
mp 25871 1797 26261
intro 26262
gen 26263
mp 22476 1797 26264
intro 26265
dne 26266
mp 25862 1797 26267
intro 26268
gen 26269
mp 22479 1797 26270
intro 26271
dne 26272
mp 25855 1797 26273
intro 26274
gen 26275
mp 546 1797 26276
intro 26277
dne 26278
mp 25848 1797 26279
intro 26280
gen 26281
mp 549 1797 26282
intro 26283
dne 26284
intro 26285
intro 26286
gen 26287
gen 26288
gen 26289
gen 26290
mp 663 25841 26291
intro 26292
+ 5 142
= 980 26294
imp 26295 89
all 26296
imp 26297 89
imp 26298 136
imp 657 26299
+ 5 529
= 184 26301
imp 26302 89
all 26303
imp 26304 89
imp 26305 123
imp 708 26306
all 26307
spec 630 17 1797
spec 26308 5 26309
spec 26300 1 26310
mp 566 26311 1797
= 128 622
imp 26313 89
all 26314
imp 26315 89
imp 16487 16374
imp 4494 26317
spec 23356 17 23357
spec 26318 42 26319
mp 635 26320 1797
spec 26314 1 1797
mp 2870 26322 25965
intro 26323
mp 26316 26321 26324
mp 626 26312 26325
mp 123 3241 26326
= 7 532
imp 26328 89
all 26329
imp 26330 89
= 184 26294
imp 26332 89
all 26333
imp 26334 89
imp 26335 123
imp 650 26336
spec 26308 1 26309
spec 26337 5 26338
+ 17 530
= 26340 20847
imp 26341 89
all 26342
imp 26343 89
imp 26344 89
all 26345
imp 26346 89
imp 657 26347
= 20921 22465
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 708 26355
all 26356
spec 578 17 1797
spec 26357 5 26358
spec 26348 1 26359
mp 566 26360 1797
mp 575 26339 26361
= 128 532
imp 26363 89
all 26364
imp 26365 89
spec 16489 2863 16490
mp 434 26367 1797
= 18 2863
spec 26364 5 1797
spec 25963 5 25964
mp 26369 26370 26371
intro 26372
mp 26366 26368 26373
mp 26331 26362 26374
mp 219 26327 26375
intro 26376
intro 26377
intro 26378
gen 26379
gen 26380
gen 26381
mp 641 26293 26382
intro 26383
+ 622 1
= 26385 17
imp 26386 89
all 26387
imp 26388 89
= 980 528
imp 26390 89
all 26391
imp 26392 89
= 9141 5
imp 26394 89
all 26395
imp 26396 89
imp 26397 16374
imp 26393 26398
spec 23356 42 23357
spec 26399 5 26400
mp 626 26401 1797
imp 201 26397
imp 650 26403
+ 25387 1
= 26405 5
imp 26406 89
all 26407
imp 26408 89
imp 201 26409
imp 708 26410
all 26411
spec 613 17 1797
spec 26412 1 26413
spec 26404 5 26414
mp 575 26415 26361
mp 618 26416 4513
mp 26389 26402 26417
mp 23792 23793 26418
intro 26419
dne 26420
intro 26421
intro 26422
gen 26423
gen 26424
gen 26425
mp 631 26384 26426
intro 26427
imp 4509 3237
spec 221 5 1797
spec 26429 1 26430
mp 215 26431 1797
mp 219 24731 26432
imp 1205 136
spec 125 5 1797
spec 26434 1 26435
subst 807 1 5 1797 3270
mp 119 26436 26437
mp 123 1797 26438
intro 26439
mp 815 26433 26440
intro 26441
gen 26442
gen 26443
mp 621 26428 26444
intro 26445
= 128 412
imp 26447 89
all 26448
imp 26449 89
imp 16374 136
imp 26450 26451
imp 123 16487
imp 24852 26453
all 26454
spec 140 5 1797
spec 26455 6 26456
spec 26452 1 26457
mp 24437 26458 24451
mp 201 26459 1797
= 4063 17
imp 26461 89
all 26462
imp 26463 89
= 174 17
imp 26465 89
all 26466
imp 26467 89
= 4063 150
imp 26469 89
all 26470
imp 26471 89
+ 10124 1
= 26473 148
imp 26474 89
all 26475
imp 26476 89
= 149 5
imp 26478 89
all 26479
imp 26480 89
= 26473 5
imp 26482 89
all 26483
imp 26484 89
imp 26481 26485
imp 26477 26486
= 10211 17
imp 26488 89
all 26489
imp 26490 89
= 10211 5
imp 26492 89
all 26493
imp 26494 89
imp 123 26495
imp 26491 26496
all 26497
spec 140 532 1797
spec 26498 25 26499
spec 26487 5 26500
= 26473 4066
imp 26502 89
all 26503
imp 26504 89
imp 16636 26505
imp 23581 26506
+ 3454 1
= 26508 7486
imp 26509 89
all 26510
imp 26511 89
imp 123 26512
imp 23591 26513
all 26514
+ 3473 1
= 26516 150
imp 26517 89
all 26518
imp 26519 89
imp 123 26520
imp 23602 26521
all 26522
all 26523
spec 159 17 1797
spec 26524 17 26525
spec 26515 127 26526
spec 26507 1 26527
mp 16688 26528 16735
imp 207 16636
imp 17907 26530
spec 487 127 1797
spec 26531 1 26532
+ 148 533
= 542 26534
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
all 26539
imp 26540 89
imp 26541 19846
imp 19846 26541
imp 26543 89
imp 26542 26544
+ 3454 691
= 690 26546
imp 26547 89
all 26548
imp 26549 89
imp 26550 89
all 26551
imp 26552 89
imp 26553 17907
imp 17907 26553
imp 26555 89
imp 26554 26556
imp 26557 89
+ 588 3970
= 22265 26559
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
imp 26566 19495
imp 19495 26566
imp 26568 89
imp 26567 26569
imp 26570 89
all 26571
spec 603 127 1797
spec 26572 17 26573
spec 26558 1 26574
mp 26542 1797 1797
intro 26576
intro 26577
mp 26545 26575 26578
intro 26579
dne 26580
= 1 150
refl 25
law 26583
subst 26582 25 5 1797 26584
subst 22262 5 25 26585 1797
mp 26541 26581 26586
mp 19846 26533 26587
mp 207 26588 1797
mp 16487 26529 26589
mp 26472 26501 26590
= 150 1
imp 26592 26481
spec 125 25 1797
spec 26593 5 26594
mp 120 26595 1797
mp 26468 26591 26596
intro 26597
imp 21442 21277
spec 204 17 1797
spec 26599 5 26600
mp 16370 26601 1797
= 20994 1
= 20994 128
refl 24901
law 26605
subst 26604 0 1 3279 26606
subst 26603 25 5 1797 26607
= 1 20994
add0 17
law 26610
subst 26609 24901 17 26611 26606
subst 16644 24901 5 26608 26612
mp 37 26602 26613
intro 26614
mp 207 26598 26615
mp 26464 1797 26616
intro 26617
gen 26618
mp 122 26460 26619
intro 26620
dne 26621
intro 26622
intro 26623
gen 26624
gen 26625
gen 26626
mp 614 26446 26627
intro 26628
+ 0 558
= 567 26630
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
+ 0 533
= 26340 26638
imp 26639 89
all 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 26645 19846
spec 526 17 1797
spec 26646 1 26647
+ 588 556
+ 20994 558
= 26649 26650
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
all 26655
imp 26656 89
+ 532 530
+ 24901 533
= 26658 26659
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
all 26664
imp 26665 89
= 642 26638
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 26666 26673
+ 528 689
+ 532 691
= 26675 26676
imp 26677 89
all 26678
imp 26679 89
imp 26680 89
all 26681
imp 26682 89
imp 26683 22472
all 26684
imp 25385 15853
all 26686
all 26687
spec 554 17 1797
spec 26688 1 26689
spec 26685 0 26690
spec 26674 5 26691
+ 4009 530
= 26693 643
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
= 1 24901
refl 17956
law 26702
subst 26701 17956 5 17958 26703
spec 26348 8 26359
mp 596 26705 1797
subst 26347 8 8 2632 26706
subst 26700 5 17956 26704 26707
mp 26657 26692 26708
mp 26637 26648 26709
intro 26710
mp 597 1797 26711
= 26649 568
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
+ 4009 533
= 26340 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
all 26725
imp 26726 89
imp 26700 26727
spec 26357 8 26358
spec 26728 5 26729
+ 24201 533
= 26340 26731
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
imp 26673 26666
imp 22472 26683
all 26740
all 25386
all 26742
spec 583 17 1797
spec 26743 1 26744
spec 26741 0 26745
spec 26739 5 26746
imp 19846 26645
spec 586 17 1797
spec 26748 1 26749
mp 505 26750 1797
mp 26637 26747 26751
subst 26738 8 8 2632 26752
subst 26700 17956 5 17958 26753
mp 26719 26730 26754
intro 26755
mp 598 26712 26756
intro 26757
gen 26758
gen 26759
gen 26760
mp 604 26629 26761
intro 26762
= 557 26630
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
all 26768
imp 26769 89
+ 17 16564
= 26771 517
imp 26772 89
all 26773
imp 26774 89
spec 26768 0 1797
+ 5 19550
= 26777 22170
spec 26773 1 1797
= 26771 1
= 163 1
+ 0 163
= 1 26782
= 26782 1
+ 0 265
spec 3 265 1797
= 26782 2
refl 22170
law 26788
subst 26787 70 265 2100 26789
subst 26784 26785 265 26786 26790
subst 26783 22170 265 26791 26789
subst 26781 265 22170 26792 2100
subst 1205 70 22170 26793 24946
= 26771 25
refl 26777
law 26796
subst 26795 19550 0 19552 26797
subst 26780 17956 5 17958 26798
subst 26780 5 22170 26794 26799
mp 26778 26779 26800
intro 26801
mp 26775 26776 26802
intro 26803
mp 26770 1797 26804
intro 26805
gen 26806
mp 483 1797 26807
intro 26808
dne 26809
intro 26810
gen 26811
gen 26812
mp 587 26763 26813
intro 26814
+ 4094 689
+ 4053 691
= 26816 26817
imp 26818 89
all 26819
imp 26820 89
imp 26821 89
all 26822
imp 26823 89
+ 14089 3968
+ 10124 3970
= 26825 26826
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
all 26831
imp 26832 89
= 4126 26817
imp 26834 89
all 26835
imp 26836 89
spec 26831 5 1797
spec 26835 1 1797
= 4126 1
= 1 4075
= 4075 1
subst 26842 4052 4013 4074 4079
subst 26841 534 4013 26843 4078
subst 4016 4013 534 26844 4050
subst 4141 542 543 1797 4149
subst 4006 3987 534 26845 26846
= 1 4005
subst 26848 3986 4091 4151 4149
subst 26840 4093 4091 4125 4131
subst 26840 4091 3986 26849 26850
subst 26840 3986 534 26847 26851
mp 535 26839 26852
intro 26853
mp 26837 26838 26854
intro 26855
mp 26833 1797 26856
intro 26857
gen 26858
mp 546 1797 26859
intro 26860
dne 26861
mp 26824 1797 26862
intro 26863
gen 26864
mp 549 1797 26865
intro 26866
dne 26867
intro 26868
gen 26869
gen 26870
gen 26871
gen 26872
mp 584 26815 26873
intro 26874
spec 20860 1 1797
= 559 557
spec 20849 5 1797
+ 142 1422
= 1 26879
refl 557
law 26881
subst 26880 557 559 1797 26882
mp 26877 26878 26883
intro 26884
mp 20851 26876 26885
intro 26886
mp 20862 1797 26887
intro 26888
gen 26889
mp 562 1797 26890
intro 26891
dne 26892
mp 20854 1797 26893
intro 26894
gen 26895
mp 565 1797 26896
intro 26897
dne 26898
intro 26899
gen 26900
gen 26901
gen 26902
mp 579 26875 26903
intro 26904
subst 26842 4013 3987 4051 26843
subst 26840 534 3987 26906 1797
= 1 4126
subst 26908 531 4091 26850 4130
subst 4006 4091 531 26909 4151
subst 4006 531 3987 26907 26910
mp 3988 4004 26911
mp 544 3985 26912
intro 26913
mp 3983 3984 26914
intro 26915
mp 3978 1797 26916
intro 26917
gen 26918
mp 537 1797 26919
intro 26920
dne 26921
mp 699 1797 26922
intro 26923
gen 26924
mp 540 1797 26925
intro 26926
dne 26927
intro 26928
gen 26929
gen 26930
gen 26931
gen 26932
mp 555 26905 26933
intro 26934
+ 127 161
= 558 26936
imp 26937 89
all 26938
imp 26939 89
= 558 161
imp 26941 89
all 26942
imp 26943 89
= 533 4066
imp 26945 89
all 26946
imp 26947 89
imp 26948 19491
imp 17907 26949
= 691 18
imp 26951 89
all 26952
imp 26953 89
= 691 17
imp 26955 89
all 26956
imp 26957 89
imp 26954 26958
imp 19495 26959
all 26960
spec 514 127 1797
spec 26961 17 26962
spec 26950 163 26963
= 163 163
spec 26942 5 1797
mp 26965 26966 17600
intro 26967
mp 26944 26964 26968
= 456 516
spec 26938 1 1797
= 556 1
= 1 26936
refl 516
law 26974
subst 26973 516 517 1797 26975
+ 0 556
= 1 26977
= 26977 1
+ 0 263
spec 3 263 1797
= 26977 2
refl 517
law 26983
subst 26982 456 263 2075 26984
subst 26979 26980 263 26981 26985
subst 26978 517 263 26986 26984
subst 26972 263 517 26987 2075
subst 26972 517 516 26976 26988
mp 26970 26971 26989
intro 26990
mp 26940 26969 26991
mp 1102 1797 26992
intro 26993
gen 26994
mp 520 1797 26995
intro 26996
dne 26997
mp 497 1797 26998
intro 26999
gen 27000
mp 523 1797 27001
intro 27002
dne 27003
intro 27004
gen 27005
gen 27006
mp 527 26935 27007
intro 27008
= 456 2863
imp 27010 89
all 27011
imp 27012 89
= 558 18
imp 27014 89
all 27015
imp 27016 89
imp 27017 19846
imp 17740 27018
= 533 18
imp 27020 89
all 27021
imp 27022 89
imp 27023 17907
imp 20222 27024
all 27025
spec 509 17 1797
spec 27026 1 27027
spec 27019 5 27028
mp 505 27029 1797
subst 19846 8 13 2872 1797
mp 27013 27030 27031
intro 27032
intro 27033
gen 27034
gen 27035
gen 27036
mp 515 27009 27037
intro 27038
+ 4009 1
= 27040 142
imp 27041 89
all 27042
imp 27043 89
spec 102 142 1797
subst 19495 0 17 17466 27045
intro 27046
= 128 0
imp 27048 89
all 27049
imp 27050 89
spec 492 17 1797
+ 0 142
= 4063 27053
imp 27054 89
all 27055
imp 27056 89
+ 0 5
= 4067 27058
imp 27059 89
all 27060
imp 27061 89
= 143 0
imp 27063 89
all 27064
imp 27065 89
imp 27062 27066
= 7487 18
imp 27068 89
all 27069
imp 27070 89
imp 27071 16632
all 27072
spec 181 17 1797
spec 27073 0 27074
spec 27067 127 27075
= 27040 27053
imp 27077 89
all 27078
imp 27079 89
= 4063 4009
imp 27081 89
all 27082
imp 27083 89
= 26473 4695
imp 27085 89
all 27086
imp 27087 89
+ 4695 1
= 27089 5
imp 27090 89
all 27091
imp 27092 89
imp 27093 26485
imp 27088 27094
+ 0 127
spec 26498 588 26499
spec 27095 27096 27097
= 532 588
= 4053 1
imp 27100 26485
spec 125 532 1797
spec 27101 588 27102
= 1 4009
refl 588
law 27105
subst 27104 588 532 4082 27106
mp 27099 27103 27107
mp 27084 27098 27108
= 143 27053
imp 27110 89
all 27111
imp 27112 89
= 27089 529
imp 27114 89
all 27115
imp 27116 89
imp 16636 27093
imp 27117 27118
+ 4717 1
= 27120 17
imp 27121 89
all 27122
imp 27123 89
= 27120 5
imp 27125 89
all 27126
imp 27127 89
imp 123 27128
imp 27124 27129
all 27130
spec 140 588 1797
spec 27131 127 27132
spec 27119 27096 27133
mp 27044 27134 1797
= 127 27096
= 142 1
imp 27137 16636
spec 125 127 1797
spec 27138 27096 27139
= 1 27053
spec 3 127 1797
refl 27096
law 27143
subst 27141 27096 127 27142 27144
mp 27136 27140 27145
mp 27113 27135 27146
mp 27080 27109 27147
mp 27057 27076 27148
mp 27051 27052 27149
mp 449 27047 27150
intro 27151
= 21252 142
imp 27153 89
all 27154
imp 27155 89
= 27040 530
imp 27157 89
all 27158
imp 27159 89
= 27089 3130
imp 27161 89
all 27162
imp 27163 89
= 23603 5
imp 27165 89
all 27166
imp 27167 89
imp 27168 27093
imp 27164 27169
spec 27131 558 27132
spec 27170 127 27171
= 588 558
= 4009 1
imp 27174 27093
spec 125 588 1797
spec 27175 558 27176
= 1 530
refl 558
law 27179
subst 27178 558 588 1797 27180
mp 27173 27177 27181
mp 27160 27172 27182
= 21045 142
imp 27184 89
all 27185
imp 27186 89
= 21252 1422
imp 27188 89
all 27189
imp 27190 89
= 23603 15606
imp 27192 89
all 27193
imp 27194 89
+ 15606 1
= 27196 5
imp 27197 89
all 27198
imp 27199 89
imp 27200 27168
imp 27195 27201
+ 3995 1
= 27203 17
imp 27204 89
all 27205
imp 27206 89
= 27203 5
imp 27208 89
all 27209
imp 27210 89
imp 123 27211
imp 27207 27212
all 27213
spec 140 558 1797
spec 27214 556 27215
spec 27202 127 27216
= 4254 688
imp 27218 89
all 27219
imp 27220 89
= 23603 689
imp 27222 89
all 27223
imp 27224 89
imp 123 27225
imp 27221 27226
= 10909 3161
imp 27228 89
all 27229
imp 27230 89
+ 15815 1
= 27232 3968
imp 27233 89
all 27234
imp 27235 89
imp 123 27236
imp 27231 27237
all 27238
= 14645 127
imp 27240 89
all 27241
imp 27242 89
+ 25889 1
= 27244 163
imp 27245 89
all 27246
imp 27247 89
imp 123 27248
imp 27243 27249
all 27250
all 27251
spec 172 142 1797
spec 27252 142 27253
spec 27239 1 27254
spec 27227 5 27255
spec 107 142 1797
mp 23591 27256 27257
mp 219 27258 26432
mp 27191 27217 27259
= 556 127
= 1422 1
imp 27262 27200
spec 125 556 1797
spec 27263 127 27264
mp 27261 27265 1797
mp 27187 27260 27266
mp 27156 27183 27267
mp 27044 27152 27268
mp 24665 1797 27269
intro 27270
= 691 142
imp 27272 89
all 27273
imp 27274 89
spec 27273 1 1797
= 20847 4009
= 4080 4034
= 689 142
imp 27278 27279
+ 1 15815
= 27281 13
= 15815 5
imp 27282 27283
all 27284
spec 46 533 1797
spec 27285 127 27286
spec 27280 142 27287
= 690 1
+ 15606 689
= 27290 1
* 688 150
= 27292 1
= 27292 691
refl 19439
law 27295
subst 27294 25 5 1797 27296
subst 27293 530 4009 1797 27297
= 1 27292
* 688 128
+ 15606 691
= 27300 27301
spec 13339 17 13340
spec 27302 1 27303
subst 27299 19439 19440 27304 27296
subst 27291 19439 4009 27298 27305
= 690 4080
refl 20847
law 27308
subst 27307 142 1422 17301 27309
subst 27289 19440 4009 27306 27310
mp 27277 27288 27311
mp 24662 27276 27312
intro 27313
mp 27275 1797 27314
intro 27315
gen 27316
mp 122 1797 27317
intro 27318
dne 27319
mp 24665 1797 27320
intro 27321
mp 215 27271 27322
intro 27323
dne 27324
mp 24665 1797 27325
intro 27326
gen 27327
mp 19417 1797 27328
intro 27329
dne 27330
mp 17740 1797 27331
intro 27332
gen 27333
mp 496 1797 27334
intro 27335
dne 27336
intro 27337
intro 27338
gen 27339
gen 27340
gen 27341
mp 510 27039 27342
intro 27343
spec 229 1 1797
spec 228 0 27345
mp 491 27346 1797
mp 112 27347 16382
intro 27348
gen 27349
mp 493 27344 27350
intro 27351
= 20945 17
imp 27353 89
all 27354
imp 27355 89
= 128 163
imp 27357 89
all 27358
imp 27359 89
= 143 161
imp 27361 89
all 27362
imp 27363 89
= 162 5
imp 27365 89
all 27366
imp 27367 89
imp 27368 16487
imp 27364 27369
spec 16639 70 16640
spec 27370 5 27371
= 143 556
imp 27373 89
all 27374
imp 27375 89
imp 283 27376
spec 479 17 1797
spec 27377 1 27378
mp 283 27379 22057
mp 27360 27372 27380
imp 26781 27368
spec 125 70 1797
spec 27382 5 27383
mp 481 27384 1797
mp 27356 27381 27385
intro 27386
= 163 456
subst 27388 1 0 1797 19712
subst 26781 19550 0 19552 27389
subst 1205 70 0 27390 24946
mp 306 1797 27391
intro 27392
mp 207 27387 27393
mp 132 1797 27394
intro 27395
gen 27396
mp 483 1797 27397
intro 27398
dne 27399
intro 27400
intro 27401
gen 27402
gen 27403
mp 488 27352 27404
intro 27405
+ 4457 1
= 27407 69
imp 27408 89
all 27409
imp 27410 89
= 25 4457
imp 27412 89
all 27413
imp 27414 89
= 128 3147
imp 27416 89
all 27417
imp 27418 89
+ 3147 1
= 27420 5
imp 27421 89
all 27422
imp 27423 89
imp 27424 136
imp 27419 27425
spec 26455 4392 26456
spec 27426 59 27427
= 5 4392
spec 26434 4392 26435
= 1 4457
refl 4392
law 27432
subst 27431 4392 5 4462 27433
mp 27429 27430 27434
mp 27415 27428 27435
= 27420 163
imp 27437 89
all 27438
imp 27439 89
imp 283 27440
imp 16688 27441
= 162 556
imp 27443 89
all 27444
imp 27445 89
imp 123 27446
imp 23581 27447
all 27448
spec 23515 5 23516
spec 27449 51 27450
spec 27442 1 27451
mp 19524 27452 19570
mp 283 27453 1797
mp 27411 27436 27454
intro 27455
gen 27456
gen 27457
mp 480 27406 27458
intro 27459
mp 451 1797 22154
mp 434 1797 22148
spec 459 5 1797
mp 438 1797 21175
intro 27464
dne 27465
mp 436 27463 27466
intro 27467
mp 461 27462 27468
intro 27469
intro 27470
mp 465 27461 27471
intro 27472
intro 27473
gen 27474
gen 27475
gen 27476
gen 27477
mp 473 27460 27478
intro 27479
spec 410 1 1797
mp 283 27481 1797
imp 20952 89
all 27483
imp 27484 89
imp 20965 89
all 27486
imp 27487 89
subst 1011 5 208 1797 3257
+ 21514 5
= 27490 142
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
imp 16342 27495
imp 27496 89
imp 27497 89
all 27498
spec 429 1 1797
spec 428 17 27500
+ 21525 1
= 27502 529
imp 27503 89
imp 20626 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
all 27510
imp 27511 89
= 7 1165
imp 27513 89
all 27514
imp 27515 89
+ 1170 1
= 27517 688
imp 27518 89
imp 27516 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
all 27525
imp 27526 89
spec 27525 1 1797
imp 17881 27492
imp 27529 89
spec 27507 5 1797
mp 17881 1797 1797
mp 27491 27532 1797
intro 27533
mp 27530 27531 27534
intro 27535
mp 27509 27528 27536
intro 27537
mp 27527 1797 27538
intro 27539
gen 27540
mp 27493 1797 27541
intro 27542
dne 27543
intro 27544
mp 27494 1797 1797
intro 27546
intro 27547
mp 27496 1797 27548
intro 27549
dne 27550
mp 27494 27545 27551
intro 27552
mp 16342 1797 1797
intro 27554
intro 27555
mp 27496 1797 27556
intro 27557
dne 27558
mp 16342 27553 27559
intro 27560
mp 27497 27561 1797
mp 27512 1797 27562
intro 27563
gen 27564
mp 27499 27501 27565
intro 27566
dne 27567
subst 27488 208 5 27489 27568
mp 27485 1797 27569
intro 27570
gen 27571
mp 211 27482 27572
intro 27573
dne 27574
intro 27575
gen 27576
gen 27577
mp 448 27480 27578
intro 27579
= 418 183
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
imp 416 27585
imp 27586 89
imp 27587 89
all 27588
imp 27589 89
imp 428 27590
all 27591
= 27490 0
imp 27593 89
all 27594
imp 27595 89
imp 27596 89
imp 16342 27597
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
ind 428
+ 58 0
= 27604 0
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
imp 315 27609
imp 27610 89
spec 27600 0 1797
spec 315 1 1797
mp 315 1797 27613
* 208 0
+ 27615 0
= 27616 0
spec 27606 0 1797
* 6 0
+ 27619 0
= 27620 1
mul0 208
law 27622
add0 27615
law 27624
subst 27621 27615 0 27623 27625
mp 27617 27618 27626
intro 27627
mp 27608 27614 27628
intro 27629
mp 27611 27612 27630
intro 27631
mp 27602 27603 27632
+ 1173 5
= 27634 412
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
imp 20626 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
mp 422 1797 1797
intro 27645
intro 27646
mp 424 1797 27647
intro 27648
dne 27649
* 1165 1
+ 27651 5
= 27652 939
imp 27653 89
all 27654
imp 27655 89
imp 27656 89
imp 27516 27657
imp 27658 89
imp 27659 89
all 27660
imp 27661 89
= 6 412
imp 27663 89
= 24312 939
imp 27665 89
all 27666
imp 27667 89
+ 1173 183
= 27669 412
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 27668 27674
imp 27675 89
spec 27660 6 1797
= 184 939
imp 27678 89
all 27679
imp 27680 89
imp 24898 89
imp 27682 24409
imp 16374 27683
spec 225 6 1797
spec 27684 412 27685
mp 27681 27686 1797
mp 27664 27687 1797
mp 27668 1797 27688
+ 417 6
= 27690 183
spec 27671 1 1797
+ 1170 183
= 27693 1
s 418
+ 1170 17
s 27696
= 27697 208
refl 27695
law 27699
subst 27698 418 17 1797 27700
addS 417 5
law 27702
subst 27694 27695 183 27701 27703
mp 27691 27692 27704
intro 27705
mp 27673 27689 27706
intro 27707
mp 27676 27677 27708
intro 27709
mp 27662 1797 27710
intro 27711
+ 1173 0
= 27713 412
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
imp 21438 27718
imp 27719 89
spec 27660 0 1797
spec 315 127 1797
mp 21438 1797 27722
* 412 208
+ 27724 0
= 27725 183
spec 27715 208 1797
+ 21932 0
= 27728 1
+ 417 412
= 21775 1
+ 64 1
+ 64 183
= 27732 27733
= 1 939
subst 24897 6 412 1797 24915
refl 412
law 27737
subst 27735 412 6 27736 27738
+ 58 6
refl 27740
law 27741
subst 27734 6 412 27739 27742
subst 27731 27690 183 27704 27743
mulS 412 1
law 27745
add0 27724
law 27747
subst 27729 27724 27730 27746 27748
subst 27729 27730 183 27744 27749
mp 27726 27727 27750
intro 27751
mp 27717 27723 27752
intro 27753
mp 27720 27721 27754
intro 27755
mp 27662 1797 27756
intro 27757
mp 27664 27712 27758
intro 27759
dne 27760
mp 27662 1797 27761
intro 27762
gen 27763
mp 421 27650 27764
intro 27765
dne 27766
intro 27767
mp 416 1797 1797
intro 27769
intro 27770
mp 424 1797 27771
intro 27772
dne 27773
mp 416 27768 27774
mp 27644 1797 27775
intro 27776
gen 27777
mp 427 1797 27778
intro 27779
dne 27780
intro 27781
gen 27782
mp 27592 27633 27783
gen 27784
mp 430 27580 27785
intro 27786
spec 213 1 1797
mp 207 27788 22119
intro 27789
gen 27790
mp 411 27787 27791
intro 27792
+ 260 368
= 27794 400
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
imp 387 390
imp 27802 89
* 367 0
+ 249 27804
= 27805 400
imp 27806 89
all 27807
imp 27808 89
spec 27799 0 1797
+ 250 27804
* 367 24565
+ 51 27812
= 27811 27813
spec 27807 24565 1797
= 27805 1
* 4293 4293
= 27817 1
+ 252 252
+ 252 27819
+ 252 27820
+ 1 27821
+ 1 27822
+ 1 27823
+ 1 27824
+ 51 27825
* 367 24567
+ 51 27827
= 1 27828
= 27828 275
= 27827 1
* 2200 24482
+ 5 250
* 2200 27833
= 27834 1
+ 1 27820
+ 1 27836
+ 1 27837
+ 24482 27838
+ 5 2638
+ 5 27840
+ 5 27841
+ 27833 27842
= 27843 1
+ 252 27838
+ 1 27845
+ 250 27842
+ 5 27847
= 27848 8
= 27847 1
+ 252 27837
+ 1 27851
+ 250 27841
+ 5 27853
= 27854 8
= 27853 1
+ 252 27836
+ 1 27857
+ 250 27840
+ 5 27859
= 27860 8
spec 24578 27820 24583
refl 27858
law 27863
subst 27861 27857 27822 27862 27864
spec 24578 27836 24583
subst 27856 27858 27823 27865 27866
refl 27852
law 27868
subst 27855 27851 27823 27867 27869
spec 24578 27837 24583
subst 27850 27852 27824 27870 27871
refl 27846
law 27873
subst 27849 27845 27824 27872 27874
+ 27833 1
= 27876 24577
spec 22 252 2866
spec 27877 27838 27878
subst 27844 27846 27825 27875 27879
* 51 24482
* 2199 24482
+ 27881 27882
* 51 27833
* 2199 27833
+ 27884 27885
= 27886 1
+ 24482 27882
+ 27833 27885
= 27889 27876
= 27885 1
+ 1 27819
+ 1 27892
+ 24482 27893
+ 5 2637
+ 5 27895
+ 27833 27896
= 27897 1
+ 252 27893
+ 1 27899
+ 250 27896
+ 5 27901
= 27902 8
= 27901 1
+ 252 27892
+ 1 27905
+ 250 27895
+ 5 27907
= 27908 8
spec 24578 27819 24583
refl 27906
law 27911
subst 27909 27905 27836 27910 27912
spec 24578 27892 24583
subst 27904 27906 27837 27913 27914
refl 27900
law 27916
subst 27903 27899 27837 27915 27917
spec 27877 27893 27878
subst 27898 27900 27838 27918 27919
* 2198 24482
+ 27881 27921
* 2198 27833
+ 27884 27923
= 27924 1
+ 24482 27921
+ 27833 27923
= 27927 27876
= 27923 1
+ 24482 24482
+ 27833 27833
= 27931 1
+ 252 24482
+ 1 27933
+ 250 27833
+ 5 27935
= 27936 8
spec 24578 252 24583
refl 27934
law 27939
subst 27937 27933 27892 27938 27940
spec 27877 24482 27878
subst 27932 27934 27893 27941 27942
+ 27881 27881
+ 27884 27884
= 27945 1
+ 24482 27881
+ 27833 27884
= 27948 27876
= 27884 1
* 51 252
+ 55 27951
+ 1446 3002
= 27953 1
+ 1 27951
+ 5 3002
= 27956 8
spec 56 252 1797
refl 27955
law 27959
subst 27957 27951 252 27958 27960
+ 1 3002
= 27953 27962
refl 27952
law 27964
subst 27963 55 1 4370 27965
subst 27954 27955 24482 27961 27966
spec 3026 1 3027
spec 3025 252 27968
subst 27950 27952 24482 27967 27969
refl 27947
law 27971
subst 27949 27881 24482 27970 27972
+ 1 27884
= 27945 27974
refl 27944
law 27976
subst 27975 27881 24482 27970 27977
subst 27946 27947 27930 27973 27978
spec 2245 24482 2252
subst 27929 27944 27930 27979 27980
subst 27929 27930 27893 27943 27981
refl 27926
law 27983
subst 27928 27921 27893 27982 27984
+ 1 27923
= 27924 27986
refl 27922
law 27988
subst 27987 27881 24482 27970 27989
subst 27925 27926 27894 27985 27990
spec 2266 24482 2267
subst 27891 27922 27894 27991 27992
subst 27891 27894 27838 27920 27993
refl 27888
law 27995
subst 27890 27882 27838 27994 27996
+ 1 27885
= 27886 27998
refl 27883
law 28000
subst 27999 27881 24482 27970 28001
subst 27887 27888 27839 27997 28002
spec 2281 24482 2282
subst 27835 27883 27839 28003 28004
subst 27835 27839 27825 27880 28005
* 2200 24565
* 2200 24567
= 28008 2279
refl 28007
law 28010
subst 28009 24565 24482 24572 28011
* 1 24567
= 27827 28013
refl 27812
law 28015
subst 28014 367 2200 2470 28016
subst 27831 28007 27832 28012 28017
subst 27831 27832 27825 28006 28018
refl 27813
law 28020
subst 27830 27812 27825 28019 28021
subst 27829 27813 27826 28022 28021
+ 51 4360
* 28024 28024
+ 51 2649
* 28026 28026
= 28027 1
+ 28024 27823
+ 5 2639
+ 5 28030
+ 28026 28031
= 28032 1
+ 4360 27823
+ 51 28034
+ 2649 28031
+ 51 28036
= 28037 275
+ 2649 1
+ 5 8
= 28039 28040
spec 22 1 2866
spec 28041 27823 28042
refl 28035
law 28044
subst 28038 28034 27825 28043 28045
+ 28026 1
+ 51 28039
= 28047 28048
spec 2396 4360 2397
spec 28049 27823 28050
subst 28033 28035 27826 28046 28051
* 51 28024
* 4360 28024
+ 28053 28054
* 51 28026
* 2649 28026
+ 28056 28057
= 28058 1
+ 28024 28054
+ 28026 28057
= 28061 28047
= 28057 1
+ 27892 27892
+ 27895 27895
= 28065 1
+ 27819 27892
+ 1 28067
+ 2637 27895
+ 5 28069
= 28070 8
= 28069 1
+ 252 27905
+ 250 27907
= 28074 881
refl 28073
law 28076
subst 28075 27905 27836 27910 28077
+ 2637 1
+ 250 881
= 28079 28080
spec 2691 252 2692
spec 28081 27892 28082
subst 28072 28073 27857 28078 28083
subst 28072 27857 27822 27862 28084
refl 28068
law 28086
subst 28071 28067 27822 28085 28087
+ 27895 1
+ 5 28079
= 28089 28090
spec 22 27819 2866
spec 28091 27892 28092
subst 28066 28068 27823 28088 28093
* 1 28024
+ 28095 28095
* 5 28026
+ 28097 28097
= 28098 1
+ 27892 28095
+ 27895 28097
= 28101 28089
= 28097 1
* 1 4360
+ 52 28104
+ 4392 2769
= 28106 1
+ 1 28104
+ 5 2769
= 28109 8
spec 2842 1 2843
refl 28108
law 28112
subst 28110 28104 27819 28111 28113
+ 1 2769
= 28106 28115
refl 28105
law 28117
subst 28116 52 1 4398 28118
subst 28107 28108 27892 28114 28119
spec 4410 4360 4411
subst 28103 28105 27892 28120 28121
refl 28100
law 28123
subst 28102 28095 27892 28122 28124
+ 1 28097
= 28098 28126
refl 28096
law 28128
subst 28127 28095 27892 28122 28129
subst 28099 28100 28064 28125 28130
* 2649 1
+ 59 59
= 28132 28133
spec 79 1 2853
spec 28134 28024 28135
subst 28063 28096 28064 28131 28136
subst 28063 28064 27823 28094 28137
refl 28060
law 28139
subst 28062 28054 27823 28138 28140
+ 1 28057
= 28058 28142
= 28056 1
* 51 4360
+ 861 28145
* 51 2649
+ 861 28147
= 28148 1
+ 51 28145
+ 51 28147
= 28151 275
= 28147 1
spec 3025 1 27968
subst 28153 2244 4360 4379 28154
refl 28150
law 28156
subst 28152 28145 4360 28155 28157
+ 1 28147
= 28148 28159
refl 28146
law 28161
subst 28160 861 51 8446 28162
subst 28149 28150 28024 28158 28163
spec 8453 4360 8454
subst 28144 28146 28024 28164 28165
refl 28055
law 28167
subst 28143 28053 28024 28166 28168
subst 28059 28060 28029 28141 28169
* 28026 1
+ 55 28132
= 28171 28172
spec 2250 4360 2251
spec 28173 28024 28174
subst 28028 28055 28029 28170 28175
subst 28028 28029 27826 28052 28176
* 28024 388
* 28026 4293
= 28179 28171
= 4293 1
+ 4360 51
+ 2649 51
= 28183 1
+ 1 275
+ 5 275
= 28186 2394
spec 34 1 1797
spec 33 51 28188
spec 28187 1 28189
+ 1 5251
+ 5 23886
= 28192 8
refl 28191
law 28194
subst 28193 5251 275 23885 28195
spec 28041 51 28042
subst 28184 28191 28185 28196 28197
subst 28184 28185 28024 28190 28198
= 4293 5251
refl 388
law 28201
subst 28200 353 4360 4386 28202
subst 28181 28182 28024 28199 28203
refl 28178
law 28205
subst 28180 388 28024 28204 28206
* 1 4293
= 27817 28208
refl 9212
law 28210
subst 28209 388 28024 28204 28211
subst 27818 28178 28025 28207 28212
subst 27818 28025 27826 28177 28213
subst 27818 27826 27813 28023 28214
+ 252 27804
= 28216 27817
= 1 4293
subst 28218 388 5 1797 28202
subst 1011 5 388 28219 3257
+ 27817 27804
= 28221 1
= 1 27817
subst 28223 9212 27826 28214 28211
+ 27826 0
add0 27826
law 28226
+ 27826 27804
+ 5 28031
+ 5 28229
+ 51 28230
+ 28231 27804
+ 28231 1
= 28232 28233
= 27804 1
* 2200 0
mul0 2200
law 28237
* 1 0
= 27804 28239
refl 27804
law 28241
subst 28240 367 2200 2470 28242
subst 28235 28236 0 28238 28243
refl 28228
law 28245
subst 28234 27804 0 28244 28246
+ 1 27804
= 28221 28248
+ 9212 27804
refl 28250
law 28251
subst 28249 9212 27826 28214 28252
subst 28222 28228 28225 28247 28253
subst 28222 28225 27826 28227 28254
subst 28222 27826 9212 28224 28255
subst 28217 388 5 28220 28256
subst 27816 9212 27813 28215 28257
mp 27814 27815 28258
intro 28259
mp 27809 27810 28260
intro 28261
intro 28262
mp 389 15036 1797
intro 28264
mp 27803 28263 28265
mp 27801 1797 28266
intro 28267
gen 28268
mp 391 1797 28269
intro 28270
dne 28271
intro 28272
mp 392 1797 1797
intro 28274
intro 28275
mp 394 1797 28276
intro 28277
dne 28278
mp 392 28273 28279
intro 28280
mp 394 1797 15056
intro 28282
dne 28283
mp 387 28281 28284
intro 28285
mp 396 1797 1797
intro 28287
intro 28288
mp 398 1797 28289
intro 28290
dne 28291
mp 352 28292 3744
mp 395 28286 28293
intro 28294
gen 28295
mp 409 27793 28296
intro 28297
= 27794 371
imp 28299 89
all 28300
imp 28301 89
imp 28302 89
all 28303
imp 28304 89
imp 352 356
imp 28306 89
= 27805 371
imp 28308 89
all 28309
imp 28310 89
spec 28303 0 1797
* 367 252
+ 0 28313
= 27811 28314
spec 28309 252 1797
* 354 354
* 25154 25154
= 28318 1
* 367 250
+ 0 28320
= 1 28321
= 28321 1
+ 0 27821
spec 3 27821 1797
= 28321 2
= 28320 1
* 2200 252
* 2200 250
= 28329 1
* 2199 252
+ 27951 28331
* 2199 250
+ 3002 28333
= 28334 1
+ 252 28331
+ 250 28333
= 28337 881
= 28333 1
* 2198 252
+ 27951 28340
* 2198 250
+ 3002 28342
= 28343 1
+ 252 28340
+ 250 28342
= 28346 881
= 28342 1
+ 27951 27951
+ 3002 3002
= 28350 1
+ 252 27951
+ 250 3002
= 28353 881
refl 28352
law 28355
subst 28354 27951 252 27958 28356
= 28350 27962
refl 28349
law 28359
subst 28358 27951 252 27958 28360
subst 28351 28352 27819 28357 28361
spec 2245 252 2252
subst 28348 28349 27819 28362 28363
refl 28345
law 28365
subst 28347 28340 27819 28364 28366
+ 1 28342
= 28343 28368
refl 28341
law 28370
subst 28369 27951 252 27958 28371
subst 28344 28345 27820 28367 28372
spec 2266 252 2267
subst 28339 28341 27820 28373 28374
refl 28336
law 28376
subst 28338 28331 27820 28375 28377
+ 1 28333
= 28334 28379
refl 28332
law 28381
subst 28380 27951 252 27958 28382
subst 28335 28336 27821 28378 28383
spec 2281 252 2282
subst 28330 28332 27821 28384 28385
= 28320 2189
refl 28313
law 28388
subst 28387 367 2200 2470 28389
subst 28327 28328 27821 28386 28390
refl 28314
law 28392
subst 28326 28313 27821 28391 28393
subst 28323 28324 27821 28325 28394
subst 28322 28314 27821 28395 28393
* 4360 4360
* 2649 2649
= 28398 1
+ 27819 27819
spec 28081 27819 28082
+ 28104 28104
+ 2769 2769
= 28403 1
+ 27819 28104
+ 2637 2769
= 28406 28079
refl 28405
law 28408
subst 28407 28104 27819 28111 28409
= 28403 28115
refl 28402
law 28412
subst 28411 28104 27819 28111 28413
subst 28404 28405 28400 28410 28414
spec 28134 4360 28135
subst 28399 28402 28400 28415 28416
subst 28399 28400 27821 28401 28417
* 4360 354
* 2649 25154
= 28420 28132
refl 28419
law 28422
subst 28421 354 4360 25164 28423
* 1 25154
= 28318 28425
refl 28317
law 28427
subst 28426 354 4360 25164 28428
subst 28319 28419 28397 28424 28429
subst 28319 28397 27821 28418 28430
subst 28319 27821 28314 28396 28431
= 28216 28318
subst 25155 354 5 1797 25162
subst 1011 5 354 28434 3257
+ 28318 27804
= 28436 1
= 1 28318
subst 28438 28317 27821 28431 28428
+ 27821 0
add0 27821
law 28441
+ 27821 27804
+ 2639 27804
+ 2639 1
= 28444 28445
refl 28443
law 28447
subst 28446 27804 0 28244 28448
= 28436 28248
+ 28317 27804
refl 28451
law 28452
subst 28450 28317 27821 28431 28453
subst 28437 28443 28440 28449 28454
subst 28437 28440 27821 28442 28455
subst 28437 27821 28317 28439 28456
subst 28433 354 5 28435 28457
subst 27816 28317 28314 28432 28458
mp 28315 28316 28459
intro 28460
mp 28311 28312 28461
intro 28462
intro 28463
mp 355 15085 1797
intro 28465
mp 28307 28464 28466
mp 28305 1797 28467
intro 28468
gen 28469
mp 357 1797 28470
intro 28471
dne 28472
intro 28473
mp 358 1797 1797
intro 28475
intro 28476
mp 360 1797 28477
intro 28478
dne 28479
mp 358 28474 28480
intro 28481
mp 360 1797 15105
intro 28483
dne 28484
mp 352 28482 28485
intro 28486
mp 362 1797 1797
intro 28488
intro 28489
mp 364 1797 28490
intro 28491
dne 28492
mp 352 28493 3744
mp 361 28487 28494
intro 28495
gen 28496
mp 380 28298 28497
intro 28498
imp 802 201
imp 745 28500
spec 16377 338 16378
spec 28501 1 28502
mp 342 28503 1797
mp 802 28504 22924
mp 195 16360 28505
intro 28506
dne 28507
mp 317 1797 28508
intro 28509
mp 317 1797 1797
intro 28511
mp 771 28510 28512
intro 28513
dne 28514
intro 28515
intro 28516
gen 28517
mp 345 28499 28518
intro 28519
= 251 246
imp 449 834
imp 28522 89
imp 806 318
all 28524
mp 449 1797 1797
intro 28526
intro 28527
mp 28522 1797 28528
intro 28529
dne 28530
imp 736 1350
all 28532
intro 3782
intro 28534
mp 28522 1797 28535
intro 28536
dne 28537
subst 28533 5 0 28538 1797
subst 28525 17 0 28531 28539
mp 320 1797 28540
intro 28541
+ 260 252
= 28543 246
imp 1242 207
imp 28545 89
imp 28544 28546
spec 310 17 1797
spec 28547 5 28548
mp 28521 28549 1797
mp 28523 28542 28550
intro 28551
= 261 252
subst 28553 1 0 1797 1797
mp 28521 28552 28554
intro 28555
intro 28556
intro 28557
gen 28558
gen 28559
gen 28560
mp 337 28520 28561
intro 28562
spec 315 0 1797
mp 3302 3306 28564
imp 49 89
all 28566
imp 28567 89
spec 319 0 1797
spec 92 0 1797
mp 28568 28569 28570
mp 28568 28571 28570
mp 3298 28565 28572
intro 28573
mp 321 28563 28574
intro 28575
gen 22144
mp 316 28576 28577
intro 28578
= 250 0
spec 302 5 1797
= 2 249
imp 28582 89
all 28583
imp 28584 89
= 971 0
imp 28586 89
all 28587
imp 28588 89
= 8 260
imp 28590 89
all 28591
imp 28592 89
imp 28593 19925
imp 23470 28594
spec 229 250 1797
spec 28595 0 28596
+ 251 1
= 28598 0
imp 28599 89
all 28600
imp 28601 89
imp 14661 89
all 28603
imp 28604 89
= 1907 261
imp 28606 89
all 28607
imp 28608 89
+ 261 1
= 28610 5
imp 28611 89
all 28612
imp 28613 89
imp 28614 23470
imp 28609 28615
spec 23483 304 23484
spec 28616 0 28617
= 304 304
spec 28603 252 1797
mp 28619 28620 14663
intro 28621
mp 28605 28618 28622
= 304 0
= 251 1
imp 28625 28614
spec 125 304 1797
spec 28626 0 28627
subst 28625 246 0 15676 1797
mp 28624 28628 28629
mp 28602 28623 28630
mp 28589 28597 28631
spec 112 250 1797
mp 28585 28632 28633
mp 28580 28581 28634
mp 306 1797 28635
= 2 250
imp 28637 89
all 28638
imp 28639 89
= 8 249
imp 28641 89
all 28642
imp 28643 89
imp 28644 23952
imp 1970 28645
spec 229 252 1797
spec 28646 0 28647
= 881 251
imp 28649 89
all 28650
imp 28651 89
= 971 261
imp 28653 89
all 28654
imp 28655 89
imp 28614 1970
imp 28656 28657
spec 24446 304 24447
spec 28658 0 28659
+ 252 250
= 28661 304
spec 28650 250 1797
= 1 251
+ 1 249
= 971 28665
spec 15 250 1797
spec 28666 252 28667
subst 28664 304 28661 28668 14663
mp 28662 28663 28669
intro 28670
mp 28652 28660 28671
mp 28602 28672 28630
mp 24328 28648 28673
spec 112 252 1797
mp 28640 28674 28675
mp 292 19908 28676
mp 206 28636 28677
intro 28678
intro 28679
gen 28680
gen 28681
mp 311 28579 28682
intro 28683
spec 294 1 1797
mp 207 28685 1797
mp 292 28686 1797
intro 28687
dne 28688
mp 206 1797 28689
intro 28690
mp 206 1797 1797
intro 28692
mp 207 28691 28693
intro 28694
dne 28695
intro 28696
gen 28697
mp 303 28684 28698
intro 28699
= 250 208
imp 28701 89
all 28702
spec 213 252 1797
mp 293 28704 28686
* 727 208
= 28706 16824
* 4625 208
= 28708 16827
imp 28709 4643
* 4587 208
= 28711 236
= 4587 5
imp 28712 28713
all 28714
spec 244 727 1797
spec 28715 249 28716
spec 28710 1 28717
* 4625 1
= 28719 16840
* 4625 249
= 28721 1
* 2006 2006
+ 28723 17558
* 1324 1324
+ 28725 17559
= 28726 1
subst 19791 2203 2194 19789 19792
subst 28727 2507 2194 28728 1797
* 5 16764
+ 17503 28730
= 1 28726
+ 28730 17503
* 17 3442
* 17 28734
+ 28735 1
+ 1 28735
= 28736 28737
spec 15 28730 1797
spec 28738 17503 28739
+ 28730 17558
+ 28735 17559
= 28742 28736
refl 28741
law 28744
subst 28743 17558 17503 17582 28745
+ 1 17559
= 28726 28747
= 28725 1
* 5 16771
* 529 1324
* 17 28751
= 28752 70
= 28751 1
* 2006 142
spec 17125 142 17126
* 1422 529
= 28757 4012
refl 16780
law 28759
subst 28758 556 2006 17129 28760
= 1 28757
spec 18318 142 18319
subst 28762 16780 16771 28763 28760
subst 28754 16780 28755 28761 28764
subst 28754 28755 16764 28756 28765
refl 28750
law 28767
subst 28753 16771 16764 28766 28768
spec 17125 2006 17126
subst 28749 28750 28730 28769 28770
refl 28724
law 28772
subst 28748 28723 28730 28771 28773
subst 28727 28741 28733 28746 28774
subst 28727 28733 28731 28740 28775
subst 28732 28724 28731 28776 28773
+ 260 726
* 28778 250
* 4629 249
= 28780 1
* 726 250
+ 19578 28782
* 726 249
* 3442 249
+ 28784 28785
= 28786 1
+ 17503 28782
* 17 726
* 17 28789
+ 28790 28785
+ 28790 1
= 28791 28792
= 28785 1
* 5 2006
* 142 28795
* 17 1324
* 529 28797
= 28798 1
* 556 2006
* 1422 1324
= 28801 15948
refl 28800
law 28803
subst 28802 556 2006 17129 28804
= 1 28801
spec 18318 2006 18319
subst 28806 28800 28796 28807 28804
subst 28799 28800 28723 28805 28808
subst 28799 28723 28750 28770 28809
subst 28799 28750 28730 28769 28810
* 142 250
* 142 28812
* 529 249
* 529 28814
= 28815 533
= 28814 1
* 5 556
* 17 1422
= 28819 70
refl 28818
law 28821
subst 28820 556 2006 17129 28822
* 2006 5
spec 17125 5 17126
* 556 5
* 1422 17
= 28827 265
refl 28826
law 28829
subst 28828 556 2006 17129 28830
= 1 28827
spec 18318 5 18319
subst 28832 28826 28812 28833 28830
subst 28817 28826 28824 28831 28834
subst 28817 28824 28818 28825 28835
subst 28817 28818 28795 28823 28836
refl 28813
law 28838
subst 28816 28812 28795 28837 28839
* 529 533
= 4791 28841
spec 16883 142 16884
spec 28842 250 28843
subst 28794 28813 28796 28840 28844
subst 28794 28796 28730 28811 28845
refl 28788
law 28847
subst 28793 28782 28730 28846 28848
+ 1 28785
= 28786 28850
= 28784 1
* 142 16853
= 28853 1
* 161 1329
= 28855 17992
refl 19651
law 28857
subst 28856 163 1995 2106 28858
= 1 28855
spec 17546 1995 17547
subst 28860 19651 19628 28861 28858
subst 28854 19651 17558 28859 28862
subst 28854 17558 17562 17581 28863
subst 28854 17562 17503 17580 28864
* 142 16850
= 28866 558
refl 19664
law 28868
subst 28867 17470 17507 17552 28869
= 19824 16576
spec 16789 127 16790
spec 28871 250 28872
subst 28852 19664 19628 28870 28873
subst 28852 19628 17503 28865 28874
refl 28783
law 28876
subst 28851 19578 17503 28875 28877
subst 28787 28788 28731 28849 28878
* 4629 1
+ 19824 4791
= 28880 28881
* 7451 1
+ 4791 59
= 28883 28884
all 28885
spec 80 260 1797
spec 28886 726 28887
spec 28882 250 28888
subst 28781 28783 28731 28879 28889
= 28721 19622
+ 1 3442
= 4539 28892
spec 15 726 1797
spec 28893 260 28894
* 727 250
refl 28896
law 28897
subst 28891 727 28778 28895 28898
subst 28722 28779 28731 28890 28899
subst 28722 28731 28724 28777 28900
subst 28722 28724 2194 28729 28901
subst 28720 250 208 1797 28902
mp 28707 28718 28903
mp 728 1797 28904
intro 28905
gen 28906
mp 28703 28705 28907
intro 28908
dne 28909
intro 28910
intro 28911
gen 28912
gen 28913
gen 28914
gen 28915
mp 301 28700 28916
intro 28917
= 0 252
= 275 250
imp 28920 89
all 28921
imp 28922 89
spec 3304 252 3305
spec 290 1 1797
spec 289 1 28925
mp 283 28926 22057
mp 283 28927 22057
mp 28923 28924 28928
subst 14501 252 0 1797 14504
mp 28919 28929 28930
intro 28931
intro 28932
gen 28933
mp 295 28918 28934
intro 28935
+ 861 1
= 28937 69
imp 28938 89
all 28939
imp 28940 89
= 28937 5
imp 28942 89
all 28943
imp 28944 89
imp 28945 283
imp 865 28946
spec 16727 861 16728
spec 28947 59 28948
= 51 861
imp 381 283
spec 125 51 1797
spec 28951 861 28952
mp 28950 28953 17802
mp 865 28949 28954
= 28937 163
imp 28956 89
all 28957
imp 28958 89
imp 283 28959
imp 455 28960
= 16703 556
imp 28962 89
all 28963
imp 28964 89
imp 123 28965
imp 1248 28966
all 28967
spec 16718 5 16719
spec 28968 51 28969
spec 28961 1 28970
mp 279 28971 1797
mp 283 28972 1797
mp 28941 28955 28973
intro 28974
intro 28975
gen 28976
gen 28977
mp 291 28936 28978
intro 28979
= 28724 1
* 252 261
* 250 727
= 28983 1
* 252 250
* 250 249
= 28986 1
= 1 2507
refl 268
law 28989
subst 28988 268 2190 2514 28990
* 5 59
= 19300 28992
spec 85 1 2304
spec 28993 250 28994
subst 28987 2190 268 28991 28995
= 19300 28986
refl 28985
law 28998
subst 28997 250 261 19354 28999
subst 28984 28985 268 28996 29000
* 1 16761
+ 19623 29002
= 1 28983
+ 249 260
* 252 29005
* 250 28778
= 29007 1
* 252 249
* 252 260
+ 29009 29010
* 250 260
* 250 726
+ 29012 29013
= 29014 1
+ 19623 29010
+ 17503 29013
+ 17503 1
= 29017 29018
spec 28993 260 28994
refl 29016
law 29021
subst 29019 29010 29002 29020 29022
+ 1 29013
= 29014 29024
spec 28993 249 28994
refl 29011
law 29027
subst 29025 29009 19623 29026 29028
subst 29015 29016 29003 29023 29029
* 250 1907
+ 29012 19300
= 29031 29032
* 249 8
* 249 5
+ 29035 788
= 29034 29036
all 29037
spec 74 252 1797
spec 29038 249 29039
spec 29033 260 29040
subst 29008 29011 29003 29030 29041
= 28983 19300
spec 7367 249 7368
refl 28982
law 29045
subst 29043 261 29005 29044 29046
subst 28984 29006 29003 29042 29047
subst 29004 28982 29003 29048 29046
+ 29002 19623
+ 28730 1
+ 1 28730
= 29051 29052
spec 15 29002 1797
spec 29053 19623 29054
+ 29002 266
= 28741 29051
refl 29056
law 29058
subst 29057 266 19623 19695 29059
+ 1 17558
= 28724 29061
= 28723 1
* 1 16770
= 28750 59
refl 29064
law 29066
subst 29065 16770 16761 16795 29067
spec 16776 263 16777
subst 29063 29064 29002 29068 29069
refl 267
law 29071
subst 29062 264 29002 29070 29072
subst 28981 29056 29050 29060 29073
subst 28981 29050 29003 29055 29074
subst 28981 29003 28982 29049 29075
subst 28981 28982 268 29001 29076
intro 29077
gen 29078
gen 29079
gen 29080
gen 29081
mp 274 28980 29082
intro 29083
= 29005 1
= 1 261
+ 1 260
= 1907 29087
spec 15 249 1797
spec 29088 250 29089
refl 251
law 29091
subst 29086 251 254 29090 29092
subst 29085 251 252 1797 29093
intro 29094
gen 29095
gen 29096
gen 29097
mp 259 29084 29098
intro 29099
= 247 1
+ 0 246
= 29102 2
refl 29102
law 29104
subst 29103 246 0 15676 29105
+ 1 246
= 247 29107
refl 247
law 29109
subst 29108 246 0 15676 29110
subst 29101 29102 24641 29106 29111
subst 29101 24641 0 24643 29112
subst 29101 0 246 17841 29113
mp 248 29100 29114
intro 29115
= 236 235
= 235 20385
imp 29118 20675
imp 23490 29119
= 20385 236
imp 29121 1204
imp 24852 29122
all 29123
spec 241 5 1797
spec 29124 17 29125
spec 29120 1 29126
mp 1282 29127 23525
* 127 6
= 1 29129
refl 235
law 29131
subst 29130 235 236 1797 29132
mp 29117 29128 29133
subst 1011 5 17 29134 3257
mp 37 1797 29135
intro 29136
= 20385 235
= 127 17
imp 29138 29139
imp 147 29140
* 142 208
= 29142 236
imp 29143 21257
imp 16632 29144
all 29145
spec 241 17 1797
spec 29146 5 29147
spec 29141 1 29148
mp 132 29149 1797
mp 237 29150 1797
mp 37 1797 29151
intro 29152
mp 23520 29137 29153
intro 29154
dne 29155
intro 29156
gen 29157
gen 29158
gen 29159
mp 245 29116 29160
intro 29161
= 24546 0
= 142 143
= 1 24201
refl 20994
law 29166
subst 29165 20994 127 20996 29167
subst 29164 0 1 3279 29168
subst 27137 128 17 1797 29169
intro 29170
= 27732 0
= 2524 0
imp 29173 206
spec 233 64 1797
spec 29174 1 29175
+ 1994 5
= 29177 1
* 5 183
= 1 29179
mulS 1 5
law 29181
refl 24546
law 29183
subst 29180 24546 27732 29182 29184
subst 29178 24546 0 1797 29185
mp 29172 29176 29186
mp 206 29171 29187
intro 29188
+ 29129 24546
+ 29129 0
= 29190 29191
+ 1 29179
= 29193 3750
= 29179 0
imp 29194 29195
* 17 412
+ 1 29197
= 29198 13
= 29197 5
imp 29199 29200
all 29201
spec 46 24546 1797
spec 29202 0 29203
spec 29196 29129 29204
* 142 183
+ 29206 29179
= 29207 1
* 128 6
* 4066 183
= 29210 1
* 17 6
* 127 183
= 29213 1
+ 29206 0
= 1 29215
add0 29129
law 29217
refl 29191
law 29219
subst 29216 29191 29129 29218 29220
= 1 29206
refl 29129
law 29223
subst 29222 29129 29212 1797 29224
subst 29214 29129 29191 29221 29225
* 1 183
= 29210 29227
refl 29209
law 29229
subst 29228 128 17 1797 29230
subst 29211 29212 29191 29226 29231
+ 1995 127
+ 64 29233
+ 1 29234
= 1 29210
* 14659 2246
* 26294 25022
= 29238 1
+ 1 64
+ 29240 29233
+ 5 1994
+ 29242 1
+ 5 2524
= 29243 29244
spec 22 64 2866
spec 29245 29233 29246
* 1 2246
* 127 2246
+ 29248 29249
* 5 25022
* 142 25022
+ 29251 29252
= 29253 1
+ 29240 29249
+ 29242 29252
= 29256 29243
= 29252 1
+ 127 1995
spec 4035 1995 4036
+ 3147 163
+ 3113 161
= 29262 1
+ 127 163
+ 142 161
= 29265 143
refl 29264
law 29267
subst 29266 163 1995 2106 29268
= 29262 5195
refl 29261
law 29271
subst 29270 3147 127 3149 29272
subst 29263 29264 29259 29269 29273
spec 8386 5 8387
subst 29258 29261 29259 29274 29275
subst 29258 29259 29233 29260 29276
refl 29255
law 29278
subst 29257 29249 29233 29277 29279
+ 1 29252
= 29253 29281
= 29251 1
+ 52 64
+ 4392 1994
+ 1 1994
= 29285 29286
refl 29284
law 29288
subst 29287 52 1 4398 29289
spec 4410 5 4411
subst 29283 29284 29240 29290 29291
refl 29250
law 29293
subst 29282 29248 29240 29292 29294
subst 29254 29255 29241 29280 29295
* 26294 1
+ 59 558
= 29297 29298
spec 79 127 2853
spec 29299 2246 29300
subst 29239 29250 29241 29296 29301
subst 29239 29241 29235 29247 29302
* 14659 6
* 26294 183
= 29305 29297
refl 29304
law 29307
subst 29306 6 2246 24913 29308
spec 4035 1 4036
subst 29228 128 14659 29310 29230
subst 29211 29304 29237 29309 29311
subst 29211 29237 29235 29303 29312
subst 29236 29209 29235 29313 29230
+ 29233 29240
+ 1329 142
+ 29316 29242
= 29317 1
+ 64 127
+ 1 29319
+ 1995 29320
+ 1994 142
+ 5 29322
+ 1329 29323
= 29324 1
+ 1995 29319
+ 1 29326
+ 1329 29322
+ 5 29328
= 29329 8
+ 1329 2524
+ 1994 2023
= 29331 29332
spec 2039 64 2040
spec 29333 127 29334
refl 29327
law 29336
subst 29330 29326 29234 29335 29337
+ 5 2023
= 2052 29339
spec 2039 1 2040
spec 29340 29319 29341
subst 29325 29327 29235 29338 29342
+ 127 29240
+ 1995 29344
+ 142 29242
+ 1329 29346
= 29347 2023
= 29346 1
+ 127 64
+ 1 29350
+ 142 1994
+ 5 29352
= 29353 8
spec 4035 64 4036
refl 29351
law 29356
subst 29354 29350 29319 29355 29357
spec 5931 1 5932
spec 4026 64 29359
subst 29349 29351 29320 29358 29360
refl 29345
law 29362
subst 29348 29344 29320 29361 29363
+ 29316 1
= 29365 5926
spec 7751 127 7752
spec 29366 29240 29367
subst 29318 29345 29321 29364 29368
subst 29318 29321 29235 29343 29369
+ 29233 24546
+ 29316 29179
= 29372 29365
= 29179 1
= 29179 59
subst 29375 6 2246 24913 29184
subst 29374 29248 29240 29292 29376
refl 29371
law 29378
subst 29373 24546 29240 29377 29379
= 29207 29193
= 29206 1
= 29206 558
subst 29383 6 2246 24913 29224
subst 29382 29249 29233 29277 29384
refl 29190
law 29386
subst 29381 29129 29233 29385 29387
subst 29208 29371 29315 29380 29388
subst 29208 29315 29235 29370 29389
subst 29208 29235 29209 29314 29390
subst 29208 29209 29191 29232 29391
mp 29192 29205 29392
mp 29163 29189 29393
mp 29139 1797 29394
intro 29395
gen 29396
mp 131 1797 29397
intro 29398
dne 29399
intro 29400
intro 29401
gen 29402
gen 29403
gen 29404
mp 242 29162 29405
intro 29406
+ 5 208
= 29408 0
= 208 0
imp 29409 29410
imp 232 29411
all 29412
= 3750 0
imp 29414 22099
ind 232
mp 29415 29416 22114
= 9 0
nz 8
law 29419
s 18
= 29421 1
+ 17 6
= 1 29423
addS 5 1
law 29425
refl 29408
law 29427
subst 29424 29408 9 29426 29428
subst 29422 29408 0 1797 29429
mp 29418 29420 29430
intro 29431
dne 29432
intro 29433
intro 29434
gen 29435
mp 29413 29417 29436
gen 29437
mp 234 29407 29438
intro 29439
spec 23356 1 23357
spec 16376 5 29441
imp 1206 16374
imp 136 29443
spec 225 5 1797
spec 29444 1 29445
mp 123 29446 1797
mp 202 29447 1797
mp 201 29442 29448
mp 219 29449 1797
mp 23792 23793 29450
intro 29451
dne 29452
intro 29453
intro 29454
gen 29455
gen 29456
mp 230 29440 29457
intro 29458
mp 207 27788 1797
spec 942 1 1797
+ 939 5
= 29462 1
= 29462 143
+ 51 14659
+ 127 208
+ 142 6
= 1 29467
= 29467 1
+ 142 2246
= 29470 1
+ 51 4066
= 29472 275
refl 5235
law 29474
subst 29473 128 14659 29310 29475
spec 8216 1 8217
subst 29471 5235 29465 29476 29477
= 29467 143
refl 29466
law 29480
subst 29479 208 275 23910 29481
subst 29469 5234 29465 29478 29482
subst 29468 29466 29465 29483 29481
+ 5232 1
+ 14589 5
= 29486 1
+ 14589 1
= 29488 8215
spec 2396 127 2397
spec 29489 1 29490
subst 29487 5235 29465 29476 29491
= 29462 13
refl 980
law 29494
subst 29493 412 5232 24213 29495
subst 29463 29485 29465 29492 29496
subst 29463 29465 29466 29484 29497
subst 29464 208 5 27489 29498
subst 29463 150 17 9214 29499
mp 16367 29461 29500
intro 29501
mp 944 1797 29502
intro 29503
gen 29504
mp 211 29460 29505
intro 29506
dne 29507
mp 16370 1797 29508
intro 29509
= 127 128
subst 29511 0 1 3279 26612
subst 16644 25 5 1797 29512
mp 37 1797 29513
intro 29514
dne 29515
mp 16370 1797 29516
intro 29517
mp 207 29510 29518
intro 29519
dne 29520
mp 16370 1797 29521
intro 29522
gen 29523
mp 122 1797 29524
intro 29525
dne 29526
intro 29527
intro 29528
gen 29529
gen 29530
mp 226 29459 29531
intro 29532
= 8 183
imp 29534 89
all 29535
imp 29536 89
imp 869 29537
all 29538
imp 221 29539
all 29540
imp 112 89
imp 29542 491
all 29543
ind 221
mp 112 1797 16382
intro 29546
dne 29547
intro 29548
gen 29549
mp 29544 29545 29550
= 8 939
imp 29552 89
all 29553
imp 29554 89
spec 190 1 1797
spec 189 17 29556
spec 23522 1 1797
imp 16487 21466
spec 190 17 1797
spec 29559 1 29560
mp 136 29561 1797
subst 21442 208 5 27489 29562
mp 16370 1797 29563
intro 29564
mp 4509 29558 29565
mp 3237 29557 29566
subst 29555 208 5 27489 29567
mp 20543 1797 29568
intro 29569
gen 29570
mp 211 29460 29571
intro 29572
dne 29573
mp 29537 1797 29574
intro 29575
spec 112 6 1797
subst 24414 0 1 3279 29577
mp 29537 1797 29578
intro 29579
mp 207 29576 29580
intro 29581
dne 29582
intro 29583
gen 29584
intro 29585
gen 29586
mp 29541 29551 29587
mp 222 29533 29588
intro 29589
imp 29410 89
= 6 208
imp 29592 89
all 29593
imp 29594 89
imp 29591 29595
imp 213 29596
all 29597
imp 22099 89
= 0 208
imp 29600 89
all 29601
imp 29602 89
imp 29599 29603
ind 213
mp 22099 1797 16598
intro 29606
dne 29607
intro 29608
mp 29604 29605 29609
= 208 208
spec 29593 1 1797
refl 208
law 29613
mp 29611 29612 29614
intro 29615
intro 29616
intro 29617
gen 29618
mp 29598 29610 29619
mp 214 29590 29620
intro 29621
mp 201 29442 1797
spec 125 1 1797
spec 124 5 29624
subst 1011 5 1 1797 3257
mp 807 29625 29626
mp 219 29623 29627
mp 23792 23793 29628
intro 29629
intro 29630
gen 29631
gen 29632
mp 205 29622 29633
intro 29634
nz 1
law 29636
= 29408 17956
+ 1 6
= 29639 3750
= 6 0
imp 29640 29641
+ 1 183
= 29643 13
= 183 5
imp 29644 29645
all 29646
spec 46 208 1797
spec 29647 0 29648
spec 29642 5 29649
= 29423 1
+ 183 5
= 29652 1
subst 29653 5 17956 26704 1797
+ 51 13
= 1 29652
+ 25022 5
= 29657 1
+ 51 18
= 29659 275
refl 2394
law 29661
subst 29660 8 13 2872 29662
+ 25022 1
= 29664 8199
spec 2396 5 2397
spec 29665 1 29666
subst 29658 2394 29655 29663 29667
= 29652 13
refl 7
law 29670
subst 29669 6 2246 24913 29671
subst 29653 2393 29655 29668 29672
subst 29656 7 29655 29673 29671
+ 17 2246
= 29675 1
spec 8200 1 8205
subst 29676 2394 29655 29663 29677
= 29423 25
subst 29679 208 275 23910 29428
subst 29651 28186 29655 29678 29680
subst 29651 29655 7 29674 29681
subst 29651 7 17956 29654 29682
mp 29638 29650 29683
mp 29410 29637 29684
mp 89 1797 29685
intro 29686
gen 29687
mp 194 1797 29688
intro 29689
dne 29690
intro 29691
gen 29692
mp 197 29635 29693
intro 29694
spec 21496 1 1797
= 15314 208
subst 1011 5 25 26585 3257
= 15314 1
+ 51 42
s 25
= 1 15315
= 15315 1
+ 42 51
+ 622 51
= 29705 1
+ 1 25022
spec 28187 17 28189
+ 1 24839
+ 5 5239
= 29710 8
spec 25963 51 25964
refl 29709
law 29713
subst 29711 24839 25022 29712 29714
= 26385 8201
spec 22 17 2866
spec 29716 51 29717
subst 29706 29709 29707 29715 29718
subst 29706 29707 29700 29708 29719
s 42
= 1 29705
+ 42 0
s 29723
+ 622 0
s 29725
= 29726 208
add0 42
law 29728
refl 29724
law 29730
subst 29727 29723 42 29729 29731
addS 42 0
law 29733
subst 29706 29724 29721 29732 29734
refl 29704
law 29736
subst 29722 29704 29721 29735 29737
= 15315 208
refl 29701
law 29740
subst 29739 25 42 25965 29741
subst 29703 29721 29704 29738 29742
subst 29703 29704 29700 29720 29743
subst 29702 29701 29700 29744 29741
+ 5232 5
= 29746 1
+ 51 150
= 29748 275
refl 8199
law 29750
subst 29749 25 42 25965 29751
= 29485 5235
spec 2396 17 2397
spec 29753 1 29754
subst 29747 8199 29700 29752 29755
= 15314 13
= 412 1
= 1 5239
= 5239 1
= 24200 208
refl 24902
law 29762
subst 29761 24901 17 26611 29763
addS 17 0
law 29765
subst 29760 24902 183 29764 29766
refl 24839
law 29768
subst 29759 24839 183 29767 29769
subst 29758 24839 25022 29712 29770
refl 184
law 29772
subst 29757 183 25022 29771 29773
subst 29699 29664 29700 29756 29774
subst 29699 29700 29701 29745 29775
subst 29697 25 5 29698 29776
mp 185 29696 29777
intro 29778
mp 21498 1797 29779
intro 29780
gen 29781
mp 122 1797 29782
intro 29783
dne 29784
intro 29785
gen 29786
gen 29787
mp 191 29695 29788
intro 29789
spec 145 1 1797
+ 128 5
= 29792 18
= 4067 128
= 4066 127
imp 29794 29795
= 26508 8
= 3454 5
imp 29797 29798
all 29799
spec 40 128 1797
spec 29800 17 29801
spec 29796 5 29802
+ 4066 17
= 29804 1
+ 1 622
+ 148 5
= 1 29807
= 29807 1
+ 528 5
= 29810 1
+ 5 14659
spec 8203 1 8204
spec 32 127 29813
+ 17 4066
= 29815 25
refl 8201
law 29817
subst 29816 128 14659 29310 29818
spec 9142 1 9143
subst 29811 8201 29812 29819 29820
subst 29811 29812 29806 29814 29821
= 29807 13
refl 174
law 29824
subst 29823 150 622 8247 29825
subst 29809 26385 29806 29822 29826
subst 29808 174 29806 29827 29825
+ 14659 5
+ 26294 17
= 29830 1
+ 1 150
+ 5 148
= 29833 8
refl 29832
law 29835
subst 29834 150 622 8247 29836
+ 26294 1
= 29838 4025
spec 22 127 2866
spec 29839 5 29840
subst 29831 29832 29806 29837 29841
= 29804 42
refl 29792
law 29844
subst 29843 128 14659 29310 29845
subst 29805 29829 29806 29842 29846
subst 29805 29806 174 29828 29847
subst 29805 174 18 1797 29848
mp 29793 29803 29849
mp 129 29791 29850
intro 29851
mp 147 1797 29852
intro 29853
gen 29854
mp 177 1797 29855
intro 29856
dne 29857
intro 29858
gen 29859
gen 29860
gen 29861
mp 182 29790 29862
intro 29863
= 24115 161
imp 29865 89
all 29866
imp 29867 89
= 24127 1419
imp 29869 89
all 29870
imp 29871 89
+ 1995 558
+ 1419 29873
= 29874 161
spec 29870 29873 1797
+ 1329 64
+ 10142 29877
= 29878 263
= 1 3473
refl 7486
law 29881
subst 29880 7486 142 1797 29882
subst 3616 142 7486 29883 14175
* 3473 5
+ 1329 29885
+ 10142 29886
* 3473 1
= 29887 29888
= 1 4066
refl 128
law 29891
subst 29890 128 17 1797 29892
subst 450 17 128 29893 3101
= 29887 1
+ 1995 2034
+ 4012 29896
+ 64 29897
* 7486 128
* 3473 4066
= 1 29900
= 29900 1
* 26301 14659
+ 17 688
* 29904 26294
= 29905 1
+ 64 1995
+ 4012 2034
+ 29907 29908
+ 1994 1329
+ 4019 9752
+ 29910 29911
= 29912 1
+ 1995 29908
+ 64 29914
+ 1329 29911
+ 1994 29916
= 29917 2524
+ 1329 4020
+ 4019 2023
= 29919 29920
spec 2039 4012 2040
spec 29921 2034 29922
refl 29915
law 29924
subst 29918 29914 29897 29923 29925
+ 29910 1
= 29927 29332
spec 2677 1995 2678
spec 29928 29908 29929
subst 29913 29915 29898 29926 29930
* 5 14659
* 529 14659
+ 29932 29933
* 17 26294
* 688 26294
+ 29935 29936
= 29937 1
+ 29907 29933
+ 29910 29936
= 29940 29927
= 29936 1
+ 533 1419
+ 689 10142
= 29944 1
+ 4012 1419
+ 4019 10142
= 29947 4020
refl 29946
law 29949
subst 29948 1419 2034 10148 29950
= 29944 10152
refl 29943
law 29953
subst 29952 533 4012 4042 29954
subst 29945 29946 29908 29951 29955
spec 13339 1 13340
spec 9350 127 29957
subst 29942 29943 29908 29956 29958
refl 29939
law 29960
subst 29941 29933 29908 29959 29961
+ 1 29936
= 29937 29963
= 29935 1
+ 59 1995
+ 69 1329
= 29967 2024
refl 29966
law 29969
subst 29968 59 64 2312 29970
spec 72 127 2796
subst 29965 29966 29907 29971 29972
refl 29934
law 29974
subst 29964 29932 29907 29973 29975
subst 29938 29939 29909 29962 29976
* 29904 1
+ 70 691
= 29978 29979
spec 2814 529 2815
spec 29980 14659 29981
subst 29906 29934 29909 29977 29982
subst 29906 29909 29898 29931 29983
* 26301 128
* 29904 4066
= 29986 29978
refl 29985
law 29988
subst 29987 128 14659 29310 29989
* 1 4066
= 29900 29991
spec 10205 5 10206
refl 29899
law 29994
subst 29992 7486 26301 29993 29995
subst 29902 29985 29903 29990 29996
subst 29902 29903 29898 29984 29997
subst 29901 29899 29898 29998 29995
+ 4012 1995
+ 64 30000
+ 2034 30001
+ 4019 1329
+ 1994 30003
+ 9752 30004
= 30005 1
+ 2034 30000
+ 64 30007
+ 9752 30003
+ 1994 30009
= 30010 2524
= 30009 1
+ 2034 1995
+ 4012 30013
+ 9752 1329
+ 4019 30015
= 30016 4020
spec 18592 1995 18593
refl 30014
law 30019
subst 30017 30013 29896 30018 30020
+ 9752 4020
+ 4019 9883
= 30022 30023
spec 10344 4012 10345
spec 30024 1995 30025
subst 30012 30014 29897 30021 30026
refl 30008
law 30028
subst 30011 30007 29897 30027 30029
+ 9752 2524
+ 1994 9883
= 30031 30032
spec 10344 64 10345
spec 30033 30000 30034
subst 30006 30008 29898 30030 30035
+ 1995 8159
+ 2034 30037
+ 9752 29886
= 30039 9883
= 29886 1
+ 64 4012
+ 1995 30042
+ 1994 4019
+ 1329 30044
= 30045 1
+ 1995 4012
+ 64 30047
+ 1329 4019
+ 1994 30049
= 30050 2524
spec 2025 4012 2026
refl 30048
law 30053
subst 30051 30047 30000 30052 30054
spec 29333 4012 29334
subst 30046 30048 30001 30055 30056
= 29886 2023
= 29885 1
* 26301 1
* 29904 5
= 30061 1
+ 59 533
+ 69 689
= 30064 1
+ 64 533
+ 1994 689
= 30067 2524
refl 30066
law 30069
subst 30068 533 4012 4042 30070
= 30064 4080
refl 30063
law 30073
subst 30072 59 64 2312 30074
subst 30065 30066 30042 30071 30075
spec 29980 1 29981
subst 30062 30063 30042 30076 30077
= 29885 64
refl 8159
law 30080
subst 30079 7486 26301 29993 30081
subst 30059 30060 30042 30078 30082
refl 30037
law 30084
subst 30058 8159 30042 30083 30085
subst 30041 30043 30001 30057 30086
refl 30038
law 30088
subst 30040 30037 30001 30087 30089
+ 1 29886
= 29887 30091
+ 1419 30037
refl 30093
law 30094
subst 30092 1419 2034 10148 30095
subst 29895 30038 30002 30090 30096
subst 29895 30002 29898 30036 30097
subst 29895 29898 29899 29999 30098
subst 29889 128 17 29894 30099
subst 29879 7486 142 29884 30100
mp 29875 29876 30101
intro 30102
mp 29872 1797 30103
intro 30104
gen 30105
mp 131 1797 30106
intro 30107
dne 30108
mp 29868 1797 30109
intro 30110
gen 30111
mp 146 1797 30112
intro 30113
dne 30114
intro 30115
intro 30116
gen 30117
gen 30118
gen 30119
gen 30120
mp 173 29864 30121
intro 30122
+ 709 1
= 30124 148
imp 30125 89
all 30126
imp 30127 89
+ 10677 1
= 30129 709
imp 30130 89
all 30131
imp 30132 89
+ 709 8
= 30134 148
spec 30131 8 1797
+ 10677 18
= 30137 14659
= 30137 26516
= 30137 1
+ 5 4094
+ 1 30141
+ 7486 128
+ 3473 4066
= 1 30144
= 30144 1
+ 26301 14659
+ 29904 26294
= 30148 1
+ 1 4094
+ 5 30150
spec 32 4094 29813
+ 529 14659
+ 5 30153
+ 688 26294
+ 17 30155
= 30156 25
= 30155 1
+ 1 709
+ 5 10677
= 30160 8
refl 30159
law 30162
subst 30161 709 4094 13214 30163
spec 10912 1 10913
spec 10194 127 30165
subst 30158 30159 30150 30164 30166
refl 30154
law 30168
subst 30157 30153 30150 30167 30169
+ 29904 1
+ 17 4254
= 30171 30172
spec 4853 529 4854
spec 30173 14659 30174
subst 30149 30154 30151 30170 30175
subst 30149 30151 30142 30152 30176
+ 26301 128
+ 29904 4066
= 30179 30171
refl 30178
law 30181
subst 30180 128 14659 29310 30182
+ 1 4066
= 30144 30184
refl 30143
law 30186
subst 30185 7486 26301 29993 30187
subst 30146 30178 30147 30183 30188
subst 30146 30147 30142 30177 30189
subst 30145 30143 30142 30190 30187
+ 4094 13
+ 14089 2863
= 30193 1
+ 1 26301
+ 127 30195
+ 5 29904
+ 142 30197
= 30198 1
+ 127 26301
+ 1 30200
+ 142 29904
+ 5 30202
= 30203 8
spec 5999 529 6000
refl 30201
law 30206
subst 30204 30200 30141 30205 30207
spec 4026 26301 29359
subst 30199 30201 30142 30208 30209
+ 529 13
+ 127 30211
+ 688 2863
+ 142 30213
= 30214 143
= 30213 1
+ 1 7486
+ 5 3473
= 30218 8
refl 30217
law 30220
subst 30219 7486 26301 29993 30221
spec 10194 5 30165
subst 30216 30217 30195 30222 30223
refl 30212
law 30225
subst 30215 30211 30195 30224 30226
spec 14103 13 14104
subst 30194 30212 30196 30227 30228
subst 30194 30196 30142 30210 30229
+ 4094 8
+ 14089 18
= 30232 14102
refl 30231
law 30234
subst 30233 8 13 2872 30235
+ 1 18
= 30137 30237
refl 30134
law 30239
subst 30238 709 4094 13214 30240
subst 30140 30231 30192 30236 30241
subst 30140 30192 30142 30230 30242
subst 30140 30142 30143 30191 30243
subst 30139 128 17 29894 30244
subst 30138 7486 142 29884 30245
mp 30135 30136 30246
intro 30247
mp 30133 1797 30248
intro 30249
gen 30250
mp 131 1797 30251
intro 30252
dne 30253
mp 30128 1797 30254
intro 30255
gen 30256
mp 146 1797 30257
intro 30258
dne 30259
intro 30260
intro 30261
gen 30262
gen 30263
gen 30264
gen 30265
mp 160 30123 30266
intro 30267
= 4024 17
spec 21484 8 1797
+ 529 18
= 30271 1
= 30271 13
= 1 3454
refl 4066
law 30275
subst 30274 4066 127 1797 30276
subst 3666 127 4066 30277 14791
+ 1 26294
+ 3454 5
= 1 30280
= 30280 1
+ 25387 5
= 30283 1
+ 5 4034
spec 32 142 29813
+ 17 7486
= 30287 25
spec 4113 1 4114
refl 4025
law 30290
subst 30288 143 4034 30289 30291
+ 17 4111
= 26405 30293
spec 4853 142 4854
spec 30294 1 30295
subst 30284 4025 30285 30292 30296
subst 30284 30285 30279 30286 30297
= 30280 13
spec 4113 5 4114
refl 4067
law 30301
subst 30299 4066 26294 30300 30302
subst 30282 29838 30279 30298 30303
subst 30281 4067 30279 30304 30302
+ 142 13
+ 529 2863
= 30307 1
+ 5 3454
= 30309 8
refl 30184
law 30311
subst 30310 4066 26294 30300 30312
spec 10195 1 10196
spec 5930 5 30314
subst 30308 30184 30279 30313 30315
= 30271 4111
refl 4024
law 30318
subst 30317 8 13 2872 30319
subst 30272 30306 30279 30316 30320
subst 30272 30279 4067 30305 30321
subst 30273 4066 127 30278 30322
subst 30272 128 17 29894 30323
mp 30269 30270 30324
intro 30325
mp 21486 1797 30326
intro 30327
gen 30328
mp 131 1797 30329
intro 30330
dne 30331
mp 24852 1797 30332
intro 30333
gen 30334
mp 131 1797 30335
intro 30336
dne 30337
intro 30338
intro 30339
gen 30340
gen 30341
gen 30342
mp 141 30268 30343
intro 30344
= 17956 1
spec 121 0 1797
= 24901 1
subst 30348 5 1 1797 17958
mp 30346 30347 30349
intro 30350
intro 30351
gen 30352
gen 30353
mp 126 30345 30354
intro 30355
= 5251 208
spec 115 51 1797
= 1 6
subst 30359 208 275 23910 29614
subst 23888 275 208 30360 23885
mp 30357 30358 30361
intro 30362
gen 30363
mp 118 30356 30364
intro 30365
spec 110 1 1797
mp 3 30367 17936
intro 30368
gen 30369
mp 113 30366 30370
intro 30371
= 3750 1
spec 105 0 1797
mp 30373 30374 23893
intro 30375
gen 30376
mp 108 30372 30377
intro 30378
= 28239 0
spec 100 0 1797
mul0 1
law 30382
mp 30380 30381 30383
intro 30384
gen 30385
mp 103 30379 30386
intro 30387
spec 95 1 1797
mp 56 30389 4370
intro 30390
gen 30391
mp 98 30388 30392
intro 30393
spec 90 51 1797
mp 53 30395 4398
intro 30396
gen 30397
mp 93 30394 30398
intro 30399
* 69 208
* 17 236
= 30401 30402
imp 84 30403
all 30404
* 59 0
* 5 28239
= 30406 30407
ind 84
* 69 0
= 30410 1
= 19550 70
= 1 19904
refl 28239
law 30414
subst 30413 28239 0 30383 30415
refl 19904
law 30417
subst 30412 0 28239 30416 30418
= 1 19550
subst 30420 19904 0 19912 30418
subst 347 19904 30407 30419 30421
mul0 59
law 30423
subst 30411 0 30407 30422 30424
mp 30408 30409 30425
* 1137 6
= 30427 1
+ 82 69
* 1137 5
+ 30430 1137
= 30431 1
+ 83 69
* 127 69
+ 30434 1137
= 30435 1
+ 59 5
* 17 30437
+ 69 17
* 127 30439
= 30440 456
= 1 29212
mulS 5 1
law 30443
refl 236
law 30445
subst 30442 236 30437 30444 30446
refl 30438
law 30448
subst 30441 30437 236 30447 30449
= 1 30440
* 127 435
+ 30434 456
= 30452 30453
spec 16049 59 16050
spec 30454 5 30455
subst 30451 30438 30433 30456 30449
subst 30436 30438 30402 30450 30457
+ 1 1137
= 30431 30459
refl 30429
law 30461
subst 30460 82 83 1797 30462
subst 30432 30433 30402 30458 30463
mulS 69 1
law 30465
subst 30428 30429 30402 30464 30466
intro 30467
gen 30468
mp 30405 30426 30469
gen 30470
gen 30471
mp 87 30400 30472
intro 30473
* 588 5
= 30475 1
* 1 18
* 5 588
= 30478 1
+ 265 64
= 2017 1
+ 70 64
+ 163 1994
= 30483 20945
spec 66 1 1797
spec 65 5 30485
refl 30482
law 30487
subst 30484 64 59 30486 30488
= 2017 29286
spec 65 17 30485
refl 30480
law 30492
subst 30490 265 70 30491 30493
subst 30481 30482 77 30489 30494
* 5 128
+ 1995 59
= 30496 30497
spec 73 17 2834
spec 30498 5 30499
subst 30479 30480 77 30495 30500
* 588 1
* 1 588
= 30502 30503
spec 66 18 1797
spec 30504 1 30505
subst 30476 30477 77 30501 30506
gen 30507
gen 30508
gen 30509
mp 81 30474 30510
intro 30511
* 17 29408
+ 69 235
= 30513 30514
imp 72 30515
all 30516
* 5 3750
+ 59 19904
= 30518 30519
ind 72
* 17 17956
= 30522 1
+ 59 0
+ 69 0
= 30525 435
refl 30524
law 30527
subst 30526 0 19904 30421 30528
= 1 30525
add0 59
law 30531
subst 30530 30524 59 30532 30528
subst 9655 30524 30519 30529 30533
= 30522 70
refl 30518
law 30536
subst 30535 3750 1 23893 30537
subst 30523 59 30519 30534 30538
mp 30520 30521 30539
* 127 29423
= 30541 1
* 17 9
* 127 29421
= 30544 1
+ 68 17
* 127 18
+ 30547 127
= 30548 1
+ 71 17
+ 1137 163
+ 30551 127
= 30552 1
+ 70 17
+ 69 30554
+ 163 127
+ 1137 30556
= 30557 1138
mulS 17 1
law 30559
subst 29130 235 30554 30560 29132
refl 30555
law 30562
subst 30558 30554 235 30561 30563
+ 30551 1
+ 1137 20945
= 30565 30566
+ 21238 1
+ 1189 8
= 30568 30569
all 30570
spec 23 69 1797
spec 30571 70 30572
spec 30567 17 30573
subst 30553 30555 30514 30564 30574
= 30548 14659
refl 30546
law 30577
subst 30576 68 71 1797 30578
subst 30549 30550 30514 30575 30579
mulS 17 8
law 30581
subst 30545 30546 30514 30580 30582
= 30541 456
refl 30513
law 30585
subst 30584 29408 9 29426 30586
subst 30542 30543 30514 30583 30587
intro 30588
gen 30589
mp 30517 30540 30590
gen 30591
gen 30592
mp 75 30512 30593
intro 30594
* 208 5
= 236 30596
imp 65 30597
all 30598
= 28239 48
ind 65
subst 24791 48 0 17962 24793
subst 19905 0 48 30602 30383
mp 30600 30601 30603
= 29212 1
= 30439 1
+ 64 5
* 6 17
= 1 30608
spec 62 1 1797
spec 61 5 30610
refl 30596
law 30612
subst 30609 30596 30607 30611 30613
= 30439 42
refl 30437
law 30616
subst 30615 59 64 1797 30617
subst 30606 30607 30596 30614 30618
subst 30605 30437 30596 30619 30444
intro 30620
gen 30621
mp 30599 30604 30622
gen 30623
mp 67 30595 30624
intro 30625
* 6 208
+ 236 208
= 30627 30628
imp 61 30629
all 30630
+ 28239 0
= 27615 30632
ind 61
= 27619 1
+ 19904 0
= 1 30636
add0 28239
law 30638
refl 30632
law 30640
subst 30637 30632 28239 30639 30641
subst 347 28239 30632 30642 30416
subst 30635 0 30632 30643 27623
mp 30633 30634 30644
* 183 6
= 30646 1
+ 21511 183
= 30648 1
+ 60 6
+ 69 5
+ 30651 183
= 30652 1
+ 60 5
s 30654
+ 30651 17
s 30656
= 30657 1
+ 30437 1
s 30659
+ 30439 5
s 30661
= 30662 1
+ 30437 208
+ 30439 6
= 30665 29639
refl 30664
law 30667
subst 30666 30437 236 30447 30668
= 1 30665
addS 30437 1
law 30671
subst 30670 30664 30660 30672 30668
subst 30663 30664 30628 30669 30673
= 30657 208
+ 30651 1
+ 435 5
= 30676 30677
+ 21181 1
+ 1138 5
= 30679 30680
all 30681
spec 29 59 1797
spec 30682 1 30683
spec 30678 5 30684
refl 30655
law 30686
subst 30675 30654 30659 30685 30687
subst 30658 30660 30628 30674 30688
addS 60 5
law 30690
subst 30653 30655 30628 30689 30691
= 30648 29643
subst 30693 58 60 1797 27742
subst 30649 30650 30628 30692 30694
mulS 6 1
law 30696
subst 30647 27740 30628 30695 30697
intro 30698
gen 30699
mp 30631 30645 30700
gen 30701
mp 63 30626 30702
intro 30703
* 51 208
= 30705 208
imp 56 30706
all 30707
* 51 0
= 30709 0
ind 56
mul0 51
law 30712
mp 30710 30711 30713
* 51 6
= 30715 1
+ 55 51
+ 1446 51
= 30718 1
+ 55 0
s 30720
+ 1446 0
s 30722
= 30723 1
subst 23903 55 1 1797 23905
= 30723 208
add0 55
law 30727
refl 30721
law 30729
subst 30726 30720 55 30728 30730
subst 30724 23874 208 30725 30731
addS 55 0
law 30733
subst 30719 30721 208 30732 30734
mulS 51 1
law 30736
subst 30716 30717 208 30735 30737
intro 30738
gen 30739
mp 30708 30714 30740
mp 57 30704 30741
intro 30742
= 4392 1
+ 28239 1
+ 19904 5
= 30746 1
= 30746 13
refl 30745
law 30749
subst 30748 28239 0 30383 30750
subst 30747 2 1 17936 30751
mulS 1 0
law 30753
subst 30744 30745 1 30752 30754
gen 30755
mp 54 30743 30756
intro 30757
* 0 208
= 30759 0
imp 49 30760
all 30761
= 246 0
ind 49
mp 30763 30764 15676
* 0 6
= 30766 1
+ 48 0
+ 1449 0
= 30769 1
add0 48
law 30771
subst 30770 48 0 1797 30772
mulS 0 1
law 30774
subst 30767 30768 0 30773 30775
intro 30776
gen 30777
mp 30762 30765 30778
mp 50 30758 30779
intro 30780
= 128 25
imp 30782 29139
= 143 8
imp 30784 21257
all 30785
spec 40 17 1797
spec 30786 5 30787
spec 30783 1 30788
= 622 1
spec 14 5 23884
subst 30790 13 8 30791 1797
subst 26592 42 8 30792 25965
mp 36 30789 30793
intro 30794
gen 30795
gen 30796
gen 30797
mp 47 30781 30798
intro 30799
+ 17 208
= 30801 29408
imp 30802 37
imp 38 30803
all 30804
= 17956 3750
imp 30806 119
ind 38
subst 30348 3750 1 23893 1797
subst 1205 17956 1 30809 26704
intro 30810
mp 30807 30808 30811
= 29701 9
inj 25 8
law 30814
+ 127 6
= 30816 1
subst 30817 29408 9 29426 1797
= 1 30816
addS 17 1
law 30820
refl 30801
law 30822
subst 30819 30801 29701 30821 30823
subst 29703 30801 9 30818 30824
mp 30813 30815 30825
mp 36 1797 30826
intro 30827
intro 30828
gen 30829
mp 30805 30812 30830
gen 30831
gen 30832
mp 41 30800 30833
intro 30834
+ 127 18
= 30836 1
+ 588 5
= 30838 1
+ 17 128
= 605 30840
spec 4853 17 4854
spec 30841 1 30842
= 30838 13
refl 19
law 30845
subst 30844 18 2863 26371 30846
subst 30839 2864 31 30843 30847
= 1 30838
+ 588 1
+ 127 25
= 30850 30851
spec 4069 5 4070
spec 30852 1 30853
subst 30849 19 20 30854 30846
subst 30837 19 31 30848 30855
gen 30856
gen 30857
gen 30858
mp 35 30835 30859
intro 30860
+ 17 13
+ 150 17
= 1 30863
spec 4069 1 4070
spec 4852 5 30865
refl 26
law 30867
subst 30864 26 30862 30866 30868
= 30836 128
refl 20
law 30871
subst 30870 8 13 2872 30872
subst 30837 30862 26 30869 30873
subst 30839 20 26 30874 30854
gen 30875
gen 30876
gen 30877
mp 30 30861 30878
intro 30879
+ 18 208
+ 17 29408
= 30881 30882
imp 21 30883
all 30884
+ 8 0
+ 5 3750
= 30886 30887
ind 21
+ 18 0
= 30890 1
= 18 25
= 1 17956
refl 3750
law 30894
subst 30893 3750 1 23893 30895
subst 30892 1 3750 30896 2632
add0 8
law 30898
subst 30891 8 30887 30897 30899
mp 30888 30889 30900
+ 588 6
= 30902 1
s 19
s 30838
= 30905 1
s 20
s 30836
= 30908 1
+ 17 9
+ 127 29421
= 30911 128
refl 30910
law 30913
subst 30912 9 29408 29429 30914
= 1 30911
addS 17 8
law 30917
subst 30916 30910 30907 30918 30914
subst 30909 30910 30882 30915 30919
= 30905 208
refl 30904
law 30922
subst 30921 19 20 1797 30923
subst 30906 30907 30882 30920 30924
addS 18 1
law 30926
subst 30903 30904 30882 30925 30927
intro 30928
gen 30929
mp 30885 30901 30930
gen 30931
gen 30932
mp 24 30880 30933
intro 30934
+ 208 5
= 29408 30936
imp 14 30937
all 30938
= 3750 2
ind 14
= 1 27058
refl 2
law 30943
subst 30942 2 1 17936 30944
subst 30346 1 2 30945 23893
mp 30940 30941 30946
s 13
+ 6 17
= 1 30949
spec 11 1 1797
spec 10 5 30951
refl 30936
law 30953
subst 30950 30936 30948 30952 30954
= 29421 208
refl 9
law 30957
subst 30956 8 13 1797 30958
subst 29422 30948 30936 30955 30959
subst 29651 9 30936 30960 29426
intro 30961
gen 30962
mp 30939 30947 30963
gen 30964
mp 16 30935 30965
intro 30966
+ 6 208
s 29408
= 30968 30969
imp 10 30970
all 30971
+ 208 0
= 30973 23889
ind 10
+ 6 0
= 30976 1
subst 29592 1 3750 30896 29614
add0 208
law 30979
subst 30977 208 23889 30978 30980
mp 30974 30975 30981
+ 183 6
= 30983 1
s 7
s 29652
= 30986 1
s 9
s 29421
= 30989 208
refl 30988
law 30991
subst 30990 9 29408 29429 30992
= 30986 208
refl 30985
law 30995
subst 30994 7 9 1797 30996
subst 30987 30988 30969 30993 30997
addS 6 1
law 30999
subst 30984 30985 30969 30998 31000
intro 31001
gen 31002
mp 30972 30982 31003
gen 31004
mp 12 30967 31005
intro 31006
+ 0 208
= 31008 208
imp 3 31009
all 31010
= 24641 0
ind 3
mp 31012 31013 24643
+ 0 6
= 31015 1
s 2
s 27058
= 31018 208
refl 31017
law 31020
subst 31019 2 1 1797 31021
addS 0 1
law 31023
subst 31016 31017 208 31022 31024
intro 31025
gen 31026
mp 31011 31014 31027
mp 4 31007 31028"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = (n3 * n3)) → ((n1 = (n4 * n4)) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) → (((((n1 + (n4 * n4)) = (n3 * n3)) → ((((n2 = ((n3 * n3) + (n4 * n4))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = (n3 * n3)) ∧ (n1 = (n4 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2))))) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) ∧ (((n1 + (n4 * n4)) = (n3 * n3)) ∧ ((n2 = ((n3 * n3) + (n4 * n4))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))))))))))))))))))))))))))))))) :=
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
