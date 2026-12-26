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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n5
* 13 11
+ 27 28
* 13 3
+ 0 30
= 29 31
imp 32 7
all 33
imp 34 7
imp 35 7
all 36
imp 37 7
imp 38 7
= 2 0
= 11 0
imp 40 41
+ 1 3
= 43 2
imp 44 7
all 45
imp 46 7
s 11
+ 48 3
= 49 2
imp 50 7
all 51
imp 52 7
v n2
* 2 54
+ 55 3
= 56 5
imp 57 7
imp 53 58
imp 59 7
imp 60 7
all 61
imp 62 7
imp 47 63
imp 64 7
imp 42 65
imp 66 7
* 1 11
s 68
= 4 69
imp 70 7
all 71
imp 72 7
* 3 69
+ 74 1
= 54 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
s 54
+ 83 3
v n6
= 84 85
imp 86 7
all 87
imp 88 7
* 83 5
s 90
= 49 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 11
= 13 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
v n8
* 11 105
s 106
+ 107 3
s 83
* 109 5
s 110
= 108 111
imp 112 7
all 113
imp 114 7
* 3 111
+ 116 106
= 13 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 104 124
imp 89 125
all 126
all 127
s 5
+ 129 3
s 13
* 131 11
s 132
= 130 133
imp 134 7
all 135
imp 136 7
* 3 133
+ 138 5
= 54 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 137 144
imp 145 7
imp 146 7
imp 128 147
imp 148 7
imp 149 7
imp 82 150
imp 151 7
imp 152 7
all 153
imp 154 7
imp 155 7
all 156
imp 157 7
* 54 54
* 27 11
+ 159 160
* 27 3
+ 85 162
= 161 163
imp 164 7
all 165
imp 166 7
imp 167 7
all 168
imp 169 7
imp 170 7
all 171
imp 172 7
+ 54 28
+ 1 30
= 174 175
imp 176 7
all 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 173 182
imp 158 183
imp 67 184
imp 39 185
imp 26 186
all 187
all 188
all 189
all 190
= 4 13
imp 192 7
all 193
imp 194 7
= 12 27
imp 196 7
all 197
imp 198 7
= 3 13
imp 19 200
imp 199 201
all 202
imp 203 7
imp 195 204
imp 205 7
* 85 11
+ 159 207
v n7
* 85 3
+ 209 210
= 208 211
imp 212 7
all 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 218 7
all 219
imp 220 7
imp 221 7
+ 85 160
+ 0 162
= 223 224
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
imp 231 7
= 43 13
imp 233 7
all 234
imp 235 7
+ 1 54
= 237 5
imp 236 238
+ 13 3
= 240 1
imp 241 7
all 242
imp 243 7
= 54 0
imp 244 245
imp 246 7
imp 239 247
imp 248 7
= 56 13
imp 250 7
imp 53 251
imp 252 7
imp 253 7
all 254
imp 255 7
imp 47 256
imp 257 7
imp 42 258
imp 259 7
v n9
* 11 261
s 262
+ 263 3
= 264 111
imp 265 7
all 266
imp 267 7
+ 116 262
= 13 269
imp 270 7
all 271
imp 272 7
imp 273 7
imp 268 274
imp 275 7
imp 104 276
imp 89 277
all 278
all 279
imp 280 147
imp 281 7
imp 282 7
imp 82 283
imp 284 7
imp 285 7
all 286
imp 287 7
imp 288 7
all 289
imp 290 7
+ 54 160
+ 13 162
= 292 293
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
= 5 2
imp 301 7
imp 302 7
imp 300 303
imp 304 7
imp 291 305
imp 260 306
imp 249 307
imp 232 308
imp 222 309
imp 206 310
all 311
all 312
all 313
all 314
all 315
* 83 209
s 317
= 49 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 11
= 105 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
imp 331 104
imp 89 332
all 333
all 334
imp 335 7
imp 146 336
imp 337 7
imp 338 7
all 339
imp 340 7
imp 341 7
all 342
imp 343 7
all 344
all 345
all 346
all 347
imp 182 173
imp 349 7
imp 183 350
imp 351 7
imp 158 352
imp 67 353
imp 39 354
imp 26 355
all 356
all 357
all 358
all 359
imp 300 7
+ 1 162
= 292 362
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 361 369
imp 291 370
imp 260 371
imp 249 372
imp 232 373
imp 206 374
all 375
all 376
all 377
all 378
all 379
imp 380 7
imp 360 381
imp 382 7
imp 383 7
imp 348 384
imp 385 7
imp 316 386
imp 191 387"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
s 51
+ 722 1
= 723 117
imp 724 89
all 725
imp 726 89
= 1 51
imp 728 89
= 1 117
imp 729 730
imp 502 731
all 732
imp 733 89
imp 727 734
imp 735 89
* 132 5
+ 369 737
* 132 1
+ 0 739
= 738 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
= 722 0
= 5 0
imp 749 750
= 221 722
imp 752 89
all 753
imp 754 89
= 7 722
imp 756 89
all 757
imp 758 89
* 722 17
+ 760 1
= 761 117
imp 762 89
imp 759 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 755 768
imp 769 89
imp 751 770
imp 771 89
* 51 5
s 773
= 723 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 51
= 17 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
* 5 695
s 788
+ 789 1
s 173
* 791 117
s 792
= 790 793
imp 794 89
all 795
imp 796 89
* 1 793
+ 798 788
= 132 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 797 804
imp 805 89
imp 330 806
imp 688 807
all 808
all 809
imp 684 89
imp 810 811
imp 812 89
imp 813 89
imp 787 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
* 17 17
* 369 5
+ 823 824
* 369 1
+ 517 826
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
+ 17 737
+ 51 739
= 838 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 837 846
imp 822 847
imp 772 848
imp 748 849
imp 736 850
all 851
all 852
all 853
all 854
= 723 132
imp 856 89
all 857
imp 858 89
= 1 132
imp 729 860
imp 373 861
all 862
imp 863 89
imp 859 864
imp 865 89
* 517 5
+ 823 867
* 517 1
+ 524 869
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
+ 517 824
+ 0 826
= 882 883
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
+ 51 17
= 892 117
imp 364 893
= 133 51
imp 895 89
all 896
imp 897 89
= 17 0
imp 898 899
imp 900 89
imp 894 901
imp 902 89
= 761 132
imp 904 89
imp 759 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 755 910
imp 911 89
imp 751 912
imp 913 89
v n9
* 5 915
s 916
+ 917 1
= 918 793
imp 919 89
all 920
imp 921 89
+ 798 916
= 132 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 922 928
imp 929 89
imp 330 930
imp 688 931
all 932
all 933
imp 934 811
imp 935 89
imp 936 89
imp 787 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
+ 17 824
+ 132 826
= 946 947
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
= 117 722
imp 955 89
imp 956 89
imp 954 957
imp 958 89
imp 945 959
imp 914 960
imp 903 961
imp 891 962
imp 881 963
imp 866 964
all 965
all 966
all 967
all 968
all 969
imp 970 851
imp 855 971
all 972
all 973
all 974
all 975
imp 380 206
imp 122 196
imp 978 89
imp 977 979
imp 980 89
imp 981 89
all 982
imp 983 89
all 984
all 985
= 723 5
imp 987 89
all 988
imp 989 89
= 1 5
imp 729 991
imp 273 992
all 993
imp 994 89
imp 990 995
imp 996 89
imp 997 990
all 998
imp 970 965
imp 855 1000
all 1001
all 1002
all 1003
all 1004
all 1005
= 70 5
imp 1007 89
all 1008
imp 1009 89
imp 197 113
imp 1010 1011
all 1012
all 1013
= 8 0
imp 1015 89
all 1016
imp 1017 89
imp 1018 196
all 1019
= 243 18
imp 1021 89
all 1022
imp 1023 89
= 243 5
imp 1025 89
all 1026
imp 1027 89
imp 1024 1028
imp 247 1029
all 1030
all 1031
all 1032
imp 1024 247
imp 1028 1034
all 1035
all 1036
all 1037
+ 17 153
+ 0 243
= 1039 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 1010
all 1048
all 1049
+ 17 132
+ 1051 824
+ 17 117
+ 1053 826
= 1052 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
+ 132 824
+ 117 826
= 1062 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1061 1070
all 1071
all 1072
all 1073
all 1074
+ 117 737
+ 17 739
= 1076 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
+ 117 739
= 838 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1084 1092
all 1093
all 1094
all 1095
imp 1070 1061
all 1097
all 1098
all 1099
all 1100
imp 1010 1047
all 1102
all 1103
+ 117 17
+ 1105 739
= 1076 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 1028
imp 1028 1113
imp 1115 89
imp 1114 1116
imp 1117 89
all 1118
all 1119
all 1120
+ 1053 1
= 1122 5
imp 1123 89
all 1124
imp 1125 89
imp 191 1126
imp 1084 1127
all 1128
all 1129
all 1130
+ 5 117
= 174 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 113
imp 1084 1137
all 1138
all 1139
all 1140
= 174 117
imp 1142 89
all 1143
imp 1144 89
imp 428 109
imp 1145 1146
imp 1084 1147
all 1148
all 1149
all 1150
+ 117 824
+ 17 826
= 1152 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
= 1062 1153
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1160 1167
imp 1070 1168
all 1169
all 1170
all 1171
all 1172
imp 846 837
imp 1174 89
imp 847 1175
imp 1176 89
imp 822 1177
imp 772 1178
imp 748 1179
imp 736 1180
imp 970 1181
imp 855 1182
all 1183
all 1184
all 1185
all 1186
imp 954 89
+ 51 826
= 946 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1188 1196
imp 945 1197
imp 914 1198
imp 903 1199
imp 891 1200
imp 866 1201
imp 970 1202
imp 855 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1181
all 1210
all 1211
all 1212
all 1202
all 1214
all 1215
all 1216
all 1217
imp 1218 89
imp 1213 1219
imp 1220 89
hyp
mp 721 1222 1222
imp 749 899
* 722 117
+ 1225 1
= 1226 132
imp 1227 89
imp 759 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 755 1233
imp 1234 89
imp 1224 1235
imp 1236 89
= 174 524
imp 1238 89
all 1239
imp 1240 89
imp 1241 931
all 1242
all 1243
* 568 5
s 1245
= 670 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 117
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 89
imp 1244 1260
imp 1261 89
imp 1262 89
imp 787 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 880 1196
imp 1196 880
imp 1273 89
imp 1272 1274
imp 1275 89
imp 1271 1276
imp 1237 1277
imp 891 1278
imp 866 1279
imp 970 1280
imp 855 1281
= 723 369
imp 1283 89
all 1284
imp 1285 89
= 59 517
imp 1287 89
all 1288
imp 1289 89
= 1 369
imp 729 1291
imp 1290 1292
all 1293
imp 1294 89
imp 1286 1295
imp 1296 89
+ 524 867
+ 0 869
= 1298 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
= 761 369
imp 1308 89
imp 759 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 755 1314
imp 1315 89
imp 751 1316
imp 1317 89
v n10
* 5 1319
s 1320
+ 1321 1
= 1322 793
imp 1323 89
all 1324
imp 1325 89
+ 798 1320
= 132 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 330 1334
imp 688 1335
all 1336
all 1337
imp 1338 811
imp 1339 89
imp 1340 89
imp 787 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
* 524 5
+ 823 1350
* 524 1
+ 695 1352
= 1351 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
+ 17 867
+ 51 869
= 1364 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1363 1372
imp 1372 1363
imp 1374 89
imp 1373 1375
imp 1376 89
imp 1349 1377
imp 1318 1378
imp 1307 1379
imp 1297 1380
imp 970 1381
imp 855 1382
all 1383
+ 695 737
= 1385 740
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
v n11
* 5 1394
s 1395
+ 1396 1
= 1397 793
imp 1398 89
all 1399
imp 1400 89
+ 798 1395
= 132 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 330 1409
imp 688 1410
all 1411
all 1412
imp 1413 811
imp 1414 89
imp 1415 89
imp 787 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
+ 915 826
= 825 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 846
imp 846 1435
imp 1437 89
imp 1436 1438
imp 1439 89
imp 1424 1440
imp 772 1441
imp 1393 1442
imp 736 1443
imp 970 1444
imp 855 1445
all 1446
all 1447
spec 1186 117 1222
spec 1448 17 1449
spec 1384 5 1450
spec 1282 1 1451
mp 855 1452 1222
mp 970 1453 1222
gen 1454
gen 1455
gen 1456
gen 1457
mp 1213 1222 1458
= 221 369
imp 1460 89
all 1461
imp 1462 89
+ 51 117
= 1464 132
imp 1463 1465
+ 369 1
= 1467 51
imp 1468 89
all 1469
imp 1470 89
= 117 0
imp 1471 1472
imp 1473 89
imp 1466 1474
imp 1475 89
= 1226 369
imp 1477 89
imp 759 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 755 1483
imp 1484 89
imp 1224 1485
imp 1486 89
imp 1241 1335
all 1488
all 1489
imp 1490 1260
imp 1491 89
imp 1492 89
imp 787 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
+ 369 869
= 1364 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1510 1372
imp 1501 1511
imp 1487 1512
imp 1476 1513
imp 1307 1514
imp 1297 1515
imp 970 1516
imp 855 1517
= 723 517
imp 1519 89
all 1520
imp 1521 89
= 59 524
imp 1523 89
all 1524
imp 1525 89
= 1 517
imp 729 1527
imp 1526 1528
all 1529
imp 1530 89
imp 1522 1531
imp 1532 89
+ 695 1350
+ 0 1352
= 1534 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
= 221 517
imp 1544 89
all 1545
imp 1546 89
+ 51 132
= 1548 369
imp 1547 1549
+ 517 1
= 1551 51
imp 1552 89
all 1553
imp 1554 89
= 132 0
imp 1555 1556
imp 1557 89
imp 1550 1558
imp 1559 89
= 761 517
imp 1561 89
imp 759 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 755 1567
imp 1568 89
imp 751 1569
imp 1570 89
+ 17 1350
+ 517 1352
= 1572 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
+ 51 1352
= 1572 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1581 1589
imp 1424 1590
imp 1571 1591
imp 1560 1592
imp 1543 1593
imp 1533 1594
imp 970 1595
imp 855 1596
all 1597
= 723 524
imp 1599 89
all 1600
imp 1601 89
= 59 695
imp 1603 89
all 1604
imp 1605 89
= 1 524
imp 729 1607
imp 1606 1608
all 1609
imp 1610 89
imp 1602 1611
imp 1612 89
* 695 5
+ 915 1614
* 695 1
+ 0 1616
= 1615 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
= 221 524
imp 1626 89
all 1627
imp 1628 89
= 892 517
imp 1629 1630
+ 524 1
= 1632 51
imp 1633 89
all 1634
imp 1635 89
imp 1636 899
imp 1637 89
imp 1631 1638
imp 1639 89
= 761 524
imp 1641 89
imp 759 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 755 1647
imp 1648 89
imp 751 1649
imp 1650 89
v n12
* 5 1652
s 1653
+ 1654 1
= 1655 793
imp 1656 89
all 1657
imp 1658 89
+ 798 1653
= 132 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 330 1667
imp 688 1668
all 1669
all 1670
imp 1671 811
imp 1672 89
imp 1673 89
imp 787 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
+ 17 1614
+ 132 1616
= 1683 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
+ 51 1616
= 1683 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1692 1700
imp 1682 1701
imp 1651 1702
imp 1640 1703
imp 1625 1704
imp 1613 1705
imp 970 1706
imp 855 1707
all 1708
all 1709
+ 1319 824
= 1711 883
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
v n13
* 5 1720
s 1721
+ 1722 1
= 1723 793
imp 1724 89
all 1725
imp 1726 89
+ 798 1721
= 132 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 330 1735
imp 688 1736
all 1737
all 1738
imp 1739 811
imp 1740 89
imp 1741 89
imp 787 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 1197
imp 914 1751
imp 903 1752
imp 1719 1753
imp 866 1754
imp 970 1755
imp 855 1756
all 1757
all 1758
all 1759
spec 1208 132 1222
spec 1760 117 1761
spec 1710 17 1762
spec 1598 5 1763
spec 1518 1 1764
mp 855 1765 1222
mp 970 1766 1222
gen 1767
gen 1768
gen 1769
gen 1770
gen 1771
mp 1218 1459 1772
intro 1773
mp 1221 1223 1774
intro 1775
intro 1776
intro 1777
intro 1778
imp 1363 89
= 132 722
imp 1781 89
imp 1782 89
imp 1509 1783
imp 1784 89
imp 1501 1785
imp 1487 1786
imp 1476 1787
imp 1307 1788
imp 1780 1789
imp 1297 1790
imp 970 1791
imp 855 1792
+ 823 1614
+ 915 1616
= 1794 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
= 369 722
imp 1807 89
imp 1808 89
imp 1580 1809
imp 1810 89
imp 1424 1811
imp 1571 1812
imp 1560 1813
imp 1543 1814
imp 1806 1815
imp 1533 1816
imp 970 1817
imp 855 1818
all 1819
* 915 5
+ 823 1821
* 915 1
+ 1319 1823
= 1822 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
= 517 722
imp 1836 89
imp 1837 89
imp 1691 1838
imp 1839 89
imp 1682 1840
imp 1651 1841
imp 1640 1842
imp 1625 1843
imp 1835 1844
imp 1613 1845
imp 970 1846
imp 855 1847
all 1848
all 1849
+ 1394 869
= 868 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1750 959
imp 914 1863
imp 903 1864
imp 1719 1865
imp 1862 1866
imp 866 1867
imp 970 1868
imp 855 1869
all 1870
all 1871
all 1872
spec 1005 132 1222
spec 1873 117 1874
spec 1850 17 1875
spec 1820 5 1876
spec 1793 1 1877
mp 855 1878 1222
mp 970 1879 1222
mp 866 1880 1222
mp 881 1881 1222
mp 891 1882 1222
mp 903 1883 1222
mp 914 1884 1222
mp 945 1885 1222
mp 954 1222 1222
intro 1887
intro 1888
mp 958 1886 1889
intro 1890
dne 1891
mp 954 1222 1892
intro 1893
dne 1894
mp 1196 1222 1895
intro 1896
imp 1501 1373
imp 1487 1898
imp 1307 1899
imp 1297 1900
imp 970 1901
imp 855 1902
imp 1805 1589
imp 1424 1904
imp 1571 1905
imp 1543 1906
imp 1533 1907
imp 970 1908
imp 855 1909
all 1910
+ 915 737
= 1912 740
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
+ 1319 826
= 825 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 846
imp 1682 1932
imp 772 1933
imp 1920 1934
imp 736 1935
imp 970 1936
imp 855 1937
all 1938
all 1939
spec 975 132 1222
spec 1940 117 1941
spec 1911 5 1942
spec 1903 1 1943
mp 855 1944 1222
mp 970 1945 1222
mp 866 1946 1222
mp 891 1947 1222
mp 914 1948 1222
mp 945 1949 1222
mp 880 1950 1222
mp 1196 1222 1951
intro 1952
mp 881 1897 1953
intro 1954
dne 1955
intro 1956
intro 1957
intro 1958
intro 1959
intro 1960
intro 1961
intro 1962
intro 1963
gen 1964
gen 1965
gen 1966
gen 1967
gen 1968
mp 1209 1779 1969
intro 1970
imp 1271 1272
imp 1237 1972
imp 891 1973
imp 866 1974
imp 970 1975
imp 855 1976
imp 1349 1373
imp 1318 1978
imp 1307 1979
imp 1297 1980
imp 970 1981
imp 855 1982
all 1983
imp 1424 1436
imp 772 1985
imp 1393 1986
imp 736 1987
imp 970 1988
imp 855 1989
all 1990
all 1991
spec 975 117 1222
spec 1992 17 1993
spec 1984 5 1994
spec 1977 1 1995
mp 855 1996 1222
mp 970 1997 1222
mp 736 1998 1222
mp 748 1999 1222
mp 772 2000 1222
mp 822 2001 1222
mp 837 2002 1222
intro 2003
mp 847 1222 2004
imp 364 495
imp 898 196
imp 2007 89
imp 2006 2008
imp 2009 89
imp 2010 89
all 2011
= 25 369
imp 2013 89
all 2014
imp 2015 89
imp 2016 365
= 1467 17
imp 2018 89
all 2019
imp 2020 89
imp 2021 196
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
spec 985 17 1222
spec 2028 51 2029
= 198 117
imp 1160 957
imp 2032 89
= 132 1
= 198 722
= 7 132
imp 2036 89
all 2037
imp 2038 89
+ 117 867
+ 17 869
= 2040 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 7 369
imp 2049 89
all 2050
imp 2051 89
imp 2052 109
imp 516 2053
imp 2048 2054
+ 117 1350
+ 17 1352
= 2056 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 7 517
imp 2065 89
all 2066
imp 2067 89
imp 2068 109
imp 688 2069
imp 2064 2070
all 2071
spec 1150 117 1222
spec 2072 1 2073
spec 2055 51 2074
= 1152 1189
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 946 1063
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
+ 132 869
= 2040 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
+ 132 867
= 2098 2041
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 2048
imp 2097 2106
+ 132 1350
+ 117 1352
= 2108 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
= 2108 2057
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2064 2123
imp 2116 2124
all 2125
+ 132 1614
+ 117 1616
= 2127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
+ 117 1614
+ 17 1616
= 2136 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
= 2127 2137
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2144 2151
imp 2135 2152
all 2153
all 2154
spec 1172 117 1222
spec 2155 1 2156
spec 2126 5 2157
spec 2107 51 2158
= 1364 2090
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2105 2166
= 1572 2109
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2064 2174
all 2175
spec 1095 117 1222
spec 2176 5 2177
spec 2167 1 2178
mp 1160 2179 1222
mp 2089 2159 2180
mp 2082 2181 1222
mp 1196 2075 2182
spec 97 198 1222
subst 191 198 117 1222 2184
mp 2039 2183 2185
spec 998 117 1222
mp 866 2187 1222
mp 859 2186 2188
refl 1
law 2190
subst 991 1 51 2189 2191
refl 722
law 2193
subst 2035 51 1 2192 2194
= 1 6
refl 198
law 2197
subst 2196 198 117 1222 2198
subst 2034 198 722 2195 2199
mp 955 1222 2200
intro 2201
mp 956 1222 1222
intro 2203
intro 2204
mp 2032 1222 2205
intro 2206
dne 2207
mp 956 2202 2208
intro 2209
mp 1160 1222 1222
intro 2211
intro 2212
mp 2032 1222 2213
intro 2214
dne 2215
mp 1160 2210 2216
intro 2217
= 567 1246
imp 2219 89
all 2220
imp 2221 89
+ 1251 132
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 2230 89
imp 1244 2231
imp 2232 89
imp 2233 89
imp 787 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
+ 51 5
= 2243 132
imp 1463 2244
imp 1471 750
imp 2246 89
imp 2245 2247
imp 2248 89
imp 749 1472
* 722 132
+ 2251 1
= 2252 369
imp 2253 89
imp 759 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 755 2259
imp 2260 89
imp 2250 2261
imp 2262 89
= 174 695
imp 2264 89
all 2265
imp 2266 89
imp 2267 1335
all 2268
all 2269
s 517
* 2271 5
s 2272
= 670 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 117
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
imp 2286 89
imp 2270 2287
imp 2288 89
imp 2289 89
imp 787 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
+ 117 869
= 1364 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 1783
imp 2307 89
imp 2298 2308
imp 2263 2309
imp 2249 2310
imp 1307 2311
imp 1780 2312
imp 1297 2313
imp 970 2314
imp 855 2315
= 892 369
imp 1547 2317
imp 1555 899
imp 2319 89
imp 2318 2320
imp 2321 89
+ 132 1352
= 1572 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1809
imp 2331 89
imp 1424 2332
imp 1571 2333
imp 2322 2334
imp 1543 2335
imp 1806 2336
imp 1533 2337
imp 970 2338
imp 855 2339
all 2340
spec 1850 1 1875
spec 2341 17 2342
spec 2316 5 2343
mp 855 2344 1222
mp 970 2345 1222
mp 866 2346 1222
mp 881 2347 1222
mp 891 2348 1222
mp 2010 2349 1222
mp 1237 2350 1222
mp 2242 2351 1222
mp 2033 2218 2352
intro 2353
= 6 1
+ 1 51
spec 15 1 1222
spec 14 51 2357
+ 5 51
= 1 2359
= 2359 1
+ 1 0
s 2362
+ 5 0
s 2364
= 2365 198
add0 1
law 2367
refl 2363
law 2369
subst 2366 2362 1 2368 2370
addS 1 0
law 2372
subst 2361 2363 198 2371 2373
refl 2356
law 2375
subst 2360 2356 198 2374 2376
subst 2355 2356 221 2358 2377
subst 2196 198 221 2378 2198
= 1 2243
mp 2006 1222 1222
intro 2381
intro 2382
mp 2009 1222 2383
intro 2384
dne 2385
imp 990 234
imp 755 2387
imp 113 234
imp 230 2389
all 2390
spec 130 51 1222
spec 2391 722 2392
spec 2388 117 2393
spec 107 51 1222
mp 755 2394 2395
mp 859 2396 2188
mp 364 2386 2397
refl 221
law 2399
subst 2380 221 117 2398 2400
subst 2034 221 198 2379 2401
refl 117
law 2403
subst 860 117 198 2402 2404
mp 2031 2354 2405
mp 89 1222 2406
intro 2407
gen 2408
mp 2012 2030 2409
intro 2410
dne 2411
intro 2412
dne 2413
intro 2414
mp 1174 2005 2415
intro 2416
intro 2417
intro 2418
intro 2419
intro 2420
intro 2421
intro 2422
gen 2423
gen 2424
gen 2425
gen 2426
mp 1187 1971 2427
intro 2428
+ 369 867
= 2430 2299
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
+ 517 1350
= 2438 2323
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
+ 369 1350
= 2446 2323
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
+ 524 1614
+ 369 1616
= 2453 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
+ 695 1821
+ 517 1823
= 2462 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
* 695 138
+ 524 2471
= 2472 2454
imp 2473 89
all 2474
imp 2475 89
spec 2468 140 1222
* 524 140
+ 517 2478
* 524 25
+ 132 2480
= 2479 2481
spec 2474 25 1222
= 2472 1
* 524 117
+ 517 2485
+ 2486 1350
* 695 132
+ 524 2488
* 695 17
+ 2489 2490
= 2491 1
* 524 17
+ 369 2493
+ 2494 1350
* 695 117
+ 517 2496
+ 2497 2490
= 2498 1
+ 2446 2493
+ 517 2490
+ 2501 2496
= 2502 1
+ 2323 2493
+ 369 1614
+ 2505 2496
= 2506 1
* 1 524
* 17 524
+ 2509 132
+ 2508 2510
* 695 140
+ 369 2512
= 1 2513
= 2513 1
+ 2508 2509
+ 132 2516
* 117 695
+ 788 2518
+ 369 2519
= 2520 1
+ 132 2509
+ 2508 2522
+ 369 2518
+ 788 2524
+ 788 1
= 2525 2526
+ 1 369
= 1467 2528
spec 15 132 1222
spec 2529 2509 2530
refl 2523
law 2532
subst 2527 2522 2510 2531 2533
+ 369 2526
+ 788 1467
= 2535 2536
+ 517 8
+ 5 1551
= 2538 2539
all 2540
spec 34 132 1222
spec 2541 2508 2542
spec 2537 2509 2543
subst 2521 2523 2511 2534 2544
= 2513 1467
= 2512 1
* 524 42
* 695 1132
= 2549 1
+ 1352 2493
+ 1614 2496
= 2552 1
+ 2508 2493
+ 788 2496
= 2555 2526
* 1 695
= 1616 2557
spec 66 524 1222
spec 2558 17 2559
refl 2554
law 2561
subst 2556 2493 2509 2560 2562
+ 1 2496
= 2552 2564
spec 2558 1 2559
refl 2551
law 2567
subst 2565 1352 2508 2566 2568
subst 2553 2554 2516 2563 2569
* 695 8
+ 1614 1616
= 2571 2572
* 915 8
+ 1821 1823
= 2574 2575
all 2576
spec 74 524 1222
spec 2577 1 2578
spec 2573 17 2579
subst 2550 2551 2516 2570 2580
= 2512 1616
+ 1 117
= 118 2583
spec 15 17 1222
spec 2584 1 2585
refl 2480
law 2587
subst 2582 25 42 2586 2588
subst 2547 2548 2516 2581 2589
refl 2481
law 2591
subst 2546 2480 2516 2590 2592
subst 2515 2517 2511 2545 2593
subst 2514 2481 2511 2594 2592
+ 2508 132
+ 2596 2509
+ 788 369
+ 2598 2518
= 2599 1
+ 2598 1
= 2601 2536
* 17 915
+ 2603 5
+ 2604 1
+ 2603 8
= 2605 2606
all 2607
spec 23 2508 1222
spec 2608 132 2609
spec 2602 2509 2610
subst 2600 2523 2511 2534 2611
+ 2596 2493
+ 2598 2496
= 2614 2601
refl 2613
law 2616
subst 2615 2493 2509 2560 2617
= 2506 2564
= 2505 1
+ 132 2508
spec 2529 2508 2530
= 2505 1467
refl 2323
law 2624
subst 2623 1352 2508 2566 2625
subst 2620 2621 2596 2622 2626
refl 2504
law 2628
subst 2619 2323 2596 2627 2629
subst 2507 2613 2597 2618 2630
subst 2507 2597 2511 2612 2631
subst 2507 2511 2481 2595 2632
= 2502 2564
refl 2500
law 2635
subst 2634 2446 2323 1222 2636
subst 2503 2504 2481 2633 2637
* 5 524
+ 2509 369
+ 2639 2640
= 1 2502
+ 2639 369
+ 2643 2509
* 17 695
+ 2645 517
+ 2646 2518
= 2647 1
+ 369 2509
+ 2639 2649
+ 517 2518
+ 2645 2651
+ 2645 1
= 2652 2653
+ 1 517
= 1551 2655
spec 15 369 1222
spec 2656 2509 2657
refl 2650
law 2659
subst 2654 2649 2640 2658 2660
+ 2646 1
+ 2645 1551
= 2662 2663
* 117 915
+ 2665 5
+ 2666 1
+ 2665 8
= 2667 2668
all 2669
spec 23 2639 1222
spec 2670 369 2671
spec 2664 2509 2672
subst 2648 2650 2641 2661 2673
+ 2643 2493
+ 2646 2496
= 2676 2662
refl 2675
law 2678
subst 2677 2493 2509 2560 2679
= 2501 1
+ 369 2639
spec 2656 2639 2657
= 2501 1551
spec 2558 5 2559
refl 2446
law 2686
subst 2684 1350 2639 2685 2687
subst 2681 2682 2643 2683 2688
subst 2634 2446 2643 2689 2636
subst 2503 2675 2644 2680 2690
subst 2503 2644 2641 2674 2691
subst 2642 2500 2641 2692 2636
+ 2640 2639
+ 2518 517
+ 2695 2645
= 2696 1
+ 2509 2643
+ 2518 2653
+ 2518 1
+ 2645 2700
= 2699 2701
* 132 915
+ 2703 8
+ 2703 1
+ 5 2705
= 2704 2706
all 2707
spec 34 2509 1222
spec 2708 2639 2709
spec 2702 369 2710
+ 2509 2682
+ 517 2645
+ 2518 2713
= 2714 2700
refl 2712
law 2716
subst 2715 2682 2643 2683 2717
+ 2695 1
+ 2518 1551
= 2719 2720
+ 2703 5
+ 2722 1
= 2723 2704
all 2724
spec 23 2509 1222
spec 2725 369 2726
spec 2721 2639 2727
subst 2697 2712 2698 2718 2728
subst 2697 2698 2641 2711 2729
+ 2640 1350
+ 2695 2490
= 2732 2719
refl 2731
law 2734
subst 2733 1350 2639 2685 2735
+ 1 2490
= 2498 2737
= 2497 1
= 2497 1551
refl 2494
law 2741
subst 2740 2493 2509 2560 2742
subst 2739 2649 2640 2658 2743
refl 2495
law 2745
subst 2738 2494 2640 2744 2746
subst 2499 2731 2694 2736 2747
subst 2499 2694 2641 2730 2748
subst 2499 2641 2500 2693 2749
subst 2499 2500 2481 2638 2750
= 2491 2737
refl 2487
law 2753
subst 2752 2486 2494 1222 2754
subst 2492 2495 2481 2751 2755
* 117 524
+ 2757 517
+ 2639 2758
= 1 2491
+ 2758 2639
* 132 695
+ 2762 524
+ 2763 2645
= 2764 1
+ 2639 517
+ 2757 2766
+ 2762 2653
+ 2762 1
+ 2645 2769
= 2768 2770
* 369 915
+ 2772 8
+ 2772 1
+ 5 2774
= 2773 2775
all 2776
spec 34 2757 1222
spec 2777 2639 2778
spec 2771 517 2779
+ 517 2639
+ 2757 2781
+ 524 2645
+ 2762 2783
= 2784 2769
+ 1 524
= 1632 2786
spec 15 517 1222
spec 2787 2639 2788
refl 2782
law 2790
subst 2785 2781 2766 2789 2791
+ 2763 1
+ 2762 1632
= 2793 2794
+ 2772 5
+ 2796 1
= 2797 2773
all 2798
spec 23 2757 1222
spec 2799 517 2800
spec 2795 2639 2801
subst 2765 2782 2767 2792 2802
subst 2765 2767 2759 2780 2803
+ 2758 1350
+ 2763 2490
= 2806 2793
refl 2805
law 2808
subst 2807 1350 2639 2685 2809
= 2489 1
+ 517 2757
spec 2787 2757 2788
= 2489 1632
spec 2558 117 2559
refl 2486
law 2816
subst 2814 2485 2757 2815 2817
subst 2811 2812 2758 2813 2818
subst 2752 2486 2758 2819 2754
subst 2492 2805 2761 2810 2820
subst 2492 2761 2759 2804 2821
subst 2760 2487 2759 2822 2754
+ 2639 2757
+ 517 2824
+ 2645 2762
+ 524 2826
= 2827 1
+ 2639 2812
+ 524 2762
+ 2645 2830
= 2831 2653
refl 2829
law 2833
subst 2832 2812 2758 2813 2834
+ 524 2653
+ 2645 1632
= 2836 2837
+ 695 8
+ 695 1
+ 5 2840
= 2839 2841
all 2842
spec 34 517 1222
spec 2843 2639 2844
spec 2838 2757 2845
subst 2828 2829 2759 2835 2846
= 2472 1632
= 2471 1
* 524 1132
* 695 1051
= 2851 1
+ 1350 2485
+ 2490 2488
= 2854 1
+ 2639 2485
+ 2645 2488
= 2857 2653
refl 2856
law 2859
subst 2858 2485 2757 2815 2860
+ 1 2488
= 2854 2862
refl 2853
law 2864
subst 2863 1350 2639 2685 2865
subst 2855 2856 2824 2861 2866
* 695 25
+ 2490 1616
= 2868 2869
spec 2577 5 2578
spec 2870 117 2871
subst 2852 2853 2824 2867 2872
= 2471 1616
+ 1 132
= 133 2875
spec 15 117 1222
spec 2876 5 2877
refl 2478
law 2879
subst 2874 140 1132 2878 2880
subst 2849 2850 2824 2873 2881
refl 2479
law 2883
subst 2848 2478 2824 2882 2884
subst 2484 2825 2759 2847 2885
subst 2484 2759 2487 2823 2886
subst 2484 2487 2481 2756 2887
mp 2482 2483 2888
intro 2889
mp 2476 2477 2890
intro 2891
mp 2470 1222 2892
intro 2893
gen 2894
mp 2449 1222 2895
intro 2896
dne 2897
mp 2461 1222 2898
intro 2899
gen 2900
mp 2452 1222 2901
intro 2902
dne 2903
mp 2445 1222 2904
intro 2905
gen 2906
mp 1066 1222 2907
intro 2908
dne 2909
mp 2437 1222 2910
intro 2911
gen 2912
mp 1069 1222 2913
intro 2914
dne 2915
intro 2916
intro 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 1173 2429 2922
intro 2923
= 17 1
imp 269 2925
imp 126 2926
spec 219 5 1222
spec 2927 1 2928
+ 5 132
= 670 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 126
imp 1167 2935
+ 5 369
= 174 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 113
imp 2048 2942
all 2943
spec 1140 17 1222
spec 2944 5 2945
spec 2936 1 2946
mp 1084 2947 1222
= 118 1132
imp 2949 89
all 2950
imp 2951 89
= 670 132
imp 2953 89
all 2954
imp 2955 89
= 670 5
imp 2957 89
all 2958
imp 2959 89
imp 640 2960
imp 2956 2961
= 567 17
imp 2963 89
all 2964
imp 2965 89
= 567 5
imp 2967 89
all 2968
imp 2969 89
imp 113 2970
imp 2966 2971
all 2972
spec 130 6 1222
spec 2973 17 2974
spec 2962 42 2975
mp 1145 2976 1222
= 25 42
spec 2950 1 1222
mp 2978 2979 2586
intro 2980
mp 2952 2977 2981
mp 1136 2948 2982
mp 113 2929 2983
= 7 1053
imp 2985 89
all 2986
imp 2987 89
= 174 2930
imp 2989 89
all 2990
imp 2991 89
imp 2992 113
imp 1160 2993
spec 2944 1 2945
spec 2994 5 2995
imp 1167 954
imp 2048 2306
all 2998
spec 1095 17 1222
spec 2999 5 3000
spec 2997 1 3001
mp 1084 3002 1222
mp 1092 2996 3003
= 118 1053
imp 3005 89
all 3006
imp 3007 89
= 174 132
imp 3009 89
all 3010
imp 3011 89
imp 640 191
imp 3012 3013
+ 5 17
= 670 17
imp 3016 89
all 3017
imp 3018 89
imp 113 2960
imp 3019 3020
all 3021
spec 130 198 1222
spec 3022 17 3023
spec 3014 3015 3024
mp 428 3025 1222
= 18 3015
spec 3006 5 1222
spec 2584 5 2585
mp 3027 3028 3029
intro 3030
mp 3008 3026 3031
mp 2988 3004 3032
mp 209 2984 3033
intro 3034
intro 3035
intro 3036
gen 3037
gen 3038
gen 3039
mp 1151 2924 3040
intro 3041
= 174 17
imp 3043 89
all 3044
imp 3045 89
spec 186 5 1222
+ 1132 1
= 3048 17
imp 3049 89
all 3050
imp 3051 89
= 670 1051
imp 3053 89
all 3054
imp 3055 89
+ 1051 1
= 3057 5
imp 3058 89
all 3059
imp 3060 89
imp 3061 2960
imp 3056 3062
spec 2973 42 2974
spec 3063 5 3064
mp 1136 3065 1222
imp 191 3061
imp 1160 3067
+ 17 369
+ 3069 1
= 3070 5
imp 3071 89
all 3072
imp 3073 89
imp 191 3074
imp 2048 3075
all 3076
spec 1130 17 1222
spec 3077 1 3078
spec 3068 5 3079
mp 1092 3080 3003
imp 277 428
spec 564 5 1222
spec 3082 1 3083
mp 205 3084 1222
mp 384 3081 3085
mp 3052 3066 3086
mp 3046 3047 3087
intro 3088
dne 3089
intro 3090
intro 3091
gen 3092
gen 3093
gen 3094
mp 1141 3042 3095
intro 3096
= 25 173
imp 3098 89
all 3099
imp 3100 89
= 118 288
imp 3102 89
all 3103
imp 3104 89
imp 2960 126
imp 3105 3106
= 133 17
imp 3108 89
all 3109
imp 3110 89
imp 113 640
imp 3111 3112
all 3113
spec 130 5 1222
spec 3114 6 3115
spec 3107 1 3116
spec 107 5 1222
mp 3101 3117 3118
mp 191 3119 1222
+ 117 132
+ 3121 1
= 3122 17
imp 3123 89
all 3124
imp 3125 89
= 164 17
imp 3127 89
all 3128
imp 3129 89
= 3122 140
imp 3131 89
all 3132
imp 3133 89
+ 132 369
+ 3135 1
= 3136 138
imp 3137 89
all 3138
imp 3139 89
= 139 5
imp 3141 89
all 3142
imp 3143 89
= 3136 5
imp 3145 89
all 3146
imp 3147 89
imp 3144 3148
imp 3140 3149
+ 369 517
+ 3151 1
= 3152 17
imp 3153 89
all 3154
imp 3155 89
= 3152 5
imp 3157 89
all 3158
imp 3159 89
imp 113 3160
imp 3156 3161
all 3162
spec 130 1053 1222
spec 3163 25 3164
spec 3150 5 3165
= 118 117
imp 3167 89
all 3168
imp 3169 89
= 133 132
imp 3171 89
all 3172
imp 3173 89
= 1467 5
imp 3175 89
all 3176
imp 3177 89
+ 132 5
= 3136 3179
imp 3180 89
all 3181
imp 3182 89
imp 3178 3183
imp 3174 3184
= 1467 369
imp 3186 89
all 3187
imp 3188 89
+ 369 17
+ 3190 1
= 3191 480
imp 3192 89
all 3193
imp 3194 89
imp 113 3195
imp 3189 3196
all 3197
= 1551 117
imp 3199 89
all 3200
imp 3201 89
+ 517 17
+ 3203 1
= 3204 140
imp 3205 89
all 3206
imp 3207 89
imp 113 3208
imp 3202 3209
all 3210
all 3211
spec 149 17 1222
spec 3212 17 3213
spec 3198 117 3214
spec 3185 1 3215
spec 97 17 1222
mp 3170 3216 3217
= 739 5
imp 3219 89
all 3220
imp 3221 89
= 826 5
imp 3223 89
all 3224
imp 3225 89
imp 197 3178
imp 3226 3227
spec 1013 117 1222
spec 3228 1 3229
+ 138 826
= 1062 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 3222
imp 3222 3238
imp 3240 89
imp 3239 3241
+ 3190 869
= 2430 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 3226
imp 3226 3250
imp 3252 89
imp 3251 3253
imp 3254 89
+ 1105 1352
= 2056 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 869 5
imp 3264 89
all 3265
imp 3266 89
imp 3263 3267
imp 3267 3263
imp 3269 89
imp 3268 3270
imp 3271 89
all 3272
spec 1120 117 1222
spec 3273 17 3274
spec 3255 1 3275
mp 3239 1222 1222
intro 3277
intro 3278
mp 3242 3276 3279
intro 3280
dne 3281
= 2430 2041
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
= 1 140
refl 25
law 3291
subst 3290 25 5 1222 3292
subst 3289 5 25 3293 1222
mp 3238 3282 3294
mp 3222 3230 3295
mp 197 3296 1222
mp 640 3218 3297
mp 3134 3166 3298
= 140 1
imp 3300 3144
spec 115 25 1222
spec 3301 5 3302
mp 110 3303 1222
mp 3130 3299 3304
intro 3305
= 117 1
imp 3307 89
imp 2970 3308
spec 194 17 1222
spec 3309 5 3310
mp 3019 3311 1222
+ 17 0
+ 117 0
= 3314 1
= 3314 118
subst 991 1 0 1222 2191
refl 3313
law 3318
subst 3316 0 1 3317 3319
subst 3315 25 5 1222 3320
= 1 3314
add0 17
law 3323
subst 3322 3313 17 3324 3319
subst 3307 3313 5 3321 3325
mp 37 3312 3326
intro 3327
mp 197 3306 3328
mp 3126 1222 3329
intro 3330
gen 3331
mp 112 3120 3332
intro 3333
dne 3334
intro 3335
intro 3336
gen 3337
gen 3338
gen 3339
mp 1131 3097 3340
intro 3341
= 838 740
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
= 946 883
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 3222
spec 1049 17 1222
spec 3357 1 3358
+ 1105 737
+ 3314 739
= 3360 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
+ 1053 824
+ 3313 826
= 3369 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 1152 883
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3377 3384
+ 1051 867
+ 1053 869
= 3386 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
= 2098 2299
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3394 3401
all 3402
+ 1051 1350
+ 1053 1352
= 3404 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 2116
all 3413
all 3414
spec 1074 17 1222
spec 3415 1 3416
spec 3403 0 3417
spec 3385 5 3418
+ 132 117
+ 3420 824
= 3421 1153
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 1 3313
add0 5
law 3430
refl 2364
law 3432
subst 3429 2364 5 3431 3433
refl 8
law 3435
spec 2997 8 3001
mp 1113 3437 1222
subst 954 8 8 3436 3438
subst 3428 5 2364 3434 3439
mp 3368 3419 3440
mp 3349 3359 3441
intro 3442
mp 1114 1222 3443
= 3360 1085
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
+ 3420 826
= 946 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3428 3459
spec 2999 8 3000
spec 3460 5 3461
+ 132 0
+ 3463 826
= 946 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3384 3377
imp 3401 3394
all 3473
imp 2116 3412
all 3475
all 3476
spec 1100 17 1222
spec 3477 1 3478
spec 3474 0 3479
spec 3472 5 3480
imp 3222 3356
spec 1103 17 1222
spec 3482 1 3483
mp 1028 3484 1222
mp 3349 3481 3485
subst 3471 8 8 3436 3486
subst 3428 2364 5 3431 3487
mp 3451 3462 3488
intro 3489
mp 1115 3444 3490
intro 3491
gen 3492
gen 3493
gen 3494
mp 1121 3342 3495
intro 3496
= 1076 740
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
* 117 0
+ 17 3505
= 3506 1040
imp 3507 89
all 3508
imp 3509 89
spec 3502 0 1222
* 17 0
+ 5 3512
+ 0 70
= 3513 3514
spec 3508 1 1222
= 3506 1
= 153 1
* 1 17
+ 0 153
= 1 3520
= 3520 1
+ 0 3519
spec 3 3519 1222
= 3520 2
* 1 117
= 243 3526
spec 66 17 1222
spec 3527 1 3528
refl 3514
law 3530
subst 3525 70 3519 3529 3531
subst 3522 3523 3519 3524 3532
subst 3521 3514 3519 3533 3531
subst 3518 3519 3514 3534 3529
= 1 153
refl 70
law 3537
subst 3536 70 5 1222 3538
subst 2925 70 3514 3535 3539
= 3506 25
mul0 17
law 3542
refl 3513
law 3544
subst 3541 3512 0 3543 3545
subst 3517 2364 5 3431 3546
subst 3517 5 3514 3540 3547
mp 3515 3516 3548
intro 3549
mp 3510 3511 3550
intro 3551
mp 3504 1222 3552
intro 3553
gen 3554
mp 1009 1222 3555
intro 3556
dne 3557
intro 3558
gen 3559
gen 3560
mp 1104 3497 3561
intro 3562
+ 117 369
+ 3564 867
+ 3121 869
= 3565 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
+ 132 517
+ 3574 1350
+ 3135 1352
= 3575 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
* 517 17
+ 3564 3584
= 3585 3566
imp 3586 89
all 3587
imp 3588 89
spec 3581 5 1222
spec 3587 1 1222
= 3585 1
+ 17 1062
+ 369 3584
+ 117 3594
= 3595 1
+ 17 1063
+ 117 2098
= 3598 1
* 1 369
+ 3600 1053
+ 3121 867
= 1 3602
= 3602 1
+ 1053 3600
* 5 517
+ 3121 3606
= 3607 1
+ 3600 117
+ 17 3609
+ 3606 1
+ 117 3611
+ 3606 118
= 3612 3613
+ 132 8
+ 5 133
= 3615 3616
all 3617
spec 34 17 1222
spec 3618 3600 3619
spec 3614 117 3620
+ 117 3600
+ 17 3622
+ 132 3606
+ 117 3624
= 3625 118
spec 2876 3600 2877
refl 3623
law 3628
subst 3626 3622 3609 3627 3629
+ 117 133
= 3122 3631
+ 3179 1
= 3633 3615
all 3634
spec 23 17 1222
spec 3635 117 3636
spec 3632 3600 3637
subst 3608 3623 3610 3630 3638
subst 3608 3610 3601 3621 3639
= 3602 3122
* 1 517
= 869 3642
spec 66 369 1222
spec 3643 1 3644
refl 1054
law 3646
subst 3641 826 3600 3645 3647
subst 3604 3605 3601 3640 3648
subst 3603 1054 3601 3649 3647
= 3598 118
= 2098 1
= 2098 133
refl 1063
law 3654
subst 3653 826 3600 3645 3655
subst 3652 3622 3609 3627 3656
refl 3597
law 3658
subst 3651 1063 3609 3657 3659
subst 3599 3610 3601 3621 3660
subst 3599 3601 1054 3650 3661
= 3595 118
refl 3593
law 3664
subst 3663 1062 1063 1222 3665
subst 3596 3597 1054 3662 3666
* 5 369
+ 3668 1051
= 1 3595
+ 3668 132
+ 17 3671
* 17 517
+ 3673 1
+ 117 3674
+ 3673 118
= 3675 3676
spec 3618 3668 3619
spec 3677 132 3678
= 3594 1
+ 132 3668
spec 2529 3668 2530
= 3594 1467
spec 3643 5 3644
refl 1062
law 3685
subst 3683 824 3668 3684 3686
subst 3680 3681 3671 3682 3687
subst 3663 1062 3671 3688 3665
subst 3596 3672 3669 3679 3689
subst 3670 3593 3669 3690 3665
+ 1051 3668
+ 3564 3673
= 3693 1
+ 17 3681
+ 369 3673
+ 117 3696
= 3697 118
refl 3695
law 3699
subst 3698 3681 3671 3682 3700
+ 3564 1
+ 117 1467
= 3702 3703
spec 3635 132 3636
spec 3704 3668 3705
subst 3694 3695 3672 3701 3706
subst 3694 3672 3669 3679 3707
= 3585 3702
refl 1052
law 3710
subst 3709 824 3668 3684 3711
subst 3592 3692 3669 3708 3712
subst 3592 3669 3593 3691 3713
subst 3592 3593 1054 3667 3714
mp 1055 3591 3715
intro 3716
mp 3589 3590 3717
intro 3718
mp 3583 1222 3719
intro 3720
gen 3721
mp 1066 1222 3722
intro 3723
dne 3724
mp 3573 1222 3725
intro 3726
gen 3727
mp 1069 1222 3728
intro 3729
dne 3730
intro 3731
gen 3732
gen 3733
gen 3734
gen 3735
mp 1101 3563 3736
intro 3737
= 1152 947
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 2098 1502
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
spec 3750 1 1222
= 1077 1076
spec 3740 5 1222
* 369 17
+ 132 3756
= 1 3757
refl 1076
law 3759
subst 3758 1076 1077 1222 3760
mp 3754 3755 3761
intro 3762
mp 3742 3753 3763
intro 3764
mp 3752 1222 3765
intro 3766
gen 3767
mp 1080 1222 3768
intro 3769
dne 3770
mp 3745 1222 3771
intro 3772
gen 3773
mp 1083 1222 3774
intro 3775
dne 3776
intro 3777
gen 3778
gen 3779
gen 3780
mp 1096 3738 3781
intro 3782
= 2430 2090
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
+ 369 1352
= 2438 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
= 3594 2090
imp 3799 89
all 3800
imp 3801 89
spec 3796 5 1222
spec 3800 1 1222
= 3593 3597
+ 1 3594
+ 1 2098
= 3806 3807
= 3594 2098
imp 3808 3809
+ 1 2486
= 3811 13
= 2486 5
imp 3812 3813
all 3814
spec 46 1062 1222
spec 3815 1063 3816
spec 3810 17 3817
= 1 3598
subst 3819 3597 3601 3661 3659
subst 3604 3601 3597 3820 3649
subst 3592 1054 3597 3821 1222
= 1 3585
subst 3823 1052 3669 3713 3711
subst 3596 3669 1052 3824 3690
subst 3596 1052 3597 3822 3825
mp 3805 3818 3826
mp 1064 3804 3827
intro 3828
mp 3802 3803 3829
intro 3830
mp 3798 1222 3831
intro 3832
gen 3833
mp 1057 1222 3834
intro 3835
dne 3836
mp 3790 1222 3837
intro 3838
gen 3839
mp 1060 1222 3840
intro 3841
dne 3842
intro 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 1075 3783 3848
intro 3849
= 739 117
imp 3851 89
all 3852
imp 3853 89
+ 117 151
= 739 3855
imp 3856 89
all 3857
imp 3858 89
= 739 151
imp 3860 89
all 3861
imp 3862 89
= 826 3179
imp 3864 89
all 3865
imp 3866 89
= 826 132
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
imp 3226 3872
= 869 18
imp 3874 89
all 3875
imp 3876 89
= 869 17
imp 3878 89
all 3879
imp 3880 89
imp 3877 3881
imp 3267 3882
all 3883
spec 1037 117 1222
spec 3884 17 3885
spec 3873 153 3886
= 153 153
spec 3861 5 1222
refl 153
law 3890
mp 3888 3889 3891
intro 3892
mp 3863 3887 3893
= 243 1039
spec 3857 1 1222
= 737 1
= 1 3855
refl 1039
law 3899
subst 3898 1039 1040 1222 3900
+ 0 737
= 1 3902
= 3902 1
+ 0 3526
spec 3 3526 1222
= 3902 2
* 1 132
= 739 3908
spec 66 117 1222
spec 3909 1 3910
refl 1040
law 3912
subst 3907 243 3526 3911 3913
subst 3904 3905 3526 3906 3914
subst 3903 1040 3526 3915 3913
subst 3897 3526 1040 3916 3911
subst 3897 1040 1039 3901 3917
mp 3895 3896 3918
intro 3919
mp 3859 3894 3920
mp 3854 1222 3921
intro 3922
gen 3923
mp 1043 1222 3924
intro 3925
dne 3926
mp 247 1222 3927
intro 3928
gen 3929
mp 1046 1222 3930
intro 3931
dne 3932
intro 3933
gen 3934
gen 3935
mp 1050 3850 3936
intro 3937
= 243 3015
imp 3939 89
all 3940
imp 3941 89
= 739 17
imp 3943 89
all 3944
imp 3945 89
= 739 18
imp 3947 89
all 3948
imp 3949 89
imp 3950 3222
imp 3946 3951
= 826 17
imp 3953 89
all 3954
imp 3955 89
= 826 18
imp 3957 89
all 3958
imp 3959 89
imp 3960 3226
imp 3956 3961
all 3962
spec 1032 17 1222
spec 3963 1 3964
spec 3952 5 3965
mp 1028 3966 1222
spec 15 5 1222
spec 2978 1 3968
subst 3222 8 13 3969 1222
mp 3942 3967 3970
intro 3971
intro 3972
gen 3973
gen 3974
gen 3975
mp 1038 3938 3976
intro 3977
= 739 1105
imp 3979 89
all 3980
= 826 117
imp 3982 89
all 3983
imp 3984 89
+ 3420 1
= 3986 132
imp 3987 89
all 3988
imp 3989 89
refl 17
law 3991
subst 730 17 0 1222 3992
spec 92 132 1222
subst 3267 0 17 3993 3994
intro 3995
= 118 0
imp 3997 89
all 3998
imp 3999 89
spec 1019 17 1222
+ 0 132
= 3122 4002
imp 4003 89
all 4004
imp 4005 89
+ 0 5
= 3633 4007
imp 4008 89
all 4009
imp 4010 89
= 133 0
imp 4012 89
all 4013
imp 4014 89
imp 4011 4015
+ 480 1
= 4017 18
imp 4018 89
all 4019
imp 4020 89
imp 4021 2021
all 4022
spec 171 17 1222
spec 4023 0 4024
spec 4016 117 4025
= 3986 4002
imp 4027 89
all 4028
imp 4029 89
= 3122 3420
imp 4031 89
all 4032
imp 4033 89
+ 369 132
= 3136 4035
imp 4036 89
all 4037
imp 4038 89
+ 4035 1
= 4040 5
imp 4041 89
all 4042
imp 4043 89
imp 4044 3148
imp 4039 4045
+ 0 117
spec 3163 1105 3164
spec 4046 4047 4048
= 1053 1105
= 3121 1
imp 4051 3148
spec 115 1053 1222
spec 4052 1105 4053
= 1 3420
spec 2876 17 2877
refl 1105
law 4057
subst 4055 1105 1053 4056 4058
mp 4050 4054 4059
mp 4034 4049 4060
= 133 4002
imp 4062 89
all 4063
imp 4064 89
= 4040 369
imp 4066 89
all 4067
imp 4068 89
imp 3178 4044
imp 4069 4070
+ 517 369
+ 4072 1
= 4073 17
imp 4074 89
all 4075
imp 4076 89
= 4073 5
imp 4078 89
all 4079
imp 4080 89
imp 113 4081
imp 4077 4082
all 4083
spec 130 1105 1222
spec 4084 117 4085
spec 4071 4047 4086
mp 3990 4087 1222
= 117 4047
imp 2034 3178
spec 115 117 1222
spec 4090 4047 4091
= 1 4002
spec 3 117 1222
refl 4047
law 4095
subst 4093 4047 117 4094 4096
mp 4089 4092 4097
mp 4065 4088 4098
mp 4030 4061 4099
mp 4006 4026 4100
mp 4000 4001 4101
mp 899 3996 4102
intro 4103
+ 824 1
= 4105 132
imp 4106 89
all 4107
imp 4108 89
= 3986 824
imp 4110 89
all 4111
imp 4112 89
= 4040 3584
imp 4114 89
all 4115
imp 4116 89
+ 3584 1
= 4118 5
imp 4119 89
all 4120
imp 4121 89
imp 4122 4044
imp 4117 4123
spec 4084 739 4085
spec 4124 117 4125
= 1105 739
= 3420 1
imp 4128 4044
spec 115 1105 1222
spec 4129 739 4130
= 1 824
refl 739
law 4133
subst 4132 739 1105 1222 4134
mp 4127 4131 4135
mp 4113 4126 4136
+ 3756 1
= 4138 132
imp 4139 89
all 4140
imp 4141 89
= 4105 3756
imp 4143 89
all 4144
imp 4145 89
* 517 117
= 4118 4147
imp 4148 89
all 4149
imp 4150 89
+ 4147 1
= 4152 5
imp 4153 89
all 4154
imp 4155 89
imp 4156 4122
imp 4151 4157
+ 2485 1
= 4159 17
imp 4160 89
all 4161
imp 4162 89
= 4159 5
imp 4164 89
all 4165
imp 4166 89
imp 113 4167
imp 4163 4168
all 4169
spec 130 739 1222
spec 4170 737 4171
spec 4158 117 4172
= 1551 517
imp 4174 89
all 4175
imp 4176 89
= 4118 867
imp 4178 89
all 4179
imp 4180 89
imp 113 4181
imp 4177 4182
= 1632 524
imp 4184 89
all 4185
imp 4186 89
+ 2493 1
= 4188 1350
imp 4189 89
all 4190
imp 4191 89
imp 113 4192
imp 4187 4193
all 4194
= 2840 117
imp 4196 89
all 4197
imp 4198 89
+ 2490 1
= 4200 153
imp 4201 89
all 4202
imp 4203 89
imp 113 4204
imp 4199 4205
all 4206
all 4207
spec 162 132 1222
spec 4208 132 4209
spec 4195 1 4210
spec 4183 5 4211
spec 97 132 1222
mp 3189 4212 4213
imp 277 269
spec 211 5 1222
spec 4215 1 4216
mp 205 4217 1222
mp 209 4214 4218
mp 4146 4173 4219
= 737 117
= 3756 1
imp 4222 4156
spec 115 737 1222
spec 4223 117 4224
mp 4221 4225 1222
mp 4142 4220 4226
mp 4109 4137 4227
mp 3990 4104 4228
mp 3985 1222 4229
intro 4230
= 869 132
imp 4232 89
all 4233
imp 4234 89
spec 4233 1 1222
= 947 3420
+ 1 867
= 4238 2875
= 867 132
imp 4239 4240
+ 1 2493
= 4242 13
= 2493 5
imp 4243 4244
all 4245
spec 46 826 1222
spec 4246 117 4247
spec 4241 132 4248
= 2430 1
+ 3756 826
+ 4147 867
= 4252 1
* 369 25
* 517 140
= 4255 1
= 4255 869
refl 4254
law 4258
subst 4257 25 5 1222 4259
subst 4256 824 3420 1222 4260
= 1 4255
* 517 118
+ 4147 869
= 4263 4264
* 524 8
+ 1350 1352
= 4266 4267
all 4268
spec 74 369 1222
spec 4269 17 4270
spec 4265 1 4271
subst 4262 4254 4251 4272 4259
subst 4253 4254 3420 4261 4273
= 2430 4238
= 1 4147
refl 3756
law 4277
subst 4276 3756 132 1222 4278
refl 947
law 4280
subst 4275 132 3756 4279 4281
subst 4250 4251 3420 4274 4282
mp 4237 4249 4283
mp 3982 4236 4284
intro 4285
mp 4235 1222 4286
intro 4287
gen 4288
mp 112 1222 4289
intro 4290
dne 4291
mp 3985 1222 4292
intro 4293
mp 205 4231 4294
intro 4295
dne 4296
mp 3985 1222 4297
intro 4298
gen 4299
mp 3981 1222 4300
intro 4301
dne 4302
mp 3946 1222 4303
intro 4304
gen 4305
mp 246 1222 4306
intro 4307
dne 4308
intro 4309
intro 4310
gen 4311
gen 4312
gen 4313
mp 1033 3978 4314
intro 4315
spec 219 1 1222
spec 218 0 4317
mp 1018 4318 1222
spec 102 1 1222
mp 102 4319 4320
intro 4321
gen 4322
mp 1020 4316 4323
intro 4324
+ 153 1
= 4326 17
imp 4327 89
all 4328
imp 4329 89
= 118 153
imp 4331 89
all 4332
imp 4333 89
= 133 151
imp 4335 89
all 4336
imp 4337 89
= 152 5
imp 4339 89
all 4340
imp 4341 89
imp 4342 640
imp 4338 4343
imp 113 3178
imp 2021 4345
all 4346
spec 130 17 1222
spec 4347 70 4348
spec 4344 5 4349
= 133 737
imp 4351 89
all 4352
imp 4353 89
imp 234 4354
spec 264 17 1222
spec 4355 1 4356
= 0 1
imp 4358 89
imp 4359 234
imp 102 4360
spec 215 0 1222
spec 4361 1 4362
mp 102 4363 4320
refl 0
law 4365
subst 196 0 1 1222 4366
mp 196 1222 4367
intro 4368
mp 4359 4364 4369
mp 234 4357 4370
mp 4334 4350 4371
imp 3518 4342
spec 115 70 1222
spec 4373 5 4374
mp 1007 4375 1222
mp 4330 4372 4376
intro 4377
= 153 243
subst 4379 1 0 1222 3538
subst 3518 3512 0 3543 4380
subst 2925 70 0 4381 3539
mp 750 1222 4382
intro 4383
mp 197 4378 4384
mp 122 1222 4385
intro 4386
gen 4387
mp 1009 1222 4388
intro 4389
dne 4390
intro 4391
intro 4392
gen 4393
gen 4394
mp 1014 4325 4395
intro 4396
all 1817
all 1846
all 4399
all 1868
all 4401
all 4402
spec 969 132 1222
spec 4403 117 4404
spec 4400 17 4405
spec 4398 5 4406
spec 1791 1 4407
intro 4408
intro 4409
gen 4410
gen 4411
gen 4412
gen 4413
gen 4414
mp 1006 4397 4415
intro 4416
mp 990 1222 1222
intro 4418
intro 4419
mp 996 1222 4420
intro 4421
dne 4422
intro 4423
gen 4424
mp 999 4417 4425
intro 4426
= 118 132
imp 4428 89
all 4429
imp 4430 89
imp 4431 377
imp 137 196
imp 4433 89
imp 4432 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
spec 4437 1 1222
intro 1222
mp 977 1222 4441
mp 122 1222 1222
intro 4443
dne 4444
intro 4445
mp 978 4442 4446
intro 4447
mp 981 4440 4448
intro 4449
mp 4439 1222 4450
intro 4451
gen 4452
mp 208 4218 4453
intro 4454
dne 4455
mp 984 1222 4456
intro 4457
= 2362 5
imp 209 4459
= 0 0
imp 113 4461
imp 4462 89
imp 4460 4463
imp 4464 89
spec 982 0 1222
= 2364 1
spec 218 5 4317
mp 209 4468 1222
mp 113 4469 1222
subst 4467 1 5 4470 2368
intro 4471
mp 4460 1222 4472
intro 4366
mp 4462 4473 4474
intro 4475
mp 4465 4466 4476
intro 4477
mp 984 1222 4478
intro 4479
mp 205 4458 4480
intro 4481
dne 4482
gen 4483
gen 4484
mp 986 4427 4485
intro 4486
all 1981
all 1988
all 4489
spec 854 117 1222
spec 4490 17 4491
spec 4488 5 4492
spec 1975 1 4493
intro 4494
intro 4495
gen 4496
gen 4497
gen 4498
gen 4499
mp 976 4487 4500
intro 4501
imp 368 273
imp 234 4503
all 4504
= 3191 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4505 4510
imp 4511 89
imp 4512 89
imp 234 4513
imp 4514 89
imp 4515 89
all 4516
+ 517 117
+ 4518 1
= 4519 5
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 276 4524
imp 4525 89
imp 4526 89
imp 234 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
spec 286 118 1222
spec 4532 5 4533
* 173 695
s 4535
= 7 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 5
= 915 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 330
imp 1241 4550
all 4551
all 4552
imp 4553 89
imp 2230 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 704 655
imp 688 4563
all 4564
all 4565
imp 4566 89
all 4567
= 8 369
imp 4569 89
all 4570
imp 4571 89
imp 4572 273
imp 234 4573
all 4574
= 1551 5
imp 4576 89
all 4577
imp 4578 89
imp 4549 655
imp 1241 4580
all 4581
all 4582
imp 4583 89
all 4584
imp 4585 89
imp 4579 4586
imp 4575 4587
imp 234 4588
= 1632 5
imp 4590 89
all 4591
imp 4592 89
* 173 915
s 4594
= 7 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 5
= 1319 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
imp 4608 655
imp 516 4609
all 4610
all 4611
imp 4612 89
all 4613
imp 4614 89
imp 4593 4615
imp 276 4616
imp 234 4617
all 4618
= 2840 5
imp 4620 89
all 4621
imp 4622 89
= 1394 526
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 523 4628
imp 4629 89
imp 4630 655
imp 516 4631
all 4632
all 4633
imp 4634 89
all 4635
imp 4636 89
imp 4623 4637
imp 276 4638
imp 234 4639
all 4640
all 4641
spec 668 132 1222
spec 4642 117 4643
spec 4619 17 4644
spec 4589 1 4645
mp 234 4646 1222
mp 4505 4647 1222
= 1467 3190
imp 4649 89
all 4650
imp 4651 89
= 1551 4518
imp 4653 89
all 4654
imp 4655 89
imp 4523 4579
imp 4656 4657
= 1632 17
imp 4659 89
all 4660
imp 4661 89
imp 113 4593
imp 4662 4663
all 4664
spec 130 132 1222
spec 4665 3179 4666
spec 4658 1 4667
= 3179 3179
spec 4650 5 1222
refl 3179
law 4671
mp 4669 4670 4672
intro 4673
mp 4652 4668 4674
mp 4509 4675 1222
mp 3178 4648 4676
+ 568 1
= 4678 2273
imp 4679 89
all 4680
imp 4681 89
+ 2278 369
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4608 330
imp 2267 4691
all 4692
all 4693
imp 4694 89
imp 4690 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
* 568 117
s 4704
= 567 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 132
= 5 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
= 7 386
imp 4719 89
all 4720
imp 4721 89
* 1 386
+ 4723 5
= 132 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
= 117 4724
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4722 4736
imp 4737 89
imp 4731 4738
imp 1241 4739
all 4740
all 4741
imp 4742 89
imp 4718 4743
imp 4744 89
imp 4745 89
all 4746
imp 4572 421
imp 234 4748
all 4749
= 8 517
imp 4751 89
all 4752
imp 4753 89
imp 4754 502
imp 234 4755
all 4756
* 2271 132
s 4758
= 174 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 17
= 5 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
= 369 526
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 523 4777
imp 4778 89
imp 4779 540
imp 2267 4780
all 4781
all 4782
imp 4783 89
imp 4772 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 269 4789
imp 4757 4790
imp 498 4791
imp 269 373
imp 234 4793
all 4794
= 174 389
imp 4796 89
all 4797
imp 4798 89
* 1 389
+ 4800 17
= 5 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
= 517 697
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 694 4813
imp 4814 89
= 117 697
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 694 4820
imp 4821 89
imp 4815 4822
imp 516 4823
all 4824
all 4825
imp 4826 89
imp 4808 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 368 4832
imp 4795 4833
imp 364 4834
all 4835
spec 556 1 1222
spec 555 5 4837
spec 4836 117 4838
spec 4792 17 4839
mp 230 4840 1222
mp 4750 4841 1222
= 4519 17
imp 4843 89
all 4844
imp 4845 89
= 118 4518
imp 4847 89
all 4848
imp 4849 89
+ 524 132
= 133 4851
imp 4852 89
all 4853
imp 4854 89
+ 4851 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
imp 4860 640
imp 4855 4861
spec 4347 3190 4348
spec 4862 5 4863
= 3069 3190
spec 4848 369 1222
spec 2584 369 2585
mp 4865 4866 4867
intro 4868
mp 4850 4864 4869
mp 4846 4870 1222
mp 122 4842 4871
+ 2271 1
s 524
* 4874 5
s 4875
= 4873 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 517
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
= 174 915
imp 4890 89
all 4891
imp 4892 89
* 173 1319
s 4894
= 7 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 5
= 1394 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
imp 4908 330
imp 4893 4909
all 4910
all 4911
imp 4912 89
imp 4889 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
spec 4919 1 1222
imp 4549 4738
imp 1241 4923
all 4924
all 4925
imp 4926 89
imp 4718 4927
imp 4928 89
spec 4698 17 1222
mp 4718 1222 1222
= 670 695
imp 4932 89
all 4933
imp 4934 89
* 288 517
s 4936
= 7 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 5
= 369 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
= 132 4943
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4941 4955
imp 4956 89
imp 4950 4957
imp 4935 4958
= 369 697
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 694 4964
imp 4965 89
imp 4815 4966
imp 4893 4967
all 4968
spec 4969 5 1222
spec 4959 1 4970
mp 1241 4971 1222
* 288 915
s 4973
= 7 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 5
= 1319 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4987 4950
imp 4935 4988
imp 4908 4815
imp 4893 4990
all 4991
spec 4992 5 1222
spec 4989 1 4993
mp 1241 4994 1222
mp 4549 4995 1222
mp 4731 4972 4996
intro 4997
intro 4998
gen 4999
gen 5000
mp 4926 4931 5001
intro 5002
mp 4929 4930 5003
intro 5004
mp 4700 4922 5005
intro 5006
intro 5007
mp 4742 1222 1222
intro 5009
intro 5010
mp 4744 1222 5011
intro 5012
dne 5013
mp 4742 5008 5014
intro 5015
intro 4931
intro 5017
mp 4744 1222 5018
intro 5019
dne 5020
mp 4718 5016 5021
intro 5022
mp 4745 5023 1222
mp 4921 1222 5024
intro 5025
gen 5026
mp 4747 4872 5027
intro 5028
dne 5029
mp 4703 1222 5030
intro 5031
gen 5032
mp 4568 4677 5033
intro 5034
dne 5035
intro 5036
mp 4509 1222 1222
intro 5038
intro 5039
mp 4511 1222 5040
intro 5041
dne 5042
mp 4509 5037 5043
intro 5044
mp 4505 1222 1222
intro 5046
intro 5047
mp 4511 1222 5048
intro 5049
dne 5050
mp 4505 5045 5051
intro 5052
mp 4512 1222 1222
intro 5054
intro 5055
mp 4514 1222 5056
intro 5057
dne 5058
mp 4512 5053 5059
intro 5060
mp 234 1222 1222
intro 5062
intro 5063
mp 4514 1222 5064
intro 5065
dne 5066
mp 234 5061 5067
intro 5068
mp 4515 5069 1222
mp 4562 1222 5070
intro 5071
gen 5072
mp 4517 4534 5073
intro 5074
dne 5075
gen 5076
gen 5077
gen 5078
gen 5079
mp 721 4502 5080
intro 5081
imp 704 4738
imp 3012 5083
all 5084
all 5085
imp 5086 89
all 5087
imp 5088 89
imp 269 5089
all 5090
= 25 17
imp 5092 89
all 5093
imp 5094 89
spec 5090 5 1222
spec 97 5 1222
mp 5095 5096 5097
intro 5098
= 174 566
imp 5100 89
all 5101
imp 5102 89
imp 5103 5083
all 5104
all 5105
imp 5106 89
all 5107
imp 5108 89
imp 428 5109
imp 5090 5110
all 5111
= 2 17
imp 5113 89
all 5114
imp 5115 89
= 174 0
imp 5117 89
all 5118
imp 5119 89
imp 5120 656
all 5121
all 5122
imp 5123 89
all 5124
imp 5125 89
imp 5116 5126
ind 5090
= 517 4724
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 4722 5133
imp 5134 89
= 0 323
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 312 5140
imp 5141 89
imp 5135 5142
imp 5120 5143
all 5144
all 5145
spec 5124 0 1222
= 670 0
imp 5148 89
all 5149
imp 5150 89
imp 102 2960
imp 5151 5152
spec 2973 0 2974
spec 5153 5 5154
mp 5120 5155 1222
spec 102 5 1222
mp 5116 5156 5157
mp 3046 3047 5158
intro 5159
dne 5160
intro 5161
intro 5162
gen 5163
gen 5164
mp 5146 5147 5165
intro 5166
intro 5167
mp 5127 5128 5168
mp 269 1222 1222
= 174 568
imp 5171 89
all 5172
imp 5173 89
imp 4549 540
imp 5174 5175
all 5176
all 5177
imp 5178 89
all 5179
imp 5180 89
= 524 4943
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 4941 5186
imp 5187 89
imp 5188 89
all 5189
imp 704 89
all 5191
imp 5192 89
= 915 323
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 312 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
all 5203
spec 340 369 1222
spec 5204 132 5205
spec 5193 5 5206
= 174 2271
imp 5208 89
all 5209
imp 5210 89
imp 4608 4822
imp 5211 5212
all 5213
all 5214
imp 5215 89
all 5216
imp 5217 89
* 566 369
s 5219
= 174 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 17
= 5 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
imp 4966 4822
imp 688 5234
all 5235
all 5236
imp 5237 89
imp 5233 5238
imp 5239 89
imp 5240 89
all 5241
imp 4572 1290
imp 234 5243
all 5244
* 568 517
s 5246
= 174 5247
imp 5248 89
all 5249
imp 5250 89
* 1 5247
+ 5252 17
= 5 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5251 5258
imp 5259 89
= 517 4542
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 4540 5265
imp 5266 89
= 117 4542
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 4540 5272
imp 5273 89
imp 5267 5274
imp 1241 5275
all 5276
all 5277
imp 5278 89
imp 5260 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 4572 5284
imp 5245 5285
imp 1463 5286
imp 269 1526
imp 234 5288
all 5289
* 288 524
s 5291
= 174 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 17
= 5 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
= 524 4601
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 4599 5310
imp 5311 89
= 117 4601
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 4599 5317
imp 5318 89
imp 5312 5319
imp 516 5320
all 5321
all 5322
imp 5323 89
imp 5305 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 4754 5329
imp 5290 5330
imp 1547 5331
all 5332
= 695 526
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 523 5338
imp 5339 89
imp 5340 540
imp 516 5341
all 5342
all 5343
imp 5344 89
imp 512 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 269 5350
imp 505 5351
imp 498 5352
all 5353
all 5354
spec 556 5 1222
spec 5355 117 5356
spec 5333 17 5357
spec 5287 1 5358
mp 364 5359 1222
= 8 524
imp 5361 89
all 5362
imp 5363 89
imp 5364 1290
imp 234 5365
spec 5366 1 1222
mp 234 5367 1222
= 133 517
imp 5369 89
all 5370
imp 5371 89
imp 3178 113
imp 2016 5373
spec 130 1 1222
spec 129 117 5375
spec 5374 369 5376
mp 368 5377 1222
mp 5372 5378 1222
mp 4754 5368 5379
intro 5380
intro 5381
gen 5382
mp 376 5360 5383
= 1632 132
imp 5385 89
all 5386
imp 5387 89
= 25 695
imp 5389 89
all 5390
imp 5391 89
imp 4623 113
imp 5392 5393
spec 129 517 5375
spec 5394 117 5395
* 566 524
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 695 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
= 8 695
imp 5412 89
all 5413
imp 5414 89
imp 5411 5415
= 8 915
imp 5417 89
all 5418
imp 5419 89
imp 4549 5420
all 5421
= 1319 323
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 312 5427
imp 5428 89
= 8 1319
imp 5430 89
all 5431
imp 5432 89
imp 5429 5433
all 5434
all 5435
spec 561 517 1222
spec 5436 369 5437
spec 5422 17 5438
spec 5416 1 5439
mp 5188 5440 1222
mp 5364 5396 5441
mp 5388 5442 1222
mp 368 5384 5443
= 174 4874
imp 5445 89
all 5446
imp 5447 89
imp 4908 5274
imp 5448 5449
all 5450
all 5451
imp 5452 89
all 5453
imp 5454 89
spec 5453 1 1222
= 5 369
imp 5457 89
= 670 524
imp 5459 89
all 5460
imp 5461 89
* 288 695
s 5463
= 7 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 5
= 517 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
= 132 5470
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5468 5482
imp 5483 89
imp 5477 5484
imp 5462 5485
= 369 4601
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 4599 5491
imp 5492 89
imp 5312 5493
imp 2267 5494
all 5495
spec 5496 5 1222
spec 5486 1 5497
mp 688 5498 1222
* 288 1319
s 5500
= 7 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 5
= 1394 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
imp 5514 5477
imp 5462 5515
* 173 1394
s 5517
= 7 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 5
= 1652 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
imp 5531 5312
imp 2267 5532
all 5533
spec 5534 5 1222
spec 5516 1 5535
mp 688 5536 1222
mp 4608 5537 1222
mp 4966 5499 5538
intro 5539
= 25 517
imp 5541 89
all 5542
imp 5543 89
imp 2925 89
imp 5545 2960
imp 126 5546
spec 215 5 1222
spec 5547 369 5548
= 670 6
imp 5550 89
all 5551
imp 5552 89
imp 5553 126
spec 257 5 1222
spec 5554 369 5555
mp 5211 5556 1222
mp 5544 5549 5557
mp 5458 5558 1222
mp 688 5540 5559
mp 4822 1222 5560
intro 5561
* 6 695
s 5563
= 174 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 17
= 132 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
= 1 17
refl 5
law 5579
subst 5578 5 369 1222 5580
* 2271 915
s 5582
= 7 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5
= 1319 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
* 4874 695
s 5597
= 7 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 5
= 132 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
= 567 5583
imp 5612 89
all 5613
imp 5614 89
+ 5588 132
= 1319 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
* 4874 1319
s 5624
= 4678 5625
imp 5626 89
all 5627
imp 5628 89
* 1 5625
+ 5630 369
= 1394 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5629 5636
imp 5637 89
= 7 5625
imp 5639 89
all 5640
imp 5641 89
+ 5630 5
= 1394 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5642 5648
imp 5649 89
imp 5650 2034
imp 5638 5651
s 695
* 5653 1394
s 5654
= 174 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 17
= 1652 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
= 7 5655
imp 5669 89
all 5670
imp 5671 89
+ 5660 5
= 1652 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 109
imp 5668 5681
all 5682
* 288 1652
s 5684
= 174 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 17
= 1720 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
= 7 5685
imp 5699 89
all 5700
imp 5701 89
+ 5690 5
= 1720 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5702 5708
imp 5709 89
imp 5710 109
imp 5698 5711
all 5712
all 5713
v n14
= 5715 467
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 465 5720
imp 5721 89
= 5715 622
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 621 5727
imp 5728 89
imp 5729 109
imp 5722 5730
all 5731
all 5732
all 5733
spec 635 915 1222
spec 5734 695 5735
spec 5714 369 5736
spec 5683 117 5737
spec 5652 1 5738
mp 5623 5739 1222
mp 5596 5740 1222
subst 5611 117 1 5741 1222
intro 5742
* 6 1319
s 5744
= 174 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 17
= 1394 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
refl 369
law 5759
subst 1527 369 5 5581 5760
subst 5758 5 369 5761 1222
mp 5596 5743 5762
subst 5577 369 5 5581 5763
mp 4822 1222 5764
intro 5765
mp 5458 5562 5766
intro 5767
dne 5768
intro 5769
intro 5770
gen 5771
gen 5772
mp 5215 5456 5773
intro 5774
intro 5775
mp 5237 1222 1222
intro 5777
intro 5778
mp 5239 1222 5779
intro 5780
dne 5781
mp 5237 5776 5782
intro 5783
mp 5233 1222 1222
intro 5785
intro 5786
mp 5239 1222 5787
intro 5788
dne 5789
mp 5233 5784 5790
intro 5791
mp 5240 5792 1222
mp 5455 1222 5793
intro 5794
gen 5795
mp 5242 5444 5796
intro 5797
dne 5798
mp 5218 1222 5799
intro 5800
gen 5801
mp 5190 5207 5802
intro 5803
dne 5804
mp 5181 1222 5805
intro 5806
gen 5807
mp 5088 5170 5808
intro 5809
dne 5810
intro 5811
imp 191 113
imp 3101 5813
spec 129 198 5375
spec 5814 17 5815
spec 107 1 1222
mp 107 5816 5817
mp 428 5818 1222
mp 269 5812 5819
intro 5820
intro 5821
gen 5822
mp 5112 5169 5823
mp 5091 5099 5824
intro 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 669 5082 5832
intro 5833
+ 475 5
= 5835 369
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 621 5840
imp 5841 89
+ 475 17
= 5843 369
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 465 5848
imp 5849 89
= 670 5220
imp 5851 89
all 5852
imp 5853 89
* 5220 1
+ 5855 117
= 5856 517
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
= 7 5220
imp 5864 89
all 5865
imp 5866 89
+ 5855 5
= 5868 517
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 2925
imp 5863 5876
* 5247 1
+ 5878 17
= 5879 524
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5251 5884
imp 5885 89
= 7 5247
imp 5887 89
all 5888
imp 5889 89
+ 5878 5
= 5891 524
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5890 5896
imp 5897 89
imp 5898 109
imp 5886 5899
all 5900
= 592 695
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 591 5906
imp 5907 89
= 294 695
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 292 5913
imp 5914 89
imp 5915 109
imp 5908 5916
all 5917
all 5918
spec 611 132 1222
spec 5919 307 5920
spec 5901 5 5921
spec 5877 1 5922
+ 5225 5
= 517 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5867 5929
imp 5930 89
imp 5931 5875
* 519 1
+ 5933 5
= 5934 524
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 523 5939
imp 5940 89
imp 533 5941
all 5942
= 695 323
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 312 5948
imp 5949 89
= 314 695
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 312 5955
imp 5956 89
imp 5950 5957
all 5958
all 5959
spec 616 132 1222
spec 5960 117 5961
spec 5943 17 5962
spec 5932 5 5963
mp 474 5964 1222
mp 5850 5923 5965
spec 5932 1 5963
mp 629 5967 1222
mp 5842 5966 5968
intro 5969
intro 5970
gen 5971
gen 5972
gen 5973
gen 5974
gen 5975
mp 636 5834 5976
intro 5977
mp 312 1222 1222
intro 5979
intro 5980
mp 329 1222 5981
intro 5982
dne 5983
mp 312 1222 5984
mp 327 1222 1222
intro 5986
intro 5987
mp 329 1222 5988
intro 5989
dne 5990
spec 5845 1 1222
* 433 5
+ 5993 17
= 5994 1
refl 132
law 5996
subst 1291 132 323 1222 5997
= 5994 42
= 475 466
spec 66 308 1222
spec 6000 1 6001
refl 314
law 6003
subst 5999 313 322 6002 6004
subst 5995 323 132 5998 6005
mp 315 5992 6006
intro 6007
mp 5847 1222 6008
intro 6009
gen 6010
mp 326 5991 6011
intro 6012
dne 6013
mp 318 5985 6014
intro 6015
intro 6016
gen 6017
gen 6018
gen 6019
gen 6020
mp 617 5978 6021
intro 6022
imp 578 89
all 6024
= 117 17
+ 573 17
= 574 6027
= 2875 2583
= 132 117
imp 6029 6030
= 2528 13
= 369 5
imp 6032 6033
all 6034
spec 46 117 1222
spec 6035 17 6036
spec 6031 573 6037
* 568 17
+ 6039 132
= 6040 1
= 517 1
* 568 1
+ 6043 117
+ 6039 117
= 6044 6045
= 670 568
imp 6047 89
all 6048
imp 6049 89
= 567 2271
imp 6051 89
all 6052
imp 6053 89
+ 1245 117
= 6055 517
+ 6043 132
= 6057 517
imp 6058 209
imp 6056 6059
imp 6054 6060
= 4678 4874
imp 6062 89
all 6063
imp 6064 89
+ 2272 132
= 6066 524
* 2271 1
+ 6068 369
= 6069 524
imp 6070 209
imp 6067 6071
imp 6065 6072
all 6073
= 4873 5653
imp 6075 89
all 6076
imp 6077 89
+ 4875 369
= 6079 695
* 4874 1
+ 6081 17
= 6082 695
imp 6083 209
imp 6080 6084
imp 6078 6085
all 6086
all 6087
s 915
= 567 6089
imp 6090 89
all 6091
imp 6092 89
* 5653 5
+ 6094 117
= 6095 915
* 5653 1
+ 6097 17
= 6098 915
imp 6099 209
imp 6096 6100
imp 6093 6101
all 6102
all 6103
all 6104
= 574 1319
= 577 1319
imp 6107 209
imp 6106 6108
imp 572 6109
all 6110
all 6111
all 6112
all 6113
spec 586 369 1222
spec 6114 132 6115
spec 6105 17 6116
spec 6088 117 6117
spec 6074 1 6118
spec 6061 5 6119
mp 6050 6120 1222
mp 578 6121 1222
mp 575 6122 1222
mp 113 2929 6123
= 4678 2271
imp 6125 89
all 6126
imp 6127 89
= 6040 517
= 6044 517
imp 6130 269
imp 6129 6131
imp 6128 6132
= 4873 4874
imp 6134 89
all 6135
imp 6136 89
+ 2272 369
= 6138 524
+ 6068 132
= 6140 524
imp 6141 209
imp 6139 6142
imp 6137 6143
all 6144
+ 4874 1
= 6146 5653
imp 6147 89
all 6148
imp 6149 89
+ 4875 517
= 6151 695
imp 6152 6084
imp 6150 6153
all 6154
all 6155
spec 6105 117 6116
spec 6156 17 6157
spec 6145 5 6158
spec 6133 1 6159
mp 572 6160 1222
mp 575 6161 1222
mp 578 6162 1222
mp 209 6124 6163
subst 5578 5 1 6164 5580
subst 991 1 5 6165 2191
refl 6027
law 6167
subst 6046 5 1 6166 6168
= 1 6055
refl 577
law 6171
subst 6170 577 369 1222 6172
subst 6042 577 6027 6169 6173
subst 6041 369 6027 6174 1222
mp 6028 6038 6175
mp 6026 1222 6176
intro 6177
gen 6178
mp 6025 1222 6179
intro 6180
dne 6181
mp 37 1222 6182
intro 6183
gen 6184
mp 595 1222 6185
intro 6186
dne 6187
intro 6188
mp 603 1222 1222
intro 6190
intro 6191
mp 605 1222 6192
intro 6193
dne 6194
mp 603 6189 6195
intro 6196
mp 292 1222 1222
intro 6198
intro 6199
mp 605 1222 6200
intro 6201
dne 6202
mp 292 6197 6203
intro 6204
mp 606 6205 1222
intro 6206
mp 596 1222 1222
intro 6208
intro 6209
mp 598 1222 6210
intro 6211
dne 6212
mp 596 6207 6213
intro 6214
mp 591 1222 1222
intro 6216
intro 6217
mp 598 1222 6218
intro 6219
dne 6220
mp 591 6215 6221
intro 6222
mp 599 6223 1222
intro 6224
intro 6225
gen 6226
gen 6227
gen 6228
gen 6229
mp 612 6023 6230
intro 6231
s 6040
+ 6233 1
= 6234 6040
imp 6235 89
all 6236
imp 6237 89
spec 186 574 1222
+ 6055 1
= 6240 6040
imp 6241 89
all 6242
imp 6243 89
= 6234 6055
imp 6245 89
all 6246
imp 6247 89
* 2271 117
+ 6249 369
s 6250
+ 6251 1
* 2271 17
+ 6253 132
= 6252 6254
imp 6255 89
all 6256
imp 6257 89
+ 6254 1
= 6259 5
imp 6260 89
all 6261
imp 6262 89
= 6252 5
imp 6264 89
all 6265
imp 6266 89
imp 6263 6267
imp 6258 6268
* 4874 132
+ 6270 517
s 6271
+ 6272 1
= 6273 17
imp 6274 89
all 6275
imp 6276 89
= 6273 5
imp 6278 89
all 6279
imp 6280 89
imp 113 6281
imp 6277 6282
all 6283
s 574
spec 130 6285 1222
spec 6284 577 6286
spec 6269 574 6287
+ 6039 568
+ 6289 1
= 6290 6055
imp 6291 89
all 6292
imp 6293 89
= 6234 6289
imp 6295 89
all 6296
imp 6297 89
+ 6249 2271
= 6252 6299
imp 6300 89
all 6301
imp 6302 89
+ 6299 1
= 6304 5
imp 6305 89
all 6306
imp 6307 89
imp 6308 6267
imp 6303 6309
+ 573 566
spec 6284 6311 6286
spec 6310 577 6312
+ 6039 566
+ 6314 1
= 6315 6289
imp 6316 89
all 6317
imp 6318 89
= 6234 6314
imp 6320 89
all 6321
imp 6322 89
+ 6249 568
= 6252 6324
imp 6325 89
all 6326
imp 6327 89
+ 6324 1
= 6329 5
imp 6330 89
all 6331
imp 6332 89
imp 6333 6267
imp 6328 6334
+ 573 288
spec 6284 6336 6286
spec 6335 6311 6337
= 6285 6336
= 6233 1
imp 6340 6267
spec 115 6285 1222
spec 6341 6336 6342
= 1 6314
addS 573 117
law 6345
refl 6336
law 6347
subst 6344 6336 6285 6346 6348
mp 6339 6343 6349
mp 6323 6338 6350
+ 6039 1
= 6352 6039
imp 6353 89
all 6354
imp 6355 89
+ 6249 1
= 6357 6249
imp 6358 89
all 6359
imp 6360 89
= 4678 5
imp 6362 89
all 6363
imp 6364 89
+ 6249 5
= 6329 6366
imp 6367 89
all 6368
imp 6369 89
imp 6365 6370
imp 6361 6371
+ 6270 1
= 6373 6270
imp 6374 89
all 6375
imp 6376 89
+ 6270 17
+ 6378 1
+ 6270 5
= 6379 6380
imp 6381 89
all 6382
imp 6383 89
imp 113 6384
imp 6377 6385
all 6386
* 5653 369
+ 6388 1
= 6389 117
imp 6390 89
all 6391
imp 6392 89
+ 6388 17
+ 6394 1
= 6395 140
imp 6396 89
all 6397
imp 6398 89
imp 113 6399
imp 6393 6400
all 6401
all 6402
spec 149 573 1222
spec 6403 573 6404
spec 6387 288 6405
spec 6372 566 6406
spec 97 573 1222
mp 6356 6407 6408
mp 572 6409 1222
mp 6319 6351 6410
mp 6298 6313 6411
+ 1245 1
= 6413 6055
imp 6414 89
all 6415
imp 6416 89
= 6290 1245
imp 6418 89
all 6419
imp 6420 89
= 6304 6253
imp 6422 89
all 6423
imp 6424 89
+ 6253 1
= 6426 5
imp 6427 89
all 6428
imp 6429 89
imp 6430 6308
imp 6425 6431
+ 6270 4874
+ 6433 1
= 6434 17
imp 6435 89
all 6436
imp 6437 89
= 6434 5
imp 6439 89
all 6440
imp 6441 89
imp 113 6442
imp 6438 6443
all 6444
spec 130 6311 1222
spec 6445 576 6446
spec 6432 577 6447
* 568 173
+ 6449 1
= 6450 1245
imp 6451 89
all 6452
imp 6453 89
= 6290 6449
imp 6455 89
all 6456
imp 6457 89
* 2271 288
= 6304 6459
imp 6460 89
all 6461
imp 6462 89
+ 6459 1
= 6464 5
imp 6465 89
all 6466
imp 6467 89
imp 6468 6308
imp 6463 6469
* 566 6
spec 6445 6471 6446
spec 6470 576 6472
= 6311 6471
= 6289 1
imp 6475 6308
spec 115 6311 1222
spec 6476 6471 6477
= 1 6449
mulS 566 5
law 6480
refl 6471
law 6482
subst 6479 6471 6311 6481 6483
mp 6474 6478 6484
mp 6458 6473 6485
= 4678 568
imp 6487 89
all 6488
imp 6489 89
= 4873 2271
imp 6491 89
all 6492
imp 6493 89
= 6464 2272
imp 6495 89
all 6496
imp 6497 89
imp 2960 6498
imp 6494 6499
= 6146 4874
imp 6501 89
all 6502
imp 6503 89
* 4874 17
+ 6505 1
= 6506 4875
imp 6507 89
all 6508
imp 6509 89
imp 113 6510
imp 6504 6511
all 6512
+ 5653 1
= 6514 117
imp 6515 89
all 6516
imp 6517 89
* 5653 17
+ 6519 1
= 6520 153
imp 6521 89
all 6522
imp 6523 89
imp 113 6524
imp 6518 6525
all 6526
all 6527
spec 162 566 1222
spec 6528 566 6529
spec 6513 6 6530
spec 6500 1 6531
spec 97 566 1222
mp 6490 6532 6533
mp 191 6534 1222
mp 6454 6486 6535
mp 6421 6448 6536
= 577 577
spec 6415 17 1222
mp 6538 6539 6172
intro 6540
mp 6417 6537 6541
mp 6294 6412 6542
mp 6248 6288 6543
= 577 574
= 6055 1
imp 6546 6263
spec 115 577 1222
spec 6547 574 6548
= 1 6040
refl 574
law 6551
subst 6550 574 369 1222 6552
subst 6546 369 574 6553 1222
mp 6545 6549 6554
mp 6244 6544 6555
mp 6238 6239 6556
intro 6557
imp 209 89
spec 564 1 1222
spec 563 5 6560
mp 6559 6561 1222
mp 191 6558 6562
intro 6563
dne 6564
intro 6565
intro 6566
intro 6567
gen 6568
gen 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 587 6232 6574
intro 6575
imp 991 89
spec 215 1 1222
spec 214 5 6578
mp 209 6579 4218
imp 2925 126
spec 115 5 1222
spec 6581 1 6582
subst 991 1 5 1222 2191
mp 109 6583 6584
mp 113 1222 6585
intro 6586
mp 6577 6580 6587
intro 6588
gen 6589
gen 6590
mp 565 6576 6591
intro 6592
+ 5 322
= 6594 132
spec 2014 322 1222
* 5 433
+ 17 6597
= 6598 1
spec 2978 322 3968
subst 6599 323 132 5998 6600
mp 6595 6596 6601
intro 6602
mp 2016 1222 6603
intro 6604
gen 6605
mp 326 5991 6606
intro 6607
dne 6608
intro 6609
gen 6610
gen 6611
gen 6612
gen 6613
mp 562 6593 6614
intro 6615
* 6 369
s 6617
* 6618 1
* 5220 17
s 6620
= 6619 6621
imp 6622 89
all 6623
imp 6624 89
imp 2039 6625
all 6626
imp 6627 89
all 6628
imp 209 373
imp 234 6630
all 6631
* 6 517
s 6633
* 6634 1
* 4937 17
s 6636
= 6635 6637
imp 6638 89
all 6639
imp 6640 89
imp 428 6641
all 6642
imp 6643 89
all 6644
imp 6645 89
imp 6632 6646
imp 364 6647
spec 447 17 1222
spec 6648 5 6649
mp 498 6650 1222
mp 505 6651 1222
+ 5225 117
= 5 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 5854 6658
imp 6659 89
imp 704 4822
imp 688 6661
all 6662
all 6663
imp 6664 89
imp 6660 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
s 5993
* 432 369
+ 6672 17
* 6671 6673
+ 369 6674
= 6675 467
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 465 6680
imp 6681 89
* 5247 117
s 6683
* 5246 524
+ 6685 132
* 6684 6686
+ 524 6687
= 6688 526
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 523 6693
imp 6694 89
imp 533 6695
imp 516 6696
all 6697
all 6698
imp 6699 89
imp 6682 6700
imp 6701 89
s 313
* 307 132
+ 6704 5
* 6703 6705
+ 132 6706
spec 6668 6707 1222
= 25 432
imp 6709 89
all 6710
imp 6711 89
imp 126 5553
spec 180 5 1222
spec 6713 307 6714
= 133 432
imp 6716 89
all 6717
imp 6718 89
= 25 132
imp 6720 89
all 6721
imp 6722 89
= 118 369
imp 6724 89
all 6725
imp 6726 89
imp 3178 126
imp 6727 6728
spec 3114 117 3115
spec 6729 307 6730
mp 6723 6731 1222
* 51 132
+ 6733 1
= 6734 432
imp 6735 89
all 6736
imp 6737 89
= 133 6733
imp 6739 89
all 6740
imp 6741 89
* 51 369
= 1467 6743
imp 6744 89
all 6745
imp 6746 89
+ 6743 1
= 6748 5
imp 6749 89
all 6750
imp 6751 89
imp 6752 3178
imp 6747 6753
= 1551 17
imp 6755 89
all 6756
imp 6757 89
imp 113 4579
imp 6758 6759
all 6760
* 51 117
spec 130 117 1222
spec 6761 6762 6763
spec 6754 307 6764
= 117 6762
spec 4090 6762 4091
= 1 6733
spec 56 117 1222
refl 6762
law 6770
subst 6768 6762 117 6769 6771
mp 6766 6767 6772
mp 6742 6765 6773
= 221 288
imp 6775 89
all 6776
imp 6777 89
= 221 566
imp 6779 89
all 6780
imp 6781 89
= 6748 573
imp 6783 89
all 6784
imp 6785 89
imp 3178 6786
imp 6782 6787
= 221 568
imp 6789 89
all 6790
imp 6791 89
* 51 17
+ 6793 1
= 6794 1245
imp 6795 89
all 6796
imp 6797 89
imp 113 6798
imp 6792 6799
all 6800
= 6794 153
imp 6802 89
all 6803
imp 6804 89
imp 113 6805
imp 498 6806
all 6807
all 6808
spec 162 51 1222
spec 6809 173 6810
spec 6801 117 6811
spec 6788 117 6812
spec 225 17 1222
mp 6778 6813 6814
spec 97 117 1222
mp 3174 6815 6816
mp 6738 6774 6817
mp 6719 6732 6818
mp 6712 6715 6819
mp 465 1222 6820
* 1 6705
+ 6822 132
* 6823 308
+ 6824 5
= 6707 6825
spec 6677 6823 1222
s 475
* 6828 6673
+ 369 6829
* 1 6673
+ 6831 369
* 6832 433
+ 6833 17
= 6830 6834
s 5855
* 5219 517
+ 6837 5
* 6836 6838
+ 517 6839
* 1 6838
+ 6841 517
* 6842 5220
+ 6843 5
= 6840 6844
all 6845
s 5878
* 5246 17
+ 6848 5
* 6847 6849
+ 17 6850
* 1 6849
+ 6852 17
* 6853 5247
+ 6854 5
= 6851 6855
all 6856
all 6857
spec 460 307 1222
spec 6858 132 6859
spec 6846 5 6860
spec 6835 1 6861
mp 6826 6827 6862
intro 6863
mp 6679 6821 6864
intro 6865
mp 6682 1222 6866
= 5933 6687
imp 6868 89
all 6869
imp 6870 89
= 695 5298
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 5296 6876
imp 6877 89
* 5292 1
= 6879 5
imp 6880 89
all 6881
imp 6882 89
+ 695 5
= 6884 5298
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 5296 6889
imp 6890 89
imp 6883 6891
imp 6878 6892
+ 6837 117
* 6621 6894
* 566 695
s 6896
= 174 6897
imp 6898 89
all 6899
imp 6900 89
* 1 6897
+ 6902 17
= 915 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6901 6908
imp 6909 89
* 6897 1
= 6911 5
imp 6912 89
all 6913
imp 6914 89
+ 915 5
= 6916 6903
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6901 6921
imp 6922 89
imp 6915 6923
imp 6910 6924
all 6925
= 174 4974
imp 6927 89
all 6928
imp 6929 89
+ 4979 17
= 1319 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
* 4974 1
= 6939 5
imp 6940 89
all 6941
imp 6942 89
+ 1319 5
= 6944 6931
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6930 6949
imp 6950 89
imp 6943 6951
imp 6938 6952
all 6953
all 6954
= 1394 467
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 465 6960
imp 6961 89
+ 1394 5
= 6963 467
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 465 6968
imp 6969 89
imp 479 6970
imp 6962 6971
all 6972
all 6973
all 6974
spec 493 517 1222
spec 6975 369 6976
spec 6955 5 6977
spec 6926 1 6978
spec 6893 6895 6979
mp 533 6980 1222
= 5933 6684
imp 6982 89
all 6983
imp 6984 89
* 2271 524
s 6986
* 6987 132
s 6988
= 6879 6989
imp 6990 89
all 6991
imp 6992 89
* 6989 5
= 6879 6994
imp 6995 89
all 6996
imp 6997 89
imp 6993 6998
= 6911 17
imp 7000 89
all 7001
imp 7002 89
= 6911 69
imp 7004 89
all 7005
imp 7006 89
imp 7003 7007
all 7008
spec 254 6618 1222
spec 7009 6621 7010
spec 6999 6894 7011
* 6 524
s 7013
* 7014 1
= 7015 6989
imp 7016 89
all 7017
imp 7018 89
imp 2068 7019
spec 7020 5 1222
mp 516 7021 1222
mp 6985 7012 7022
mp 6871 6981 7023
intro 7024
intro 7025
gen 7026
gen 7027
mp 6699 6867 7028
intro 7029
mp 6702 6708 7030
intro 7031
mp 6670 1222 7032
intro 7033
gen 7034
mp 6629 6652 7035
intro 7036
dne 7037
intro 7038
intro 7039
intro 7040
gen 7041
gen 7042
gen 7043
gen 7044
mp 557 6616 7045
intro 7046
mp 465 1222 1222
intro 7048
intro 7049
mp 473 1222 7050
intro 7051
dne 7052
mp 465 1222 7053
mp 471 1222 1222
intro 7055
intro 7056
mp 473 1222 7057
intro 7058
dne 7059
= 3203 6653
imp 7061 89
all 7062
imp 7063 89
= 5855 17
imp 7065 89
all 7066
+ 524 117
+ 5252 132
= 7068 7069
imp 7070 89
all 7071
imp 7072 89
* 8 5220
+ 7074 117
= 3203 7075
spec 7071 8 1222
* 18 5247
+ 7078 132
= 2583 7079
* 5 5220
+ 7081 117
refl 517
law 7083
subst 1607 517 7082 1222 7084
* 17 5247
+ 7086 132
+ 7087 1
= 7088 7079
* 5247 5
= 1 7090
refl 5855
law 7092
subst 7091 5855 17 1222 7093
subst 730 17 5855 7094 3992
+ 7087 7090
= 7096 1
* 132 369
* 1 7098
* 5 7098
+ 3668 117
+ 7100 7101
+ 5 7102
+ 3600 7103
+ 7099 7104
+ 1 7105
= 1 7079
= 7079 1
+ 7100 3668
+ 5 7109
+ 3600 7110
+ 7099 7111
+ 1 7112
+ 7113 117
* 369 517
* 5 7115
* 17 7115
+ 7117 3673
+ 17 7118
+ 3606 7119
+ 7116 7120
+ 5 7121
+ 7122 132
= 7123 1
+ 7112 117
+ 1 7125
+ 7121 132
+ 5 7127
= 7128 8
= 7127 1
+ 7111 117
+ 7099 7131
+ 7120 132
+ 7116 7133
+ 7116 1
= 7134 7135
= 7133 1
+ 7110 117
+ 3600 7138
+ 7119 132
+ 3606 7140
= 7141 3611
= 7140 1
+ 7109 117
+ 5 7144
+ 7118 132
+ 17 7146
= 7147 25
+ 7118 1
+ 7117 3674
= 7149 7150
* 517 524
* 117 7152
+ 7153 5
+ 7154 1
+ 7153 8
= 7155 7156
all 7157
spec 23 7100 1222
spec 7158 3668 7159
spec 7151 117 7160
refl 7145
law 7162
subst 7148 7144 7102 7161 7163
+ 7119 1
+ 17 7149
= 7165 7166
+ 117 8
= 164 7168
all 7169
spec 23 5 1222
spec 7170 7109 7171
spec 7167 117 7172
subst 7143 7145 7103 7164 7173
refl 7139
law 7175
subst 7142 7138 7103 7174 7176
+ 7120 1
+ 3606 7165
= 7178 7179
+ 2509 5
+ 7181 1
+ 2509 8
= 7182 7183
all 7184
spec 23 3600 1222
spec 7185 7110 7186
spec 7180 117 7187
subst 7137 7139 7104 7177 7188
refl 7132
law 7190
subst 7136 7131 7104 7189 7191
+ 7121 1
+ 7116 7178
= 7193 7194
* 17 7152
+ 7196 5
+ 7197 1
+ 7196 8
= 7198 7199
all 7200
spec 23 7099 1222
spec 7201 7111 7202
spec 7195 117 7203
subst 7130 7132 7105 7192 7204
refl 7126
law 7206
subst 7129 7125 7105 7205 7207
+ 7122 1
+ 5 7193
= 7209 7210
spec 23 1 1222
spec 22 7112 7212
spec 7211 117 7213
subst 7124 7126 7106 7208 7214
= 7079 2875
= 7078 1
+ 7098 369
+ 51 7218
* 13 7219
+ 7115 517
+ 51 7221
* 3015 7222
= 7223 1
+ 7099 3600
+ 1 7225
+ 7226 7110
+ 7116 3606
+ 5 7228
+ 7229 7119
= 7230 1
+ 7225 7110
+ 1 7232
+ 7228 7119
+ 5 7234
= 7235 8
+ 7228 1
+ 7116 3611
= 7237 7238
spec 7201 3600 7202
spec 7239 7110 7240
refl 7233
law 7242
subst 7236 7232 7112 7241 7243
+ 7229 1
+ 5 7237
= 7245 7246
spec 22 7225 7212
spec 7247 7110 7248
subst 7231 7233 7113 7244 7249
* 1 7219
* 5 7219
+ 7251 7252
* 5 7222
* 17 7222
+ 7254 7255
= 7256 1
+ 7226 7252
+ 7229 7255
= 7259 7245
= 7255 1
* 5 51
* 5 7218
+ 7262 7263
* 17 51
* 17 7221
+ 7265 7266
= 7267 1
+ 5 7263
+ 17 7266
= 7270 25
+ 7115 1
* 17 7272
+ 7117 70
= 7273 7274
* 117 8
+ 153 243
= 7276 7277
all 7278
spec 74 5 1222
spec 7279 7098 7280
spec 7275 369 7281
refl 7269
law 7283
subst 7271 7263 7109 7282 7284
+ 1 7266
= 7267 7286
spec 53 5 1222
refl 7264
law 7289
subst 7287 7262 5 7288 7290
subst 7268 7269 7110 7285 7291
* 17 221
+ 7265 70
= 7293 7294
spec 7279 51 7280
spec 7295 7218 7296
subst 7261 7264 7110 7292 7297
refl 7258
law 7299
subst 7260 7252 7110 7298 7300
+ 1 7255
= 7256 7302
= 7254 1
* 1 7218
+ 52 7305
* 5 7221
+ 7262 7307
= 7308 1
+ 1 7305
+ 5 7307
= 7311 8
* 5 7272
+ 7116 59
= 7313 7314
spec 74 1 1222
spec 73 7098 7316
spec 7315 369 7317
refl 7310
law 7319
subst 7312 7305 7225 7318 7320
+ 1 7307
= 7308 7322
spec 53 1 1222
refl 7306
law 7325
subst 7323 52 1 7324 7326
subst 7309 7310 7226 7321 7327
* 5 221
+ 7262 59
= 7329 7330
spec 73 51 7316
spec 7331 7218 7332
subst 7304 7306 7226 7328 7333
refl 7253
law 7335
subst 7303 7251 7226 7334 7336
subst 7257 7258 7227 7301 7337
* 3015 1
+ 59 70
= 7339 7340
spec 80 1 1222
spec 79 5 7342
spec 7341 7219 7343
subst 7224 7253 7227 7338 7344
subst 7224 7227 7113 7250 7345
* 13 5220
* 3015 5247
= 7348 7339
= 5247 1
+ 7218 51
+ 7221 51
= 7352 1
+ 51 369
+ 7098 7354
+ 7115 221
+ 51 7272
= 7356 7357
+ 7152 8
+ 7152 1
+ 5 7360
= 7359 7361
all 7362
spec 34 7098 1222
spec 7363 51 7364
spec 7358 369 7365
+ 369 51
+ 7098 7367
+ 517 51
+ 7115 7369
= 7370 7272
spec 2656 51 2657
refl 7368
law 7373
subst 7371 7367 7354 7372 7374
+ 7221 1
+ 7115 1551
= 7376 7377
+ 7152 5
+ 7379 1
= 7380 7359
all 7381
spec 23 7098 1222
spec 7382 369 7383
spec 7378 51 7384
subst 7353 7368 7355 7375 7385
subst 7353 7355 7219 7366 7386
s 7218
= 1 7352
+ 7218 0
s 7390
+ 7221 0
s 7392
= 7393 198
add0 7218
law 7395
refl 7391
law 7397
subst 7394 7390 7218 7396 7398
addS 7218 0
law 7400
subst 7353 7391 7388 7399 7401
refl 7351
law 7403
subst 7389 7351 7388 7402 7404
= 5247 198
= 5246 1
* 1548 369
* 7354 517
= 7409 1
+ 369 7098
spec 2656 7098 2657
+ 6743 7098
* 51 517
+ 7414 7115
+ 1 7115
= 7415 7416
spec 56 369 1222
refl 7413
law 7419
subst 7417 6743 369 7418 7420
* 7354 1
+ 55 826
= 7422 7423
* 2243 1
+ 55 59
= 7425 7426
all 7427
spec 80 51 1222
spec 7428 132 7429
spec 7424 369 7430
subst 7410 7413 7411 7421 7431
subst 7410 7411 7218 7412 7432
= 5246 3642
= 568 1
+ 132 51
spec 2529 51 2530
= 1 7367
= 7367 1
s 3463
+ 369 0
s 7441
= 7442 198
add0 132
law 7444
refl 7440
law 7446
subst 7443 3463 132 7445 7447
addS 132 0
law 7449
subst 7439 7440 566 7448 7450
refl 7436
law 7452
subst 7438 7436 566 7451 7453
subst 7435 7436 1548 7437 7454
refl 5219
law 7456
subst 7434 566 1548 7455 7457
subst 7407 7408 7218 7433 7458
refl 5220
law 7460
subst 7406 5219 7218 7459 7461
subst 7350 7388 7351 7405 7462
subst 7350 7351 7219 7387 7463
refl 7347
law 7465
subst 7349 5220 7219 7464 7466
= 7078 5252
refl 7074
law 7469
subst 7468 8 13 3969 7470
subst 7217 7347 7220 7467 7471
subst 7217 7220 7113 7346 7472
refl 7075
law 7474
subst 7216 7074 7113 7473 7475
subst 7108 7114 7106 7215 7476
subst 7107 7075 7106 7477 7475
+ 7103 7226
+ 3673 132
+ 7117 7480
+ 17 7481
+ 7482 7229
= 7483 1
+ 3600 7102
+ 7099 7485
+ 1 7486
+ 5 7487
+ 3606 7481
+ 7116 7489
+ 5 7490
+ 17 7491
= 7492 1
+ 5 7486
+ 1 7494
+ 17 7490
+ 5 7496
= 7497 8
= 7496 1
+ 5 7485
+ 7099 7500
+ 17 7489
+ 7116 7502
= 7503 7135
+ 17 3611
+ 3606 25
= 7505 7506
+ 5 118
= 7168 7508
all 7509
spec 34 5 1222
spec 7510 3600 7511
spec 7507 7102 7512
refl 7501
law 7514
subst 7504 7500 7104 7513 7515
+ 17 7135
+ 7116 25
= 7517 7518
spec 7510 7099 7511
spec 7519 7485 7520
subst 7499 7501 7105 7516 7521
refl 7495
law 7523
subst 7498 7494 7105 7522 7524
spec 7510 1 7511
spec 32 7486 7526
subst 7493 7495 7106 7525 7527
+ 7102 7226
+ 5 7529
+ 7481 7229
+ 17 7531
= 7532 25
= 7531 1
+ 3600 7101
+ 7099 7535
+ 1 7536
+ 7100 7537
+ 3606 7480
+ 7116 7539
+ 5 7540
+ 7117 7541
= 7542 1
+ 7100 7536
+ 1 7544
+ 7117 7540
+ 5 7546
= 7547 8
= 7546 1
+ 7100 7535
+ 7099 7550
+ 7117 7539
+ 7116 7552
= 7553 7135
+ 7117 3611
+ 7117 1
+ 3606 7556
= 7555 7557
+ 7153 1
+ 5 7559
= 7156 7560
all 7561
spec 34 7100 1222
spec 7562 3600 7563
spec 7558 7101 7564
refl 7551
law 7566
subst 7554 7550 7485 7565 7567
+ 7117 7135
+ 7116 7556
= 7569 7570
spec 7562 7099 7563
spec 7571 7535 7572
subst 7549 7551 7486 7568 7573
refl 7545
law 7575
subst 7548 7544 7486 7574 7576
+ 7117 8
+ 5 7556
= 7578 7579
spec 7562 1 7563
spec 7580 7536 7581
subst 7543 7545 7487 7577 7582
+ 7101 7226
+ 7100 7584
+ 7480 7229
+ 7117 7586
= 7587 7556
= 7586 1
+ 7099 3609
+ 1 7590
+ 3668 7591
+ 3606 132
+ 7116 7593
+ 5 7594
+ 3673 7595
= 7596 1
+ 3668 7590
+ 1 7598
+ 3673 7594
+ 5 7600
= 7601 8
= 7600 1
+ 3668 3609
+ 7099 7604
+ 3673 7593
+ 7116 7606
= 7607 7135
+ 3673 3611
+ 3606 3674
= 7609 7610
+ 2757 8
+ 2757 1
+ 5 7613
= 7612 7614
all 7615
spec 34 3668 1222
spec 7616 3600 7617
spec 7611 117 7618
refl 7605
law 7620
subst 7608 7604 7535 7619 7621
+ 3673 7135
+ 7116 3674
= 7623 7624
spec 7616 7099 7617
spec 7625 3609 7626
subst 7603 7605 7536 7622 7627
refl 7599
law 7629
subst 7602 7598 7536 7628 7630
+ 3673 8
+ 5 3674
= 7632 7633
spec 7616 1 7617
spec 7634 7590 7635
subst 7597 7599 7537 7631 7636
+ 117 7226
+ 3668 7638
+ 132 7229
+ 3673 7640
= 7641 3674
= 7640 1
+ 117 7225
+ 1 7644
+ 132 7228
+ 5 7646
= 7647 8
= 7646 1
+ 7099 3622
+ 7116 3624
= 7651 7135
refl 7650
law 7653
subst 7652 3622 3609 3627 7654
+ 132 7135
+ 7116 133
= 7656 7657
+ 369 8
+ 5 1467
= 7659 7660
all 7661
spec 34 117 1222
spec 7662 7099 7663
spec 7658 3600 7664
subst 7649 7650 7590 7655 7665
refl 7645
law 7667
subst 7648 7644 7590 7666 7668
spec 7662 1 7663
spec 3617 7225 7670
subst 7643 7645 7591 7669 7671
refl 7639
law 7673
subst 7642 7638 7591 7672 7674
+ 7480 1
+ 3673 133
= 7676 7677
+ 2757 5
+ 7679 1
= 7680 7612
all 7681
spec 23 3668 1222
spec 7682 117 7683
spec 7678 7226 7684
subst 7589 7639 7592 7675 7685
subst 7589 7592 7537 7637 7686
refl 7585
law 7688
subst 7588 7584 7537 7687 7689
+ 7481 1
+ 7117 7676
= 7691 7692
spec 7158 7101 7159
spec 7693 7226 7694
subst 7534 7585 7538 7690 7695
subst 7534 7538 7487 7583 7696
refl 7530
law 7698
subst 7533 7529 7487 7697 7699
+ 7482 1
+ 17 7691
= 7701 7702
spec 7170 7102 7171
spec 7703 7226 7704
subst 7484 7530 7488 7700 7705
subst 7484 7488 7106 7528 7706
+ 7103 5855
+ 7482 7090
= 7709 7701
= 7090 1
* 7219 1
* 7222 5
= 7713 1
* 7218 1
+ 55 7715
* 7221 5
+ 773 7717
= 7718 1
+ 1 7715
+ 5 7717
= 7721 8
= 7717 1
* 7098 1
+ 7724 826
* 7115 5
+ 7726 867
= 7727 1
+ 7099 826
+ 7116 867
= 7730 7135
refl 7729
law 7732
subst 7731 826 3600 3645 7733
= 7727 4238
= 7726 1
* 132 3600
* 369 3606
= 7738 1
* 3908 369
* 3668 1
* 5 826
= 7741 7742
spec 86 1 1222
spec 85 132 7744
spec 7743 369 7745
* 739 369
* 824 517
= 7748 3642
= 826 3600
spec 66 132 1222
spec 7750 1 7751
refl 7747
law 7753
subst 7749 739 3908 7752 7754
= 1 7748
* 824 1
* 369 59
= 7757 7758
* 867 1
* 517 59
= 7760 7761
all 7762
spec 86 132 1222
spec 7763 1 7764
spec 7759 369 7765
subst 7756 7747 7737 7766 7754
subst 7739 7747 7740 7755 7767
subst 7739 7740 7099 7746 7768
* 132 826
* 369 867
= 7771 826
refl 7770
law 7773
subst 7772 826 3600 3645 7774
* 7115 1
* 369 869
= 7776 7777
spec 7763 369 7764
spec 7778 1 7779
subst 7736 7770 7737 7775 7780
subst 7736 7737 7099 7769 7781
refl 7725
law 7783
subst 7735 7724 7099 7782 7784
subst 7728 7729 7225 7734 7785
* 7221 1
+ 7776 869
= 7787 7788
* 7379 1
* 7152 1
+ 7791 59
= 7790 7792
all 7793
spec 80 7098 1222
spec 7794 369 7795
spec 7789 1 7796
subst 7723 7725 7225 7786 7797
refl 7720
law 7799
subst 7722 7715 7225 7798 7800
+ 1 7717
= 7718 7802
spec 56 1 1222
refl 7716
law 7805
subst 7803 55 1 7804 7806
subst 7719 7720 7226 7801 7807
* 7222 1
+ 55 7787
= 7809 7810
spec 7428 7218 7429
spec 7811 1 7812
subst 7714 7716 7226 7808 7813
= 7090 64
subst 7815 5220 7219 7464 7093
subst 7711 7712 7226 7814 7816
refl 7708
law 7818
subst 7710 5855 7226 7817 7819
+ 1 7090
= 7096 7821
= 7087 1
= 7087 2875
= 7086 1
= 7086 70
refl 7081
law 7827
subst 7826 5220 7219 7464 7828
subst 7825 7252 7110 7298 7829
refl 7082
law 7831
subst 7824 7081 7110 7830 7832
subst 7823 7138 7103 7174 7833
+ 7082 5855
refl 7835
law 7836
subst 7822 7082 7103 7834 7837
subst 7097 7708 7479 7820 7838
subst 7097 7479 7106 7707 7839
subst 7097 7106 7075 7478 7840
subst 7089 5855 17 7095 7841
subst 7080 7082 517 7085 7842
mp 7076 7077 7843
intro 7844
mp 7073 1222 7845
intro 7846
gen 7847
mp 7067 1222 7848
intro 7849
dne 7850
mp 7064 1222 7851
intro 7852
gen 7853
mp 470 7060 7854
intro 7855
dne 7856
mp 484 7054 7857
intro 7858
intro 7859
intro 7860
gen 7861
gen 7862
gen 7863
gen 7864
gen 7865
mp 494 7047 7866
intro 7867
* 132 117
+ 7869 17
* 671 7870
+ 117 7871
= 7872 1
* 5 117
* 1 7874
* 17 117
* 1 7876
* 117 117
* 17 7878
* 1 7879
+ 17 7876
+ 5 7881
+ 7880 7882
+ 7877 7883
+ 7875 7884
+ 64 7885
* 5 7870
+ 7887 117
* 7888 566
+ 7889 17
= 1 7890
= 7890 1
+ 7880 7881
+ 7877 7893
+ 7875 7894
+ 64 7895
+ 7896 5
* 5 17
* 17 132
* 5 7899
* 117 132
* 5 7901
* 132 132
* 117 7903
* 5 7904
+ 117 7901
+ 7905 7906
+ 7902 7907
+ 7900 7908
+ 7898 7909
+ 7910 17
= 7911 1
+ 7895 5
+ 64 7913
+ 7909 17
+ 7898 7915
+ 7898 1
= 7916 7917
= 7915 1
+ 7894 5
+ 7875 7920
+ 7908 17
+ 7900 7922
+ 7900 1
= 7923 7924
= 7922 1
+ 7893 5
+ 7877 7927
+ 7907 17
+ 7902 7929
+ 7902 1
= 7930 7931
= 7929 1
+ 7881 5
+ 7880 7934
+ 7906 17
+ 7905 7936
+ 7905 1
= 7937 7938
= 7936 1
+ 5 7876
+ 17 7941
+ 117 25
+ 17 118
= 7943 7944
spec 3618 5 3619
spec 7945 7876 7946
+ 7876 5
+ 17 7948
+ 7901 17
+ 117 7950
= 7951 118
+ 7901 1
+ 1 7901
= 7953 7954
spec 15 7876 1222
spec 7955 5 7956
refl 7949
law 7958
subst 7952 7948 7941 7957 7959
+ 7906 1
+ 117 7953
= 7961 7962
spec 3635 7876 3636
spec 7963 5 7964
subst 7940 7949 7942 7960 7965
subst 7940 7942 7882 7947 7966
refl 7935
law 7968
subst 7939 7934 7882 7967 7969
+ 7907 1
+ 7905 7961
= 7971 7972
* 369 369
* 132 7974
* 17 7975
+ 7976 5
+ 7977 1
+ 7976 8
= 7978 7979
all 7980
spec 23 7880 1222
spec 7981 7881 7982
spec 7973 5 7983
subst 7933 7935 7883 7970 7984
refl 7928
law 7986
subst 7932 7927 7883 7985 7987
+ 7908 1
+ 7902 7971
= 7989 7990
* 17 7098
+ 7992 5
+ 7993 1
+ 7992 8
= 7994 7995
all 7996
spec 23 7877 1222
spec 7997 7893 7998
spec 7991 5 7999
subst 7926 7928 7884 7988 8000
refl 7921
law 8002
subst 7925 7920 7884 8001 8003
+ 7909 1
+ 7900 7989
= 8005 8006
* 117 369
* 17 8008
+ 8009 5
+ 8010 1
+ 8009 8
= 8011 8012
all 8013
spec 23 7875 1222
spec 8014 7894 8015
spec 8007 5 8016
subst 7919 7921 7885 8004 8017
refl 7914
law 8019
subst 7918 7913 7885 8018 8020
+ 7910 1
+ 7898 8005
= 8022 8023
+ 7948 1
+ 7876 8
= 8025 8026
all 8027
spec 23 64 1222
spec 8028 7895 8029
spec 8024 5 8030
subst 7912 7914 7886 8021 8031
= 7890 42
= 7889 1
+ 7877 17
+ 64 8035
* 8036 1464
+ 7902 117
+ 7898 8038
* 8039 1548
= 8040 1
+ 64 7875
+ 8042 7894
+ 7898 7900
+ 8044 1
+ 7898 7924
= 8045 8046
spec 8028 7875 8029
spec 8047 7894 8048
* 64 1464
* 8035 1464
+ 8050 8051
* 7898 1548
* 8038 1548
+ 8053 8054
= 8055 1
+ 8042 8051
+ 8044 8054
= 8058 8045
= 8054 1
+ 7877 7880
+ 8061 7881
+ 7902 7905
+ 8063 1
+ 7902 7938
= 8064 8065
spec 7997 7880 7998
spec 8066 7881 8067
* 7877 1464
* 17 1464
+ 8069 8070
* 7902 1548
* 117 1548
+ 8072 8073
= 8074 1
+ 8061 8070
+ 8063 8073
= 8077 8064
= 8073 1
+ 7265 7876
* 117 51
+ 8081 7901
= 8082 7954
spec 53 17 1222
refl 8080
law 8085
subst 8083 7265 17 8084 8086
* 117 221
+ 8081 243
= 8088 8089
* 132 8
+ 737 739
= 8091 8092
all 8093
spec 74 17 1222
spec 8094 51 8095
spec 8090 117 8096
subst 8079 8080 7881 8087 8097
refl 8076
law 8099
subst 8078 8070 7881 8098 8100
+ 1 8073
= 8074 8102
= 8072 1
* 7877 51
* 7877 117
+ 8105 8106
* 7902 51
* 7902 132
+ 8108 8109
= 8110 1
+ 7877 8106
+ 7902 8109
= 8113 7931
= 8109 1
* 7876 117
* 1 8116
* 7901 132
* 5 8118
= 8119 59
* 7901 1
* 117 739
= 8121 8122
* 737 1
* 132 59
= 8124 8125
all 8126
spec 86 17 1222
spec 8127 117 8128
spec 8123 117 8129
refl 8117
law 8131
subst 8120 8116 7879 8130 8132
* 7902 1
* 5 8121
= 8134 8135
spec 85 7876 7744
spec 8136 117 8137
subst 8115 8117 7880 8133 8138
refl 8112
law 8140
subst 8114 8106 7880 8139 8141
+ 1 8109
= 8110 8143
spec 53 7877 1222
refl 8107
law 8146
subst 8144 8105 7877 8145 8147
subst 8111 8112 8061 8142 8148
* 7902 221
+ 8108 8134
= 8150 8151
* 7992 8
* 7992 5
* 7992 1
+ 8154 8155
= 8153 8156
all 8157
spec 74 7877 1222
spec 8158 51 8159
spec 8152 117 8160
subst 8104 8107 8061 8149 8161
refl 8071
law 8163
subst 8103 8069 8061 8162 8164
subst 8075 8076 8062 8101 8165
* 8038 1
+ 8134 243
= 8167 8168
* 7993 1
+ 8155 59
= 8170 8171
all 8172
spec 80 7877 1222
spec 8173 17 8174
spec 8169 1464 8175
subst 8060 8071 8062 8166 8176
subst 8060 8062 7894 8068 8177
refl 8057
law 8179
subst 8059 8051 7894 8178 8180
+ 1 8054
= 8055 8182
= 8053 1
* 64 51
* 64 117
+ 8185 8186
* 7898 51
* 7898 132
+ 8188 8189
= 8190 1
+ 64 8186
+ 7898 8189
= 8193 7917
* 7898 1
* 5 70
= 8195 8196
spec 85 5 7744
spec 8197 117 8198
refl 8192
law 8200
subst 8194 8186 7875 8199 8201
+ 1 8189
= 8190 8203
spec 53 64 1222
refl 8187
law 8206
subst 8204 8185 64 8205 8207
subst 8191 8192 8042 8202 8208
* 7898 221
+ 8188 8195
= 8210 8211
* 7876 8
* 7876 5
* 7876 1
+ 8214 8215
= 8213 8216
all 8217
spec 74 64 1222
spec 8218 51 8219
spec 8212 117 8220
subst 8184 8187 8042 8209 8221
refl 8052
law 8223
subst 8183 8050 8042 8222 8224
subst 8056 8057 8043 8181 8225
* 8039 1
+ 8195 8167
= 8227 8228
* 7948 1
+ 8215 59
= 8230 8231
all 8232
spec 80 64 1222
spec 8233 8035 8234
spec 8229 1464 8235
subst 8041 8052 8043 8226 8236
subst 8041 8043 7896 8049 8237
* 8036 288
* 8039 566
= 8240 8227
= 566 1
+ 117 51
spec 2876 51 2877
= 1 7436
= 7436 1
s 3314
= 7440 198
add0 117
law 8249
refl 8247
law 8251
subst 8248 3314 117 8250 8252
addS 117 0
law 8254
subst 8246 8247 288 8253 8255
refl 8243
law 8257
subst 8245 8243 288 8256 8258
subst 8242 8243 1464 8244 8259
refl 8239
law 8261
subst 8241 288 1464 8260 8262
* 1 566
= 7889 8264
= 7888 1
+ 64 7877
+ 8267 17
+ 7898 7902
+ 8269 1
+ 7898 7931
= 8270 8271
spec 8028 7877 8029
spec 8272 17 8273
= 7888 2583
= 7887 1
* 1 7941
* 5 25
+ 7898 59
= 8278 8279
spec 73 5 7316
spec 8280 7876 8281
= 7887 59
= 7870 1
= 7870 42
spec 3909 17 3910
refl 450
law 8287
subst 8285 353 7876 8286 8288
subst 8284 7948 7941 7957 8289
refl 453
law 8291
subst 8283 450 7941 8290 8292
subst 8276 8277 8267 8282 8293
refl 454
law 8295
subst 8275 453 8267 8294 8296
subst 8266 8268 8036 8274 8297
refl 455
law 8299
subst 8265 454 8036 8298 8300
subst 8034 8239 8037 8263 8301
subst 8034 8037 7896 8238 8302
refl 456
law 8304
subst 8033 455 7896 8303 8305
subst 7892 7897 7886 8032 8306
subst 7891 456 7886 8307 8305
+ 7880 7941
+ 7877 8309
+ 7875 8310
+ 64 8311
+ 17 8312
+ 17 7901
+ 7905 8314
+ 7902 8315
+ 7900 8316
+ 7898 8317
+ 117 8318
= 8319 1
+ 17 8311
+ 64 8321
+ 117 8317
+ 7898 8323
= 8324 7917
= 8323 1
+ 17 8310
+ 7875 8327
+ 117 8316
+ 7900 8329
= 8330 7924
= 8329 1
+ 17 8309
+ 7877 8333
+ 117 8315
+ 7902 8335
= 8336 7931
= 8335 1
+ 7880 7942
+ 117 8314
+ 7905 8340
= 8341 7938
refl 8339
law 8343
subst 8342 7942 7882 7947 8344
+ 117 7938
+ 7905 118
= 8346 8347
spec 3618 7880 3619
spec 8348 7941 8349
subst 8338 8339 7883 8345 8350
refl 8334
law 8352
subst 8337 8333 7883 8351 8353
+ 117 7931
+ 7902 118
= 8355 8356
spec 3618 7877 3619
spec 8357 8309 8358
subst 8332 8334 7884 8354 8359
refl 8328
law 8361
subst 8331 8327 7884 8360 8362
+ 117 7924
+ 7900 118
= 8364 8365
spec 3618 7875 3619
spec 8366 8310 8367
subst 8326 8328 7885 8363 8368
refl 8322
law 8370
subst 8325 8321 7885 8369 8371
+ 117 7917
+ 7898 118
= 8373 8374
spec 3618 64 3619
spec 8375 8311 8376
subst 8320 8322 7886 8372 8377
= 7872 118
= 7871 1
+ 1 3526
+ 51 8381
* 8382 7941
* 5 132
+ 5 8384
+ 51 8385
* 8386 8314
= 8387 1
+ 7875 8061
+ 64 8389
+ 7941 8390
+ 7900 8063
+ 7898 8392
+ 8314 8393
= 8394 1
+ 7880 7876
+ 7877 8396
+ 7875 8397
+ 64 8398
+ 5 8399
+ 7905 7901
+ 7902 8401
+ 7900 8402
+ 7898 8403
+ 17 8404
= 8405 1
+ 5 8398
+ 64 8407
+ 17 8403
+ 7898 8409
= 8410 7917
= 8409 1
+ 5 8397
+ 7875 8413
+ 17 8402
+ 7900 8415
= 8416 7924
= 8415 1
+ 5 8396
+ 7877 8419
+ 17 8401
+ 7902 8421
= 8422 7931
+ 17 7938
+ 7905 25
= 8424 8425
spec 7510 7880 7511
spec 8426 7876 8427
refl 8420
law 8429
subst 8423 8419 8309 8428 8430
+ 17 7931
+ 7902 25
= 8432 8433
spec 7510 7877 7511
spec 8434 8396 8435
subst 8418 8420 8310 8431 8436
refl 8414
law 8438
subst 8417 8413 8310 8437 8439
+ 17 7924
+ 7900 25
= 8441 8442
spec 7510 7875 7511
spec 8443 8397 8444
subst 8412 8414 8311 8440 8445
refl 8408
law 8447
subst 8411 8407 8311 8446 8448
+ 17 7917
+ 7898 25
= 8450 8451
spec 7510 64 7511
spec 8452 8398 8453
subst 8406 8408 8312 8449 8454
+ 7876 8390
+ 5 8456
+ 7901 8393
+ 17 8458
= 8459 25
= 8458 1
+ 7876 8389
+ 64 8462
+ 7901 8392
+ 7898 8464
= 8465 7917
= 8464 1
+ 7876 8061
+ 7875 8468
+ 7901 8063
+ 7900 8470
= 8471 7924
= 8470 1
+ 7876 7880
+ 7877 8474
+ 7901 7905
+ 7902 8476
= 8477 7931
spec 7955 7880 7956
refl 8475
law 8480
subst 8478 8474 8396 8479 8481
+ 7901 7931
+ 7902 7953
= 8483 8484
+ 7098 8
+ 7098 1
+ 5 8487
= 8486 8488
all 8489
spec 34 7876 1222
spec 8490 7877 8491
spec 8485 7880 8492
subst 8473 8475 8397 8482 8493
refl 8469
law 8495
subst 8472 8468 8397 8494 8496
+ 7901 7924
+ 7900 7953
= 8498 8499
spec 8490 7875 8491
spec 8500 8061 8501
subst 8467 8469 8398 8497 8502
refl 8463
law 8504
subst 8466 8462 8398 8503 8505
+ 7901 7917
+ 7898 7953
= 8507 8508
spec 8490 64 8491
spec 8509 8389 8510
subst 8461 8463 8399 8506 8511
refl 8457
law 8513
subst 8460 8456 8399 8512 8514
+ 8314 1
+ 17 7953
= 8516 8517
spec 7170 7876 7171
spec 8518 8390 8519
subst 8395 8457 8400 8515 8520
subst 8395 8400 8312 8455 8521
* 51 7941
* 8381 7941
+ 8523 8524
* 51 8314
* 8385 8314
+ 8526 8527
= 8528 1
+ 7941 8524
+ 8314 8527
= 8531 8516
= 8527 1
+ 7875 7880
+ 8267 8534
+ 7900 7905
+ 8269 8536
= 8537 1
+ 7877 8534
+ 64 8539
+ 7902 8536
+ 7898 8541
= 8542 7917
+ 7902 7924
+ 7900 7931
= 8544 8545
+ 7992 1
+ 5 8547
= 7995 8548
all 8549
spec 34 7877 1222
spec 8550 7875 8551
spec 8546 7880 8552
refl 8540
law 8554
subst 8543 8539 8389 8553 8555
spec 8272 8534 8273
subst 8538 8540 8390 8556 8557
* 3526 7941
+ 8277 8559
* 5 8314
* 8384 8314
+ 8561 8562
= 8563 1
+ 8267 8559
+ 8269 8562
= 8566 8270
= 8562 1
* 3526 5
* 3526 7876
+ 8569 8570
* 8384 17
* 8384 7901
+ 8572 8573
= 8574 1
+ 7875 8570
+ 7900 8573
= 8577 7924
= 8573 1
* 117 7876
* 1 8580
* 132 7901
* 5 8582
= 8583 59
= 8582 1
* 353 117
* 7869 132
= 8587 3908
refl 8586
law 8589
subst 8588 353 7876 8286 8590
= 1 8587
* 7869 1
* 132 243
= 8593 8594
all 7759
spec 86 117 1222
spec 8596 17 8597
spec 8595 117 8598
subst 8592 8586 8580 8599 8590
subst 8585 8586 8116 8591 8600
subst 8585 8116 7879 8130 8601
refl 8581
law 8603
subst 8584 8580 7879 8602 8604
* 8384 1
* 5 739
= 8606 8607
spec 85 117 7744
spec 8608 7876 8609
subst 8579 8581 7880 8605 8610
refl 8576
law 8612
subst 8578 8570 7880 8611 8613
+ 1 8573
= 8574 8615
= 8572 1
* 1 153
* 5 151
= 8619 59
spec 3909 5 3910
refl 8618
law 8622
subst 8620 153 7874 8621 8623
spec 8608 5 8609
subst 8617 8618 7875 8624 8625
refl 8571
law 8627
subst 8616 8569 7875 8626 8628
subst 8575 8576 8534 8614 8629
* 8384 25
+ 8572 8606
= 8631 8632
* 17 369
* 8634 8
* 8634 5
* 8634 1
+ 8636 8637
= 8635 8638
all 8639
spec 74 3526 1222
spec 8640 5 8641
spec 8633 7876 8642
subst 8568 8571 8534 8630 8643
refl 8565
law 8645
subst 8567 8559 8534 8644 8646
+ 1 8562
= 8563 8648
refl 8560
law 8650
subst 8649 8277 8267 8282 8651
subst 8564 8565 8535 8647 8652
* 8385 1
+ 59 8606
= 8654 8655
spec 79 3526 7342
spec 8656 7941 8657
subst 8533 8560 8535 8653 8658
subst 8533 8535 8390 8558 8659
refl 8530
law 8661
subst 8532 8524 8390 8660 8662
+ 1 8527
= 8528 8664
= 8526 1
* 51 7876
+ 773 8667
* 51 7901
+ 6793 8669
= 8670 1
+ 5 8667
+ 17 8669
= 8673 25
spec 56 7876 1222
refl 8672
law 8676
subst 8674 8667 7876 8675 8677
+ 1 8669
= 8670 8679
spec 56 5 1222
refl 8668
law 8682
subst 8680 773 5 8681 8683
subst 8671 8672 7941 8678 8684
* 51 25
+ 6793 55
= 8686 8687
* 51 8
+ 773 55
= 8689 8690
all 8691
spec 74 51 1222
spec 8692 5 8693
spec 8688 7876 8694
subst 8666 8668 7941 8685 8695
refl 8525
law 8697
subst 8665 8523 7941 8696 8698
subst 8529 8530 8391 8663 8699
* 8386 1
+ 55 8654
= 8701 8702
spec 7428 8381 7429
spec 8703 7941 8704
subst 8388 8525 8391 8700 8705
subst 8388 8391 8312 8522 8706
* 8382 450
* 8386 7870
= 8709 8701
refl 8708
law 8711
subst 8710 450 7941 8290 8712
* 1 7870
= 7871 8714
= 671 1
+ 8381 51
+ 8385 51
= 8718 1
+ 51 3526
+ 1 8720
+ 5 221
+ 51 8
= 8722 8723
spec 34 1 1222
spec 33 51 8725
spec 8724 3526 8726
+ 3526 51
+ 1 8728
+ 8384 51
+ 5 8730
= 8731 8
+ 8384 1
+ 1 8384
= 8733 8734
spec 15 3526 1222
spec 8735 51 8736
refl 8729
law 8738
subst 8732 8728 8720 8737 8739
+ 8385 1
+ 5 8733
= 8741 8742
spec 22 3526 7212
spec 8743 51 8744
subst 8719 8729 8721 8740 8745
subst 8719 8721 8382 8727 8746
s 8381
= 1 8718
+ 8381 0
s 8750
+ 8385 0
s 8752
= 8753 198
add0 8381
law 8755
refl 8751
law 8757
subst 8754 8750 8381 8756 8758
addS 8381 0
law 8760
subst 8719 8751 8748 8759 8761
refl 8717
law 8763
subst 8749 8717 8748 8762 8764
= 671 198
= 573 1
* 1464 1
* 1548 5
= 8769 1
+ 55 243
+ 773 737
= 8772 1
+ 1 243
+ 5 737
= 8775 8
refl 8774
law 8777
subst 8776 243 3526 3911 8778
+ 1 737
= 8772 8780
refl 8771
law 8782
subst 8781 55 1 7804 8783
subst 8773 8774 8381 8779 8784
* 1548 1
+ 55 739
= 8786 8787
spec 7428 117 7429
spec 8788 1 8789
subst 8770 8771 8381 8785 8790
= 573 64
refl 293
law 8793
subst 8792 288 1464 8260 8794
subst 8767 8768 8381 8791 8795
refl 449
law 8797
subst 8766 293 8381 8796 8798
subst 8716 8748 8717 8765 8799
subst 8716 8717 8382 8747 8800
refl 451
law 8802
subst 8715 449 8382 8801 8803
subst 8380 8708 8383 8713 8804
subst 8380 8383 8312 8707 8805
refl 452
law 8807
subst 8379 451 8312 8806 8808
subst 7873 8313 7886 8378 8809
subst 7873 7886 456 8308 8810
gen 8811
gen 8812
gen 8813
gen 8814
mp 461 7868 8815
intro 8816
imp 428 6625
all 8818
imp 8819 89
all 8820
imp 8821 89
imp 209 8822
all 8823
spec 8823 1 1222
spec 97 1 1222
mp 97 8825 8826
intro 8827
imp 292 6625
all 8829
imp 8830 89
all 8831
imp 8832 89
imp 384 8833
imp 8823 8834
all 8835
= 7 0
imp 8837 89
all 8838
imp 8839 89
imp 8840 439
all 8841
imp 8842 89
all 8843
imp 8844 89
imp 102 8845
ind 8823
* 6 117
s 8848
* 8849 1
* 308 0
s 8851
= 8850 8852
imp 8853 89
all 8854
imp 8855 89
imp 8840 8856
all 8857
spec 8843 0 1222
spec 186 1 1222
imp 102 191
imp 5120 8861
spec 3022 0 3023
spec 8862 1 8863
mp 8840 8864 1222
mp 102 8865 4320
mp 185 8860 8866
intro 8867
dne 8868
intro 8869
gen 8870
mp 8858 8859 8871
intro 8872
intro 8873
mp 8846 8847 8874
spec 5814 5 5815
mp 107 8876 5817
mp 384 8877 1222
mp 209 1222 8878
= 7 566
imp 8880 89
all 8881
imp 8882 89
* 5247 17
s 8884
= 6635 8885
imp 8886 89
all 8887
imp 8888 89
imp 8883 8889
all 8890
imp 8891 89
all 8892
imp 8893 89
* 389 5
= 8895 6836
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
* 519 5
= 8902 6847
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 2039 8909
imp 3174 8910
imp 5245 8911
imp 1463 8912
imp 4754 1526
imp 234 8914
all 8915
* 690 5
s 6879
= 8917 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 384 8925
imp 2016 8926
imp 8916 8927
imp 1547 8928
all 8929
imp 368 1606
imp 234 8931
all 8932
* 4536 5
* 5464 1
s 8935
= 8934 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 384 8943
imp 380 8944
imp 8933 8945
imp 1629 8946
all 8947
all 8948
spec 405 117 1222
spec 8949 17 8950
spec 8930 17 8951
spec 8913 5 8952
mp 364 8953 1222
mp 376 8954 1222
mp 3170 8955 3217
mp 1145 8956 1222
= 7 568
imp 8958 89
all 8959
imp 8960 89
* 6987 17
s 8962
= 7015 8963
imp 8964 89
all 8965
imp 8966 89
imp 8961 8967
all 8968
imp 8969 89
all 8970
imp 8971 89
= 7 2271
imp 8973 89
all 8974
imp 8975 89
* 5564 1
* 5598 17
s 8978
= 8977 8979
imp 8980 89
all 8981
imp 8982 89
imp 8976 8983
all 8984
imp 8985 89
all 8986
imp 8987 89
* 132 8963
+ 8989 17
* 6987 8990
s 8991
= 7015 8992
imp 8993 89
all 8994
imp 8995 89
imp 8961 8996
all 8997
* 17 6836
+ 8999 1
spec 8986 9000 1222
* 4536 1
= 9002 5
imp 9003 89
all 9004
imp 9005 89
s 7090
* 6684 9007
* 117 9007
+ 9009 5
* 5247 9010
s 9011
= 1 8992
* 6987 1
s 9014
* 132 9015
+ 9016 1
* 6987 9017
s 9018
* 6989 9015
= 9019 9020
* 5598 1
s 9022
* 5 9023
+ 9024 1
* 5598 9025
s 9026
* 5598 5
s 9028
* 9029 9023
= 9027 9030
all 9031
spec 416 5247 1222
spec 9032 117 9033
spec 9021 5 9034
refl 9012
law 9036
subst 9013 9012 9008 9035 9037
imp 860 89
* 6989 8963
= 7015 9040
imp 9041 89
all 9042
imp 9043 89
* 5598 369
s 9045
= 9002 9046
imp 9047 89
all 9048
imp 9049 89
* 9046 5
= 9002 9051
imp 9052 89
all 9053
imp 9054 89
imp 9050 9055
= 6939 17
imp 9057 89
all 9058
imp 9059 89
= 6939 69
imp 9061 89
all 9062
imp 9063 89
imp 9060 9064
all 9065
* 198 517
s 9067
spec 254 9068 1222
spec 9066 6684 9069
spec 9056 9007 9070
= 8977 9046
imp 9072 89
all 9073
imp 9074 89
imp 2068 9075
spec 9076 1 1222
spec 214 132 6578
spec 257 1 1222
spec 256 132 9079
mp 8961 9080 1222
mp 4572 9078 9081
mp 9039 9082 1222
mp 2052 9077 9083
mp 7019 9071 9084
mp 9044 1222 9085
intro 9086
* 5598 117
s 9088
* 9046 9089
= 8977 9090
imp 9091 89
all 9092
imp 9093 89
subst 991 1 132 1222 2191
* 2271 695
s 9096
* 9097 1
= 9098 5
imp 9099 89
all 9100
imp 9101 89
* 9007 6684
= 1 9040
* 6989 1
* 1 6989
= 9105 9106
spec 66 6684 1222
spec 9107 9007 9108
refl 9008
law 9110
subst 9104 9008 9103 9109 9111
* 568 524
s 9113
* 9114 1
= 9115 8963
imp 9116 89
all 9117
imp 9118 89
= 9098 9089
imp 9120 89
all 9121
imp 9122 89
* 9089 5
= 9098 9124
imp 9125 89
all 9126
imp 9127 89
imp 9123 9128
* 4874 915
s 9130
* 9131 1
= 9132 17
imp 9133 89
all 9134
imp 9135 89
= 9132 69
imp 9137 89
all 9138
imp 9139 89
imp 9136 9140
all 9141
* 566 517
s 9143
spec 254 9144 1222
spec 9142 9007 9145
spec 9129 6684 9146
* 9144 17
= 9148 9007
spec 9117 17 1222
mp 9149 9150 1222
intro 9151
mp 9119 9147 9152
subst 9102 9103 9008 9112 9153
subst 9094 132 1 9095 9154
mp 9044 1222 9155
intro 9156
mp 9039 9087 9157
intro 9158
dne 9159
subst 9006 9008 9012 9038 9160
intro 9161
gen 9162
mp 8998 9001 9163
intro 9164
mp 8988 1222 9165
intro 9166
gen 9167
mp 8898 1222 9168
intro 9169
dne 9170
mp 8972 1222 9171
intro 9172
gen 9173
mp 8901 8957 9174
intro 9175
dne 9176
mp 8894 1222 9177
intro 9178
gen 9179
mp 8821 8879 9180
intro 9181
dne 9182
intro 9183
intro 9184
gen 9185
mp 8836 8875 9186
mp 8824 8828 9187
intro 9188
intro 9189
gen 9190
gen 9191
mp 448 8817 9192
intro 9193
s 153
* 17 9195
+ 9196 5
* 117 9197
s 9198
= 9199 1
* 5 823
* 1 9201
+ 3519 7898
+ 9202 9203
+ 51 9204
s 353
* 9206 9195
= 1 9207
= 9207 1
+ 51 7898
+ 51 3519
* 9210 9211
+ 51 7876
+ 51 7874
* 9213 9214
= 9215 1
+ 9202 7898
+ 9211 9217
* 5 7879
+ 9219 7876
+ 9214 9220
= 9221 1
+ 3519 9217
+ 51 9223
+ 7874 9220
+ 51 9225
= 9226 221
+ 9219 1
+ 7874 9228
+ 7874 1
+ 9219 9230
= 9229 9231
+ 7899 8
+ 7899 1
+ 5 9234
= 9233 9235
all 9236
spec 34 3519 1222
spec 9237 9202 9238
spec 9232 7898 9239
refl 9224
law 9241
subst 9227 9223 9204 9240 9242
+ 9214 1
+ 51 9230
= 9244 9245
+ 2243 1
= 9247 8723
all 9248
spec 23 51 1222
spec 9249 3519 9250
spec 9246 9217 9251
subst 9222 9224 9205 9243 9252
* 51 9211
* 7898 9211
+ 9254 9255
* 51 9214
* 7876 9214
+ 9257 9258
= 9259 1
+ 9211 9255
+ 9214 9258
= 9262 9244
= 9258 1
+ 7898 9202
+ 7876 1
+ 1 7876
= 9266 9267
spec 15 7898 1222
spec 9268 9202 9269
* 7898 3519
+ 8188 9271
* 7876 51
* 7876 7874
+ 9273 9274
= 9275 1
+ 7898 9271
+ 7876 9274
= 9278 9266
= 9274 1
* 1 823
* 5 9281
* 5 7878
* 17 9283
= 9284 1
* 64 823
spec 8197 823 8198
* 59 823
* 69 7878
* 1 7878
= 9289 9290
= 70 3519
spec 66 5 1222
spec 9292 1 9293
refl 9288
law 9295
subst 9291 59 64 9294 9296
= 1 9289
* 153 1
* 117 59
= 9299 9300
all 9301
spec 86 5 1222
spec 9302 1 9303
spec 84 823 9304
subst 9298 9288 9282 9305 9296
subst 9285 9288 9286 9297 9306
subst 9285 9286 9202 9287 9307
* 17 3519
* 5 9309
* 117 7874
* 17 9311
= 9312 70
= 9311 1
* 3519 17
* 7874 1
* 5 243
= 9316 9317
spec 85 17 7744
spec 9318 17 9319
* 70 17
* 153 117
= 9322 3526
refl 9321
law 9324
subst 9323 70 3519 3529 9325
= 1 9322
spec 8127 1 8128
spec 9301 17 9328
subst 9327 9321 9309 9329 9325
subst 9314 9321 9315 9326 9330
subst 9314 9315 9281 9320 9331
refl 9310
law 9333
subst 9313 9309 9281 9332 9334
* 17 243
= 8215 9336
spec 9302 17 9303
spec 9337 3519 9338
subst 9280 9310 9282 9335 9339
subst 9280 9282 9202 9308 9340
refl 9277
law 9342
subst 9279 9271 9202 9341 9343
+ 1 9274
= 9275 9345
spec 53 7898 1222
refl 9272
law 9348
subst 9346 8188 7898 9347 9349
subst 9276 9277 9265 9344 9350
* 7876 221
+ 9273 8215
= 9352 9353
* 7901 8
* 7901 5
+ 9356 8121
= 9355 9357
all 9358
spec 74 7898 1222
spec 9359 51 9360
spec 9354 3519 9361
subst 9264 9272 9265 9351 9362
subst 9264 9265 9217 9270 9363
refl 9261
law 9365
subst 9263 9255 9217 9364 9366
+ 1 9258
= 9259 9368
= 9257 1
* 51 51
* 51 3519
+ 9371 9372
* 51 7874
+ 9371 9374
= 9375 1
+ 51 9372
+ 51 9374
= 9378 221
spec 56 3519 1222
refl 9377
law 9381
subst 9379 9372 3519 9380 9382
+ 1 9374
= 9375 9384
spec 56 51 1222
refl 9373
law 9387
subst 9385 9371 51 9386 9388
subst 9376 9377 9211 9383 9389
* 51 221
+ 9371 55
= 9391 9392
spec 8692 51 8693
spec 9393 3519 9394
subst 9370 9373 9211 9390 9395
refl 9256
law 9397
subst 9369 9254 9211 9396 9398
subst 9260 9261 9218 9367 9399
* 9213 1
+ 55 8215
= 9401 9402
spec 7428 7898 7429
spec 9403 9211 9404
subst 9216 9256 9218 9400 9405
subst 9216 9218 9205 9253 9406
* 9210 407
* 9213 9195
= 9409 9401
= 9195 1
+ 3519 51
+ 1 7874
= 9230 9413
spec 15 3519 1222
spec 9414 51 9415
s 3519
+ 7874 51
= 1 9418
= 9418 1
+ 3519 0
s 9421
+ 7874 0
s 9423
= 9424 198
add0 3519
law 9426
refl 9422
law 9428
subst 9425 9421 3519 9427 9429
addS 3519 0
law 9431
subst 9420 9422 9417 9430 9432
refl 9412
law 9434
subst 9419 9412 9417 9433 9435
= 9195 198
refl 407
law 9438
subst 9437 70 3519 3529 9439
subst 9411 9417 9412 9436 9440
subst 9411 9412 9211 9416 9441
refl 9408
law 9443
subst 9410 407 9211 9442 9444
* 1 9195
= 9207 9446
= 9206 1
+ 7898 51
spec 9268 51 9269
s 7898
+ 7876 51
= 1 9452
= 9452 1
+ 7898 0
s 9455
+ 7876 0
s 9457
= 9458 198
add0 7898
law 9460
refl 9456
law 9462
subst 9459 9455 7898 9461 9463
addS 7898 0
law 9465
subst 9454 9456 9451 9464 9466
refl 9449
law 9468
subst 9453 9449 9451 9467 9469
= 9206 198
spec 3527 5 3528
refl 412
law 9473
subst 9471 69 7898 9472 9474
subst 9448 9451 9449 9470 9475
subst 9448 9449 9210 9450 9476
refl 413
law 9478
subst 9447 412 9210 9477 9479
subst 9209 9408 9212 9445 9480
subst 9209 9212 9205 9407 9481
subst 9208 413 9205 9482 9479
+ 9204 51
+ 7874 7876
+ 9219 9485
+ 9486 51
= 9487 1
+ 51 9203
+ 9202 9489
+ 9219 221
+ 51 9228
= 9491 9492
* 17 7904
+ 9494 8
+ 9494 1
+ 5 9496
= 9495 9497
all 9498
spec 34 9202 1222
spec 9499 51 9500
spec 9493 9203 9501
+ 9203 51
+ 9202 9503
+ 9485 51
+ 9219 9505
= 9506 9228
= 9505 1
+ 3519 9210
+ 7874 221
= 9510 9245
spec 9237 51 9238
spec 9511 7898 9512
+ 3519 9449
+ 7874 9452
= 9515 9230
refl 9514
law 9517
subst 9516 9449 9210 9450 9518
+ 9485 1
+ 7874 9266
= 9520 9521
+ 7899 5
+ 9523 1
= 9524 9233
all 9525
spec 23 3519 1222
spec 9526 7898 9527
spec 9522 51 9528
subst 9508 9514 9509 9519 9529
subst 9508 9509 9489 9513 9530
refl 9504
law 9532
subst 9507 9503 9489 9531 9533
+ 9486 1
+ 9219 9520
= 9535 9536
+ 9494 5
+ 9538 1
= 9539 9495
all 9540
spec 23 9202 1222
spec 9541 9203 9542
spec 9537 51 9543
subst 9488 9504 9490 9534 9544
subst 9488 9490 9205 9502 9545
s 9204
= 1 9487
+ 9204 0
s 9549
+ 9486 0
s 9551
= 9552 198
add0 9204
law 9554
refl 9550
law 9556
subst 9553 9549 9204 9555 9557
addS 9204 0
law 9559
subst 9488 9550 9547 9558 9560
refl 9484
law 9562
subst 9548 9484 9547 9561 9563
= 9199 198
= 9198 1
* 1 7898
+ 9567 5
+ 1 9568
* 17 9569
* 5 7876
+ 9571 17
+ 5 9572
* 117 9573
= 9574 1
* 17 9568
+ 70 9576
* 117 9572
+ 153 9578
= 9579 1
+ 3519 9576
+ 7874 9578
= 9582 9230
= 9578 1
* 17 9567
+ 9585 69
* 117 9571
+ 9587 353
= 9588 1
+ 9202 69
+ 9219 353
= 9591 9228
refl 9590
law 9593
subst 9592 69 7898 9472 9594
+ 1 353
= 9588 9596
= 9587 1
* 17 7898
* 1 9599
* 5 8580
= 9601 59
= 8580 1
* 7898 17
spec 9337 17 9338
* 69 17
= 8586 3526
refl 9606
law 9608
subst 9607 69 7898 9472 9609
= 1 8586
* 353 1
* 117 70
= 9612 9613
spec 8127 5 8128
spec 9614 17 9615
subst 9611 9606 9599 9616 9609
subst 9603 9606 9604 9610 9617
subst 9603 9604 9201 9605 9618
refl 9600
law 9620
subst 9602 9599 9201 9619 9621
* 3519 7898
spec 9318 7898 9319
* 70 7898
* 153 7876
= 9626 7877
refl 9625
law 9628
subst 9627 70 3519 3529 9629
= 1 9626
spec 9301 7898 9328
subst 9631 9625 9585 9632 9629
subst 9598 9625 9623 9630 9633
subst 9598 9623 9600 9624 9634
subst 9598 9600 9202 9622 9635
refl 9586
law 9637
subst 9597 9585 9202 9636 9638
subst 9589 9590 9217 9595 9639
+ 9571 1
* 117 9641
+ 9587 243
= 9642 9643
spec 8094 9567 8095
spec 9644 5 9645
subst 9584 9586 9217 9640 9646
refl 9581
law 9648
subst 9583 9576 9217 9647 9649
+ 1 9578
= 9579 9651
refl 9577
law 9653
subst 9652 70 3519 3529 9654
subst 9580 9581 9223 9650 9655
spec 8094 1 8095
spec 7278 9568 9657
subst 9575 9577 9223 9656 9658
subst 9575 9223 9204 9240 9659
= 9198 243
= 9197 1
+ 9568 1
+ 9572 5
= 9664 1
+ 9567 13
+ 9571 8
+ 5 9641
= 9667 9668
* 17 7901
+ 9670 8
+ 9670 1
+ 5 9672
= 9671 9673
all 9674
spec 34 9567 1222
spec 9675 1 9676
spec 9669 5 9677
+ 9567 8
+ 9571 18
= 9680 9641
refl 9679
law 9682
subst 9681 8 13 3969 9683
+ 9572 1
+ 9571 25
= 9685 9686
+ 9670 5
+ 9688 1
= 9689 9671
all 9690
spec 23 9567 1222
spec 9691 5 9692
spec 9687 1 9693
subst 9665 9679 9666 9684 9694
subst 9665 9666 9569 9678 9695
= 9197 13
= 9196 1
* 5 9211
* 17 9214
= 9700 1
+ 5 9567
spec 2978 9567 3968
* 5 3519
+ 7262 9704
* 17 7874
+ 7265 9706
= 9707 1
+ 5 9704
+ 17 9706
= 9710 25
= 9706 1
* 64 17
spec 8197 17 8198
* 59 17
* 69 117
= 9716 3526
refl 9715
law 9718
subst 9717 59 64 9294 9719
= 1 9716
spec 84 17 9304
subst 9721 9715 9704 9722 9719
subst 9712 9715 9713 9720 9723
subst 9712 9713 9567 9714 9724
refl 9709
law 9726
subst 9711 9704 9567 9725 9727
+ 1 9706
= 9707 9729
refl 9705
law 9731
subst 9730 7262 5 7288 9732
subst 9708 9709 9702 9728 9733
spec 7295 3519 7296
subst 9701 9705 9702 9734 9735
subst 9701 9702 9568 9703 9736
= 9196 70
refl 408
law 9739
subst 9738 407 9211 9442 9740
subst 9698 9699 9568 9737 9741
refl 409
law 9743
subst 9697 408 9568 9742 9744
subst 9662 9663 9569 9696 9745
refl 410
law 9747
subst 9661 409 9569 9746 9748
subst 9566 9570 9204 9660 9749
refl 411
law 9751
subst 9565 410 9204 9750 9752
subst 9200 9547 9484 9564 9753
subst 9200 9484 9205 9546 9754
subst 9200 9205 413 9483 9755
gen 9756
gen 9757
gen 9758
mp 417 9194 9759
intro 9760
* 4937 5
* 9144 1
s 9763
= 9762 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
= 58 369
imp 9772 89
all 9773
spec 5244 198 1222
spec 225 1 1222
mp 225 9775 9776
spec 3014 117 3024
+ 198 5
= 9779 17
spec 426 5 1222
+ 6 17
= 9782 1
+ 51 13
+ 173 5
= 1 9785
= 9785 1
+ 892 5
= 9788 1
+ 51 18
= 9790 221
refl 8723
law 9792
subst 9791 8 13 3969 9793
+ 892 1
+ 51 25
= 9795 9796
spec 9249 5 9250
spec 9797 1 9798
subst 9789 8723 9784 9794 9799
= 9785 13
= 173 1
spec 2978 51 3968
+ 17 51
= 1 9804
= 9804 1
s 3313
= 9807 198
refl 2365
law 9809
subst 9808 2364 5 3431 9810
addS 5 0
law 9812
subst 9806 2365 6 9811 9813
refl 2359
law 9815
subst 9805 2359 6 9814 9816
subst 9802 2359 2243 9803 9817
refl 7
law 9819
subst 9801 6 2243 9818 9820
subst 9787 9247 9784 9800 9821
subst 9786 7 9784 9822 9820
+ 221 5
spec 9249 1 9250
spec 9248 5 9825
= 9782 42
refl 9779
law 9828
subst 9827 198 221 2378 9829
subst 9783 9824 9784 9826 9830
subst 9783 9784 7 9823 9831
subst 9783 7 17 1222 9832
mp 9780 9781 9833
intro 9834
mp 428 9778 9835
mp 4431 9836 1222
mp 2039 9777 9837
* 5398 5
s 9115
= 9839 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
* 4937 1
* 4936 4936
* 4936 9849
s 9850
= 9848 9851
imp 9852 89
all 9853
= 221 4936
imp 9855 89
all 9856
imp 9857 89
spec 351 385 1222
= 221 573
imp 9860 89
all 9861
imp 9862 89
imp 234 9863
imp 6782 9864
spec 241 173 1222
spec 9865 369 9866
mp 6778 9867 6814
mp 1547 9868 1222
mp 9858 9859 9869
* 568 695
s 9871
* 9872 5
s 9098
= 9873 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
* 566 17
* 566 5397
* 9882 9883
+ 9884 5
* 5398 9885
= 9886 9840
imp 9887 89
all 9888
imp 9889 89
* 288 5
* 288 4936
* 9891 9892
+ 9893 1
spec 9879 9894 1222
* 4937 9894
* 9144 9893
s 9897
= 9896 9898
spec 9888 9893 1222
= 9886 1
* 4937 9893
+ 9902 9848
* 5398 9884
+ 9904 9839
= 9905 1
+ 9902 9851
* 5397 5397
* 5397 9908
s 9909
+ 9904 9910
= 9911 1
* 518 9893
s 9913
+ 9902 9914
* 5291 9884
s 9916
+ 9904 9917
= 9918 1
+ 4937 518
* 9920 9893
s 9921
+ 5398 5291
* 9923 9884
s 9924
* 1 9884
s 9926
= 9925 9927
= 1 9114
= 9114 1
+ 288 173
* 9931 517
s 9932
+ 566 288
* 9934 524
s 9935
= 9936 1
+ 4936 518
s 9938
= 1 9923
+ 5398 1
+ 5397 1
s 9942
= 9941 9943
spec 11 4936 1222
spec 9944 518 9945
refl 9920
law 9947
subst 9940 9920 9939 9946 9948
= 9936 198
* 9934 1
+ 576 293
= 9951 9952
+ 568 5
* 9954 1
+ 6043 59
= 9955 9956
all 9957
spec 80 288 1222
spec 9958 173 9959
spec 9953 517 9960
refl 9933
law 9962
subst 9950 9932 9938 9961 9963
subst 9937 9939 9920 9949 9964
s 2508
= 9114 9966
+ 288 17
s 9968
= 1 9934
addS 288 17
law 9971
refl 9931
law 9973
subst 9970 9931 9969 9972 9974
= 568 198
+ 566 117
= 1 9977
refl 9968
law 9979
subst 9978 9968 132 1222 9980
refl 566
law 9982
subst 9976 132 9968 9981 9983
subst 7435 9969 9931 9975 9984
refl 9144
law 9986
subst 9967 566 9931 9985 9987
subst 9930 9933 9920 9965 9988
subst 9929 9144 9920 9989 9987
refl 9922
law 9991
subst 9928 9920 9144 9990 9992
+ 9902 9913
s 9994
+ 9904 9916
s 9996
= 9997 198
= 1 9924
* 9923 1
* 5398 1
* 5291 1
+ 10001 10002
= 10000 10003
+ 9872 5
* 10005 1
* 9872 1
+ 10007 59
= 10006 10008
all 10009
spec 80 4937 1222
spec 10010 518 10011
spec 10004 9893 10012
refl 9921
law 10014
subst 9999 9921 9994 10013 10015
refl 9995
law 10017
subst 9998 9994 9921 10016 10018
addS 9902 9913
law 10020
subst 9919 9995 9922 10019 10021
subst 9919 9922 9898 9993 10022
+ 9904 198
= 9911 10024
= 1 9916
= 9916 1
* 173 9891
* 517 9892
* 10028 10029
* 524 9883
* 1 10031
= 10032 9909
* 288 9882
= 1 10034
= 10034 1
* 173 5
* 288 10037
* 288 17
* 566 10039
= 10040 576
refl 10038
law 10042
subst 10041 10037 517 1222 10043
+ 9571 7874
+ 7898 10045
+ 5 10046
= 1 10040
= 10040 1
+ 5 7898
* 1464 10050
* 1548 7881
= 10052 1
+ 10050 10045
+ 7881 1
+ 17 9266
= 10055 10056
spec 7170 7898 7171
spec 10057 10045 10058
* 51 10050
* 117 10050
+ 10060 10061
* 51 7881
* 132 7881
+ 10063 10064
= 10065 1
+ 10050 10061
+ 7881 10064
= 10068 10055
= 10064 1
+ 7874 9571
+ 1 7899
= 9234 10072
spec 15 7874 1222
spec 10073 9571 10074
* 117 7898
+ 153 10076
* 132 7876
+ 151 10078
= 10079 1
+ 7874 10076
+ 7899 10078
= 10082 9234
= 10078 1
* 5 353
* 17 7869
= 10086 70
refl 10085
law 10088
subst 10087 353 7876 8286 10089
* 7874 17
* 7899 1
* 17 739
= 10092 10093
spec 9302 117 9303
spec 10094 17 10095
* 153 17
* 151 117
= 10098 3526
refl 10097
law 10100
subst 10099 153 7874 8621 10101
= 1 10098
* 151 1
* 132 70
= 10104 10105
spec 8596 5 8597
spec 10106 17 10107
subst 10103 10097 10076 10108 10101
subst 10084 10097 10091 10102 10109
subst 10084 10091 10085 10096 10110
subst 10084 10085 9571 10090 10111
refl 10081
law 10113
subst 10083 10076 9571 10112 10114
+ 1 10078
= 10079 10116
refl 10077
law 10118
subst 10117 153 7874 8621 10119
subst 10080 10081 10071 10115 10120
* 132 25
+ 151 739
= 10122 10123
* 369 8
+ 824 826
= 10125 10126
all 10127
spec 74 117 1222
spec 10128 5 10129
spec 10124 7898 10130
subst 10070 10077 10071 10121 10131
subst 10070 10071 10045 10075 10132
refl 10067
law 10134
subst 10069 10061 10045 10133 10135
+ 1 10064
= 10065 10137
= 10063 1
* 51 7898
+ 773 10140
+ 6793 8667
= 10142 1
+ 5 10140
+ 17 8667
= 10145 25
spec 56 7898 1222
refl 10144
law 10148
subst 10146 10140 7898 10147 10149
+ 1 8667
= 10142 10151
refl 10141
law 10153
subst 10152 773 5 8681 10154
subst 10143 10144 10050 10150 10155
spec 8688 7898 8694
subst 10139 10141 10050 10156 10157
refl 10062
law 10159
subst 10138 10060 10050 10158 10160
subst 10066 10067 10054 10136 10161
spec 8788 10050 8789
subst 10053 10062 10054 10162 10163
subst 10053 10054 10047 10059 10164
* 1464 10037
* 1548 10039
= 10167 8786
= 10039 1
* 892 5
* 1464 17
= 10171 1
+ 773 69
+ 6793 353
= 10174 1
+ 5 69
+ 17 353
= 10177 25
refl 10176
law 10179
subst 10178 69 7898 9472 10180
= 10174 9596
refl 10173
law 10183
subst 10182 773 5 8681 10184
subst 10175 10176 10050 10181 10185
= 8768 8771
spec 7428 17 7429
spec 10187 5 10188
subst 10172 10173 10050 10186 10189
= 10039 3519
= 288 1
spec 2584 51 2585
= 1 8243
= 8243 1
= 8247 198
refl 9807
law 10197
subst 10196 3313 17 3324 10198
addS 17 0
law 10200
subst 10195 9807 173 10199 10201
refl 9804
law 10203
subst 10194 9804 173 10202 10204
subst 10192 9804 892 10193 10205
refl 10037
law 10207
subst 10191 173 892 10206 10208
subst 10169 10170 10050 10190 10209
refl 10166
law 10211
subst 10168 10037 10050 10210 10212
* 1 10039
= 10040 10214
subst 10215 288 1464 8260 10043
subst 10049 10166 10051 10213 10216
subst 10049 10051 10047 10165 10217
subst 10048 10038 10047 10218 10043
+ 5 7874
* 892 10220
+ 17 7899
* 1464 10222
= 10223 1
+ 7898 9571
+ 10220 10225
+ 7876 9670
+ 10222 10227
= 10228 1
+ 7874 10225
+ 5 10230
+ 7899 10227
+ 17 10232
= 10233 25
= 10232 1
+ 7898 10071
+ 7899 9670
+ 7876 10237
= 10238 9266
refl 10236
law 10240
subst 10239 10071 10045 10075 10241
+ 7899 9266
+ 7876 9234
= 10243 10244
+ 8008 8
+ 8008 1
+ 5 10247
= 10246 10248
all 10249
spec 34 7874 1222
spec 10250 7898 10251
spec 10245 9571 10252
subst 10235 10236 10046 10242 10253
refl 10231
law 10255
subst 10234 10230 10046 10254 10256
+ 10222 1
+ 17 9234
= 10258 10259
spec 7170 7874 7171
spec 10260 10225 10261
subst 10229 10231 10047 10257 10262
* 51 10220
* 17 10220
+ 10264 10265
* 51 10222
* 117 10222
+ 10267 10268
= 10269 1
+ 10220 10265
+ 10222 10268
= 10272 10258
= 10268 1
+ 69 9706
* 117 7899
+ 353 10276
= 10277 1
+ 7898 9706
+ 7876 10276
= 10280 9266
= 10276 1
* 7898 117
spec 9337 117 9338
* 353 132
= 10285 3908
refl 9716
law 10287
subst 10286 69 7898 9472 10288
= 1 10285
spec 9614 117 9615
subst 10290 9716 9706 10291 10288
subst 10282 9716 10283 10289 10292
subst 10282 10283 9571 10284 10293
refl 10279
law 10295
subst 10281 9706 9571 10294 10296
+ 1 10276
= 10277 10298
refl 10275
law 10300
subst 10299 69 7898 9472 10301
subst 10278 10279 10225 10297 10302
* 117 25
+ 353 243
= 10304 10305
spec 8094 5 8095
spec 10306 7874 10307
subst 10274 10275 10225 10303 10308
refl 10271
law 10310
subst 10273 10265 10225 10309 10311
+ 1 10268
= 10269 10313
= 10267 1
+ 773 9374
* 51 7899
+ 6793 10317
= 10318 1
+ 5 9374
+ 17 10317
= 10321 25
spec 56 7874 1222
refl 10320
law 10324
subst 10322 9374 7874 10323 10325
+ 1 10317
= 10318 10327
refl 10316
law 10329
subst 10328 773 5 8681 10330
subst 10319 10320 10220 10326 10331
spec 8688 7874 8694
subst 10315 10316 10220 10332 10333
refl 10266
law 10335
subst 10314 10264 10220 10334 10336
subst 10270 10271 10226 10312 10337
spec 10187 10220 10188
subst 10224 10266 10226 10338 10339
subst 10224 10226 10047 10263 10340
* 892 9891
* 1464 9882
= 10343 8768
= 9882 1
* 1464 5
* 1548 17
= 10347 1
+ 773 153
+ 6793 151
= 10350 1
+ 5 153
+ 17 151
= 10353 25
refl 10352
law 10355
subst 10354 153 7874 8621 10356
+ 1 151
= 10350 10358
refl 10349
law 10360
subst 10359 773 5 8681 10361
subst 10351 10352 10220 10357 10362
spec 8788 5 8789
subst 10348 10349 10220 10363 10364
= 9882 3519
refl 9891
law 10367
subst 10366 288 1464 8260 10368
subst 10345 10346 10220 10365 10369
refl 10342
law 10371
subst 10344 9891 10220 10370 10372
* 1 9882
= 10034 10374
refl 10028
law 10376
subst 10375 173 892 10206 10377
subst 10036 10342 10221 10373 10378
subst 10036 10221 10047 10341 10379
subst 10036 10047 10038 10219 10380
subst 10036 10038 4936 10044 10381
subst 10035 10028 4936 10382 10377
* 5397 1
= 10384 9909
= 1 10031
= 10031 1
* 517 288
* 10388 4936
* 524 566
* 10390 5397
* 1 5397
= 10391 10392
= 1352 2508
spec 66 517 1222
spec 10394 288 10395
refl 10389
law 10397
subst 10393 10388 4936 10396 10398
= 1 10391
* 10390 1
* 524 576
= 10401 10402
* 1614 1
* 695 59
= 10404 10405
all 10406
spec 86 517 1222
spec 10407 288 10408
spec 10403 4936 10409
subst 10400 10389 10029 10410 10398
subst 10387 10389 9849 10399 10411
refl 10029
law 10413
subst 10386 10029 9849 10412 10414
refl 9850
law 10416
subst 10385 9849 10029 10415 10417
subst 10033 4936 10028 10383 10418
* 9882 1
* 5291 10420
* 10034 1352
= 10421 10422
* 6896 59
* 573 1616
= 10424 10425
all 10426
* 6039 59
* 1245 70
= 10428 10429
all 10430
all 10431
spec 359 173 1222
spec 10432 517 10433
spec 10427 9891 10434
spec 10423 9892 10435
subst 10027 10030 9850 10419 10436
refl 9913
law 10438
subst 10026 9913 9850 10437 10439
refl 9907
law 10441
subst 10025 9850 9913 10440 10442
subst 9912 9915 9898 10023 10443
+ 9904 1
= 9905 10445
refl 9903
law 10447
subst 10446 9848 9851 1222 10448
subst 9906 9907 9898 10444 10449
+ 9884 1
* 5398 10451
+ 9904 10001
= 10452 10453
* 9872 8
+ 9873 10007
= 10455 10456
all 10457
spec 74 4937 1222
spec 10458 9893 10459
spec 10454 1 10460
subst 9901 9903 9898 10450 10461
mp 9899 9900 10462
intro 10463
mp 9890 9895 10464
intro 10465
mp 9881 1222 10466
intro 10467
gen 10468
mp 9854 9870 10469
intro 10470
dne 10471
mp 9847 1222 10472
intro 10473
gen 10474
mp 9774 9838 10475
intro 10476
dne 10477
mp 9771 1222 10478
intro 10479
gen 10480
mp 383 1222 10481
intro 10482
dne 10483
intro 10484
intro 10485
intro 10486
intro 10487
gen 10488
gen 10489
gen 10490
gen 10491
mp 406 9761 10492
intro 10493
* 7869 69
= 10495 1
* 117 83
* 117 69
* 132 10498
= 10499 1
* 117 8196
* 151 153
= 1 10502
spec 10106 70 10107
refl 355
law 10505
subst 10503 355 10501 10504 10506
= 10499 739
= 10498 1
* 17 153
= 1 10510
= 10510 1
= 10510 70
refl 8196
law 10514
subst 10513 70 3519 3529 10515
subst 10512 9704 9567 9725 10516
subst 10511 8196 9567 10517 10515
* 17 64
= 10076 1
* 1 69
= 10085 59
refl 10521
law 10523
subst 10522 69 7898 9472 10524
* 3519 5
spec 9318 5 9319
* 70 5
= 10097 3519
refl 10528
law 10530
subst 10529 70 3519 3529 10531
= 1 10097
spec 9301 5 9328
subst 10533 10528 10519 10534 10531
subst 10520 10528 10526 10532 10535
subst 10520 10526 10521 10527 10536
subst 10520 10521 9567 10525 10537
= 10498 243
refl 83
law 10540
subst 10539 59 64 9294 10541
subst 10509 10519 9567 10538 10542
subst 10509 9567 8196 10518 10543
refl 10497
law 10545
subst 10508 83 8196 10544 10546
subst 10500 10501 355 10507 10547
spec 8595 59 8598
subst 10496 10497 355 10548 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 360 10494 10554
intro 10555
spec 342 1 1222
mp 234 10557 1222
* 173 1
* 17 823
s 10560
= 10559 10561
imp 10562 89
all 10563
imp 10564 89
s 59
* 6 10566
= 10567 346
spec 10563 10566 1222
s 64
* 198 10570
* 1 1
* 1 10572
s 10573
= 10571 10574
subst 5578 5 198 1222 5580
s 6
* 6 5
s 10578
* 10577 10579
= 10580 1
+ 10572 10573
+ 10572 10582
+ 10572 10583
+ 1 10584
+ 1 10585
+ 1 10586
+ 51 10587
+ 51 10588
* 198 198
* 198 10590
s 10591
* 6 6
* 6 10593
s 10594
= 1 10595
= 10595 1
+ 10588 51
+ 344 345
+ 344 10599
+ 344 10600
+ 5 10601
+ 5 10602
+ 5 10603
+ 51 10604
+ 10605 51
= 10606 1
+ 10587 51
+ 51 10608
+ 10604 51
+ 51 10610
= 10611 221
= 10610 1
+ 51 10586
+ 1 10614
spec 8724 10586 8726
+ 10586 51
+ 1 10617
+ 10603 51
+ 5 10619
= 10620 8
= 10619 1
+ 51 10585
+ 1 10623
spec 8724 10585 8726
+ 10585 51
+ 1 10626
+ 10602 51
+ 5 10628
= 10629 8
= 10628 1
+ 51 10584
+ 1 10632
spec 8724 10584 8726
+ 10584 51
+ 1 10635
+ 10601 51
+ 5 10637
= 10638 8
= 10637 1
+ 51 10583
+ 10572 10641
+ 344 221
+ 344 1
+ 51 10644
= 10643 10645
+ 823 8
+ 823 1
+ 5 10648
= 10647 10649
all 10650
spec 34 10572 1222
spec 10651 51 10652
spec 10646 10583 10653
+ 10583 51
+ 10572 10655
+ 10600 51
+ 344 10657
= 10658 10644
= 10657 1
+ 51 10582
+ 10572 10661
spec 10646 10582 10653
+ 10582 51
+ 10572 10664
+ 10599 51
+ 344 10666
= 10667 10644
= 10666 1
+ 51 10573
+ 10572 10670
spec 10646 10573 10653
+ 10573 51
+ 10572 10673
+ 345 51
+ 344 10675
= 10676 10644
+ 345 1
+ 1 345
= 10678 10679
spec 15 10573 1222
spec 10680 51 10681
refl 10674
law 10683
subst 10677 10673 10670 10682 10684
+ 10599 1
+ 344 10678
= 10686 10687
+ 823 5
+ 10689 1
= 10690 10647
all 10691
spec 23 10572 1222
spec 10692 10573 10693
spec 10688 51 10694
subst 10669 10674 10671 10685 10695
subst 10669 10671 10661 10672 10696
refl 10665
law 10698
subst 10668 10664 10661 10697 10699
+ 10600 1
+ 344 10686
= 10701 10702
spec 10692 10582 10693
spec 10703 51 10704
subst 10660 10665 10662 10700 10705
subst 10660 10662 10641 10663 10706
refl 10656
law 10708
subst 10659 10655 10641 10707 10709
+ 10601 1
+ 344 10701
= 10711 10712
spec 10692 10583 10693
spec 10713 51 10714
subst 10640 10656 10642 10710 10715
subst 10640 10642 10632 10654 10716
refl 10636
law 10718
subst 10639 10635 10632 10717 10719
+ 10602 1
+ 5 10711
= 10721 10722
spec 22 10584 7212
spec 10723 51 10724
subst 10631 10636 10633 10720 10725
subst 10631 10633 10623 10634 10726
refl 10627
law 10728
subst 10630 10626 10623 10727 10729
+ 10603 1
+ 5 10721
= 10731 10732
spec 22 10585 7212
spec 10733 51 10734
subst 10622 10627 10624 10730 10735
subst 10622 10624 10614 10625 10736
refl 10618
law 10738
subst 10621 10617 10614 10737 10739
+ 10604 1
+ 5 10731
= 10741 10742
spec 22 10586 7212
spec 10743 51 10744
subst 10613 10618 10615 10740 10745
subst 10613 10615 10588 10616 10746
refl 10609
law 10748
subst 10612 10608 10588 10747 10749
+ 10605 1
+ 51 10741
= 10751 10752
spec 9249 10587 9250
spec 10753 51 10754
subst 10607 10609 10589 10750 10755
s 10588
= 1 10606
+ 10588 0
s 10759
+ 10605 0
s 10761
= 10762 198
add0 10588
law 10764
refl 10760
law 10766
subst 10763 10759 10588 10765 10767
addS 10588 0
law 10769
subst 10607 10760 10757 10768 10770
refl 10598
law 10772
subst 10758 10598 10757 10771 10773
= 10595 198
= 10594 1
+ 1 10572
+ 1 10777
+ 51 10778
* 221 10779
+ 5 344
+ 5 10781
+ 51 10782
* 2243 10783
= 10784 1
+ 1 10583
+ 10779 10786
+ 5 10600
+ 10783 10788
= 10789 1
+ 10778 10786
+ 51 10791
+ 10782 10788
+ 51 10793
= 10794 221
= 10793 1
+ 10777 10786
+ 1 10797
+ 10781 10788
+ 5 10799
= 10800 8
= 10799 1
+ 10572 10786
+ 1 10803
+ 344 10788
+ 5 10805
= 10806 8
+ 344 8
+ 5 10644
= 10808 10809
spec 10651 1 10652
spec 10810 10583 10811
refl 10804
law 10813
subst 10807 10803 10585 10812 10814
+ 10781 1
= 10816 10809
spec 22 10572 7212
spec 10817 10786 10818
subst 10802 10804 10586 10815 10819
refl 10798
law 10821
subst 10801 10797 10586 10820 10822
+ 10782 1
+ 5 10816
= 10824 10825
spec 22 10777 7212
spec 10826 10786 10827
subst 10796 10798 10587 10823 10828
refl 10792
law 10830
subst 10795 10791 10587 10829 10831
+ 10783 1
+ 51 10824
= 10833 10834
spec 9249 10778 9250
spec 10835 10786 10836
subst 10790 10792 10588 10832 10837
* 51 10779
* 1 10779
+ 10839 10840
* 51 10783
* 5 10783
+ 10842 10843
= 10844 1
+ 10779 10840
+ 10783 10843
= 10847 10833
= 10843 1
* 1 10778
+ 52 10850
* 5 10782
+ 7262 10852
= 10853 1
+ 1 10850
+ 5 10852
= 10856 8
= 10852 1
* 1 10777
+ 10572 10859
* 5 10781
+ 344 10861
= 10862 10644
* 5 8
+ 344 59
= 10864 10865
spec 73 1 7316
spec 10866 10572 10867
refl 10860
law 10869
subst 10863 10859 10582 10868 10870
spec 10866 10777 10867
subst 10858 10860 10583 10871 10872
refl 10855
law 10874
subst 10857 10850 10583 10873 10875
+ 1 10852
= 10853 10877
refl 10851
law 10879
subst 10878 52 1 7324 10880
subst 10854 10855 10786 10876 10881
spec 7331 10778 7332
subst 10849 10851 10786 10882 10883
refl 10846
law 10885
subst 10848 10840 10786 10884 10886
+ 1 10843
= 10844 10888
= 10842 1
* 51 10778
+ 9371 10891
* 51 10782
+ 9371 10893
= 10894 1
+ 51 10891
+ 51 10893
= 10897 221
= 10893 1
* 51 10777
+ 55 10900
* 51 10781
+ 773 10902
= 10903 1
+ 1 10900
+ 5 10902
= 10906 8
= 10902 1
* 51 10572
+ 55 10909
* 51 344
+ 773 10911
= 10912 1
+ 1 10909
+ 5 10911
= 10915 8
spec 56 10572 1222
refl 10914
law 10918
subst 10916 10909 10572 10917 10919
+ 1 10911
= 10912 10921
refl 10910
law 10923
subst 10922 55 1 7804 10924
subst 10913 10914 10777 10920 10925
spec 8692 1 8693
spec 8691 10572 10927
subst 10908 10910 10777 10926 10928
refl 10905
law 10930
subst 10907 10900 10777 10929 10931
+ 1 10902
= 10903 10933
refl 10901
law 10935
subst 10934 55 1 7804 10936
subst 10904 10905 10778 10932 10937
spec 8691 10777 10927
subst 10899 10901 10778 10938 10939
refl 10896
law 10941
subst 10898 10891 10778 10940 10942
+ 1 10893
= 10894 10944
refl 10892
law 10946
subst 10945 9371 51 9386 10947
subst 10895 10896 10779 10943 10948
spec 9393 10778 9394
subst 10890 10892 10779 10949 10950
refl 10841
law 10952
subst 10889 10839 10779 10951 10953
subst 10845 10846 10787 10887 10954
spec 7428 1 7429
spec 7427 10779 10956
subst 10785 10841 10787 10955 10957
subst 10785 10787 10588 10838 10958
* 221 10590
* 2243 10593
= 10961 7425
= 10593 1
* 221 221
* 2243 2243
= 10965 1
+ 221 10777
spec 9248 10777 9825
* 1 221
+ 9391 10969
* 51 2243
* 5 2243
+ 10971 10972
= 10973 1
+ 221 10969
+ 2243 10972
= 10976 9247
= 10972 1
+ 52 10572
+ 7262 344
+ 1 344
= 10980 10981
refl 10979
law 10983
subst 10982 52 1 7324 10984
spec 7331 1 7332
subst 10978 10979 10777 10985 10986
refl 10975
law 10988
subst 10977 10969 10777 10987 10989
+ 1 10972
= 10973 10991
= 10971 1
+ 9371 773
= 10994 1
+ 51 55
+ 51 773
= 10997 221
refl 10996
law 10999
subst 10998 55 1 7804 11000
+ 1 773
= 10994 11002
refl 9392
law 11004
subst 11003 9371 51 9386 11005
subst 10995 10996 221 11001 11006
spec 9393 1 9394
subst 10993 9392 221 11007 11008
refl 10970
law 11010
subst 10992 9391 221 11009 11011
subst 10974 10975 10967 10990 11012
spec 7427 221 10956
subst 10966 10970 10967 11013 11014
subst 10966 10967 10779 10968 11015
* 221 198
* 2243 6
= 11018 7425
refl 11017
law 11020
subst 11019 198 221 2378 11021
* 1 6
= 10593 11023
refl 10590
law 11025
subst 11024 198 221 2378 11026
subst 10963 11017 10964 11022 11027
subst 10963 10964 10779 11016 11028
refl 10960
law 11030
subst 10962 10590 10779 11029 11031
* 1 10593
= 10594 11033
refl 10591
law 11035
subst 11034 198 221 2378 11036
subst 10776 10960 10780 11032 11037
subst 10776 10780 10588 10959 11038
refl 10592
law 11040
subst 10775 10591 10588 11039 11041
subst 10597 10757 10598 10774 11042
subst 10597 10598 10589 10756 11043
subst 10596 10592 10589 11044 11041
+ 51 221
+ 51 10777
* 11046 11047
+ 51 2243
+ 51 10781
* 11049 11050
= 11051 1
+ 1 10786
+ 51 11053
+ 11047 11054
+ 5 10788
+ 51 11056
+ 11050 11057
= 11058 1
+ 10777 11054
+ 51 11060
+ 10781 11057
+ 51 11062
= 11063 221
= 11062 1
+ 10572 11054
+ 1 11066
+ 344 11057
+ 5 11068
= 11069 8
= 11068 1
+ 10572 11053
+ 51 11072
+ 344 11056
+ 51 11074
= 11075 221
= 11074 1
spec 10810 10786 10811
subst 11077 10804 10586 10815 11078
refl 11073
law 11080
subst 11076 11072 10586 11079 11081
spec 10646 11053 10653
subst 11071 11073 10614 11082 11083
refl 11067
law 11085
subst 11070 11066 10614 11084 11086
spec 10817 11054 10818
subst 11065 11067 10615 11087 11088
subst 11065 10615 10588 10616 11089
refl 11061
law 11091
subst 11064 11060 10588 11090 11092
+ 11050 1
+ 51 10816
= 11094 11095
spec 9249 10777 9250
spec 11096 11054 11097
subst 11059 11061 10589 11093 11098
* 51 11047
* 221 11047
+ 11100 11101
* 51 11050
* 2243 11050
+ 11103 11104
= 11105 1
+ 11047 11101
+ 11050 11104
= 11108 11094
= 11104 1
+ 1 10582
+ 11047 11111
+ 5 10599
+ 11050 11113
= 11114 1
+ 10777 11111
+ 51 11116
+ 10781 11113
+ 51 11118
= 11119 221
= 11118 1
+ 10572 11111
+ 1 11122
+ 344 11113
+ 5 11124
= 11125 8
spec 10810 10582 10811
refl 11123
law 11128
subst 11126 11122 10786 11127 11129
spec 10817 11111 10818
subst 11121 11123 11053 11130 11131
refl 11117
law 11133
subst 11120 11116 11053 11132 11134
spec 11096 11111 11097
subst 11115 11117 11054 11135 11136
* 1 11047
+ 11100 11138
* 5 11050
+ 11103 11140
= 11141 1
+ 11047 11138
+ 11050 11140
= 11144 11094
= 11140 1
+ 52 10859
+ 7262 10861
= 11148 1
+ 1 10859
+ 5 10861
= 11151 8
refl 11150
law 11153
subst 11152 10859 10582 10868 11154
+ 1 10861
= 11148 11156
refl 11147
law 11158
subst 11157 52 1 7324 11159
subst 11149 11150 11111 11155 11160
spec 7331 10777 7332
subst 11146 11147 11111 11161 11162
refl 11143
law 11164
subst 11145 11138 11111 11163 11165
+ 1 11140
= 11141 11167
= 11103 1
+ 9371 10900
+ 9371 10902
= 11171 1
+ 51 10900
+ 51 10902
= 11174 221
refl 11173
law 11176
subst 11175 10900 10777 10929 11177
= 11171 10933
refl 11170
law 11180
subst 11179 9371 51 9386 11181
subst 11172 11173 11047 11178 11182
spec 9393 10777 9394
subst 11169 11170 11047 11183 11184
refl 11139
law 11186
subst 11168 11100 11047 11185 11187
subst 11142 11143 11112 11166 11188
spec 7427 11047 10956
subst 11110 11139 11112 11189 11190
subst 11110 11112 11054 11137 11191
refl 11107
law 11193
subst 11109 11101 11054 11192 11194
+ 1 11104
= 11105 11196
refl 11102
law 11198
subst 11197 11100 11047 11185 11199
subst 11106 11107 11055 11195 11200
* 11049 1
+ 55 7425
= 11202 11203
spec 7428 221 7429
spec 11204 11047 11205
subst 11052 11102 11055 11201 11206
subst 11052 11055 10589 11099 11207
* 198 1
s 11209
* 11046 11210
* 11049 10579
= 11212 11202
= 10579 1
+ 10777 51
+ 10781 51
= 11216 1
+ 51 10572
+ 1 11218
spec 8724 10572 8726
+ 10572 51
+ 1 11221
+ 344 51
+ 5 11223
= 11224 8
= 10644 10981
spec 15 10572 1222
spec 11226 51 11227
refl 11222
law 11229
subst 11225 11221 11218 11228 11230
spec 10817 51 10818
subst 11217 11222 11219 11231 11232
subst 11217 11219 11047 11220 11233
s 10777
= 1 11216
+ 10777 0
s 11237
+ 10781 0
s 11239
= 11240 198
add0 10777
law 11242
refl 11238
law 11244
subst 11241 11237 10777 11243 11245
addS 10777 0
law 11247
subst 11217 11238 11235 11246 11248
refl 11215
law 11250
subst 11236 11215 11235 11249 11251
= 10579 198
= 10578 1
* 221 1
* 2243 5
= 11256 1
+ 55 10572
+ 773 344
= 11259 10981
refl 11258
law 11261
subst 11260 55 1 7804 11262
spec 7427 1 10956
subst 11257 11258 10777 11263 11264
= 10578 64
refl 11209
law 11267
subst 11266 198 221 2378 11268
subst 11254 11255 10777 11265 11269
refl 11210
law 11271
subst 11253 11209 10777 11270 11272
subst 11214 11235 11215 11252 11273
subst 11214 11215 11047 11234 11274
refl 11211
law 11276
subst 11213 11210 11047 11275 11277
* 1 10579
= 10580 11279
s 198
= 10577 1
+ 221 51
+ 2243 51
= 11284 1
+ 51 2356
+ 51 2359
= 11287 221
refl 11286
law 11289
subst 11288 2356 221 2358 11290
spec 9248 51 9825
subst 11285 11286 11046 11291 11292
s 221
= 1 11284
+ 221 0
s 11296
+ 2243 0
s 11298
= 11299 198
add0 221
law 11301
refl 11297
law 11303
subst 11300 11296 221 11302 11304
addS 221 0
law 11306
subst 11285 11297 11294 11305 11307
refl 11283
law 11309
subst 11295 11283 11294 11308 11310
= 10577 198
refl 11281
law 11313
subst 11312 198 221 2378 11314
subst 11282 11294 11283 11311 11315
subst 11282 11283 11046 11293 11316
* 11281 11210
refl 11318
law 11319
subst 11280 11281 11046 11317 11320
subst 10581 11211 11048 11278 11321
subst 10581 11048 10589 11208 11322
subst 10581 10589 10592 11045 11323
subst 10575 198 5 10576 11324
mp 10568 10569 11325
intro 11326
mp 10565 1222 11327
intro 11328
gen 11329
mp 201 10558 11330
intro 11331
dne 11332
intro 11333
gen 11334
mp 352 10556 11335
intro 11336
spec 203 1 1222
imp 234 4359
spec 194 0 1222
spec 11339 1 11340
mp 234 11341 1222
mp 4358 11342 3317
intro 11343
mp 197 11338 11344
intro 11345
gen 11346
mp 343 11337 11347
intro 11348
imp 321 89
all 11350
= 5835 17
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 621 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
* 198 5
spec 305 11362 1222
spec 11361 17 11363
imp 629 89
all 11365
imp 11366 89
spec 11365 1 1222
imp 5842 629
* 386 1
+ 11370 5
= 11371 517
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 4722 11376
imp 11377 89
imp 11378 5135
all 11379
= 314 524
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 312 11385
imp 11386 89
= 524 323
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 312 11392
imp 11393 89
imp 11387 11394
all 11395
all 11396
spec 334 117 1222
spec 11397 17 11398
spec 11380 5 11399
spec 11369 1 11400
mp 321 11401 1222
mp 330 11368 11402
intro 11403
mp 11367 1222 11404
intro 11405
gen 11406
mp 11351 11364 11407
intro 11408
dne 11409
gen 11410
gen 11411
gen 11412
mp 341 11349 11413
intro 11414
mp 320 1222 5981
intro 11416
dne 11417
mp 312 1222 11418
mp 318 1222 1222
intro 11420
intro 11421
mp 320 1222 11422
intro 11423
dne 11424
spec 469 1 1222
= 369 1
= 1 5994
subst 11428 314 132 1222 6004
subst 11427 314 323 6005 11429
mp 324 11426 11430
intro 11431
mp 471 1222 11432
intro 11433
gen 11434
mp 317 11425 11435
intro 11436
dne 11437
mp 327 11419 11438
intro 11439
intro 11440
gen 11441
gen 11442
gen 11443
gen 11444
mp 335 11415 11445
intro 11446
= 294 173
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 292 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 304 11457
all 11458
= 7 173
imp 11460 89
all 11461
imp 11462 89
+ 10559 5
= 11464 0
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 11463 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
ind 304
+ 58 0
= 11476 0
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 225 11481
imp 11482 89
spec 11472 0 1222
mp 225 1222 9776
* 198 0
+ 11486 0
= 11487 0
spec 11478 0 1222
* 6 0
+ 11490 0
= 11491 1
mul0 198
law 11493
add0 11486
law 11495
subst 11492 11486 0 11494 11496
mp 11488 11489 11497
intro 11498
mp 11480 11485 11499
intro 11500
mp 11483 11484 11501
intro 11502
mp 11474 11475 11503
+ 576 5
= 11505 288
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 8883 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
mp 298 1222 1222
intro 11516
intro 11517
mp 300 1222 11518
intro 11519
dne 11520
+ 6043 5
= 11522 566
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 8961 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
= 6 288
imp 11533 89
+ 791 1
= 11535 566
imp 11536 89
all 11537
imp 11538 89
+ 576 173
= 11540 288
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
spec 11530 6 1222
imp 9802 89
s 288
+ 11550 1
= 11551 5
imp 11552 89
all 11553
imp 11554 89
imp 11549 11555
imp 2960 11556
spec 215 6 1222
spec 11557 288 11558
mp 5103 11559 1222
mp 11534 11560 1222
mp 11539 1222 11561
+ 293 6
= 11563 173
spec 11542 1 1222
+ 573 173
= 11566 1
s 294
s 6027
= 11569 198
refl 11568
law 11571
subst 11570 294 17 1222 11572
addS 293 5
law 11574
subst 11567 11568 173 11573 11575
mp 11564 11565 11576
intro 11577
mp 11544 11562 11578
intro 11579
mp 11547 11548 11580
intro 11581
mp 11532 1222 11582
intro 11583
+ 576 0
= 11585 288
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 6782 11590
imp 11591 89
spec 11530 0 1222
spec 225 117 1222
mp 6782 1222 11594
* 288 198
+ 11596 0
= 11597 173
spec 11587 198 1222
+ 6471 0
= 11600 1
+ 293 288
= 6311 1
+ 64 1
+ 64 173
= 11604 11605
= 1 566
= 1 173
refl 6
law 11609
subst 11608 6 288 1222 11610
refl 288
law 11612
subst 11607 288 6 11611 11613
+ 58 6
refl 11615
law 11616
subst 11606 6 288 11614 11617
subst 11603 11563 173 11576 11618
mulS 288 1
law 11620
add0 11596
law 11622
subst 11601 11596 11602 11621 11623
subst 11601 11602 173 11619 11624
mp 11598 11599 11625
intro 11626
mp 11589 11595 11627
intro 11628
mp 11592 11593 11629
intro 11630
mp 11532 1222 11631
intro 11632
mp 11534 11584 11633
intro 11634
dne 11635
mp 11532 1222 11636
intro 11637
gen 11638
mp 297 11521 11639
intro 11640
dne 11641
intro 11642
mp 300 1222 6200
intro 11644
dne 11645
mp 292 11643 11646
mp 11515 1222 11647
intro 11648
gen 11649
mp 303 1222 11650
intro 11651
dne 11652
intro 11653
gen 11654
mp 11459 11504 11655
gen 11656
mp 306 11447 11657
intro 11658
= 8 288
imp 11660 89
all 11661
imp 11662 89
imp 11663 273
imp 234 11664
all 11665
imp 11666 277
imp 11667 89
imp 11668 89
imp 234 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 285 11674
all 11675
imp 1018 273
imp 234 11677
all 11678
imp 11679 205
imp 11680 89
imp 11681 89
imp 234 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
ind 285
= 59 173
imp 11689 89
all 11690
imp 11691 89
imp 1018 11692
imp 234 11693
all 11694
imp 107 89
imp 11695 11696
imp 11697 89
imp 11698 89
imp 225 11699
imp 11700 89
spec 11685 198 1222
= 221 0
imp 11703 89
all 11704
imp 11705 89
spec 186 0 1222
spec 2391 1 2392
spec 2390 0 11708
mp 234 11709 1222
mp 1018 11710 1222
mp 11706 11707 11711
intro 11712
dne 11713
intro 11714
intro 11715
gen 11716
mp 11695 1222 11717
mp 107 11718 5817
intro 11719
mp 11698 11485 11720
intro 11721
mp 11701 11702 11722
intro 11723
mp 11687 11688 11724
= 8 566
imp 11726 89
all 11727
imp 11728 89
imp 11729 273
imp 234 11730
all 11731
imp 640 89
imp 11732 11733
imp 11734 89
imp 11735 89
imp 234 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
* 5 173
= 221 11742
imp 11743 89
all 11744
imp 11745 89
* 17 288
= 59 11747
imp 11748 89
all 11749
imp 11750 89
imp 11663 11751
imp 234 11752
all 11753
= 118 11742
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11754 11759
imp 11760 89
imp 11761 89
imp 11746 11762
imp 11763 89
spec 11739 11023 1222
= 221 173
imp 11766 89
all 11767
imp 11768 89
spec 241 1 1222
spec 240 6 11770
mp 234 11771 1222
spec 225 5 1222
mp 11769 11772 11773
mp 11746 1222 11774
imp 11608 89
= 70 117
imp 11777 89
all 11778
imp 11779 89
= 70 153
imp 11781 89
all 11782
imp 11783 89
imp 11780 11784
spec 254 1 1222
spec 253 5 11786
spec 11785 173 11787
imp 368 421
imp 234 11789
spec 11790 1 1222
mp 234 11791 1222
spec 256 17 9079
spec 214 173 6578
mp 11663 11794 1222
mp 11776 11795 1222
mp 292 11793 11796
mp 269 11792 11797
mp 273 11788 11798
mp 11751 1222 11799
intro 11800
= 64 11742
spec 11749 5 1222
= 3519 11747
subst 991 1 173 1222 2191
* 1 288
= 293 11806
spec 66 173 1222
spec 11807 5 11808
subst 11804 173 1 11805 11809
mp 11802 11803 11810
intro 11811
mp 11751 1222 11812
intro 11813
mp 11776 11801 11814
intro 11815
dne 11816
intro 11817
intro 11818
gen 11819
mp 11754 1222 11820
= 8 11742
imp 11822 89
all 11823
imp 11824 89
spec 4347 1 4348
spec 3113 11023 11826
mp 126 11827 1222
spec 264 1 1222
spec 263 6 11829
mp 11769 11830 11773
mp 11825 11828 11831
mp 11758 11821 11832
intro 11833
mp 11761 11775 11834
intro 11835
mp 11764 11765 11836
intro 11837
intro 11838
mp 126 1222 1222
intro 11840
intro 11841
mp 278 1222 11842
intro 11843
dne 11844
mp 126 11839 11845
intro 11846
mp 276 1222 1222
intro 11848
intro 11849
mp 278 1222 11850
intro 11851
dne 11852
mp 276 11847 11853
intro 11854
mp 279 1222 1222
intro 11856
intro 11857
mp 281 1222 11858
intro 11859
dne 11860
mp 279 11855 11861
intro 11862
mp 281 1222 5064
intro 11864
dne 11865
mp 234 11863 11866
intro 11867
mp 282 11868 1222
mp 11741 1222 11869
intro 11870
gen 11871
mp 284 1222 11872
intro 11873
dne 11874
intro 11875
gen 11876
mp 11676 11725 11877
gen 11878
mp 287 11659 11879
intro 11880
+ 7265 1
= 11882 69
imp 11883 89
all 11884
imp 11885 89
= 25 7265
imp 11887 89
all 11888
imp 11889 89
= 118 8081
imp 11891 89
all 11892
imp 11893 89
+ 8081 1
= 11895 5
imp 11896 89
all 11897
imp 11898 89
imp 11899 126
imp 11894 11900
spec 3114 7262 3115
spec 11901 59 11902
= 5 7262
spec 6581 7262 6582
= 1 7265
refl 7262
law 11907
subst 11906 7262 5 7288 11908
mp 11904 11905 11909
mp 11890 11903 11910
= 11895 153
imp 11912 89
all 11913
imp 11914 89
imp 234 11915
imp 3170 11916
= 152 737
imp 11918 89
all 11919
imp 11920 89
imp 113 11921
imp 3174 11922
all 11923
= 1467 117
imp 11925 89
all 11926
imp 11927 89
= 4138 153
imp 11929 89
all 11930
imp 11931 89
imp 113 11932
imp 11928 11933
all 11934
all 11935
spec 162 5 1222
spec 11936 5 11937
spec 11924 51 11938
spec 11917 1 11939
mp 5095 11940 5097
mp 234 11941 1222
mp 11886 11911 11942
intro 11943
gen 11944
gen 11945
mp 265 11881 11946
intro 11947
+ 9804 1
= 11949 2359
imp 11950 89
all 11951
imp 11952 89
= 3633 18
imp 11954 89
all 11955
imp 11956 89
imp 11957 3111
all 11958
spec 171 5 1222
spec 11959 1 11960
spec 169 51 11961
= 174 2359
imp 11963 89
all 11964
imp 11965 89
= 11949 173
imp 11967 89
all 11968
imp 11969 89
+ 8243 1
= 11971 288
imp 11972 89
all 11973
imp 11974 89
= 11971 5
imp 11976 89
all 11977
imp 11978 89
imp 2960 11979
imp 11975 11980
+ 7436 1
= 11982 17
imp 11983 89
all 11984
imp 11985 89
= 11982 5
imp 11987 89
all 11988
imp 11989 89
imp 113 11990
imp 11986 11991
all 11992
spec 130 2359 1222
spec 11993 6 11994
spec 11981 2356 11995
= 2359 6
imp 9806 11979
spec 115 2359 1222
spec 11998 6 11999
subst 11608 6 2243 9818 11610
subst 9806 2243 6 12001 9803
mp 11997 12000 12002
mp 11970 11996 12003
= 7 2359
imp 12005 89
all 12006
imp 12007 89
= 670 173
imp 12009 89
all 12010
imp 12011 89
imp 191 2960
imp 12012 12013
spec 2973 198 2974
spec 12014 2356 12015
mp 178 12016 1222
= 198 2356
imp 2355 191
spec 115 198 1222
spec 12019 2356 12020
subst 2360 2356 221 2358 2376
subst 2355 221 2356 12022 2378
mp 12018 12021 12023
mp 12008 12017 12024
mp 11966 12004 12025
mp 11953 11962 12026
intro 12027
gen 12028
gen 12029
mp 258 11948 12030
intro 12031
= 739 353
imp 12033 89
all 12034
imp 12035 89
* 117 64
= 12037 69
spec 12034 64 1222
* 132 7898
= 12040 1
* 243 5
* 737 17
= 12043 3519
refl 12042
law 12045
subst 12044 243 17 1222 12046
= 1 12043
spec 8596 1 8597
spec 8126 5 12049
subst 12048 12042 12037 12050 12046
subst 12041 12042 69 12047 12051
mp 12038 12039 12052
intro 12053
mp 12036 1222 12054
intro 12055
gen 12056
mp 246 1222 12057
intro 12058
dne 12059
intro 12060
gen 12061
gen 12062
gen 12063
mp 255 12032 12064
intro 12065
+ 9371 1
= 12067 69
imp 12068 89
all 12069
imp 12070 89
= 221 9371
imp 12072 89
all 12073
imp 12074 89
= 12067 5
imp 12076 89
all 12077
imp 12078 89
imp 12079 234
imp 12075 12080
spec 2391 9371 2392
spec 12081 59 12082
= 51 9371
= 51 1
imp 12085 234
spec 115 51 1222
spec 12086 9371 12087
= 1 9371
refl 9371
law 12090
subst 12089 9371 51 9386 12091
mp 12084 12088 12092
mp 12075 12083 12093
= 12067 153
imp 12095 89
all 12096
imp 12097 89
imp 234 12098
imp 498 12099
= 6794 737
imp 12101 89
all 12102
imp 12103 89
imp 113 12104
imp 364 12105
all 12106
spec 6809 5 6810
spec 12107 51 12108
spec 12100 1 12109
mp 230 12110 1222
mp 234 12111 1222
mp 12071 12094 12112
intro 12113
intro 12114
gen 12115
gen 12116
mp 242 12066 12117
intro 12118
imp 102 225
spec 180 0 1222
spec 12120 1 12121
mp 102 12122 4320
gen 12123
mp 226 12119 12124
intro 12125
spec 2973 1 2974
spec 3021 5 12127
spec 5547 1 5548
mp 113 12129 1222
mp 192 12130 1222
mp 191 12128 12131
mp 209 12132 1222
mp 3046 3047 12133
intro 12134
dne 12135
intro 12136
intro 12137
gen 12138
gen 12139
mp 220 12126 12140
intro 12141
mp 197 11338 1222
= 567 117
imp 12144 89
all 12145
imp 12146 89
spec 12145 1 1222
+ 566 5
= 12149 1
= 1 138
refl 140
law 12152
subst 12151 140 17 1222 12153
subst 730 17 140 12154 3992
= 12149 133
+ 51 2583
+ 117 198
+ 132 6
= 1 12159
= 12159 1
+ 117 221
+ 132 2243
= 12163 1
+ 51 118
+ 51 3179
= 12166 221
spec 2876 1 2877
refl 12165
law 12169
subst 12167 118 2583 12168 12170
+ 132 221
+ 51 133
= 12172 12173
spec 7662 51 7663
spec 12174 1 12175
subst 12164 12165 12157 12171 12176
= 12159 133
refl 12158
law 12179
subst 12178 198 221 2378 12180
subst 12161 12162 12157 12177 12181
subst 12160 12158 12157 12182 12180
+ 1464 1
+ 1548 5
= 12185 1
+ 1548 1
= 12187 12173
spec 9249 117 9250
spec 12188 1 12189
subst 12186 12165 12157 12171 12190
= 12149 13
refl 670
law 12193
subst 12192 288 1464 8260 12194
subst 12150 12184 12157 12191 12195
subst 12150 12157 12158 12183 12196
subst 12156 198 5 10576 12197
subst 12150 140 17 12155 12198
mp 3016 12148 12199
intro 12200
mp 12147 1222 12201
intro 12202
gen 12203
mp 201 12143 12204
intro 12205
dne 12206
mp 3019 1222 12207
intro 12208
= 117 118
subst 12210 0 1 3317 3325
subst 3307 25 5 1222 12211
mp 37 1222 12212
intro 12213
dne 12214
mp 3019 1222 12215
intro 12216
mp 197 12209 12217
intro 12218
dne 12219
mp 3019 1222 12220
intro 12221
gen 12222
mp 112 1222 12223
intro 12224
dne 12225
intro 12226
intro 12227
gen 12228
gen 12229
mp 216 12142 12230
intro 12231
imp 191 89
= 8 173
imp 12234 89
all 12235
imp 12236 89
imp 12233 12237
all 12238
imp 211 12239
all 12240
imp 102 89
imp 12242 1018
all 12243
ind 211
mp 102 1222 4320
intro 12246
dne 12247
intro 12248
gen 12249
mp 12244 12245 12250
= 25 288
imp 12252 89
all 12253
imp 12254 89
spec 180 1 1222
spec 179 17 12256
imp 11733 368
spec 12258 1 1222
= 567 6
imp 12260 89
all 12261
imp 12262 89
imp 640 12263
spec 180 17 1222
spec 12264 1 12265
mp 126 12266 1222
subst 2970 198 5 10576 12267
mp 3019 1222 12268
intro 12269
mp 277 12259 12270
mp 269 12257 12271
subst 11729 198 5 10576 12272
mp 12255 1222 12273
intro 12274
gen 12275
mp 201 12143 12276
intro 12277
dne 12278
mp 12237 1222 12279
intro 12280
spec 102 6 1222
subst 11663 0 1 3317 12282
mp 12237 1222 12283
intro 12284
mp 197 12281 12285
intro 12286
dne 12287
intro 12288
gen 12289
intro 12290
gen 12291
mp 12241 12251 12292
mp 212 12232 12293
intro 12294
= 198 0
imp 12296 89
= 6 198
imp 12298 89
all 12299
imp 12300 89
imp 12297 12301
imp 203 12302
all 12303
imp 4461 89
= 0 198
imp 12306 89
all 12307
imp 12308 89
imp 12305 12309
ind 203
mp 4461 1222 4366
intro 12312
dne 12313
intro 12314
mp 12310 12311 12315
= 198 198
spec 12299 1 1222
mp 12317 12318 2198
intro 12319
intro 12320
intro 12321
gen 12322
mp 12304 12316 12323
mp 204 12295 12324
intro 12325
mp 191 12128 1222
spec 115 1 1222
spec 114 5 12328
subst 5578 5 1 1222 5580
mp 991 12329 12330
mp 209 12327 12331
mp 3046 3047 12332
intro 12333
intro 12334
gen 12335
gen 12336
mp 195 12326 12337
intro 12338
nz 1
law 12340
+ 5 198
= 12342 2364
+ 1 6
= 12344 2362
= 6 0
imp 12345 12346
+ 1 173
= 12348 13
= 173 5
imp 12349 12350
all 12351
spec 46 198 1222
spec 12352 0 12353
spec 12347 5 12354
+ 17 6
= 12356 1
subst 9787 5 2364 3434 1222
+ 17 2243
= 12359 1
+ 17 221
= 12361 9796
spec 7510 51 7511
spec 12362 1 12363
subst 12360 8723 9784 9794 12364
= 12356 25
refl 12342
law 12367
subst 12366 198 221 2378 12368
subst 12357 8722 9784 12365 12369
subst 12357 9784 7 9823 12370
subst 12357 7 2364 12358 12371
mp 12343 12355 12372
mp 12296 12341 12373
mp 89 1222 12374
intro 12375
gen 12376
mp 184 1222 12377
intro 12378
dne 12379
intro 12380
gen 12381
mp 187 12339 12382
intro 12383
spec 12010 1 1222
+ 288 5
= 12386 198
subst 5578 5 25 3293 5580
= 12386 1
+ 51 42
s 25
s 140
= 1 12392
= 12392 1
+ 42 51
+ 1132 51
= 12396 1
+ 1 892
spec 8724 17 8726
+ 1 9804
+ 5 8243
= 12401 8
refl 12400
law 12403
subst 12402 9804 892 10193 12404
= 3048 7508
spec 22 17 7212
spec 12406 51 12407
subst 12397 12400 12398 12405 12408
subst 12397 12398 12390 12399 12409
s 42
= 1 12396
+ 42 0
s 12413
+ 1132 0
s 12415
= 12416 198
add0 42
law 12418
refl 12414
law 12420
subst 12417 12413 42 12419 12421
addS 42 0
law 12423
subst 12397 12414 12411 12422 12424
refl 12395
law 12426
subst 12412 12395 12411 12425 12427
= 12392 198
refl 12391
law 12430
subst 12429 25 42 2586 12431
subst 12394 12411 12395 12428 12432
subst 12394 12395 12390 12410 12433
subst 12393 12391 12390 12434 12431
+ 1464 5
= 12436 1
+ 51 140
= 12438 221
refl 9796
law 12440
subst 12439 25 42 2586 12441
= 12184 12165
spec 9249 17 9250
spec 12443 1 12444
subst 12437 9796 12390 12442 12445
= 12386 13
refl 174
law 12448
subst 12447 173 892 10206 12449
subst 12389 9795 12390 12446 12450
subst 12389 12390 12391 12435 12451
subst 12387 25 5 12388 12452
mp 175 12385 12453
intro 12454
mp 12012 1222 12455
intro 12456
gen 12457
mp 112 1222 12458
intro 12459
dne 12460
intro 12461
gen 12462
gen 12463
mp 181 12384 12464
intro 12465
spec 135 1 1222
+ 118 5
= 12468 18
= 3633 118
= 3179 117
imp 12470 12471
= 3191 8
= 3190 5
imp 12473 12474
all 12475
spec 40 118 1222
spec 12476 17 12477
spec 12472 5 12478
+ 3179 17
= 12480 1
+ 1 1132
+ 138 5
= 1 12483
= 12483 1
+ 1051 5
= 12486 1
+ 5 2583
spec 32 117 7526
+ 17 3179
= 12490 25
refl 7508
law 12492
subst 12491 118 2583 12168 12493
+ 17 133
= 3057 12495
spec 7170 117 7171
spec 12496 1 12497
subst 12487 7508 12488 12494 12498
subst 12487 12488 12482 12489 12499
= 12483 13
refl 164
law 12502
subst 12501 140 1132 2878 12503
subst 12485 3048 12482 12500 12504
subst 12484 164 12482 12505 12503
+ 2583 5
+ 2930 17
= 12508 1
+ 1 140
+ 5 138
= 12511 8
refl 12510
law 12513
subst 12512 140 1132 2878 12514
+ 2930 1
= 12516 3616
spec 22 117 7212
spec 12517 5 12518
subst 12509 12510 12482 12515 12519
= 12480 42
refl 12468
law 12522
subst 12521 118 2583 12168 12523
subst 12481 12507 12482 12520 12524
subst 12481 12482 164 12506 12525
subst 12481 164 18 1222 12526
mp 12469 12479 12527
mp 119 12467 12528
intro 12529
mp 137 1222 12530
intro 12531
gen 12532
mp 167 1222 12533
intro 12534
dne 12535
intro 12536
gen 12537
gen 12538
gen 12539
mp 172 12466 12540
intro 12541
* 369 117
+ 12543 1
= 12544 151
imp 12545 89
all 12546
imp 12547 89
* 517 132
+ 12549 1
= 12550 12543
imp 12551 89
all 12552
imp 12553 89
+ 7874 739
+ 12543 12555
= 12556 151
spec 12552 12555 1222
+ 7899 64
+ 12549 12559
= 12560 3526
= 1 3203
refl 480
law 12563
subst 12562 480 132 1222 12564
subst 1291 132 480 12565 5997
* 3203 5
+ 7899 12567
+ 12549 12568
* 3203 1
= 12569 12570
= 1 3179
refl 118
law 12573
subst 12572 118 17 1222 12574
subst 730 17 118 12575 3992
= 12569 1
+ 7874 8008
+ 3600 12578
+ 64 12579
* 480 118
* 3203 3179
= 1 12582
= 12582 1
* 2937 2583
+ 17 517
* 12586 2930
= 12587 1
+ 64 7874
+ 3600 8008
+ 12589 12590
+ 7898 7899
* 132 517
+ 3606 12593
+ 12592 12594
= 12595 1
+ 7874 12590
+ 64 12597
+ 7899 12594
+ 7898 12599
= 12600 7917
+ 7899 3611
+ 3606 9234
= 12602 12603
spec 10250 3600 10251
spec 12604 8008 12605
refl 12598
law 12607
subst 12601 12597 12579 12606 12608
+ 12592 1
+ 7898 9234
= 12610 12611
spec 8028 7874 8029
spec 12612 12590 12613
subst 12596 12598 12580 12609 12614
* 5 2583
* 369 2583
+ 12616 12617
* 17 2930
* 517 2930
+ 12619 12620
= 12621 1
+ 12589 12617
+ 12592 12620
= 12624 12610
= 12620 1
+ 826 12543
+ 867 12549
= 12628 1
+ 3600 12543
+ 3606 12549
= 12631 3611
spec 3643 117 3644
refl 12630
law 12634
subst 12632 12543 8008 12633 12635
+ 1 12549
= 12628 12637
refl 12627
law 12639
subst 12638 826 3600 3645 12640
subst 12629 12630 12590 12636 12641
* 517 8
+ 867 869
= 12643 12644
spec 4269 1 4270
spec 12645 117 12646
subst 12626 12627 12590 12642 12647
refl 12623
law 12649
subst 12625 12617 12590 12648 12650
+ 1 12620
= 12621 12652
= 12619 1
+ 59 7874
+ 69 7899
= 12656 10072
refl 12655
law 12658
subst 12657 59 64 9294 12659
spec 7279 1 7280
spec 72 117 12661
subst 12654 12655 12589 12660 12662
refl 12618
law 12664
subst 12653 12616 12589 12663 12665
subst 12622 12623 12591 12651 12666
* 12586 1
+ 70 869
= 12668 12669
* 140 1
+ 243 59
= 12671 12672
all 12673
spec 80 5 1222
spec 12674 369 12675
spec 12670 2583 12676
subst 12588 12618 12591 12667 12677
subst 12588 12591 12580 12615 12678
* 2937 118
* 12586 3179
= 12681 12668
refl 12680
law 12683
subst 12682 118 2583 12168 12684
* 1 3179
= 12582 12686
spec 2656 5 2657
refl 12581
law 12689
subst 12687 480 2937 12688 12690
subst 12584 12680 12585 12685 12691
subst 12584 12585 12580 12679 12692
subst 12583 12581 12580 12693 12690
+ 3600 7874
+ 64 12695
+ 8008 12696
+ 3606 7899
+ 7898 12698
+ 12593 12699
= 12700 1
+ 8008 12695
+ 64 12702
+ 12593 12698
+ 7898 12704
= 12705 7917
= 12704 1
+ 8008 7874
+ 3600 12708
+ 12593 7899
+ 3606 12710
= 12711 3611
+ 12593 1
+ 1 12593
= 12713 12714
spec 15 8008 1222
spec 12715 7874 12716
refl 12709
law 12718
subst 12712 12708 12578 12717 12719
+ 12593 3611
+ 3606 12713
= 12721 12722
* 369 524
+ 12724 8
+ 12724 1
+ 5 12726
= 12725 12727
all 12728
spec 34 8008 1222
spec 12729 3600 12730
spec 12723 7874 12731
subst 12707 12709 12579 12720 12732
refl 12703
law 12734
subst 12706 12702 12579 12733 12735
+ 12593 7917
+ 7898 12713
= 12737 12738
spec 12729 64 12730
spec 12739 12695 12740
subst 12701 12703 12580 12736 12741
* 480 1
+ 7874 12743
+ 8008 12744
+ 12593 12568
= 12746 12713
= 12568 1
+ 64 3600
+ 7874 12749
+ 7898 3606
+ 7899 12751
= 12752 1
+ 7874 3600
+ 64 12754
+ 7899 3606
+ 7898 12756
= 12757 7917
spec 10073 3600 10074
refl 12755
law 12760
subst 12758 12754 12695 12759 12761
+ 7899 7917
= 12763 12611
spec 10250 64 10251
spec 12764 3600 12765
subst 12753 12755 12696 12762 12766
= 12568 9234
= 12567 1
* 2937 1
* 12586 5
= 12771 1
+ 59 826
+ 69 867
= 12774 1
+ 64 826
+ 7898 867
= 12777 7917
refl 12776
law 12779
subst 12778 826 3600 3645 12780
= 12774 4238
refl 12773
law 12783
subst 12782 59 64 9294 12784
subst 12775 12776 12749 12781 12785
spec 12670 1 12676
subst 12772 12773 12749 12786 12787
= 12567 64
refl 12743
law 12790
subst 12789 480 2937 12688 12791
subst 12769 12770 12749 12788 12792
refl 12744
law 12794
subst 12768 12743 12749 12793 12795
subst 12748 12750 12696 12767 12796
refl 12745
law 12798
subst 12747 12744 12696 12797 12799
+ 1 12568
= 12569 12801
+ 12543 12744
refl 12803
law 12804
subst 12802 12543 8008 12633 12805
subst 12577 12745 12697 12800 12806
subst 12577 12697 12580 12742 12807
subst 12577 12580 12581 12694 12808
subst 12571 118 17 12576 12809
subst 12561 480 132 12566 12810
mp 12557 12558 12811
intro 12812
mp 12554 1222 12813
intro 12814
gen 12815
mp 121 1222 12816
intro 12817
dne 12818
mp 12548 1222 12819
intro 12820
gen 12821
mp 136 1222 12822
intro 12823
dne 12824
intro 12825
intro 12826
gen 12827
gen 12828
gen 12829
gen 12830
mp 163 12542 12831
intro 12832
+ 369 117
+ 12834 1
= 12835 138
imp 12836 89
all 12837
imp 12838 89
+ 517 132
+ 12840 1
= 12841 12834
imp 12842 89
all 12843
imp 12844 89
+ 12834 8
= 12846 138
spec 12843 8 1222
+ 12840 18
= 12849 2583
= 12849 3204
= 12849 1
+ 5 3564
+ 1 12853
+ 480 118
+ 3203 3179
= 1 12856
= 12856 1
+ 2937 2583
+ 12586 2930
= 12860 1
+ 1 3564
+ 5 12862
spec 32 3564 7526
+ 369 2583
+ 5 12865
+ 517 2930
+ 17 12867
= 12868 25
= 12867 1
+ 1 12834
+ 5 12840
= 12872 8
spec 2656 117 2657
refl 12871
law 12875
subst 12873 12834 3564 12874 12876
+ 524 8
+ 5 1632
= 12878 12879
all 12880
spec 34 369 1222
spec 12881 1 12882
spec 2540 117 12883
subst 12870 12871 12862 12877 12884
refl 12866
law 12886
subst 12869 12865 12862 12885 12887
+ 12586 1
+ 17 1551
= 12889 12890
spec 7170 369 7171
spec 12891 2583 12892
subst 12861 12866 12863 12888 12893
subst 12861 12863 12854 12864 12894
+ 2937 118
+ 12586 3179
= 12897 12889
refl 12896
law 12899
subst 12898 118 2583 12168 12900
+ 1 3179
= 12856 12902
refl 12855
law 12904
subst 12903 480 2937 12688 12905
subst 12858 12896 12859 12901 12906
subst 12858 12859 12854 12895 12907
subst 12857 12855 12854 12908 12905
+ 3564 13
+ 3574 3015
= 12911 1
+ 1 2937
+ 117 12913
+ 5 12586
+ 132 12915
= 12916 1
+ 117 2937
+ 1 12918
+ 132 12586
+ 5 12920
= 12921 8
+ 132 25
= 12923 12495
spec 7662 5 7663
spec 12924 369 12925
refl 12919
law 12927
subst 12922 12918 12853 12926 12928
spec 3617 2937 7670
subst 12917 12919 12854 12929 12930
+ 369 13
+ 117 12932
+ 517 3015
+ 132 12934
= 12935 133
= 12934 1
+ 1 480
+ 5 3203
= 12939 8
refl 12938
law 12941
subst 12940 480 2937 12688 12942
spec 2540 5 12883
subst 12937 12938 12913 12943 12944
refl 12933
law 12946
subst 12936 12932 12913 12945 12947
+ 3574 1
+ 132 1551
= 12949 12950
= 4017 7659
all 12952
spec 23 117 1222
spec 12953 369 12954
spec 12951 13 12955
subst 12912 12933 12914 12948 12956
subst 12912 12914 12854 12931 12957
+ 3564 8
+ 3574 18
= 12960 12949
refl 12959
law 12962
subst 12961 8 13 3969 12963
+ 1 18
= 12849 12965
refl 12846
law 12967
subst 12966 12834 3564 12874 12968
subst 12852 12959 12910 12964 12969
subst 12852 12910 12854 12958 12970
subst 12852 12854 12855 12909 12971
subst 12851 118 17 12576 12972
subst 12850 480 132 12566 12973
mp 12847 12848 12974
intro 12975
mp 12845 1222 12976
intro 12977
gen 12978
mp 121 1222 12979
intro 12980
dne 12981
mp 12839 1222 12982
intro 12983
gen 12984
mp 136 1222 12985
intro 12986
dne 12987
intro 12988
intro 12989
gen 12990
gen 12991
gen 12992
gen 12993
mp 150 12833 12994
intro 12995
= 3615 17
spec 11926 8 1222
+ 369 18
= 12999 1
= 12999 13
= 1 3190
subst 13002 3179 117 1222 4672
subst 860 117 3179 13003 2404
+ 1 2930
+ 3190 5
= 1 13006
= 13006 1
+ 3069 5
= 13009 1
+ 5 2875
spec 32 132 7526
+ 17 480
= 13013 25
spec 2529 1 2530
refl 3616
law 13016
subst 13014 133 2875 13015 13017
+ 17 1467
= 3070 13019
spec 7170 132 7171
spec 13020 1 13021
subst 13010 3616 13011 13018 13022
subst 13010 13011 13005 13012 13023
= 13006 13
spec 2529 5 2530
refl 3633
law 13027
subst 13025 3179 2930 13026 13028
subst 13008 12516 13005 13024 13029
subst 13007 3633 13005 13030 13028
+ 132 13
+ 369 3015
= 13033 1
+ 5 3190
= 13035 8
refl 12902
law 13037
subst 13036 3179 2930 13026 13038
spec 2541 1 2542
spec 7661 5 13040
subst 13034 12902 13005 13039 13041
= 12999 1467
refl 3615
law 13044
subst 13043 8 13 3969 13045
subst 13000 13032 13005 13042 13046
subst 13000 13005 3633 13031 13047
subst 13001 3179 117 13004 13048
subst 13000 118 17 12576 13049
mp 12997 12998 13050
intro 13051
mp 11928 1222 13052
intro 13053
gen 13054
mp 121 1222 13055
intro 13056
dne 13057
mp 3111 1222 13058
intro 13059
gen 13060
mp 121 1222 13061
intro 13062
dne 13063
intro 13064
intro 13065
gen 13066
gen 13067
gen 13068
mp 131 12996 13069
intro 13070
spec 111 0 1222
= 3313 1
subst 13073 5 1 1222 3431
mp 4467 13072 13074
intro 13075
intro 13076
gen 13077
gen 13078
mp 116 13071 13079
intro 13080
= 2356 198
spec 105 51 1222
subst 2361 221 198 2379 2358
mp 13082 13083 13084
intro 13085
gen 13086
mp 108 13081 13087
intro 13088
spec 100 1 1222
spec 3 1 1222
mp 3 13090 13091
intro 13092
gen 13093
mp 103 13089 13094
intro 13095
= 2362 1
spec 95 0 1222
mp 13097 13098 2368
intro 13099
gen 13100
mp 98 13096 13101
intro 13102
* 1 0
= 13104 0
spec 90 0 1222
mul0 1
law 13107
mp 13105 13106 13108
intro 13109
gen 13110
mp 93 13103 13111
intro 13112
* 69 198
* 5 198
* 17 13115
= 13114 13116
imp 84 13117
all 13118
* 59 0
* 5 13104
= 13120 13121
ind 84
* 69 0
= 13124 1
* 5 0
= 3512 70
= 1 13126
refl 13104
law 13129
subst 13128 13104 0 13108 13130
refl 13126
law 13132
subst 13127 0 13104 13131 13133
= 1 3512
mul0 5
law 13136
subst 13135 13126 0 13137 13133
subst 4358 13126 13121 13134 13138
mul0 59
law 13140
subst 13125 0 13121 13139 13141
mp 13122 13123 13142
* 353 6
= 13144 1
+ 82 69
* 353 5
+ 13147 353
= 13148 1
+ 83 69
+ 10498 353
= 13151 1
+ 59 5
* 17 13153
+ 69 17
* 117 13155
= 13156 243
* 17 6
= 1 13158
mulS 5 1
law 13160
refl 13115
law 13162
subst 13159 13115 13153 13161 13163
refl 13154
law 13165
subst 13157 13153 13115 13164 13166
= 1 13156
+ 69 1
* 117 13169
+ 10498 243
= 13170 13171
spec 8094 59 8095
spec 13172 5 13173
subst 13168 13154 13150 13174 13166
subst 13152 13154 13116 13167 13175
= 13148 9596
refl 13146
law 13178
subst 13177 82 83 1222 13179
subst 13149 13150 13116 13176 13180
mulS 69 1
law 13182
subst 13145 13146 13116 13181 13183
intro 13184
gen 13185
mp 13119 13143 13186
gen 13187
gen 13188
mp 87 13113 13189
intro 13190
* 1105 5
= 13192 1
* 1 18
* 5 1105
= 13195 1
+ 3519 64
+ 7874 7898
= 13198 1
+ 70 64
+ 153 7898
= 13201 4326
spec 66 1 1222
spec 65 5 13203
refl 13200
law 13205
subst 13202 64 59 13204 13206
+ 1 7898
= 13198 13208
spec 65 17 13203
refl 13197
law 13211
subst 13209 3519 70 13210 13212
subst 13199 13200 77 13207 13213
* 5 118
+ 7874 59
= 13215 13216
spec 73 17 7316
spec 13217 5 13218
subst 13196 13197 77 13214 13219
* 1105 1
* 1 1105
= 13221 13222
spec 66 18 1222
spec 13223 1 13224
subst 13193 13194 77 13220 13225
gen 13226
gen 13227
gen 13228
mp 81 13191 13229
intro 13230
* 17 12342
* 17 198
+ 69 13233
= 13232 13234
imp 72 13235
all 13236
* 5 2362
+ 59 13126
= 13238 13239
ind 72
* 17 2364
= 13242 1
= 69 1
+ 59 0
+ 69 0
= 13246 13169
refl 13245
law 13248
subst 13247 0 13126 13138 13249
= 1 13246
add0 59
law 13252
subst 13251 13245 59 13253 13249
subst 13244 13245 13239 13250 13254
= 13242 70
refl 13238
law 13257
subst 13256 2362 1 2368 13258
subst 13243 59 13239 13255 13259
mp 13240 13241 13260
* 117 12356
= 13262 1
* 17 9
s 18
* 117 13265
= 13266 1
+ 68 17
* 117 18
+ 13269 117
= 13270 1
+ 71 17
+ 353 153
+ 13273 117
= 13274 1
+ 70 17
+ 69 13276
+ 153 117
+ 353 13278
+ 353 1
= 13279 13280
* 117 6
= 1 13282
mulS 17 1
law 13284
refl 13233
law 13286
subst 13283 13233 13276 13285 13287
refl 13277
law 13289
subst 13281 13276 13233 13288 13290
+ 13273 1
+ 353 4326
= 13292 13293
+ 7869 5
+ 13295 1
+ 7869 8
= 13296 13297
all 13298
spec 23 69 1222
spec 13299 70 13300
spec 13294 17 13301
subst 13275 13277 13234 13291 13302
= 13270 2583
refl 13268
law 13305
subst 13304 68 71 1222 13306
subst 13271 13272 13234 13303 13307
mulS 17 8
law 13309
subst 13267 13268 13234 13308 13310
= 13262 243
addS 5 1
law 13313
refl 13232
law 13315
subst 13312 12342 9 13314 13316
subst 13263 13264 13234 13311 13317
intro 13318
gen 13319
mp 13237 13261 13320
gen 13321
gen 13322
mp 75 13231 13323
intro 13324
= 13115 11362
imp 65 13326
all 13327
= 13104 48
ind 65
= 13126 1
* 0 5
= 1 13332
spec 49 1 1222
refl 48
law 13335
subst 13333 48 0 13334 13336
subst 13331 0 48 13337 13108
mp 13329 13330 13338
= 13158 1
= 13155 1
+ 64 5
* 6 17
= 1 13343
spec 62 1 1222
spec 61 5 13345
refl 11362
law 13347
subst 13344 11362 13342 13346 13348
= 13155 42
refl 13153
law 13351
subst 13350 59 64 1222 13352
subst 13341 13342 11362 13349 13353
subst 13340 13153 11362 13354 13161
intro 13355
gen 13356
mp 13328 13339 13357
gen 13358
mp 67 13325 13359
intro 13360
* 6 198
+ 13115 198
= 13362 13363
imp 61 13364
all 13365
+ 13104 0
= 11486 13367
ind 61
= 11490 1
+ 13126 0
= 1 13371
add0 13104
law 13373
refl 13367
law 13375
subst 13372 13367 13104 13374 13376
subst 4358 13104 13367 13377 13131
subst 13370 0 13367 13378 11494
mp 13368 13369 13379
* 173 6
= 13381 1
+ 10037 173
= 13383 1
+ 60 6
+ 69 5
+ 13386 173
= 13387 1
+ 60 5
s 13389
+ 13386 17
s 13391
= 13392 1
+ 13153 1
s 13394
+ 13155 5
s 13396
= 13397 1
+ 13153 198
+ 13155 6
= 13400 12344
refl 13399
law 13402
subst 13401 13153 13115 13164 13403
= 1 13400
addS 13153 1
law 13406
subst 13405 13399 13395 13407 13403
subst 13398 13399 13363 13404 13408
= 13392 198
+ 13386 1
+ 13169 5
= 13411 13412
+ 450 1
+ 13280 5
= 13414 13415
all 13416
spec 29 59 1222
spec 13417 1 13418
spec 13413 5 13419
refl 13390
law 13421
subst 13410 13389 13394 13420 13422
subst 13393 13395 13363 13409 13423
addS 60 5
law 13425
subst 13388 13390 13363 13424 13426
= 13383 12348
subst 13428 58 60 1222 11617
subst 13384 13385 13363 13427 13429
mulS 6 1
law 13431
subst 13382 11615 13363 13430 13432
intro 13433
gen 13434
mp 13366 13380 13435
gen 13436
mp 63 13361 13437
intro 13438
* 51 198
= 13440 198
imp 56 13441
all 13442
* 51 0
= 13444 0
ind 56
mul0 51
law 13447
mp 13445 13446 13448
* 51 6
= 13450 1
+ 55 51
+ 773 51
= 13453 1
+ 55 0
s 13455
+ 773 0
s 13457
= 13458 1
s 55
= 774 198
refl 13460
law 13462
subst 13461 55 1 1222 13463
= 13458 198
add0 55
law 13466
refl 13456
law 13468
subst 13465 13455 55 13467 13469
subst 13459 13460 198 13464 13470
addS 55 0
law 13472
subst 13454 13456 198 13471 13473
mulS 51 1
law 13475
subst 13451 13452 198 13474 13476
intro 13477
gen 13478
mp 13443 13449 13479
mp 57 13439 13480
intro 13481
= 7262 1
+ 13104 1
+ 13126 5
= 13485 1
= 13485 13
refl 13484
law 13488
subst 13487 13104 0 13108 13489
subst 13486 2 1 13091 13490
mulS 1 0
law 13492
subst 13483 13484 1 13491 13493
gen 13494
mp 54 13482 13495
intro 13496
* 0 198
= 13498 0
imp 49 13499
all 13500
* 0 0
= 13502 0
ind 49
mul0 0
law 13505
mp 13503 13504 13506
* 0 6
= 13508 1
+ 48 0
+ 13332 0
= 13511 1
add0 48
law 13513
subst 13512 48 0 1222 13514
mulS 0 1
law 13516
subst 13509 13510 0 13515 13517
intro 13518
gen 13519
mp 13501 13507 13520
mp 50 13497 13521
intro 13522
= 118 25
imp 13524 6026
= 133 8
= 132 5
imp 13526 13527
all 13528
spec 40 17 1222
spec 13529 5 13530
spec 13525 1 13531
= 1132 1
spec 14 5 2357
subst 13533 13 8 13534 1222
subst 3300 42 8 13535 2586
mp 36 13532 13536
intro 13537
gen 13538
gen 13539
gen 13540
mp 47 13523 13541
intro 13542
+ 17 198
= 13544 12342
imp 13545 37
imp 38 13546
all 13547
= 2364 2362
imp 13549 109
ind 38
subst 13073 2362 1 2368 1222
subst 2925 2364 1 13552 3434
intro 13553
mp 13550 13551 13554
= 12391 9
inj 25 8
law 13557
+ 117 6
= 13559 1
subst 13560 12342 9 13314 1222
= 1 13559
addS 17 1
law 13563
refl 13544
law 13565
subst 13562 13544 12391 13564 13566
subst 12394 13544 9 13561 13567
mp 13556 13558 13568
mp 36 1222 13569
intro 13570
intro 13571
gen 13572
mp 13548 13555 13573
gen 13574
gen 13575
mp 41 13543 13576
intro 13577
+ 117 18
= 13579 1
+ 1105 5
= 13581 1
+ 3015 1
= 1122 7944
spec 7170 17 7171
spec 13584 1 13585
= 13581 13
refl 19
law 13588
subst 13587 18 3015 3029 13589
subst 13582 13583 31 13586 13590
= 1 13581
+ 1105 1
= 13593 7943
spec 3635 5 3636
spec 13594 1 13595
subst 13592 19 20 13596 13589
subst 13580 19 31 13591 13597
gen 13598
gen 13599
gen 13600
mp 35 13578 13601
intro 13602
+ 17 13
+ 140 17
= 1 13605
spec 3635 1 3636
spec 7169 5 13607
refl 26
law 13609
subst 13606 26 13604 13608 13610
= 13579 118
refl 20
law 13613
subst 13612 8 13 3969 13614
subst 13580 13604 26 13611 13615
subst 13582 20 26 13616 13596
gen 13617
gen 13618
gen 13619
mp 30 13603 13620
intro 13621
+ 18 198
+ 17 12342
= 13623 13624
imp 21 13625
all 13626
+ 8 0
+ 5 2362
= 13628 13629
ind 21
+ 18 0
= 13632 1
= 18 25
= 1 2364
refl 2362
law 13636
subst 13635 2362 1 2368 13637
subst 13634 1 2362 13638 3436
add0 8
law 13640
subst 13633 8 13629 13639 13641
mp 13630 13631 13642
+ 1105 6
= 13644 1
s 19
s 13581
= 13647 1
s 20
s 13579
= 13650 1
+ 17 9
+ 117 13265
= 13653 118
= 1 12356
subst 13655 12342 9 13314 12368
refl 13652
law 13657
subst 13654 9 12342 13656 13658
= 1 13653
addS 17 8
law 13661
subst 13660 13652 13649 13662 13658
subst 13651 13652 13624 13659 13663
= 13647 198
refl 13646
law 13666
subst 13665 19 20 1222 13667
subst 13648 13649 13624 13664 13668
addS 18 1
law 13670
subst 13645 13646 13624 13669 13671
intro 13672
gen 13673
mp 13627 13643 13674
gen 13675
gen 13676
mp 24 13622 13677
intro 13678
= 12342 9779
imp 14 13680
all 13681
= 2362 2
ind 14
= 1 4007
refl 2
law 13686
subst 13685 2 1 13091 13687
subst 4467 1 2 13688 2368
mp 13683 13684 13689
= 13265 1
s 13
= 1 9782
spec 11 1 1222
spec 10 5 13694
subst 13693 9779 13692 13695 9829
= 13265 198
refl 9
law 13698
subst 13697 8 13 1222 13699
subst 13691 13692 9779 13696 13700
subst 12357 9 9779 13701 13314
intro 13702
gen 13703
mp 13682 13690 13704
gen 13705
mp 16 13679 13706
intro 13707
+ 6 198
s 12342
= 13709 13710
imp 10 13711
all 13712
+ 198 0
= 13714 2363
ind 10
+ 6 0
= 13717 1
subst 12298 1 2362 13638 2198
add0 198
law 13720
subst 13718 198 2363 13719 13721
mp 13715 13716 13722
+ 173 6
= 13724 1
s 7
s 9785
= 13727 1
s 9
s 13265
= 13730 198
refl 13729
law 13732
subst 13731 9 12342 13656 13733
= 13727 198
refl 13726
law 13736
subst 13735 7 9 1222 13737
subst 13728 13729 13710 13734 13738
addS 6 1
law 13740
subst 13725 13726 13710 13739 13741
intro 13742
gen 13743
mp 13713 13723 13744
gen 13745
mp 12 13708 13746
intro 13747
+ 0 198
= 13749 198
imp 3 13750
all 13751
+ 0 0
= 13753 0
ind 3
add0 0
law 13756
mp 13754 13755 13757
+ 0 6
= 13759 1
s 2
s 4007
= 13762 198
refl 13761
law 13764
subst 13763 2 1 1222 13765
addS 0 1
law 13767
subst 13760 13761 198 13766 13768
intro 13769
gen 13770
mp 13752 13758 13771
mp 4 13748 13772"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n1 * n6)) = (n0 + (n1 * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → False)) → False)))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n1 * n6)) = (n0 + (n1 * n7)))))) → False) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) ∧ ((n1 = (Nat.succ (Nat.succ 0))) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))))) :=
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
