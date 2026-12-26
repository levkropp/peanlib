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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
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
v n2
* 27 27
v n7
* 29 11
+ 28 30
v n8
* 29 3
+ 32 33
= 31 34
imp 35 7
all 36
imp 37 7
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
* 13 11
+ 29 46
* 13 3
+ 0 48
= 47 49
imp 50 7
all 51
imp 52 7
imp 53 7
all 54
imp 55 7
imp 56 7
+ 1 3
v n4
= 58 59
imp 60 7
all 61
imp 62 7
s 59
+ 64 3
= 65 5
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
v n3
= 58 73
imp 74 7
all 75
imp 76 7
s 73
+ 78 3
= 79 5
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
* 5 59
+ 87 46
+ 29 48
= 88 89
imp 90 7
all 91
imp 92 7
imp 93 7
all 94
imp 95 7
imp 96 7
imp 86 97
imp 98 7
imp 99 7
imp 72 100
imp 101 7
imp 102 7
imp 57 103
imp 104 7
imp 105 7
imp 45 106
imp 107 7
imp 108 7
imp 26 109
imp 110 7
= 79 59
imp 112 7
all 113
imp 114 7
* 1 11
s 116
= 4 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 1
= 27 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
s 29
* 131 11
s 132
= 65 133
imp 134 7
all 135
imp 136 7
* 3 133
+ 138 59
= 27 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 137 144
imp 145 7
s 11
+ 147 3
= 148 32
imp 149 7
all 150
imp 151 7
s 27
+ 153 3
* 78 59
s 155
= 154 156
imp 157 7
all 158
imp 159 7
* 3 156
+ 161 27
= 5 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 160 167
imp 168 7
v n11
= 4 170
imp 171 7
all 172
imp 173 7
v n12
= 12 175
imp 176 7
all 177
imp 178 7
= 3 170
imp 19 180
imp 179 181
all 182
imp 183 7
imp 174 184
imp 185 7
v n13
* 187 11
+ 28 188
v n14
* 187 3
+ 190 191
= 189 192
imp 193 7
all 194
imp 195 7
imp 196 7
all 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
* 175 11
+ 187 204
* 175 3
+ 0 206
= 205 207
imp 208 7
all 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 214 7
= 65 170
imp 216 7
all 217
imp 218 7
imp 219 7
imp 63 220
imp 221 7
= 58 11
imp 223 7
all 224
imp 225 7
= 148 170
imp 227 7
all 228
imp 229 7
imp 230 7
imp 226 231
imp 232 7
* 5 27
+ 234 204
+ 187 206
= 235 236
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
imp 233 244
imp 245 7
imp 246 7
imp 222 247
imp 248 7
imp 249 7
imp 215 250
imp 251 7
imp 252 7
imp 203 253
imp 254 7
imp 255 7
imp 186 256
imp 257 7
v n10
= 65 259
imp 260 7
all 261
imp 262 7
= 148 259
imp 264 7
all 265
imp 266 7
imp 267 7
imp 263 268
imp 269 7
imp 270 7
imp 258 271
imp 272 7
imp 273 7
all 274
imp 275 7
= 3 27
imp 276 277
imp 276 7
imp 279 18
imp 280 7
imp 278 281
imp 282 7
* 27 11
s 284
+ 285 3
s 78
* 287 59
s 288
= 286 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 284
= 5 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
imp 302 7
imp 283 303
imp 304 7
imp 305 7
imp 169 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 311 7
all 312
imp 313 7
imp 152 314
all 315
imp 316 7
imp 146 317
imp 318 7
imp 319 7
imp 130 320
imp 321 7
imp 322 7
all 323
imp 324 7
imp 325 7
all 326
imp 327 7
= 79 133
imp 329 7
all 330
imp 331 7
+ 138 73
= 27 333
imp 334 7
all 335
imp 336 7
imp 337 7
imp 332 338
imp 339 7
s 259
= 65 341
imp 342 7
all 343
imp 344 7
= 148 341
imp 346 7
all 347
imp 348 7
imp 349 7
imp 345 350
imp 351 7
imp 352 7
imp 258 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 277
imp 358 7
imp 360 18
imp 361 7
imp 359 362
imp 363 7
imp 364 303
imp 365 7
imp 366 7
imp 169 367
imp 368 7
imp 369 7
all 370
imp 371 7
imp 372 7
all 373
imp 374 7
imp 152 375
all 376
imp 377 7
imp 340 378
imp 379 7
imp 380 7
imp 130 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 386 7
all 387
imp 388 7
+ 27 46
* 73 29
+ 391 48
= 390 392
imp 393 7
all 394
imp 395 7
imp 396 7
all 397
imp 398 7
imp 389 399
imp 328 400
imp 69 401
imp 115 402
imp 111 403
imp 26 404
all 405
all 406
all 407
all 408
all 409
all 410"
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
= 7 0
imp 263 89
all 264
imp 265 89
s 127
* 267 142
s 268
= 184 269
imp 270 89
all 271
imp 272 89
v n5
* 1 269
+ 275 17
= 274 276
imp 277 89
all 278
imp 279 89
imp 280 89
imp 273 281
imp 282 89
= 17 274
= 1 274
imp 284 285
imp 284 89
= 1 51
imp 287 288
imp 289 89
imp 286 290
imp 291 89
s 69
+ 293 1
s 267
* 295 142
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 69
= 274 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
imp 292 311
imp 312 89
imp 313 89
imp 283 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 266 322
all 323
imp 324 89
imp 262 325
imp 326 89
imp 327 89
imp 262 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
all 336
+ 51 1
= 338 6
imp 339 89
all 340
imp 341 89
all 342
= 338 17
imp 344 89
all 345
imp 346 89
= 338 5
imp 348 89
all 349
imp 350 89
= 338 69
imp 352 89
all 353
imp 354 89
imp 351 355
imp 347 356
all 357
all 358
* 127 1
= 360 17
imp 361 89
all 362
imp 363 89
= 360 69
imp 365 89
all 366
imp 367 89
imp 364 368
all 369
all 370
all 371
imp 188 123
all 373
all 374
= 25 69
imp 376 89
all 377
imp 378 89
imp 351 379
all 380
all 381
= 8 127
imp 383 89
all 384
imp 385 89
= 59 17
imp 387 89
all 388
imp 389 89
imp 386 390
imp 351 391
all 392
imp 136 89
imp 393 394
imp 395 89
imp 396 89
imp 351 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
= 7 267
imp 405 89
all 406
imp 407 89
* 267 1
+ 409 5
= 410 17
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
all 421
* 183 127
s 423
= 7 424
imp 425 89
all 426
imp 427 89
* 424 1
+ 429 5
= 430 142
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
* 1 424
+ 438 5
= 142 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 428 444
imp 445 89
imp 437 446
all 447
all 448
all 449
all 450
imp 446 89
all 452
imp 453 89
all 454
all 455
all 456
imp 351 212
all 458
* 5 5
* 5 460
s 461
= 58 462
imp 463 89
all 464
imp 465 89
imp 351 466
all 467
* 127 17
* 469 59
* 163 70
= 470 471
all 472
all 473
all 474
all 475
= 338 142
imp 477 89
all 478
imp 479 89
= 8 142
imp 481 89
all 482
imp 483 89
= 59 274
imp 485 89
all 486
imp 487 89
imp 484 488
imp 351 489
all 490
= 25 127
imp 492 89
all 493
imp 494 89
= 7 17
imp 496 89
all 497
imp 498 89
* 183 274
s 500
* 501 5
* 267 274
s 503
* 504 1
s 505
= 502 506
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 499 513
imp 495 514
imp 491 515
imp 480 516
all 517
all 518
all 519
all 520
s 70
* 5 522
+ 523 1
* 17 524
s 525
* 293 522
= 526 527
all 528
all 529
all 530
= 59 127
imp 532 89
all 533
imp 534 89
imp 219 535
imp 351 536
all 537
= 7 127
imp 539 89
all 540
imp 541 89
* 6 142
s 543
* 544 1
* 269 17
s 546
= 545 547
imp 548 89
all 549
imp 550 89
imp 542 551
all 552
imp 553 89
all 554
imp 555 89
imp 538 556
imp 347 557
all 558
all 559
s 409
+ 469 5
* 561 562
+ 17 563
* 1 562
+ 565 17
* 566 267
+ 567 5
= 564 568
all 569
all 570
all 571
all 572
* 269 1
= 574 5
imp 575 89
all 576
imp 577 89
+ 274 5
= 579 276
imp 580 89
all 581
imp 582 89
imp 583 89
imp 273 584
imp 585 89
imp 578 586
imp 283 587
all 588
all 589
all 590
all 591
all 592
= 338 127
imp 594 89
all 595
imp 596 89
= 59 142
imp 598 89
all 599
imp 600 89
imp 386 601
imp 351 602
all 603
= 5 276
imp 605 89
all 606
imp 607 89
imp 608 89
imp 273 609
imp 610 89
= 184 274
imp 612 89
all 613
imp 614 89
v n6
* 183 616
s 617
= 7 618
imp 619 89
all 620
imp 621 89
v n7
* 1 618
+ 624 5
= 623 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 622 630
imp 631 89
= 127 625
imp 633 89
all 634
imp 635 89
imp 636 89
imp 622 637
imp 638 89
imp 632 639
imp 615 640
all 641
all 642
imp 643 89
imp 611 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 386 649
imp 604 650
imp 597 651
all 652
all 653
all 654
all 655
imp 446 484
all 657
all 658
all 659
all 660
imp 215 499
all 662
all 663
s 142
+ 665 1
s 274
= 666 667
imp 668 89
all 669
imp 670 89
* 665 5
+ 672 127
= 673 274
* 665 1
+ 675 17
= 676 274
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 267
imp 687 89
all 688
imp 689 89
+ 409 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 410 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 408 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 446 437
all 712
all 713
all 714
all 715
= 7 269
imp 717 89
all 718
imp 719 89
+ 275 5
= 274 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 283 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 632 754
imp 615 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 393 762
imp 351 763
all 764
all 765
all 766
all 767
+ 267 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 616
imp 784 89
all 785
imp 786 89
* 183 623
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 446
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 667 5
s 821
= 666 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 142
= 17 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
= 7 616
imp 836 89
all 837
imp 838 89
= 17 794
= 1 794
imp 840 841
imp 840 89
imp 843 288
imp 844 89
imp 842 845
imp 846 89
imp 847 311
imp 848 89
imp 849 89
imp 283 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 839 858
all 859
imp 860 89
imp 835 861
imp 862 89
imp 863 89
imp 262 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
= 17 127
= 1 127
imp 873 874
imp 873 89
imp 876 288
imp 877 89
imp 875 878
imp 879 89
* 142 127
s 881
+ 882 1
s 667
* 884 5
s 885
= 883 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 881
= 17 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
s 616
= 7 900
imp 901 89
all 902
imp 903 89
imp 904 858
all 905
imp 906 89
imp 899 907
imp 908 89
imp 909 89
imp 262 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 880 918
imp 872 919
all 920
all 921
all 922
all 923
= 7 274
imp 925 89
all 926
imp 927 89
= 17 623
= 1 623
imp 929 930
imp 929 89
imp 932 288
imp 933 89
imp 931 934
imp 935 89
imp 936 311
imp 937 89
imp 938 89
imp 283 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 928 947
all 948
imp 949 89
imp 783 950
imp 951 89
imp 952 89
imp 262 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
all 964
all 965
= 769 249
imp 967 89
all 968
imp 969 89
+ 254 127
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
= 17 616
= 1 616
imp 979 980
imp 979 89
imp 982 288
imp 983 89
imp 981 984
imp 985 89
imp 986 311
imp 987 89
imp 988 89
imp 283 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 266 997
all 998
imp 999 89
imp 978 1000
imp 1001 89
imp 1002 89
imp 262 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 288
all 1012
all 1013
s 665
* 1015 5
s 1016
= 769 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 127
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
= 7 667
imp 1031 89
all 1032
imp 1033 89
imp 1034 947
all 1035
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 262 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
* 900 5
s 1049
= 666 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 142
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
= 7 623
imp 1064 89
all 1065
imp 1066 89
v n9
= 17 1068
= 1 1068
imp 1069 1070
imp 1069 89
imp 1072 288
imp 1073 89
imp 1071 1074
imp 1075 89
imp 1076 311
imp 1077 89
imp 1078 89
imp 283 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1067 1087
all 1088
imp 1089 89
imp 1063 1090
imp 1091 89
imp 1092 89
imp 262 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
= 127 142
= 1 142
imp 1102 1103
imp 1102 89
imp 1105 288
imp 1106 89
imp 1104 1107
imp 1108 89
= 17 59
imp 1110 89
imp 1109 1111
imp 1112 89
imp 1113 89
imp 1101 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1048 1122
all 1123
all 1124
all 1125
= 769 17
imp 1127 89
all 1128
imp 1129 89
= 1 17
imp 1130 1131
imp 1130 89
imp 1133 288
imp 1134 89
imp 1132 1135
imp 1136 89
imp 961 1137
all 1138
all 1139
all 1140
= 247 1068
imp 1142 89
all 1143
imp 1144 89
v n10
= 59 1146
imp 1147 89
all 1148
imp 1149 89
imp 288 89
imp 1151 1070
imp 1150 1152
all 1153
imp 1154 89
imp 1145 1155
imp 1156 89
* 17 17
v n11
* 1159 5
+ 1158 1160
v n12
* 1159 1
+ 1162 1163
= 1161 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
* 1146 5
+ 1159 1176
* 1146 1
+ 0 1178
= 1177 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
= 666 1068
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 480 1192
imp 1193 89
= 7 1068
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 351 1199
imp 1200 89
* 274 17
+ 1202 1176
+ 1159 1178
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1201 1212
imp 1213 89
imp 1214 89
imp 1194 1215
imp 1216 89
imp 1217 89
imp 1187 1218
imp 1219 89
imp 1220 89
imp 1175 1221
imp 1222 89
imp 1223 89
imp 1157 1224
imp 1225 89
= 666 794
imp 1227 89
all 1228
imp 1229 89
= 7 794
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1230 1235
imp 1236 89
imp 1237 89
imp 1226 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 1131
imp 1243 89
imp 1245 288
imp 1246 89
imp 1244 1247
imp 1248 89
imp 1249 311
imp 1250 89
imp 1251 89
imp 283 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 266 1260
all 1261
imp 1262 89
imp 978 1263
imp 1264 89
imp 1265 89
imp 262 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 288
all 1275
all 1276
all 1277
all 1278
= 247 1146
imp 1280 89
all 1281
imp 1282 89
= 59 1159
imp 1284 89
all 1285
imp 1286 89
= 1 1146
imp 1151 1288
imp 1287 1289
all 1290
imp 1291 89
imp 1283 1292
imp 1293 89
* 1162 5
+ 1158 1295
v n13
* 1162 1
+ 1297 1298
= 1296 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
+ 1162 1160
+ 0 1163
= 1311 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
= 666 1146
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 480 1325
imp 1326 89
= 7 1146
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 351 1332
imp 1333 89
+ 1202 1160
= 1335 1164
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1334 1343
imp 1344 89
imp 1345 89
imp 1327 1346
imp 1347 89
imp 1348 89
imp 1320 1349
imp 1350 89
imp 1351 89
imp 1310 1352
imp 1353 89
imp 1354 89
imp 1294 1355
imp 1356 89
imp 1191 1199
imp 1358 89
imp 1359 89
imp 1357 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 1131
imp 1365 89
imp 1367 288
imp 1368 89
imp 1366 1369
imp 1370 89
imp 1371 311
imp 1372 89
imp 1373 89
imp 283 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1034 1382
all 1383
imp 1384 89
imp 1030 1385
imp 1386 89
imp 1387 89
imp 262 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
= 247 1162
imp 1397 89
all 1398
imp 1399 89
= 59 1297
imp 1401 89
all 1402
imp 1403 89
= 1 1162
imp 1151 1405
imp 1404 1406
all 1407
imp 1408 89
imp 1400 1409
imp 1410 89
v n14
* 1412 5
+ 1158 1413
v n15
* 1412 1
+ 1415 1416
= 1414 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
* 1297 5
+ 1412 1429
* 1297 1
+ 0 1431
= 1430 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
= 666 1162
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 480 1445
imp 1446 89
= 7 1162
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 351 1452
imp 1453 89
+ 1202 1429
+ 1412 1431
= 1455 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1454 1464
imp 1465 89
imp 1466 89
imp 1447 1467
imp 1468 89
imp 1469 89
imp 1440 1470
imp 1471 89
imp 1472 89
imp 1428 1473
imp 1474 89
imp 1475 89
imp 1411 1476
imp 1477 89
= 666 1159
imp 1479 89
all 1480
imp 1481 89
= 7 1159
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1482 1487
imp 1488 89
imp 1489 89
imp 1478 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 1131
imp 1495 89
imp 1497 288
imp 1498 89
imp 1496 1499
imp 1500 89
imp 1501 311
imp 1502 89
imp 1503 89
imp 283 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1067 1512
all 1513
imp 1514 89
imp 1063 1515
imp 1516 89
imp 1517 89
imp 262 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 247 623
imp 1527 89
all 1528
imp 1529 89
= 59 794
imp 1531 89
all 1532
imp 1533 89
imp 1151 930
imp 1534 1535
all 1536
imp 1537 89
imp 1530 1538
imp 1539 89
* 1068 5
+ 1158 1541
* 1068 1
+ 1146 1543
= 1542 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
* 794 5
+ 1068 1556
* 794 1
+ 0 1558
= 1557 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
= 338 274
imp 1568 89
all 1569
imp 1570 89
+ 667 1
= 1572 623
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1067 89
imp 351 1580
imp 1581 89
* 616 17
+ 1583 1556
+ 1068 1558
= 1584 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1582 1593
imp 1594 89
imp 1595 89
imp 1579 1596
imp 1597 89
imp 1598 89
imp 1567 1599
imp 1600 89
imp 1601 89
imp 1555 1602
imp 1603 89
imp 1604 89
imp 1540 1605
imp 1606 89
= 1572 616
imp 1608 89
all 1609
imp 1610 89
imp 839 89
imp 1611 1612
imp 1613 89
imp 1614 89
imp 1607 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 874
imp 1620 89
imp 1622 288
imp 1623 89
imp 1621 1624
imp 1625 89
imp 1626 1111
imp 1627 89
imp 1628 89
imp 1526 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1396 1637
all 1638
all 1639
all 1640
all 1641
all 1642
= 70 5
imp 1644 89
all 1645
imp 1646 89
imp 207 123
imp 1647 1648
all 1649
all 1650
imp 231 89
all 1652
imp 1653 89
imp 1654 206
all 1655
= 360 18
imp 1657 89
all 1658
imp 1659 89
= 360 5
imp 1661 89
all 1662
imp 1663 89
imp 1660 1664
imp 364 1665
all 1666
all 1667
all 1668
imp 1660 364
imp 1664 1670
all 1671
all 1672
all 1673
+ 17 163
+ 0 360
= 1675 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 1647
all 1684
all 1685
+ 17 142
* 274 5
+ 1687 1688
+ 17 127
* 274 1
+ 1690 1691
= 1689 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
+ 142 1688
+ 127 1691
= 1700 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1699 1708
all 1709
all 1710
all 1711
all 1712
* 142 5
+ 127 1714
* 142 1
+ 17 1716
= 1715 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
+ 17 1714
+ 127 1716
= 1725 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1724 1733
all 1734
all 1735
all 1736
imp 1708 1699
all 1738
all 1739
all 1740
all 1741
imp 1647 1683
all 1743
all 1744
+ 127 17
+ 1746 1716
= 1715 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 1664
imp 1664 1754
imp 1756 89
imp 1755 1757
imp 1758 89
all 1759
all 1760
all 1761
+ 1690 1
= 1763 5
imp 1764 89
all 1765
imp 1766 89
imp 201 1767
imp 1724 1768
all 1769
all 1770
all 1771
+ 5 127
= 184 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 123
imp 1724 1778
all 1779
all 1780
all 1781
= 184 127
imp 1783 89
all 1784
imp 1785 89
imp 542 119
imp 1786 1787
imp 1724 1788
all 1789
all 1790
all 1791
= 1716 5
imp 1793 89
all 1794
imp 1795 89
imp 1708 1796
imp 1796 1708
imp 1798 89
imp 1797 1799
imp 1800 89
imp 120 1801
all 1802
all 1803
all 1804
all 1805
* 127 274
* 616 5
+ 1807 1808
* 127 142
* 616 1
+ 1810 1811
= 1809 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
= 1811 163
imp 1820 89
all 1821
imp 1822 89
imp 1823 1647
all 1824
+ 274 69
+ 142 70
= 1826 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1825 1834
imp 1819 1835
all 1836
all 1837
all 1838
all 1839
all 1840
imp 390 390
imp 102 1842
all 1843
imp 1844 89
imp 92 1845
imp 1846 89
imp 1847 89
imp 102 1848
imp 1849 89
all 1850
+ 69 1
= 1852 127
imp 1853 89
imp 542 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 351 1862
all 1863
all 1864
= 17 0
imp 1866 874
+ 360 5
= 1868 142
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 542 1873
imp 1874 89
imp 597 1875
imp 1876 89
imp 1867 1877
imp 1878 89
imp 1856 1879
all 1880
all 1881
all 1882
all 1883
= 5 0
imp 1885 1131
+ 70 5
= 1887 127
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 499 1892
imp 1893 89
imp 347 1894
imp 1895 89
imp 1886 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
all 1901
all 1902
imp 535 390
imp 601 1904
all 1905
imp 1906 89
imp 390 1907
imp 1908 89
imp 1909 89
imp 535 1910
imp 1911 89
imp 601 390
imp 535 1913
all 1914
imp 1915 89
imp 535 1916
imp 1917 89
imp 1918 89
imp 390 1919
imp 1920 89
imp 1912 1921
all 1922
all 1923
all 1924
+ 127 1688
+ 17 1691
= 1926 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
= 1700 1927
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1934 1941
imp 1708 1942
all 1943
all 1944
all 1945
all 1946
= 1716 127
imp 1948 89
all 1949
imp 1950 89
imp 1724 1934
imp 1951 1952
all 1953
all 1954
all 1955
all 1956
imp 488 390
imp 601 1958
all 1959
imp 1960 89
imp 601 1961
imp 1962 89
imp 1963 89
imp 535 1964
imp 1965 89
imp 535 1958
all 1967
imp 1968 89
imp 601 1969
imp 1970 89
imp 1971 89
imp 390 1972
imp 1973 89
imp 1966 1974
imp 1708 1975
all 1976
all 1977
all 1978
all 1979
imp 1866 1885
= 7 142
imp 1982 89
all 1983
imp 1984 89
+ 469 1
= 1986 142
imp 1987 89
imp 1985 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 597 1993
imp 1994 89
imp 1981 1995
imp 1996 89
imp 1856 1997
all 1998
all 1999
all 2000
all 2001
imp 1885 206
imp 347 1859
imp 2004 89
imp 2003 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
all 2010
all 2011
= 769 274
imp 2013 89
all 2014
imp 2015 89
+ 881 17
= 2017 274
imp 2018 89
imp 2016 2019
imp 2020 89
+ 1714 1
= 2022 274
imp 2023 89
imp 928 2024
imp 2025 89
= 127 5
= 17 1
imp 2028 89
imp 2027 2029
imp 2030 89
imp 2026 2031
imp 2021 2032
all 2033
all 2034
all 2035
all 2036
all 2037
all 2038
imp 1879 1856
imp 1997 2040
imp 597 2041
all 2042
all 2043
all 2044
all 2045
imp 1879 1853
imp 1997 2047
all 2048
all 2049
all 2050
all 2051
+ 142 360
= 1675 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 1898 2060
all 2061
all 2062
all 2063
= 127 0
= 5 17
imp 2065 2066
= 184 142
imp 2068 89
all 2069
imp 2070 89
+ 1716 17
= 2072 127
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
imp 480 2079
imp 2080 89
imp 2067 2081
imp 2082 89
imp 488 1913
all 2084
imp 2085 89
imp 535 2086
imp 2087 89
imp 2088 89
imp 601 2089
imp 2090 89
imp 1974 2091
imp 2083 2092
all 2093
all 2094
all 2095
all 2096
imp 1912 89
all 2098
imp 2099 89
imp 495 2100
all 2101
all 2102
all 2103
all 2100
all 2105
imp 1647 1664
imp 364 2107
all 2108
all 2109
all 2110
* 469 1
= 2112 163
imp 2113 89
all 2114
imp 2115 89
imp 1647 2116
all 2117
all 2118
all 2119
imp 1866 89
imp 2116 1647
imp 2121 2122
all 2123
all 2124
all 2125
= 360 274
imp 2127 89
all 2128
imp 2129 89
= 360 142
imp 2131 89
all 2132
imp 2133 89
= 59 616
imp 2135 89
all 2136
imp 2137 89
imp 488 601
imp 2138 2139
all 2140
imp 2141 89
imp 2134 2142
imp 2143 89
imp 2144 89
imp 2130 2145
imp 2146 89
* 17 274
= 59 2148
imp 2149 89
all 2150
imp 2151 89
* 17 142
= 59 2153
imp 2154 89
all 2155
imp 2156 89
* 17 127
= 59 2158
imp 2159 89
all 2160
imp 2161 89
imp 2157 2162
imp 2152 2163
imp 2147 2164
all 2165
all 2166
all 2167
all 2168
all 2169
imp 119 1647
all 2171
all 2172
imp 390 288
imp 535 2174
all 2175
= 55 17
imp 2177 89
all 2178
imp 2179 89
= 59 51
imp 2181 89
all 2182
imp 2183 89
imp 390 2184
imp 535 2185
all 2186
imp 2187 89
imp 97 2188
imp 2189 89
imp 2190 89
imp 2180 2191
imp 2192 89
imp 2176 2193
all 2194
all 2195
imp 535 288
imp 390 2197
all 2198
= 59 469
imp 2200 89
all 2201
imp 2202 89
imp 2203 535
imp 535 2203
imp 2205 89
imp 2204 2206
imp 2207 89
imp 2199 2208
all 2209
all 2210
all 2211
imp 488 2174
all 2213
+ 2153 1688
+ 2158 1691
= 2215 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 1708
imp 2214 2224
all 2225
all 2226
all 2227
all 2228
imp 1885 89
= 247 5
imp 2231 89
all 2232
imp 2233 89
= 1 5
imp 1151 2235
imp 390 2236
all 2237
imp 2238 89
imp 2234 2239
imp 2240 89
imp 2241 2199
imp 201 2242
imp 2230 2243
all 2244
all 2245
= 247 142
imp 2247 89
all 2248
imp 2249 89
imp 1151 1103
imp 488 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
+ 1158 1808
+ 623 1811
= 2257 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
+ 616 1688
+ 0 1691
= 2270 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
= 769 142
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 597 2284
imp 2285 89
imp 2071 89
imp 347 2287
imp 2288 89
+ 881 1688
+ 616 1691
= 2290 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2289 2299
imp 2300 89
imp 2301 89
imp 2286 2302
imp 2303 89
imp 2304 89
imp 2279 2305
imp 2306 89
imp 2307 89
imp 2269 2308
imp 2309 89
imp 2310 89
imp 2256 2311
imp 2312 89
imp 1985 89
imp 351 2314
imp 2315 89
+ 161 1688
= 2317 2291
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2316 2325
imp 2326 89
imp 2327 89
imp 2286 2328
imp 2329 89
imp 2330 89
imp 2279 2331
imp 2332 89
imp 2333 89
imp 2269 2334
imp 2335 89
imp 2336 89
imp 2256 2337
imp 2338 89
imp 2339 119
imp 2313 2340
all 2341
all 2342
all 2343
all 2344
all 2345
= 247 127
imp 2347 89
all 2348
imp 2349 89
imp 1151 874
imp 601 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
+ 1158 1688
= 2357 2291
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
+ 274 1714
+ 0 1716
= 2369 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 1786 89
imp 347 2379
imp 2380 89
imp 542 89
imp 351 2382
imp 2383 89
+ 469 1714
+ 274 1716
= 2385 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2384 2394
imp 2395 89
imp 2396 89
imp 2381 2397
imp 2398 89
imp 2399 89
imp 2378 2400
imp 2401 89
imp 2402 89
imp 2368 2403
imp 2404 89
imp 2405 89
imp 2356 2406
imp 2407 89
+ 2158 1714
= 2409 2386
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2381 2417
imp 2418 89
imp 2419 89
imp 2384 2420
imp 2421 89
imp 2422 89
imp 2378 2423
imp 2424 89
imp 2425 89
imp 2368 2426
imp 2427 89
imp 2428 89
imp 2356 2429
imp 2430 89
imp 2408 2431
all 2432
all 2433
all 2434
all 2435
imp 1131 89
imp 2235 89
= 247 274
imp 2439 89
all 2440
imp 2441 89
imp 1151 285
imp 2138 2443
all 2444
imp 2445 89
imp 2442 2446
imp 2447 89
* 623 5
+ 1158 2449
* 623 1
+ 794 2451
= 2450 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
+ 623 1808
+ 0 1811
= 2464 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 615 89
imp 347 2474
imp 2475 89
imp 928 89
imp 351 2477
imp 2478 89
+ 469 1808
= 2480 2258
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2479 2488
imp 2489 89
imp 2490 89
imp 2476 2491
imp 2492 89
imp 2493 89
imp 2473 2494
imp 2495 89
imp 2496 89
imp 2463 2497
imp 2498 89
imp 2499 89
imp 2448 2500
imp 2501 89
= 184 665
imp 2503 89
all 2504
imp 2505 89
= 7 665
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2506 2511
imp 2512 89
imp 2513 89
imp 2502 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2071 2314
imp 2520 89
imp 2521 89
imp 2502 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2519 2527
imp 2438 2528
imp 2437 2529
imp 1786 2530
imp 2313 2531
imp 2256 2532
all 2533
all 2534
all 2535
all 2536
all 2537
+ 469 1688
= 2539 2291
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2316 2547
imp 2548 89
imp 2549 89
imp 2289 2550
imp 2551 89
imp 2552 89
imp 2279 2553
imp 2554 89
imp 2555 89
imp 2269 2556
imp 2557 89
imp 2558 89
imp 2256 2559
imp 2560 89
imp 1786 2382
imp 2562 89
imp 2563 89
imp 2561 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 408 89
imp 690 2570
imp 2571 89
imp 2572 89
imp 2561 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2569 2578
all 2579
all 2580
all 2581
all 2582
imp 2569 89
imp 499 2584
imp 2408 2585
all 2586
all 2587
all 2588
all 2589
= 769 127
imp 2591 89
all 2592
imp 2593 89
imp 2594 2382
imp 2595 89
imp 2596 89
imp 2339 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 499 2603
imp 2408 2604
all 2605
all 2606
all 2607
all 2608
= 247 794
imp 2610 89
all 2611
imp 2612 89
= 59 1068
imp 2614 89
all 2615
imp 2616 89
imp 1151 841
imp 2617 2618
all 2619
imp 2620 89
imp 2613 2621
imp 2622 89
+ 1158 1176
= 2624 1204
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
+ 1146 1541
+ 0 1543
= 2636 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
= 338 623
imp 2646 89
all 2647
imp 2648 89
s 623
+ 2650 1
= 2651 794
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
= 338 616
imp 2659 89
all 2660
imp 2661 89
+ 900 1
= 2663 794
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
* 794 623
+ 2671 1541
= 2672 1544
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2670 2680
imp 2681 89
imp 2682 89
imp 2658 2683
imp 2684 89
imp 2685 89
imp 2645 2686
imp 2687 89
imp 2688 89
imp 2635 2689
imp 2690 89
imp 2691 89
imp 2623 2692
imp 2693 89
= 2663 623
imp 2695 89
all 2696
imp 2697 89
= 2663 1068
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2662 2703
imp 2704 89
* 623 17
+ 2706 1176
= 2707 1204
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 1201 2715
imp 2716 89
imp 2717 89
imp 2705 2718
imp 2719 89
imp 2720 89
imp 1187 2721
imp 2722 89
imp 2723 89
imp 1175 2724
imp 2725 89
imp 2726 89
imp 1157 2727
imp 2728 89
imp 2667 1235
imp 2730 89
imp 2731 89
imp 2729 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 1102
imp 2737 89
= 127 51
imp 2739 2740
imp 2741 89
imp 2738 2742
imp 2743 89
s 794
= 2663 2745
imp 2746 89
all 2747
imp 2748 89
= 7 2745
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2749 2754
imp 2755 89
imp 2756 89
imp 2729 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 17 142
imp 2762 2763
imp 2762 89
= 17 51
imp 2765 2766
imp 2767 89
imp 2764 2768
imp 2769 89
= 142 274
= 5 274
imp 2771 2772
imp 2771 89
= 5 51
imp 2774 2775
imp 2776 89
imp 2773 2777
imp 2778 89
= 142 616
imp 2780 980
imp 2780 89
imp 2782 288
imp 2783 89
imp 2781 2784
imp 2785 89
* 163 1
= 17 2787
imp 2786 2788
imp 2779 2789
imp 2770 2790
imp 2744 2791
imp 2698 2792
imp 2694 2793
imp 2623 2794
all 2795
all 2796
all 2797
all 2798
all 2799
all 2800
all 2801
all 2802
all 2803
* 2650 5
s 2805
= 2663 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 616
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
= 247 1412
imp 2820 89
all 2821
imp 2822 89
= 59 1415
imp 2824 89
all 2825
imp 2826 89
= 1 1412
imp 1151 2828
imp 2827 2829
all 2830
imp 2831 89
imp 2823 2832
imp 2833 89
v n16
* 2835 5
+ 1158 2836
v n17
* 2835 1
+ 2838 2839
= 2837 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
* 1415 5
+ 2835 2852
* 1415 1
+ 0 2854
= 2853 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
= 666 1412
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 480 2868
imp 2869 89
= 7 1412
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 351 2875
imp 2876 89
+ 1202 2852
+ 2835 2854
= 2878 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2877 2887
imp 2888 89
imp 2889 89
imp 2870 2890
imp 2891 89
imp 2892 89
imp 2863 2893
imp 2894 89
imp 2895 89
imp 2851 2896
imp 2897 89
imp 2898 89
imp 2834 2899
imp 2900 89
= 666 1297
imp 2902 89
all 2903
imp 2904 89
= 7 1297
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2905 2910
imp 2911 89
imp 2912 89
imp 2901 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 1131
imp 2918 89
imp 2920 288
imp 2921 89
imp 2919 2922
imp 2923 89
imp 2924 311
imp 2925 89
imp 2926 89
imp 283 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 1234 2935
all 2936
imp 2937 89
imp 2819 2938
imp 2939 89
imp 2940 89
imp 262 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 1572 2806
imp 2950 89
all 2951
imp 2952 89
+ 2811 274
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
s 1297
= 666 2962
imp 2963 89
all 2964
imp 2965 89
= 7 2962
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2966 2971
imp 2972 89
imp 2973 89
imp 2901 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 1131
imp 2979 89
imp 2981 288
imp 2982 89
imp 2980 2983
imp 2984 89
imp 2985 311
imp 2986 89
imp 2987 89
imp 283 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 1234 2996
all 2997
imp 2998 89
imp 2961 2999
imp 3000 89
imp 3001 89
imp 262 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
= 666 2806
imp 3011 89
all 3012
imp 3013 89
+ 2811 142
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
= 17 1146
imp 3023 1288
imp 3023 89
imp 3025 288
imp 3026 89
imp 3024 3027
imp 3028 89
imp 3029 311
imp 3030 89
imp 3031 89
imp 283 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 1234 3040
all 3041
imp 3042 89
imp 3022 3043
imp 3044 89
imp 3045 89
imp 262 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
= 769 2806
imp 3055 89
all 3056
imp 3057 89
+ 2811 127
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
= 17 1159
= 1 1159
imp 3067 3068
imp 3067 89
imp 3070 288
imp 3071 89
imp 3069 3072
imp 3073 89
imp 3074 311
imp 3075 89
imp 3076 89
imp 283 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 1234 3085
all 3086
imp 3087 89
imp 3066 3088
imp 3089 89
imp 3090 89
imp 262 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 2788
imp 3054 3100
imp 3010 3101
imp 2949 3102
all 3103
all 3104
all 3105
all 3106
all 3107
imp 499 3108
imp 2408 3109
imp 2356 3110
all 3111
all 3112
all 3113
all 3114
imp 1708 2223
all 3116
all 3117
all 3118
all 3119
* 2745 5
s 3121
= 769 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 127
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
imp 1198 858
all 3136
imp 3137 89
imp 3135 3138
imp 3139 89
imp 3140 89
imp 262 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 928 1087
all 3152
imp 3153 89
imp 783 3154
imp 3155 89
imp 3156 89
imp 262 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
hyp
spec 965 17 3169
spec 3168 142 3170
+ 127 2449
* 142 794
+ 3173 2451
= 3172 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
s 1068
* 3182 5
s 3183
= 769 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 127
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
imp 1331 3040
all 3198
imp 3199 89
imp 3197 3200
imp 3201 89
imp 3202 89
imp 262 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 928 3085
all 3214
imp 3215 89
imp 783 3216
imp 3217 89
imp 3218 89
imp 262 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
spec 965 142 3169
spec 3230 274 3231
+ 142 1556
* 274 1068
+ 3234 1558
= 3233 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
+ 274 1541
+ 17 1543
= 3243 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
* 127 623
refl 3252
law 3253
+ 17 1541
* 616 1146
+ 3256 1543
= 3255 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
* 274 142
* 127 3265
* 616 274
* 142 3267
= 3268 1
= 666 3184
imp 3270 89
all 3271
imp 3272 89
+ 3189 142
= 17 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 1331 1087
all 3282
imp 3283 89
imp 3281 3284
imp 3285 89
imp 3286 89
imp 262 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
= 1572 3184
imp 3296 89
all 3297
imp 3298 89
+ 3189 274
= 17 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3299 3305
imp 3306 89
= 247 1297
imp 3308 89
all 3309
imp 3310 89
= 59 1412
imp 3312 89
all 3313
imp 3314 89
= 1 1297
imp 1151 3316
imp 3315 3317
all 3318
imp 3319 89
imp 3311 3320
imp 3321 89
+ 1158 2852
= 3323 2879
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
+ 1415 1413
+ 0 1416
= 3335 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 2905 89
imp 480 3345
imp 3346 89
imp 351 2910
imp 3348 89
+ 1202 1413
= 3350 1417
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3349 3358
imp 3359 89
imp 3360 89
imp 3347 3361
imp 3362 89
imp 3363 89
imp 3344 3364
imp 3365 89
imp 3366 89
imp 3334 3367
imp 3368 89
imp 3369 89
imp 3322 3370
imp 3371 89
s 1162
= 666 3373
imp 3374 89
all 3375
imp 3376 89
= 7 3373
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3377 3382
imp 3383 89
imp 3384 89
imp 3372 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 1131
imp 3390 89
imp 3392 288
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 311
imp 3397 89
imp 3398 89
imp 283 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 1331 3407
all 3408
imp 3409 89
imp 3307 3410
imp 3411 89
imp 3412 89
imp 262 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 2663 3184
imp 3422 89
all 3423
imp 3424 89
+ 3189 616
= 17 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
imp 1444 1452
imp 3434 89
imp 3435 89
imp 3372 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 1131
imp 3441 89
imp 3443 288
imp 3444 89
imp 3442 3445
imp 3446 89
imp 3447 311
imp 3448 89
imp 3449 89
imp 283 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 1331 3458
all 3459
imp 3460 89
imp 3433 3461
imp 3462 89
imp 3463 89
imp 262 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
s 1146
* 3473 5
s 3474
= 2651 3475
imp 3476 89
all 3477
imp 3478 89
* 1 3475
+ 3480 623
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3479 3486
imp 3487 89
imp 1486 2935
all 3489
imp 3490 89
imp 3488 3491
imp 3492 89
imp 3493 89
imp 262 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
= 2663 3475
imp 3503 89
all 3504
imp 3505 89
+ 3480 616
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 1486 2996
all 3515
imp 3516 89
imp 3514 3517
imp 3518 89
imp 3519 89
imp 262 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 1572 3475
imp 3529 89
all 3530
imp 3531 89
+ 3480 274
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 1486 3040
all 3541
imp 3542 89
imp 3540 3543
imp 3544 89
imp 3545 89
imp 262 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
= 769 3475
imp 3555 89
all 3556
imp 3557 89
+ 3480 127
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 1486 3085
all 3567
imp 3568 89
imp 3566 3569
imp 3570 89
imp 3571 89
imp 262 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
* 161 1
= 127 3581
imp 3580 3582
imp 3554 3583
imp 3528 3584
imp 3502 3585
+ 2745 1
s 1159
* 3588 5
s 3589
= 3587 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 794
= 17 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
= 247 1415
imp 3604 89
all 3605
imp 3606 89
= 59 2835
imp 3608 89
all 3609
imp 3610 89
= 1 1415
imp 1151 3612
imp 3611 3613
all 3614
imp 3615 89
imp 3607 3616
imp 3617 89
* 2838 5
+ 1158 3619
v n18
* 2838 1
+ 3621 3622
= 3620 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
+ 2838 2836
+ 0 2839
= 3635 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
= 666 1415
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 480 3649
imp 3650 89
= 7 1415
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 351 3656
imp 3657 89
+ 1202 2836
= 3659 2840
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3658 3667
imp 3668 89
imp 3669 89
imp 3651 3670
imp 3671 89
imp 3672 89
imp 3644 3673
imp 3674 89
imp 3675 89
imp 3634 3676
imp 3677 89
imp 3678 89
imp 3618 3679
imp 3680 89
imp 2867 2875
imp 3682 89
imp 3683 89
imp 3681 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 1131
imp 3689 89
imp 3691 288
imp 3692 89
imp 3690 3693
imp 3694 89
imp 3695 311
imp 3696 89
imp 3697 89
imp 283 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 1451 3706
all 3707
imp 3708 89
imp 3603 3709
imp 3710 89
imp 3711 89
imp 262 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 2651 3590
imp 3721 89
all 3722
imp 3723 89
+ 3595 623
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
s 1412
= 666 3733
imp 3734 89
all 3735
imp 3736 89
= 7 3733
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3737 3742
imp 3743 89
imp 3744 89
imp 3681 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 1131
imp 3750 89
imp 3752 288
imp 3753 89
imp 3751 3754
imp 3755 89
imp 3756 311
imp 3757 89
imp 3758 89
imp 283 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 1451 3767
all 3768
imp 3769 89
imp 3732 3770
imp 3771 89
imp 3772 89
imp 262 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
= 666 3590
imp 3782 89
all 3783
imp 3784 89
+ 3595 142
= 17 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
imp 1451 3085
all 3794
imp 3795 89
imp 3793 3796
imp 3797 89
imp 3798 89
imp 262 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
= 769 3590
imp 3808 89
all 3809
imp 3810 89
+ 3595 127
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3811 3817
imp 3818 89
= 17 1162
imp 3820 1405
imp 3820 89
imp 3822 288
imp 3823 89
imp 3821 3824
imp 3825 89
imp 3826 311
imp 3827 89
imp 3828 89
imp 283 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 1451 3837
all 3838
imp 3839 89
imp 3819 3840
imp 3841 89
imp 3842 89
imp 262 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
* 1688 1
= 142 3852
imp 3851 3853
imp 3807 3854
imp 3781 3855
imp 3720 3856
all 3857
+ 3182 1
* 3373 5
s 3860
= 3859 3861
imp 3862 89
all 3863
imp 3864 89
* 1 3861
+ 3866 1068
= 17 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3865 3872
imp 3873 89
= 247 2835
imp 3875 89
all 3876
imp 3877 89
= 59 2838
imp 3879 89
all 3880
imp 3881 89
= 1 2835
imp 1151 3883
imp 3882 3884
all 3885
imp 3886 89
imp 3878 3887
imp 3888 89
* 3621 5
+ 1158 3890
v n19
* 3621 1
+ 3892 3893
= 3891 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
+ 3621 3619
+ 0 3622
= 3906 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
= 666 2835
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 480 3920
imp 3921 89
= 7 2835
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 351 3927
imp 3928 89
+ 1202 3619
= 3930 3623
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3929 3938
imp 3939 89
imp 3940 89
imp 3922 3941
imp 3942 89
imp 3943 89
imp 3915 3944
imp 3945 89
imp 3946 89
imp 3905 3947
imp 3948 89
imp 3949 89
imp 3889 3950
imp 3951 89
imp 3648 3656
imp 3953 89
imp 3954 89
imp 3952 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 1131
imp 3960 89
imp 3962 288
imp 3963 89
imp 3961 3964
imp 3965 89
imp 3966 311
imp 3967 89
imp 3968 89
imp 283 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 2909 3977
all 3978
imp 3979 89
imp 3874 3980
imp 3981 89
imp 3982 89
imp 262 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
= 1572 3861
imp 3992 89
all 3993
imp 3994 89
+ 3866 274
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
s 1415
= 666 4004
imp 4005 89
all 4006
imp 4007 89
= 7 4004
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4008 4013
imp 4014 89
imp 4015 89
imp 3952 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 1131
imp 4021 89
imp 4023 288
imp 4024 89
imp 4022 4025
imp 4026 89
imp 4027 311
imp 4028 89
imp 4029 89
imp 283 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 2909 4038
all 4039
imp 4040 89
imp 4003 4041
imp 4042 89
imp 4043 89
imp 262 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
= 666 3861
imp 4053 89
all 4054
imp 4055 89
+ 3866 142
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 2909 3837
all 4065
imp 4066 89
imp 4064 4067
imp 4068 89
imp 4069 89
imp 262 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 769 3861
imp 4079 89
all 4080
imp 4081 89
+ 3866 127
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
= 17 1297
imp 4091 3316
imp 4091 89
imp 4093 288
imp 4094 89
imp 4092 4095
imp 4096 89
imp 4097 311
imp 4098 89
imp 4099 89
imp 283 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 2909 4108
all 4109
imp 4110 89
imp 4090 4111
imp 4112 89
imp 4113 89
imp 262 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
* 1808 1
= 17 4123
imp 4122 4124
imp 4078 4125
imp 4052 4126
imp 3991 4127
all 4128
all 4129
* 2962 5
s 4131
= 2663 4132
imp 4133 89
all 4134
imp 4135 89
* 1 4132
+ 4137 616
= 17 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4136 4143
imp 4144 89
= 247 2838
imp 4146 89
all 4147
imp 4148 89
= 59 3621
imp 4150 89
all 4151
imp 4152 89
= 1 2838
imp 1151 4154
imp 4153 4155
all 4156
imp 4157 89
imp 4149 4158
imp 4159 89
* 3892 5
+ 1158 4161
v n20
* 3892 1
+ 4163 4164
= 4162 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
+ 3892 3890
+ 0 3893
= 4177 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
= 666 2838
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 480 4191
imp 4192 89
= 7 2838
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 351 4198
imp 4199 89
+ 1202 3890
= 4201 3894
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4200 4209
imp 4210 89
imp 4211 89
imp 4193 4212
imp 4213 89
imp 4214 89
imp 4186 4215
imp 4216 89
imp 4217 89
imp 4176 4218
imp 4219 89
imp 4220 89
imp 4160 4221
imp 4222 89
imp 3919 3927
imp 4224 89
imp 4225 89
imp 4223 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 1131
imp 4231 89
imp 4233 288
imp 4234 89
imp 4232 4235
imp 4236 89
imp 4237 311
imp 4238 89
imp 4239 89
imp 283 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 2874 4248
all 4249
imp 4250 89
imp 4145 4251
imp 4252 89
imp 4253 89
imp 262 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
= 1572 4132
imp 4263 89
all 4264
imp 4265 89
+ 4137 274
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4266 4272
imp 4273 89
s 2835
= 666 4275
imp 4276 89
all 4277
imp 4278 89
= 7 4275
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4279 4284
imp 4285 89
imp 4286 89
imp 4223 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 1131
imp 4292 89
imp 4294 288
imp 4295 89
imp 4293 4296
imp 4297 89
imp 4298 311
imp 4299 89
imp 4300 89
imp 283 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 2874 4309
all 4310
imp 4311 89
imp 4274 4312
imp 4313 89
imp 4314 89
imp 262 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
= 666 4132
imp 4324 89
all 4325
imp 4326 89
+ 4137 142
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 2874 4108
all 4336
imp 4337 89
imp 4335 4338
imp 4339 89
imp 4340 89
imp 262 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 769 4132
imp 4350 89
all 4351
imp 4352 89
+ 4137 127
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
= 17 1412
imp 4362 2828
imp 4362 89
imp 4364 288
imp 4365 89
imp 4363 4366
imp 4367 89
imp 4368 311
imp 4369 89
imp 4370 89
imp 283 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 2874 4379
all 4380
imp 4381 89
imp 4361 4382
imp 4383 89
imp 4384 89
imp 262 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 2788
imp 4349 4394
imp 4323 4395
imp 4262 4396
all 4397
all 4398
all 4399
= 247 3621
imp 4401 89
all 4402
imp 4403 89
= 59 3892
imp 4405 89
all 4406
imp 4407 89
= 1 3621
imp 1151 4409
imp 4408 4410
all 4411
imp 4412 89
imp 4404 4413
imp 4414 89
* 4163 5
+ 1158 4416
v n21
* 4163 1
+ 4418 4419
= 4417 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
+ 4163 4161
+ 0 4164
= 4432 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
= 666 3621
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 480 4446
imp 4447 89
= 7 3621
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 351 4453
imp 4454 89
+ 1202 4161
= 4456 4165
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4455 4464
imp 4465 89
imp 4466 89
imp 4448 4467
imp 4468 89
imp 4469 89
imp 4441 4470
imp 4471 89
imp 4472 89
imp 4431 4473
imp 4474 89
imp 4475 89
imp 4415 4476
imp 4477 89
imp 4190 4198
imp 4479 89
imp 4480 89
imp 4478 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 1131
imp 4486 89
imp 4488 288
imp 4489 89
imp 4487 4490
imp 4491 89
imp 4492 311
imp 4493 89
imp 4494 89
imp 283 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 1234 4503
all 4504
imp 4505 89
imp 2819 4506
imp 4507 89
imp 4508 89
imp 262 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
s 2838
= 666 4518
imp 4519 89
all 4520
imp 4521 89
= 7 4518
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4522 4527
imp 4528 89
imp 4529 89
imp 4478 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 1131
imp 4535 89
imp 4537 288
imp 4538 89
imp 4536 4539
imp 4540 89
imp 4541 311
imp 4542 89
imp 4543 89
imp 283 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 1234 4552
all 4553
imp 4554 89
imp 2961 4555
imp 4556 89
imp 4557 89
imp 262 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 1234 4379
all 4567
imp 4568 89
imp 3022 4569
imp 4570 89
imp 4571 89
imp 262 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 17 1415
imp 4581 3612
imp 4581 89
imp 4583 288
imp 4584 89
imp 4582 4585
imp 4586 89
imp 4587 311
imp 4588 89
imp 4589 89
imp 283 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 1234 4598
all 4599
imp 4600 89
imp 3066 4601
imp 4602 89
imp 4603 89
imp 262 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 2788
imp 4580 4613
imp 4566 4614
imp 4517 4615
all 4616
all 4617
all 4618
all 4619
imp 2698 89
imp 2662 4621
imp 4622 89
* 623 616
+ 4624 1556
= 4625 1585
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 1579 4633
imp 4634 89
imp 4635 89
imp 4623 4636
imp 4637 89
imp 4638 89
imp 1567 4639
imp 4640 89
imp 4641 89
imp 1555 4642
imp 4643 89
imp 4644 89
imp 1540 4645
imp 4646 89
imp 351 1235
imp 4648 89
* 794 17
+ 4650 1541
= 4651 1544
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4649 4659
imp 4660 89
imp 4661 89
imp 2658 4662
imp 4663 89
imp 4664 89
imp 2645 4665
imp 4666 89
imp 4667 89
imp 2635 4668
imp 4669 89
imp 4670 89
imp 2623 4671
imp 4672 89
= 247 3892
imp 4674 89
all 4675
imp 4676 89
= 59 4163
imp 4678 89
all 4679
imp 4680 89
= 1 3892
imp 1151 4682
imp 4681 4683
all 4684
imp 4685 89
imp 4677 4686
imp 4687 89
* 4418 5
+ 1158 4689
v n22
* 4418 1
+ 4691 4692
= 4690 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
+ 4418 4416
+ 0 4419
= 4705 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
= 666 3892
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 480 4719
imp 4720 89
= 7 3892
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 351 4726
imp 4727 89
+ 1202 4416
= 4729 4420
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4728 4737
imp 4738 89
imp 4739 89
imp 4721 4740
imp 4741 89
imp 4742 89
imp 4714 4743
imp 4744 89
imp 4745 89
imp 4704 4746
imp 4747 89
imp 4748 89
imp 4688 4749
imp 4750 89
imp 4445 4453
imp 4752 89
imp 4753 89
imp 4751 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 1131
imp 4759 89
imp 4761 288
imp 4762 89
imp 4760 4763
imp 4764 89
imp 4765 311
imp 4766 89
imp 4767 89
imp 283 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 1234 4776
all 4777
imp 4778 89
imp 2819 4779
imp 4780 89
imp 4781 89
imp 262 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
s 3621
= 666 4791
imp 4792 89
all 4793
imp 4794 89
= 7 4791
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4795 4800
imp 4801 89
imp 4802 89
imp 4751 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 1131
imp 4808 89
imp 4810 288
imp 4811 89
imp 4809 4812
imp 4813 89
imp 4814 311
imp 4815 89
imp 4816 89
imp 283 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 1234 4825
all 4826
imp 4827 89
imp 2961 4828
imp 4829 89
imp 4830 89
imp 262 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
= 17 2835
imp 4840 3883
imp 4840 89
imp 4842 288
imp 4843 89
imp 4841 4844
imp 4845 89
imp 4846 311
imp 4847 89
imp 4848 89
imp 283 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1234 4857
all 4858
imp 4859 89
imp 3066 4860
imp 4861 89
imp 4862 89
imp 262 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 2788
imp 3054 4872
imp 4839 4873
imp 4790 4874
all 4875
all 4876
all 4877
all 4878
all 4879
imp 1067 4880
imp 4673 4881
imp 2623 4882
= 184 1068
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 347 4888
imp 4889 89
+ 469 1176
= 4891 1204
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 1201 4899
imp 4900 89
imp 4901 89
imp 4890 4902
imp 4903 89
imp 4904 89
imp 1187 4905
imp 4906 89
imp 4907 89
imp 1175 4908
imp 4909 89
imp 4910 89
imp 1157 4911
imp 4912 89
= 247 4163
imp 4914 89
all 4915
imp 4916 89
= 59 4418
imp 4918 89
all 4919
imp 4920 89
= 1 4163
imp 1151 4922
imp 4921 4923
all 4924
imp 4925 89
imp 4917 4926
imp 4927 89
* 4691 5
+ 1158 4929
v n23
* 4691 1
+ 4931 4932
= 4930 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
+ 4691 4689
+ 0 4692
= 4945 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
= 666 4163
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 480 4959
imp 4960 89
= 7 4163
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 351 4966
imp 4967 89
+ 1202 4689
= 4969 4693
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4968 4977
imp 4978 89
imp 4979 89
imp 4961 4980
imp 4981 89
imp 4982 89
imp 4954 4983
imp 4984 89
imp 4985 89
imp 4944 4986
imp 4987 89
imp 4988 89
imp 4928 4989
imp 4990 89
imp 4991 2913
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 1131
imp 4996 89
imp 4998 288
imp 4999 89
imp 4997 5000
imp 5001 89
imp 5002 311
imp 5003 89
imp 5004 89
imp 283 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 1234 5013
all 5014
imp 5015 89
imp 2819 5016
imp 5017 89
imp 5018 89
imp 262 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 4991 2974
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 1131
imp 5032 89
imp 5034 288
imp 5035 89
imp 5033 5036
imp 5037 89
imp 5038 311
imp 5039 89
imp 5040 89
imp 283 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 1234 5049
all 5050
imp 5051 89
imp 2961 5052
imp 5053 89
imp 5054 89
imp 262 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 3101
imp 5027 5064
all 5065
all 5066
all 5067
all 5068
all 5069
imp 499 5070
imp 4913 5071
imp 1157 5072
all 5073
+ 1297 1691
= 2357 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
+ 1162 1714
= 5087 2370
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
+ 1162 1716
= 2385 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 2384 5104
imp 5105 89
imp 5106 89
imp 2381 5107
imp 5108 89
imp 5109 89
imp 5095 5110
imp 5111 89
imp 5112 89
imp 5086 5113
imp 5114 89
imp 5115 89
imp 2356 5116
imp 5117 89
v n24
+ 5119 2839
= 2837 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
+ 4931 2852
= 5132 2855
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
+ 4931 2854
= 2878 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 2877 5149
imp 5150 89
imp 5151 89
imp 2870 5152
imp 5153 89
imp 5154 89
imp 5140 5155
imp 5156 89
imp 5157 89
imp 5131 5158
imp 5159 89
imp 5160 89
imp 2834 5161
imp 5162 89
imp 5163 2913
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 1131
imp 5168 89
imp 5170 288
imp 5171 89
imp 5169 5172
imp 5173 89
imp 5174 311
imp 5175 89
imp 5176 89
imp 283 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 1234 5185
all 5186
imp 5187 89
imp 2819 5188
imp 5189 89
imp 5190 89
imp 262 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5163 2974
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 1131
imp 5204 89
imp 5206 288
imp 5207 89
imp 5205 5208
imp 5209 89
imp 5210 311
imp 5211 89
imp 5212 89
imp 283 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 1234 5221
all 5222
imp 5223 89
imp 2961 5224
imp 5225 89
imp 5226 89
imp 262 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 3101
imp 5199 5236
all 5237
all 5238
all 5239
all 5240
all 5241
imp 499 5242
imp 5118 5243
imp 2356 5244
all 5245
all 5246
spec 3114 623 3169
spec 5247 616 5248
spec 5074 274 5249
spec 4883 142 5250
mp 1540 5251 3169
mp 4647 5252 3169
mp 1611 5253 3169
spec 4620 616 5254
spec 4400 127 5255
spec 4130 17 5256
spec 3858 5 5257
spec 3586 1 5258
mp 3472 5259 3169
mp 3421 5260 3169
mp 3295 5261 3169
mp 3211 5262 3169
refl 17
law 5264
subst 874 17 2787 5263 5265
* 1716 5
= 3268 5267
= 5 142
imp 1576 5269
imp 1577 2775
imp 5271 89
imp 5270 5272
imp 3566 3543
imp 5274 89
imp 5275 89
imp 262 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 2667 285
imp 2668 288
imp 5286 89
imp 5285 5287
imp 5288 89
imp 5284 5289
= 2651 17
imp 5291 89
all 5292
imp 5293 89
imp 5294 980
imp 5294 89
imp 5296 288
imp 5297 89
imp 5295 5298
imp 5299 89
imp 3227 5300
all 5301
spec 1140 142 3169
spec 5302 616 5303
spec 5290 5 5304
mp 3295 5305 3169
mp 5270 3169 3169
intro 5307
intro 5308
mp 5273 5306 5309
intro 5310
dne 5311
+ 616 1
= 5313 623
imp 5314 89
all 5315
imp 5316 89
+ 623 1
= 5318 5
imp 5319 89
all 5320
imp 5321 89
= 2663 5
imp 5323 89
all 5324
imp 5325 89
imp 5322 5326
imp 2698 5327
= 2651 5
imp 5329 89
all 5330
imp 5331 89
imp 123 5332
imp 5294 5333
all 5334
spec 140 665 3169
spec 5335 274 5336
spec 5328 616 5337
mp 1611 5338 3169
= 5313 900
imp 5340 89
all 5341
imp 5342 89
= 5318 2650
imp 5344 89
all 5345
imp 5346 89
imp 5332 5322
imp 5347 5348
+ 794 1
= 5350 17
imp 5351 89
all 5352
imp 5353 89
= 5350 5
imp 5355 89
all 5356
imp 5357 89
imp 123 5358
imp 5354 5359
all 5360
spec 140 274 3169
spec 5361 667 5362
spec 5349 616 5363
spec 117 274 3169
mp 5343 5364 5365
mp 2698 5366 3169
mp 5317 5339 5367
mp 1576 5312 5368
refl 5
law 5370
subst 1131 5 142 5369 5371
* 142 274
* 5373 1
= 3268 5374
imp 2698 285
imp 4621 288
imp 5377 89
imp 5376 5378
imp 2655 980
imp 2656 288
imp 5381 89
imp 5380 5382
imp 5383 89
imp 3580 5384
imp 928 3837
all 5386
imp 5387 89
imp 783 5388
imp 5389 89
imp 5390 89
imp 262 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
= 3587 17
imp 5400 89
all 5401
imp 5402 89
imp 5403 930
imp 5403 89
imp 5405 288
imp 5406 89
imp 5404 5407
imp 5408 89
imp 5399 5409
all 5410
spec 1140 274 3169
spec 5411 616 5412
spec 5385 1 5413
mp 3211 5414 3169
mp 5376 3169 3169
intro 5416
intro 5417
mp 5379 5415 5418
intro 5419
dne 5420
mp 2698 5421 3169
refl 1
law 5423
subst 2235 1 274 5422 5424
* 127 5373
* 1810 274
* 5373 616
= 1 5428
* 142 1691
= 5374 5430
* 274 59
= 3852 5432
all 5433
spec 86 127 3169
spec 5434 142 5435
spec 5431 274 5436
refl 5427
law 5438
subst 5429 5427 5426 5437 5439
= 3268 1716
* 1 616
= 1811 5442
spec 66 274 3169
spec 5443 142 5444
refl 3266
law 5446
subst 5441 3265 5373 5445 5447
subst 3269 5426 5427 5440 5448
subst 5375 274 1 5425 5449
subst 5268 142 5 5372 5450
subst 3269 2787 17 5266 5451
* 17 2671
+ 5453 1541
* 17 1146
+ 5455 1543
= 5454 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 2679 5463
* 1068 794
+ 5465 1176
+ 127 1178
= 5466 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
* 17 5465
+ 5475 1176
+ 2158 1178
= 5476 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5474 5484
all 5485
+ 142 1160
+ 127 1163
= 5487 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
+ 2153 1160
+ 2158 1163
= 5496 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5495 5504
all 5505
all 5506
spec 3119 616 3169
spec 5507 3265 5508
spec 5486 623 5509
spec 5464 127 5510
mp 4632 5511 3169
intro 5512
mp 4632 3169 3169
intro 5514
intro 5515
mp 4634 3169 5516
intro 5517
dne 5518
mp 4632 5513 5519
intro 5520
mp 1579 3169 3169
intro 5522
intro 5523
mp 4634 3169 5524
intro 5525
dne 5526
mp 1579 5521 5527
intro 5528
mp 4635 3169 3169
intro 5530
intro 5531
mp 4637 3169 5532
intro 5533
dne 5534
mp 4635 5529 5535
intro 5536
mp 4623 3169 3169
intro 5538
intro 5539
mp 4637 3169 5540
intro 5541
dne 5542
mp 4623 5537 5543
intro 5544
mp 4638 3169 3169
intro 5546
intro 5547
mp 4640 3169 5548
intro 5549
dne 5550
mp 4638 5545 5551
intro 5552
mp 1567 3169 3169
intro 5554
intro 5555
mp 4640 3169 5556
intro 5557
dne 5558
mp 1567 5553 5559
intro 5560
mp 4641 3169 3169
intro 5562
intro 5563
mp 4643 3169 5564
intro 5565
dne 5566
mp 4641 5561 5567
intro 5568
mp 1555 3169 3169
intro 5570
intro 5571
mp 4643 3169 5572
intro 5573
dne 5574
mp 1555 5569 5575
intro 5576
mp 4644 3169 3169
intro 5578
intro 5579
mp 4646 3169 5580
intro 5581
dne 5582
mp 4644 5577 5583
intro 5584
mp 1540 3169 3169
intro 5586
intro 5587
mp 4646 3169 5588
intro 5589
dne 5590
mp 1540 5585 5591
intro 5592
mp 4647 5593 3169
subst 3264 3266 17 5452 5594
subst 3251 3252 3252 3254 5595
mp 3242 3169 5596
intro 5597
gen 5598
mp 3213 3232 5599
intro 5600
dne 5601
mp 3181 3169 5602
intro 5603
gen 5604
mp 3151 3171 5605
intro 5606
dne 5607
intro 5608
intro 5609
intro 5610
intro 5611
intro 5612
intro 5613
gen 5614
gen 5615
gen 5616
gen 5617
gen 5618
gen 5619
intro 5620
* 142 616
+ 5622 2449
+ 5373 2451
= 5623 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
* 616 469
+ 1807 5632
= 5633 1812
imp 5634 89
all 5635
imp 5636 89
spec 5629 69 3169
* 274 69
+ 2153 5639
* 274 70
+ 2158 5641
= 5640 5642
spec 5635 70 3169
= 5633 1
* 17 1700
+ 274 1583
* 127 5647
= 5648 1
* 17 1701
+ 142 1808
* 127 5651
= 5652 1
* 1 2148
+ 5654 2158
* 616 163
+ 1810 5656
= 1 5657
= 5657 1
+ 2158 5654
+ 1810 1
+ 1 1810
= 5661 5662
spec 15 2158 3169
spec 5663 5654 5664
= 5657 5661
= 5656 1
* 1 17
* 274 5668
* 5 127
* 616 5670
= 5671 1
* 1 1202
* 616 127
* 5 5674
= 5675 59
spec 5443 17 5444
refl 5673
law 5678
subst 5676 1202 2148 5677 5679
* 1 274
* 5681 17
* 5 616
* 5683 1
* 5 1811
= 5684 5685
spec 86 1 3169
spec 85 274 5687
spec 5686 17 5688
* 1691 17
* 1808 127
* 1 127
= 5691 5692
spec 5443 1 5444
refl 5690
law 5695
subst 5693 1691 5681 5694 5696
= 1 5691
* 616 59
= 4123 5699
* 2449 1
* 623 59
= 5701 5702
all 5703
spec 86 274 3169
spec 5704 1 5705
spec 5700 17 5706
subst 5698 5690 5669 5707 5696
subst 5672 5690 5682 5697 5708
subst 5672 5682 5673 5689 5709
subst 5672 5673 5654 5680 5710
= 5656 1811
= 360 5692
spec 66 17 3169
spec 5713 1 5714
refl 5641
law 5716
subst 5712 70 5668 5715 5717
subst 5667 5669 5654 5711 5718
refl 5642
law 5720
subst 5666 5641 5654 5719 5721
subst 5659 5660 5655 5665 5722
subst 5658 5642 5655 5723 5721
+ 5681 127
* 17 5725
+ 5683 142
* 127 5727
= 5728 1
* 17 5681
+ 5730 2158
* 127 5683
+ 5732 1810
= 5733 5662
= 5732 1
* 5668 274
* 5670 1
* 5 360
= 5737 5738
spec 85 17 5687
spec 5739 274 5740
* 70 274
* 163 616
= 5743 5442
refl 5742
law 5745
subst 5744 70 5668 5715 5746
= 1 5743
* 127 59
= 2787 5749
* 1714 1
* 142 59
= 5751 5752
all 5753
spec 86 17 3169
spec 5754 1 5755
spec 5750 274 5756
subst 5748 5742 5730 5757 5746
subst 5735 5742 5736 5747 5758
subst 5735 5736 5654 5741 5759
refl 5731
law 5761
subst 5734 5730 5654 5760 5762
+ 5683 1
* 127 5764
+ 5732 360
= 5765 5766
* 142 8
+ 1714 1716
= 5768 5769
all 5770
spec 74 17 3169
spec 5771 5681 5772
spec 5767 127 5773
subst 5729 5731 5655 5763 5774
= 5652 360
= 5651 1
+ 127 5681
+ 1 142
= 143 5779
spec 15 127 3169
spec 5780 5681 5781
= 5651 143
refl 1701
law 5784
subst 5783 1691 5681 5694 5785
subst 5777 5778 5725 5782 5786
refl 5650
law 5788
subst 5776 1701 5725 5787 5789
subst 5653 5726 5655 5775 5790
subst 5653 5655 5642 5724 5791
= 5648 360
refl 5646
law 5794
subst 5793 1700 1701 3169 5795
subst 5649 5650 5642 5792 5796
* 5 2148
+ 5798 2153
= 1 5648
* 5 274
+ 5801 142
* 17 5802
* 17 616
+ 5804 274
* 127 5805
= 5806 1
* 17 5801
+ 5808 2153
* 127 5804
+ 5810 1807
+ 1 1807
= 5811 5812
= 5810 1
* 5 17
* 5815 274
* 2158 1
* 17 360
= 5817 5818
all 5750
spec 86 5 3169
spec 5820 17 5821
spec 5819 274 5822
* 69 274
* 469 616
= 5825 5442
spec 5713 5 5714
refl 5824
law 5828
subst 5826 69 5815 5827 5829
= 1 5825
* 127 70
= 2112 5832
spec 5754 5 5755
spec 5833 274 5834
subst 5831 5824 5808 5835 5829
subst 5814 5824 5816 5830 5836
subst 5814 5816 5798 5823 5837
refl 5809
law 5839
subst 5813 5808 5798 5838 5840
+ 5804 1
* 127 5842
+ 5810 360
= 5843 5844
spec 5771 5801 5772
spec 5845 142 5846
subst 5807 5809 5799 5841 5847
= 5647 1
+ 142 5801
+ 274 1
+ 1 274
= 5851 5852
spec 15 142 3169
spec 5853 5801 5854
= 5647 5851
spec 5443 5 5444
refl 1700
law 5858
subst 5856 1688 5801 5857 5859
subst 5849 5850 5802 5855 5860
subst 5793 1700 5802 5861 5795
subst 5649 5803 5799 5848 5862
subst 5800 5646 5799 5863 5795
+ 2153 5798
+ 1807 1
= 5866 5812
spec 15 2153 3169
spec 5867 5798 5868
= 5633 5866
= 5632 1
* 274 5815
* 616 2158
= 5873 1
* 5 1202
* 17 5674
= 5876 70
refl 5875
law 5878
subst 5877 1202 2148 5677 5879
* 5801 17
* 5804 1
* 17 1811
= 5882 5883
spec 5820 274 5821
spec 5884 17 5885
* 1688 17
* 1583 127
= 5888 5692
refl 5887
law 5890
subst 5889 1688 5801 5857 5891
= 1 5888
* 1583 1
* 616 70
= 5894 5895
spec 5704 5 5705
spec 5896 17 5897
subst 5893 5887 5872 5898 5891
subst 5874 5887 5881 5892 5899
subst 5874 5881 5875 5886 5900
subst 5874 5875 5798 5880 5901
= 5632 1811
refl 5639
law 5904
subst 5903 69 5815 5827 5905
subst 5871 5872 5798 5902 5906
refl 5640
law 5908
subst 5870 5639 5798 5907 5909
subst 5645 5865 5799 5869 5910
subst 5645 5799 5646 5864 5911
subst 5645 5646 5642 5797 5912
mp 5643 5644 5913
intro 5914
mp 5637 5638 5915
intro 5916
mp 5631 3169 5917
intro 5918
gen 5919
mp 1704 3169 5920
intro 5921
dne 5922
mp 1819 3169 5923
intro 5924
gen 5925
mp 1707 3169 5926
intro 5927
dne 5928
intro 5929
gen 5930
gen 5931
gen 5932
gen 5933
mp 3120 5621 5934
intro 5935
s 2650
* 5937 5
s 5938
= 2663 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 616
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
imp 2753 2935
all 5953
imp 5954 89
imp 5952 5955
imp 5956 89
imp 5957 89
imp 262 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
= 1572 5939
imp 5967 89
all 5968
imp 5969 89
+ 5944 274
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 2753 2996
all 5979
imp 5980 89
imp 5978 5981
imp 5982 89
imp 5983 89
imp 262 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
= 666 5939
imp 5993 89
all 5994
imp 5995 89
+ 5944 142
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 2753 3040
all 6005
imp 6006 89
imp 6004 6007
imp 6008 89
imp 6009 89
imp 262 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
= 769 5939
imp 6019 89
all 6020
imp 6021 89
+ 5944 127
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 2753 3085
all 6031
imp 6032 89
imp 6030 6033
imp 6034 89
imp 6035 89
imp 262 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 2788
imp 6018 6045
imp 5992 6046
imp 5966 6047
all 6048
all 6049
all 6050
all 6051
imp 3107 6052
all 6053
= 2663 249
imp 6055 89
all 6056
imp 6057 89
+ 254 616
= 17 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 266 3458
all 6067
imp 6068 89
imp 6066 6069
imp 6070 89
imp 6071 89
imp 262 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
= 1572 249
imp 6081 89
all 6082
imp 6083 89
+ 254 274
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 266 3407
all 6093
imp 6094 89
imp 6092 6095
imp 6096 89
imp 6097 89
imp 262 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
= 666 249
imp 6107 89
all 6108
imp 6109 89
+ 254 142
= 17 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6110 6116
imp 6117 89
imp 266 1087
all 6119
imp 6120 89
imp 6118 6121
imp 6122 89
imp 6123 89
imp 262 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 266 3040
all 6133
imp 6134 89
imp 978 6135
imp 6136 89
imp 6137 89
imp 262 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 2788
imp 6132 6147
imp 6106 6148
imp 6080 6149
all 6150
all 6151
all 6152
all 6153
ind 3107
* 5668 5
= 127 6156
imp 266 2935
all 6158
imp 6159 89
imp 978 6160
imp 6161 89
imp 6162 89
imp 262 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 288
imp 3681 1238
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 1131
imp 6177 89
imp 6179 288
imp 6180 89
imp 6178 6181
imp 6182 89
imp 6183 311
imp 6184 89
imp 6185 89
imp 283 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 266 6194
all 6195
imp 6196 89
imp 978 6197
imp 6198 89
imp 6199 89
imp 262 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 288
all 6209
+ 3892 1163
= 1161 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
+ 3621 1176
= 6223 1179
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
+ 3621 1178
= 1203 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 1201 6240
imp 6241 89
imp 6242 89
imp 1194 6243
imp 6244 89
imp 6245 89
imp 6231 6246
imp 6247 89
imp 6248 89
imp 6222 6249
imp 6250 89
imp 6251 89
imp 1157 6252
imp 6253 89
imp 6254 1238
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 1131
imp 6259 89
imp 6261 288
imp 6262 89
imp 6260 6263
imp 6264 89
imp 6265 311
imp 6266 89
imp 6267 89
imp 283 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 266 6276
all 6277
imp 6278 89
imp 978 6279
imp 6280 89
imp 6281 89
imp 262 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 288
all 6291
all 6292
spec 1278 623 3169
spec 6293 616 6294
spec 6210 274 6295
spec 6172 127 6296
mp 6080 6297 3169
refl 127
law 6299
subst 1103 127 51 6298 6300
* 51 17
* 6302 5
= 1 6303
imp 266 2996
all 6305
imp 6306 89
imp 978 6307
imp 6308 89
imp 6309 89
imp 262 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 288
spec 6210 667 6295
spec 6319 17 6320
mp 6106 6321 3169
subst 874 17 51 6322 5265
* 55 5
= 51 6324
imp 6146 288
spec 1013 142 3169
spec 6326 5 6327
mp 6132 6328 3169
subst 1131 5 51 6329 5371
* 51 51
* 6331 1
= 51 6332
imp 266 3085
all 6334
imp 6335 89
imp 978 6336
imp 6337 89
imp 6338 89
imp 262 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 288
spec 1013 274 3169
spec 6348 1 6349
mp 6146 6350 3169
subst 2235 1 51 6351 5424
* 6331 51
= 1 6353
= 6353 1
spec 56 51 3169
= 6353 52
refl 6353
law 6358
subst 6357 6331 51 6356 6359
subst 6355 6331 51 6356 6360
subst 6354 6353 51 6361 6359
subst 6333 51 1 6352 6362
subst 6325 51 5 6330 6363
subst 6304 51 17 6323 6364
subst 6157 51 127 6301 6365
intro 6366
intro 6367
intro 6368
intro 6369
gen 6370
gen 6371
gen 6372
gen 6373
mp 6154 6155 6374
imp 1331 3977
all 6376
imp 6377 89
imp 3281 6378
imp 6379 89
imp 6380 89
imp 262 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
= 247 1159
imp 6390 89
all 6391
imp 6392 89
= 59 1162
imp 6394 89
all 6395
imp 6396 89
imp 1151 3068
imp 6397 6398
all 6399
imp 6400 89
imp 6393 6401
imp 6402 89
+ 1158 1429
= 6404 1456
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
+ 1297 1295
+ 0 1298
= 6416 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
= 338 794
imp 6426 89
all 6427
imp 6428 89
= 3587 1159
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6429 6434
imp 6435 89
imp 351 1487
imp 6437 89
* 1068 17
+ 6439 1295
= 6440 1299
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6438 6448
imp 6449 89
imp 6450 89
imp 6436 6451
imp 6452 89
imp 6453 89
imp 6425 6454
imp 6455 89
imp 6456 89
imp 6415 6457
imp 6458 89
imp 6459 89
imp 6403 6460
imp 6461 89
= 3587 1146
imp 6463 89
all 6464
imp 6465 89
imp 6466 1332
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 980
imp 6474 89
imp 6476 288
imp 6477 89
imp 6475 6478
imp 6479 89
= 274 59
imp 6481 89
imp 6480 6482
imp 6483 89
imp 6484 89
imp 6389 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
s 2745
* 6493 5
s 6494
= 769 6495
imp 6496 89
all 6497
imp 6498 89
* 1 6495
+ 6500 127
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6499 6506
imp 6507 89
= 7 3182
imp 6509 89
all 6510
imp 6511 89
imp 6512 3706
all 6513
imp 6514 89
imp 6508 6515
imp 6516 89
imp 6517 89
imp 262 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
= 666 3475
imp 6527 89
all 6528
imp 6529 89
+ 3480 142
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 1486 4248
all 6539
imp 6540 89
imp 6538 6541
imp 6542 89
imp 6543 89
imp 262 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 338 1068
imp 6553 89
all 6554
imp 6555 89
= 3859 1162
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6556 6561
imp 6562 89
* 1146 17
+ 6564 1429
= 6565 1456
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 1454 6573
imp 6574 89
imp 6575 89
imp 6563 6576
imp 6577 89
imp 6578 89
imp 1440 6579
imp 6580 89
imp 6581 89
imp 1428 6582
imp 6583 89
imp 6584 89
imp 1411 6585
imp 6586 89
= 3859 1159
imp 6588 89
all 6589
imp 6590 89
imp 6591 1487
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 930
imp 6599 89
imp 6601 288
imp 6602 89
imp 6600 6603
imp 6604 89
imp 6605 1111
imp 6606 89
imp 6607 89
imp 6552 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6526 6616
imp 1034 3977
all 6618
imp 6619 89
imp 1030 6620
imp 6621 89
imp 6622 89
imp 262 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 1067 4503
all 6632
imp 6633 89
imp 1063 6634
imp 6635 89
imp 6636 89
imp 262 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
= 1572 1297
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 1571 6650
imp 6651 89
+ 1583 1413
= 6653 1417
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 3349 6661
imp 6662 89
imp 6663 89
imp 6652 6664
imp 6665 89
imp 6666 89
imp 3344 6667
imp 6668 89
imp 6669 89
imp 3334 6670
imp 6671 89
imp 6672 89
imp 3322 6673
imp 6674 89
= 1572 1162
imp 6676 89
all 6677
imp 6678 89
imp 6679 1452
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 874
imp 6687 89
imp 6689 288
imp 6690 89
imp 6688 6691
imp 6692 89
imp 6693 1111
imp 6694 89
imp 6695 89
imp 6645 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6631 6704
all 6705
imp 4223 1360
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 1131
imp 6711 89
imp 6713 288
imp 6714 89
imp 6712 6715
imp 6716 89
imp 6717 311
imp 6718 89
imp 6719 89
imp 283 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 1034 6728
all 6729
imp 6730 89
imp 1030 6731
imp 6732 89
imp 6733 89
imp 262 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 4751 1490
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 1131
imp 6747 89
imp 6749 288
imp 6750 89
imp 6748 6751
imp 6752 89
imp 6753 311
imp 6754 89
imp 6755 89
imp 283 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 1067 6764
all 6765
imp 6766 89
imp 1063 6767
imp 6768 89
imp 6769 89
imp 262 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
= 1572 1412
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 1571 6783
imp 6784 89
+ 1583 2852
= 6786 2879
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 2877 6794
imp 6795 89
imp 6796 89
imp 6785 6797
imp 6798 89
imp 6799 89
imp 2863 6800
imp 6801 89
imp 6802 89
imp 2851 6803
imp 6804 89
imp 6805 89
imp 2834 6806
imp 6807 89
imp 6808 1615
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 874
imp 6813 89
imp 6815 288
imp 6816 89
imp 6814 6817
imp 6818 89
imp 6819 1111
imp 6820 89
imp 6821 89
imp 6778 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6742 6830
all 6831
all 6832
+ 4418 1298
= 1296 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
+ 4163 1160
= 6846 1312
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
+ 4163 1163
= 1335 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 1334 6863
imp 6864 89
imp 6865 89
imp 1327 6866
imp 6867 89
imp 6868 89
imp 6854 6869
imp 6870 89
imp 6871 89
imp 6845 6872
imp 6873 89
imp 6874 89
imp 1294 6875
imp 6876 89
imp 6877 1360
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 1131
imp 6882 89
imp 6884 288
imp 6885 89
imp 6883 6886
imp 6887 89
imp 6888 311
imp 6889 89
imp 6890 89
imp 283 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 1034 6899
all 6900
imp 6901 89
imp 1030 6902
imp 6903 89
imp 6904 89
imp 262 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
+ 4931 1416
= 1414 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
+ 4691 1429
= 6926 1432
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
+ 4691 1431
= 1455 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 1454 6943
imp 6944 89
imp 6945 89
imp 1447 6946
imp 6947 89
imp 6948 89
imp 6934 6949
imp 6950 89
imp 6951 89
imp 6925 6952
imp 6953 89
imp 6954 89
imp 1411 6955
imp 6956 89
imp 6957 1490
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 1131
imp 6962 89
imp 6964 288
imp 6965 89
imp 6963 6966
imp 6967 89
imp 6968 311
imp 6969 89
imp 6970 89
imp 283 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 1067 6979
all 6980
imp 6981 89
imp 1063 6982
imp 6983 89
imp 6984 89
imp 262 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
+ 3621 1543
= 1542 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
+ 2838 1556
= 7006 1559
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
+ 2838 1558
= 1584 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 1582 7023
imp 7024 89
imp 7025 89
imp 1579 7026
imp 7027 89
imp 7028 89
imp 7014 7029
imp 7030 89
imp 7031 89
imp 7005 7032
imp 7033 89
imp 7034 89
imp 1540 7035
imp 7036 89
imp 7037 1615
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 874
imp 7042 89
imp 7044 288
imp 7045 89
imp 7043 7046
imp 7047 89
imp 7048 1111
imp 7049 89
imp 7050 89
imp 6993 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 6913 7059
all 7060
all 7061
all 7062
spec 1642 794 3169
spec 7063 623 7064
spec 6833 616 7065
spec 6706 142 7066
spec 6617 127 7067
mp 5966 7068 3169
* 161 5
= 127 7070
* 274 127
* 7072 17
= 142 7073
imp 1451 4552
all 7075
imp 7076 89
imp 3793 7077
imp 7078 89
imp 7079 89
imp 262 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
= 338 1146
imp 7089 89
all 7090
imp 7091 89
+ 3473 1
= 7093 1297
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
* 1159 17
+ 7101 1413
= 7102 1417
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 3349 7110
imp 7111 89
imp 7112 89
imp 7100 7113
imp 7114 89
imp 7115 89
imp 3344 7116
imp 7117 89
imp 7118 89
imp 3334 7119
imp 7120 89
imp 7121 89
imp 3322 7122
imp 7123 89
= 7093 3373
imp 7125 89
all 7126
imp 7127 89
imp 7128 3382
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 841
imp 7136 89
imp 7138 288
imp 7139 89
imp 7137 7140
imp 7141 89
= 616 59
imp 7143 89
imp 7142 7144
imp 7145 89
imp 7146 89
imp 7088 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
s 3182
* 7155 5
s 7156
= 2651 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 623
= 17 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
= 7 3473
imp 7171 89
all 7172
imp 7173 89
imp 7174 4038
all 7175
imp 7176 89
imp 7170 7177
imp 7178 89
imp 7179 89
imp 262 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
s 3473
* 7189 5
s 7190
= 769 7191
imp 7192 89
all 7193
imp 7194 89
* 1 7191
+ 7196 127
= 17 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
= 7 3588
imp 7205 89
all 7206
imp 7207 89
imp 7208 4309
all 7209
imp 7210 89
imp 7204 7211
imp 7212 89
imp 7213 89
imp 262 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 2909 4825
all 7223
imp 7224 89
imp 4064 7225
imp 7226 89
imp 7227 89
imp 262 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
= 338 1159
imp 7237 89
all 7238
imp 7239 89
+ 3588 1
= 7241 1412
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
* 1162 17
+ 7249 2852
= 7250 2879
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 2877 7258
imp 7259 89
imp 7260 89
imp 7248 7261
imp 7262 89
imp 7263 89
imp 2863 7264
imp 7265 89
imp 7266 89
imp 2851 7267
imp 7268 89
imp 7269 89
imp 2834 7270
imp 7271 89
= 7241 2962
imp 7273 89
all 7274
imp 7275 89
imp 7276 2971
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 1070
imp 7284 89
imp 7286 288
imp 7287 89
imp 7285 7288
imp 7289 89
imp 7290 1111
imp 7291 89
imp 7292 89
imp 7236 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7222 7301
imp 1034 4552
all 7303
imp 7304 89
imp 1030 7305
imp 7306 89
imp 7307 89
imp 262 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
s 3892
= 666 7317
imp 7318 89
all 7319
imp 7320 89
= 7 7317
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7321 7326
imp 7327 89
imp 7328 89
imp 4991 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 1131
imp 7334 89
imp 7336 288
imp 7337 89
imp 7335 7338
imp 7339 89
imp 7340 311
imp 7341 89
imp 7342 89
imp 283 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 1067 7351
all 7352
imp 7353 89
imp 1063 7354
imp 7355 89
imp 7356 89
imp 262 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
= 1572 1415
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 1571 7370
imp 7371 89
+ 1583 2836
= 7373 2840
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 3658 7381
imp 7382 89
imp 7383 89
imp 7372 7384
imp 7385 89
imp 7386 89
imp 3644 7387
imp 7388 89
imp 7389 89
imp 3634 7390
imp 7391 89
imp 7392 89
imp 3618 7393
imp 7394 89
= 1572 3733
imp 7396 89
all 7397
imp 7398 89
imp 7399 3742
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 874
imp 7407 89
imp 7409 288
imp 7410 89
imp 7408 7411
imp 7412 89
imp 7413 1111
imp 7414 89
imp 7415 89
imp 7365 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7316 7424
all 7425
imp 4751 1360
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 1131
imp 7431 89
imp 7433 288
imp 7434 89
imp 7432 7435
imp 7436 89
imp 7437 311
imp 7438 89
imp 7439 89
imp 283 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 1034 7448
all 7449
imp 7450 89
imp 1030 7451
imp 7452 89
imp 7453 89
imp 262 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
= 247 4418
imp 7463 89
all 7464
imp 7465 89
= 59 4691
imp 7467 89
all 7468
imp 7469 89
= 1 4418
imp 1151 7471
imp 7470 7472
all 7473
imp 7474 89
imp 7466 7475
imp 7476 89
* 4931 5
+ 1158 7478
* 4931 1
+ 5119 7480
= 7479 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
+ 4931 4929
+ 0 4932
= 7493 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
= 666 4418
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 480 7507
imp 7508 89
= 7 4418
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 351 7514
imp 7515 89
+ 1202 4929
= 7517 4933
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7516 7525
imp 7526 89
imp 7527 89
imp 7509 7528
imp 7529 89
imp 7530 89
imp 7502 7531
imp 7532 89
imp 7533 89
imp 7492 7534
imp 7535 89
imp 7536 89
imp 7477 7537
imp 7538 89
imp 7539 1490
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 1131
imp 7544 89
imp 7546 288
imp 7547 89
imp 7545 7548
imp 7549 89
imp 7550 311
imp 7551 89
imp 7552 89
imp 283 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 1067 7561
all 7562
imp 7563 89
imp 1063 7564
imp 7565 89
imp 7566 89
imp 262 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
= 1572 2835
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 1571 7580
imp 7581 89
+ 1583 3619
= 7583 3623
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 3929 7591
imp 7592 89
imp 7593 89
imp 7582 7594
imp 7595 89
imp 7596 89
imp 3915 7597
imp 7598 89
imp 7599 89
imp 3905 7600
imp 7601 89
imp 7602 89
imp 3889 7603
imp 7604 89
imp 7605 1615
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 874
imp 7610 89
imp 7612 288
imp 7613 89
imp 7611 7614
imp 7615 89
imp 7616 1111
imp 7617 89
imp 7618 89
imp 7575 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7462 7627
all 7628
all 7629
+ 4931 1298
= 1296 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
+ 4691 1160
= 7643 1312
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
+ 4691 1163
= 1335 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 1334 7660
imp 7661 89
imp 7662 89
imp 1327 7663
imp 7664 89
imp 7665 89
imp 7651 7666
imp 7667 89
imp 7668 89
imp 7642 7669
imp 7670 89
imp 7671 89
imp 1294 7672
imp 7673 89
imp 7674 1360
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 1131
imp 7679 89
imp 7681 288
imp 7682 89
imp 7680 7683
imp 7684 89
imp 7685 311
imp 7686 89
imp 7687 89
imp 283 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 1034 7696
all 7697
imp 7698 89
imp 1030 7699
imp 7700 89
imp 7701 89
imp 262 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
v n25
+ 7711 1416
= 1414 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
+ 5119 1429
= 7724 1432
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
+ 5119 1431
= 1455 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 1454 7741
imp 7742 89
imp 7743 89
imp 1447 7744
imp 7745 89
imp 7746 89
imp 7732 7747
imp 7748 89
imp 7749 89
imp 7723 7750
imp 7751 89
imp 7752 89
imp 1411 7753
imp 7754 89
imp 7755 1490
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 1131
imp 7760 89
imp 7762 288
imp 7763 89
imp 7761 7764
imp 7765 89
imp 7766 311
imp 7767 89
imp 7768 89
imp 283 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 1067 7777
all 7778
imp 7779 89
imp 1063 7780
imp 7781 89
imp 7782 89
imp 262 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
+ 4163 1543
= 1542 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
+ 3892 1556
= 7804 1559
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
+ 3892 1558
= 1584 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 1582 7821
imp 7822 89
imp 7823 89
imp 1579 7824
imp 7825 89
imp 7826 89
imp 7812 7827
imp 7828 89
imp 7829 89
imp 7803 7830
imp 7831 89
imp 7832 89
imp 1540 7833
imp 7834 89
imp 7835 1615
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 874
imp 7840 89
imp 7842 288
imp 7843 89
imp 7841 7844
imp 7845 89
imp 7846 1111
imp 7847 89
imp 7848 89
imp 7791 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7710 7857
all 7858
all 7859
all 7860
spec 1642 1146 3169
spec 7861 1068 7862
spec 7630 2745 7863
spec 7426 616 7864
spec 7302 142 7865
mp 7188 7866 3169
* 616 142
* 7868 127
= 274 7869
* 623 274
* 7871 142
= 616 7872
imp 2874 4857
all 7874
imp 7875 89
imp 4335 7876
imp 7877 89
imp 7878 89
imp 262 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
= 1146 1159
imp 7888 3068
imp 7888 89
imp 7890 288
imp 7891 89
imp 7889 7892
imp 7893 89
= 623 59
imp 7895 89
imp 7894 7896
imp 7897 89
imp 7898 89
imp 7887 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
s 3588
* 7907 5
s 7908
= 3587 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 794
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
imp 3381 4379
all 7923
imp 7924 89
imp 7922 7925
imp 7926 89
imp 7927 89
imp 262 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
s 3373
* 7937 5
s 7938
= 769 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 127
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
imp 2970 4598
all 7953
imp 7954 89
imp 7952 7955
imp 7956 89
imp 7957 89
imp 262 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
* 3733 5
s 7967
= 666 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 142
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
= 17 2838
imp 7982 4154
imp 7982 89
imp 7984 288
imp 7985 89
imp 7983 7986
imp 7987 89
imp 7988 311
imp 7989 89
imp 7990 89
imp 283 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 3655 7999
all 8000
imp 8001 89
imp 7981 8002
imp 8003 89
imp 8004 89
imp 262 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
= 1159 1162
imp 8014 1405
imp 8014 89
imp 8016 288
imp 8017 89
imp 8015 8018
imp 8019 89
imp 8020 1111
imp 8021 89
imp 8022 89
imp 8013 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 7966 8031
imp 1034 4857
all 8033
imp 8034 89
imp 1030 8035
imp 8036 89
imp 8037 89
imp 262 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
= 17 3621
imp 8047 4409
imp 8047 89
imp 8049 288
imp 8050 89
imp 8048 8051
imp 8052 89
imp 8053 311
imp 8054 89
imp 8055 89
imp 283 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 1067 8064
all 8065
imp 8066 89
imp 1063 8067
imp 8068 89
imp 8069 89
imp 262 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
= 127 1297
imp 8079 3316
imp 8079 89
imp 8081 288
imp 8082 89
imp 8080 8083
imp 8084 89
imp 8085 1111
imp 8086 89
imp 8087 89
imp 8078 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8046 8096
all 8097
spec 1125 1068 3169
spec 8098 794 8099
spec 8032 274 8100
mp 7936 8101 3169
* 794 616
* 8103 274
= 623 8104
* 1068 623
* 8106 616
= 794 8107
* 4004 5
s 8109
= 666 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 142
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
= 17 3892
imp 8124 4682
imp 8124 89
imp 8126 288
imp 8127 89
imp 8125 8128
imp 8129 89
imp 8130 311
imp 8131 89
imp 8132 89
imp 283 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 3926 8141
all 8142
imp 8143 89
imp 8123 8144
imp 8145 89
imp 8146 89
imp 262 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
= 1162 1412
imp 8156 2828
imp 8156 89
imp 8158 288
imp 8159 89
imp 8157 8160
imp 8161 89
= 794 59
imp 8163 89
imp 8162 8164
imp 8165 89
imp 8166 89
imp 8155 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
s 2962
* 8175 5
s 8176
= 3859 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 1068
= 17 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
imp 3741 7999
all 8191
imp 8192 89
imp 8190 8193
imp 8194 89
imp 8195 89
imp 262 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
s 3733
* 8205 5
s 8206
= 769 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 127
= 17 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
imp 4012 8064
all 8221
imp 8222 89
imp 8220 8223
imp 8224 89
imp 8225 89
imp 262 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
* 4275 5
s 8235
= 666 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 142
= 17 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
= 17 4163
imp 8250 4922
imp 8250 89
imp 8252 288
imp 8253 89
imp 8251 8254
imp 8255 89
imp 8256 311
imp 8257 89
imp 8258 89
imp 283 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 4197 8267
all 8268
imp 8269 89
imp 8249 8270
imp 8271 89
imp 8272 89
imp 262 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
= 1297 1415
imp 8282 3612
imp 8282 89
imp 8284 288
imp 8285 89
imp 8283 8286
imp 8287 89
imp 8288 1111
imp 8289 89
imp 8290 89
imp 8281 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8234 8299
imp 1034 8141
all 8301
imp 8302 89
imp 1030 8303
imp 8304 89
imp 8305 89
imp 262 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
= 17 4418
imp 8315 7471
imp 8315 89
imp 8317 288
imp 8318 89
imp 8316 8319
imp 8320 89
imp 8321 311
imp 8322 89
imp 8323 89
imp 283 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 1067 8332
all 8333
imp 8334 89
imp 1063 8335
imp 8336 89
imp 8337 89
imp 262 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
= 127 2835
imp 8347 3883
imp 8347 89
imp 8349 288
imp 8350 89
imp 8348 8351
imp 8352 89
imp 8353 1111
imp 8354 89
imp 8355 89
imp 8346 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8314 8364
all 8365
spec 1125 1162 3169
spec 8366 1146 8367
spec 8300 616 8368
mp 8204 8369 3169
* 1146 794
* 8371 623
= 1068 8372
* 1159 1068
* 8374 794
= 1146 8375
* 1 1146
* 8377 1068
= 1159 8378
refl 1159
law 8380
subst 1405 1159 4624 3169 8381
* 2671 1146
* 8383 1068
= 1 8384
refl 1146
law 8386
subst 3068 1146 3265 3169 8387
* 2671 1
* 8389 1068
= 3267 8390
refl 1068
law 8392
subst 1288 1068 469 3169 8393
* 2671 881
* 8395 1
= 3267 8396
refl 794
law 8398
subst 1070 794 59 3169 8399
* 8395 69
= 5681 8401
* 623 127
* 8403 5
= 2663 8110
imp 8405 89
all 8406
imp 8407 89
+ 8115 616
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 3926 8064
all 8417
imp 8418 89
imp 8416 8419
imp 8420 89
imp 8421 89
imp 262 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
= 3587 8110
imp 8431 89
all 8432
imp 8433 89
+ 8115 794
= 17 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
= 247 4691
imp 8443 89
all 8444
imp 8445 89
= 59 4931
imp 8447 89
all 8448
imp 8449 89
= 1 4691
imp 1151 8451
imp 8450 8452
all 8453
imp 8454 89
imp 8446 8455
imp 8456 89
* 5119 5
+ 1158 8458
* 5119 1
+ 7711 8460
= 8459 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
+ 5119 7478
+ 0 7480
= 8473 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
= 666 4691
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 480 8487
imp 8488 89
= 7 4691
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 351 8494
imp 8495 89
+ 1202 7478
= 8497 7481
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8496 8505
imp 8506 89
imp 8507 89
imp 8489 8508
imp 8509 89
imp 8510 89
imp 8482 8511
imp 8512 89
imp 8513 89
imp 8472 8514
imp 8515 89
imp 8516 89
imp 8457 8517
imp 8518 89
s 4418
= 666 8520
imp 8521 89
all 8522
imp 8523 89
= 7 8520
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8524 8529
imp 8530 89
imp 8531 89
imp 8519 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 1131
imp 8537 89
imp 8539 288
imp 8540 89
imp 8538 8541
imp 8542 89
imp 8543 311
imp 8544 89
imp 8545 89
imp 283 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 3926 8554
all 8555
imp 8556 89
imp 8442 8557
imp 8558 89
imp 8559 89
imp 262 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
= 7093 8110
imp 8569 89
all 8570
imp 8571 89
+ 8115 1146
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 7506 7514
imp 8581 89
imp 8582 89
imp 8519 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 1131
imp 8588 89
imp 8590 288
imp 8591 89
imp 8589 8592
imp 8593 89
imp 8594 311
imp 8595 89
imp 8596 89
imp 283 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 3926 8605
all 8606
imp 8607 89
imp 8580 8608
imp 8609 89
imp 8610 89
imp 262 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
= 7241 8236
imp 8620 89
all 8621
imp 8622 89
+ 8241 1159
= 17 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
= 247 4931
imp 8632 89
all 8633
imp 8634 89
= 59 5119
imp 8636 89
all 8637
imp 8638 89
= 1 4931
imp 1151 8640
imp 8639 8641
all 8642
imp 8643 89
imp 8635 8644
imp 8645 89
* 7711 5
+ 1158 8647
v n26
* 7711 1
+ 8649 8650
= 8648 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
+ 7711 8458
+ 0 8460
= 8663 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
= 666 4931
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 480 8677
imp 8678 89
= 7 4931
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 351 8684
imp 8685 89
+ 1202 8458
= 8687 8461
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8686 8695
imp 8696 89
imp 8697 89
imp 8679 8698
imp 8699 89
imp 8700 89
imp 8672 8701
imp 8702 89
imp 8703 89
imp 8662 8704
imp 8705 89
imp 8706 89
imp 8646 8707
imp 8708 89
imp 8486 8494
imp 8710 89
imp 8711 89
imp 8709 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 1131
imp 8717 89
imp 8719 288
imp 8720 89
imp 8718 8721
imp 8722 89
imp 8723 311
imp 8724 89
imp 8725 89
imp 283 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 4197 8734
all 8735
imp 8736 89
imp 8631 8737
imp 8738 89
imp 8739 89
imp 262 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
= 3859 8236
imp 8749 89
all 8750
imp 8751 89
+ 8241 1068
= 17 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
s 4691
= 666 8761
imp 8762 89
all 8763
imp 8764 89
= 7 8761
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8765 8770
imp 8771 89
imp 8772 89
imp 8709 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 1131
imp 8778 89
imp 8780 288
imp 8781 89
imp 8779 8782
imp 8783 89
imp 8784 311
imp 8785 89
imp 8786 89
imp 283 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 4197 8795
all 8796
imp 8797 89
imp 8760 8798
imp 8799 89
imp 8800 89
imp 262 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
= 2651 8236
imp 8810 89
all 8811
imp 8812 89
+ 8241 623
= 17 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8813 8819
imp 8820 89
imp 4197 8141
all 8822
imp 8823 89
imp 8821 8824
imp 8825 89
imp 8826 89
imp 262 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
= 769 8236
imp 8836 89
all 8837
imp 8838 89
+ 8241 127
= 17 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8839 8845
imp 8846 89
imp 8847 8270
imp 8848 89
imp 8849 89
imp 262 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
* 794 142
* 8859 1
= 616 8860
imp 8858 8861
imp 8835 8862
imp 8809 8863
imp 8748 8864
+ 3373 1
* 4518 5
s 8867
= 8866 8868
imp 8869 89
all 8870
imp 8871 89
* 1 8868
+ 8873 1162
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8872 8879
imp 8880 89
= 247 5119
imp 8882 89
all 8883
imp 8884 89
= 59 7711
imp 8886 89
all 8887
imp 8888 89
= 1 5119
imp 1151 8890
imp 8889 8891
all 8892
imp 8893 89
imp 8885 8894
imp 8895 89
* 8649 5
+ 1158 8897
v n27
* 8649 1
+ 8899 8900
= 8898 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
+ 8649 8647
+ 0 8650
= 8913 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
= 666 5119
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 480 8927
imp 8928 89
= 7 5119
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 351 8934
imp 8935 89
+ 1202 8647
= 8937 8651
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8936 8945
imp 8946 89
imp 8947 89
imp 8929 8948
imp 8949 89
imp 8950 89
imp 8922 8951
imp 8952 89
imp 8953 89
imp 8912 8954
imp 8955 89
imp 8956 89
imp 8896 8957
imp 8958 89
imp 8676 8684
imp 8960 89
imp 8961 89
imp 8959 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 1131
imp 8967 89
imp 8969 288
imp 8970 89
imp 8968 8971
imp 8972 89
imp 8973 311
imp 8974 89
imp 8975 89
imp 283 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 4452 8984
all 8985
imp 8986 89
imp 8881 8987
imp 8988 89
imp 8989 89
imp 262 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
= 7093 8868
imp 8999 89
all 9000
imp 9001 89
+ 8873 1146
= 17 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9002 9008
imp 9009 89
s 4931
= 666 9011
imp 9012 89
all 9013
imp 9014 89
= 7 9011
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9015 9020
imp 9021 89
imp 9022 89
imp 8959 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 1131
imp 9028 89
imp 9030 288
imp 9031 89
imp 9029 9032
imp 9033 89
imp 9034 311
imp 9035 89
imp 9036 89
imp 283 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 4452 9045
all 9046
imp 9047 89
imp 9010 9048
imp 9049 89
imp 9050 89
imp 262 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
= 666 8868
imp 9060 89
all 9061
imp 9062 89
+ 8873 142
= 17 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9063 9069
imp 9070 89
imp 4452 8267
all 9072
imp 9073 89
imp 9071 9074
imp 9075 89
imp 9076 89
imp 262 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
= 769 8868
imp 9086 89
all 9087
imp 9088 89
+ 8873 127
= 17 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9089 9095
imp 9096 89
imp 4452 8332
all 9098
imp 9099 89
imp 9097 9100
imp 9101 89
imp 9102 89
imp 262 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
* 1541 1
= 623 9112
imp 9111 9113
imp 9085 9114
imp 9059 9115
imp 8998 9116
all 9117
+ 2962 1
* 4791 5
s 9120
= 9119 9121
imp 9122 89
all 9123
imp 9124 89
* 1 9121
+ 9126 1297
= 17 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9125 9132
imp 9133 89
= 247 7711
imp 9135 89
all 9136
imp 9137 89
= 59 8649
imp 9139 89
all 9140
imp 9141 89
= 1 7711
imp 1151 9143
imp 9142 9144
all 9145
imp 9146 89
imp 9138 9147
imp 9148 89
* 8899 5
+ 1158 9150
v n28
* 8899 1
+ 9152 9153
= 9151 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
+ 8899 8897
+ 0 8900
= 9166 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
= 666 7711
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 480 9180
imp 9181 89
= 7 7711
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 351 9187
imp 9188 89
+ 1202 8897
= 9190 8901
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9189 9198
imp 9199 89
imp 9200 89
imp 9182 9201
imp 9202 89
imp 9203 89
imp 9175 9204
imp 9205 89
imp 9206 89
imp 9165 9207
imp 9208 89
imp 9209 89
imp 9149 9210
imp 9211 89
imp 8926 8934
imp 9213 89
imp 9214 89
imp 9212 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 1131
imp 9220 89
imp 9222 288
imp 9223 89
imp 9221 9224
imp 9225 89
imp 9226 311
imp 9227 89
imp 9228 89
imp 283 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 4725 9237
all 9238
imp 9239 89
imp 9134 9240
imp 9241 89
imp 9242 89
imp 262 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
= 1572 9121
imp 9252 89
all 9253
imp 9254 89
+ 9126 274
= 17 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9255 9261
imp 9262 89
s 5119
= 666 9264
imp 9265 89
all 9266
imp 9267 89
= 7 9264
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9268 9273
imp 9274 89
imp 9275 89
imp 9212 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 1131
imp 9281 89
imp 9283 288
imp 9284 89
imp 9282 9285
imp 9286 89
imp 9287 311
imp 9288 89
imp 9289 89
imp 283 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 4725 9298
all 9299
imp 9300 89
imp 9263 9301
imp 9302 89
imp 9303 89
imp 262 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
= 666 9121
imp 9313 89
all 9314
imp 9315 89
+ 9126 142
= 17 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 4725 8332
all 9325
imp 9326 89
imp 9324 9327
imp 9328 89
imp 9329 89
imp 262 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
= 769 9121
imp 9339 89
all 9340
imp 9341 89
+ 9126 127
= 17 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
= 17 4691
imp 9351 8451
imp 9351 89
imp 9353 288
imp 9354 89
imp 9352 9355
imp 9356 89
imp 9357 311
imp 9358 89
imp 9359 89
imp 283 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 4725 9368
all 9369
imp 9370 89
imp 9350 9371
imp 9372 89
imp 9373 89
imp 262 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
* 1176 1
= 17 9383
imp 9382 9384
imp 9338 9385
imp 9312 9386
imp 9251 9387
all 9388
all 9389
* 7317 5
s 9391
= 2663 9392
imp 9393 89
all 9394
imp 9395 89
* 1 9392
+ 9397 616
= 17 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9396 9403
imp 9404 89
= 247 8649
imp 9406 89
all 9407
imp 9408 89
= 59 8899
imp 9410 89
all 9411
imp 9412 89
= 1 8649
imp 1151 9414
imp 9413 9415
all 9416
imp 9417 89
imp 9409 9418
imp 9419 89
* 9152 5
+ 1158 9421
v n29
* 9152 1
+ 9423 9424
= 9422 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
+ 9152 9150
+ 0 9153
= 9437 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
= 666 8649
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 480 9451
imp 9452 89
= 7 8649
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 351 9458
imp 9459 89
+ 1202 9150
= 9461 9154
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9460 9469
imp 9470 89
imp 9471 89
imp 9453 9472
imp 9473 89
imp 9474 89
imp 9446 9475
imp 9476 89
imp 9477 89
imp 9436 9478
imp 9479 89
imp 9480 89
imp 9420 9481
imp 9482 89
imp 9179 9187
imp 9484 89
imp 9485 89
imp 9483 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 1131
imp 9491 89
imp 9493 288
imp 9494 89
imp 9492 9495
imp 9496 89
imp 9497 311
imp 9498 89
imp 9499 89
imp 283 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 4965 9508
all 9509
imp 9510 89
imp 9405 9511
imp 9512 89
imp 9513 89
imp 262 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
= 1572 9392
imp 9523 89
all 9524
imp 9525 89
+ 9397 274
= 17 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9526 9532
imp 9533 89
s 7711
= 666 9535
imp 9536 89
all 9537
imp 9538 89
= 7 9535
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9539 9544
imp 9545 89
imp 9546 89
imp 9483 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 1131
imp 9552 89
imp 9554 288
imp 9555 89
imp 9553 9556
imp 9557 89
imp 9558 311
imp 9559 89
imp 9560 89
imp 283 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 4965 9569
all 9570
imp 9571 89
imp 9534 9572
imp 9573 89
imp 9574 89
imp 262 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
= 666 9392
imp 9584 89
all 9585
imp 9586 89
+ 9397 142
= 17 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 4965 9368
all 9596
imp 9597 89
imp 9595 9598
imp 9599 89
imp 9600 89
imp 262 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
= 769 9392
imp 9610 89
all 9611
imp 9612 89
+ 9397 127
= 17 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
= 17 4931
imp 9622 8640
imp 9622 89
imp 9624 288
imp 9625 89
imp 9623 9626
imp 9627 89
imp 9628 311
imp 9629 89
imp 9630 89
imp 283 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 4965 9639
all 9640
imp 9641 89
imp 9621 9642
imp 9643 89
imp 9644 89
imp 262 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 2788
imp 9609 9654
imp 9583 9655
imp 9522 9656
all 9657
all 9658
all 9659
spec 9660 623 3169
spec 9390 274 9661
spec 9118 127 9662
spec 8865 5 9663
mp 8619 9664 3169
mp 8568 9665 3169
mp 8430 9666 3169
mp 8155 9667 3169
refl 274
law 9669
subst 980 274 8404 9668 9670
* 8859 17
* 9672 1
= 9673 8401
= 1162 1297
imp 9675 4091
imp 9675 89
imp 9677 2766
imp 9678 89
imp 9676 9679
imp 9680 89
= 338 1412
imp 9682 89
all 9683
imp 9684 89
+ 3733 1
= 9686 2838
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
* 1415 17
+ 9694 3890
= 9695 3894
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 4200 9703
imp 9704 89
imp 9705 89
imp 9693 9706
imp 9707 89
imp 9708 89
imp 4186 9709
imp 9710 89
imp 9711 89
imp 4176 9712
imp 9713 89
imp 9714 89
imp 4160 9715
imp 9716 89
= 9686 4275
imp 9718 89
all 9719
imp 9720 89
imp 9721 4284
imp 9722 89
imp 9723 89
imp 9717 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
= 142 1162
imp 9729 9730
imp 9729 89
= 142 51
imp 9732 9733
imp 9734 89
imp 9731 9735
imp 9736 89
= 9686 2835
imp 9738 89
all 9739
imp 9740 89
imp 9741 3927
imp 9742 89
imp 9743 89
imp 9717 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
= 616 1162
imp 9749 9750
imp 9749 89
= 616 51
imp 9752 9753
imp 9754 89
imp 9751 9755
imp 9756 89
= 9686 1415
imp 9758 89
all 9759
imp 9760 89
= 338 1415
imp 9762 89
all 9763
imp 9764 89
+ 4004 1
= 9766 2835
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9741 89
imp 9685 9774
imp 9775 89
* 2835 1415
+ 9777 3619
= 9778 3623
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9776 9786
imp 9787 89
imp 9788 89
imp 9773 9789
imp 9790 89
imp 9791 89
imp 3915 9792
imp 9793 89
imp 9794 89
imp 3905 9795
imp 9796 89
imp 9797 89
imp 3889 9798
imp 9799 89
= 338 2835
imp 9801 89
all 9802
imp 9803 89
+ 4275 1
= 9805 2838
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9804 9810
imp 9811 89
= 9766 2838
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9765 9817
imp 9818 89
* 2838 2835
+ 9820 3890
= 9821 3894
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9819 9829
imp 9830 89
imp 9831 89
imp 9812 9832
imp 9833 89
imp 9834 89
imp 4186 9835
imp 9836 89
imp 9837 89
imp 4176 9838
imp 9839 89
imp 9840 89
imp 4160 9841
imp 9842 89
= 9766 3621
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9765 9848
imp 9849 89
* 2835 17
+ 9851 4161
= 9852 4165
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 4455 9860
imp 9861 89
imp 9862 89
imp 9850 9863
imp 9864 89
imp 9865 89
imp 4441 9866
imp 9867 89
imp 9868 89
imp 4431 9869
imp 9870 89
imp 9871 89
imp 4415 9872
imp 9873 89
imp 9816 4198
imp 9875 89
imp 9876 89
imp 9874 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
= 623 1297
imp 9882 9883
imp 9882 89
= 623 51
imp 9885 9886
imp 9887 89
imp 9884 9888
imp 9889 89
= 9766 4518
imp 9891 89
all 9892
imp 9893 89
imp 9894 4527
imp 9895 89
imp 9896 89
imp 9874 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
= 274 1297
imp 9902 9903
imp 9902 89
= 274 51
imp 9905 9906
imp 9907 89
imp 9904 9908
imp 9909 89
= 1297 1412
= 127 1412
imp 9911 9912
imp 9911 89
imp 9914 2740
imp 9915 89
imp 9913 9916
imp 9917 89
* 8403 1
= 274 9919
imp 8288 9920
imp 9918 9921
imp 9910 9922
imp 9890 9923
imp 9770 9924
imp 9843 9925
imp 4160 9926
= 338 2838
imp 9928 89
all 9929
imp 9930 89
+ 4518 1
= 9932 3621
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9931 9937
imp 9938 89
= 9805 3621
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9804 9944
imp 9945 89
* 3621 2838
+ 9947 4161
= 9948 4165
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9946 9956
imp 9957 89
imp 9958 89
imp 9939 9959
imp 9960 89
imp 9961 89
imp 4441 9962
imp 9963 89
imp 9964 89
imp 4431 9965
imp 9966 89
imp 9967 89
imp 4415 9968
imp 9969 89
= 9805 3892
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9804 9975
imp 9976 89
* 2838 17
+ 9978 4416
= 9979 4420
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 4728 9987
imp 9988 89
imp 9989 89
imp 9977 9990
imp 9991 89
imp 9992 89
imp 4714 9993
imp 9994 89
imp 9995 89
imp 4704 9996
imp 9997 89
imp 9998 89
imp 4688 9999
imp 10000 89
imp 9943 4453
imp 10002 89
imp 10003 89
imp 10001 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
= 794 1412
imp 10009 10010
imp 10009 89
= 794 51
imp 10012 10013
imp 10014 89
imp 10011 10015
imp 10016 89
= 9805 4791
imp 10018 89
all 10019
imp 10020 89
imp 10021 4800
imp 10022 89
imp 10023 89
imp 10001 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
= 616 1412
imp 10029 10030
imp 10029 89
imp 10032 9753
imp 10033 89
imp 10031 10034
imp 10035 89
= 1412 1415
= 5 1415
imp 10037 10038
imp 10037 89
imp 10040 2775
imp 10041 89
imp 10039 10042
imp 10043 89
= 1412 2835
imp 10045 3883
imp 10045 89
imp 10047 288
imp 10048 89
imp 10046 10049
imp 10050 89
* 1556 1
= 616 10052
imp 10051 10053
imp 10044 10054
imp 10036 10055
imp 10017 10056
imp 9809 10057
imp 9970 10058
imp 4415 10059
all 10060
= 338 3621
imp 10062 89
all 10063
imp 10064 89
+ 4791 1
= 10066 3892
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10065 10071
imp 10072 89
= 9932 3892
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 9931 10078
imp 10079 89
* 3892 3621
+ 10081 4416
= 10082 4420
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 10080 10090
imp 10091 89
imp 10092 89
imp 10073 10093
imp 10094 89
imp 10095 89
imp 4714 10096
imp 10097 89
imp 10098 89
imp 4704 10099
imp 10100 89
imp 10101 89
imp 4688 10102
imp 10103 89
= 9932 4163
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 9931 10109
imp 10110 89
* 3621 17
+ 10112 4689
= 10113 4693
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 4968 10121
imp 10122 89
imp 10123 89
imp 10111 10124
imp 10125 89
imp 10126 89
imp 4954 10127
imp 10128 89
imp 10129 89
imp 4944 10130
imp 10131 89
imp 10132 89
imp 4928 10133
imp 10134 89
imp 10077 4726
imp 10136 89
imp 10137 89
imp 10135 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
= 1068 1415
imp 10143 10144
imp 10143 89
= 1068 51
imp 10146 10147
imp 10148 89
imp 10145 10149
imp 10150 89
= 9932 7317
imp 10152 89
all 10153
imp 10154 89
imp 10155 7326
imp 10156 89
imp 10157 89
imp 10135 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 4581
imp 10163 89
imp 10165 2766
imp 10166 89
imp 10164 10167
imp 10168 89
= 1415 2835
= 5 2835
imp 10170 10171
imp 10170 89
imp 10173 2775
imp 10174 89
imp 10172 10175
imp 10176 89
= 1415 2838
imp 10178 4154
imp 10178 89
imp 10180 288
imp 10181 89
imp 10179 10182
imp 10183 89
= 17 9112
imp 10184 10185
imp 10177 10186
imp 10169 10187
imp 10151 10188
imp 9936 10189
imp 10104 10190
imp 4688 10191
all 10192
all 10193
= 338 3892
imp 10195 89
all 10196
imp 10197 89
+ 7317 1
= 10199 4163
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10198 10204
imp 10205 89
= 10066 4163
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10065 10211
imp 10212 89
* 4163 3892
+ 10214 4689
= 10215 4693
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10213 10223
imp 10224 89
imp 10225 89
imp 10206 10226
imp 10227 89
imp 10228 89
imp 4954 10229
imp 10230 89
imp 10231 89
imp 4944 10232
imp 10233 89
imp 10234 89
imp 4928 10235
imp 10236 89
= 10066 4418
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10065 10242
imp 10243 89
* 3892 17
+ 10245 4929
= 10246 4933
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 7516 10254
imp 10255 89
imp 10256 89
imp 10244 10257
imp 10258 89
imp 10259 89
imp 7502 10260
imp 10261 89
imp 10262 89
imp 7492 10263
imp 10264 89
imp 10265 89
imp 7477 10266
imp 10267 89
imp 10210 4966
imp 10269 89
imp 10270 89
imp 10268 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 8347
imp 10276 89
imp 10278 2740
imp 10279 89
imp 10277 10280
imp 10281 89
s 4163
= 10066 10283
imp 10284 89
all 10285
imp 10286 89
= 7 10283
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10287 10292
imp 10293 89
imp 10294 89
imp 10268 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 4840
imp 10300 89
imp 10302 2766
imp 10303 89
imp 10301 10304
imp 10305 89
= 2835 2838
= 5 2838
imp 10307 10308
imp 10307 89
imp 10310 2775
imp 10311 89
imp 10309 10312
imp 10313 89
= 2835 3621
imp 10315 4409
imp 10315 89
imp 10317 288
imp 10318 89
imp 10316 10319
imp 10320 89
imp 10321 2788
imp 10314 10322
imp 10306 10323
imp 10282 10324
imp 10070 10325
imp 10237 10326
imp 4928 10327
all 10328
all 10329
all 10330
= 338 4163
imp 10332 89
all 10333
imp 10334 89
+ 10283 1
= 10336 4418
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10335 10341
imp 10342 89
= 10199 4418
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10198 10348
imp 10349 89
* 4418 4163
+ 10351 4929
= 10352 4933
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 10350 10360
imp 10361 89
imp 10362 89
imp 10343 10363
imp 10364 89
imp 10365 89
imp 7502 10366
imp 10367 89
imp 10368 89
imp 7492 10369
imp 10370 89
imp 10371 89
imp 7477 10372
imp 10373 89
= 2663 4691
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 2662 10379
imp 10380 89
+ 2706 7478
= 10382 7481
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 8496 10390
imp 10391 89
imp 10392 89
imp 10381 10393
imp 10394 89
imp 10395 89
imp 8482 10396
imp 10397 89
imp 10398 89
imp 8472 10399
imp 10400 89
imp 10401 89
imp 8457 10402
imp 10403 89
= 2663 4418
imp 10405 89
all 10406
imp 10407 89
imp 10408 7514
imp 10409 89
imp 10410 89
imp 10404 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 1102
imp 10416 89
imp 10418 2740
imp 10419 89
imp 10417 10420
imp 10421 89
= 2663 8520
imp 10423 89
all 10424
imp 10425 89
imp 10426 8529
imp 10427 89
imp 10428 89
imp 10404 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 2763
imp 10434 89
imp 10436 2766
imp 10437 89
imp 10435 10438
imp 10439 89
= 142 3621
= 5 3621
imp 10441 10442
imp 10441 89
imp 10444 2775
imp 10445 89
imp 10443 10446
imp 10447 89
= 142 3892
imp 10449 4682
imp 10449 89
imp 10451 288
imp 10452 89
imp 10450 10453
imp 10454 89
imp 10455 2788
imp 10448 10456
imp 10440 10457
imp 10422 10458
imp 10203 10459
imp 10374 10460
imp 7477 10461
all 10462
all 10463
all 10464
all 10465
= 338 4418
imp 10467 89
all 10468
imp 10469 89
+ 8520 1
= 10471 4691
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
* 4691 623
+ 10479 7478
= 10480 7481
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10381 10488
imp 10489 89
imp 10490 89
imp 10478 10491
imp 10492 89
imp 10493 89
imp 8482 10494
imp 10495 89
imp 10496 89
imp 8472 10497
imp 10498 89
imp 10499 89
imp 8457 10500
imp 10501 89
= 2663 4931
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 2662 10507
imp 10508 89
+ 2706 8458
= 10510 8461
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 8686 10518
imp 10519 89
imp 10520 89
imp 10509 10521
imp 10522 89
imp 10523 89
imp 8672 10524
imp 10525 89
imp 10526 89
imp 8662 10527
imp 10528 89
imp 10529 89
imp 8646 10530
imp 10531 89
imp 10378 8494
imp 10533 89
imp 10534 89
imp 10532 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 1102
imp 10540 89
imp 10542 2740
imp 10543 89
imp 10541 10544
imp 10545 89
= 2663 8761
imp 10547 89
all 10548
imp 10549 89
imp 10550 8770
imp 10551 89
imp 10552 89
imp 10532 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 2763
imp 10558 89
imp 10560 2766
imp 10561 89
imp 10559 10562
imp 10563 89
= 142 4163
imp 10565 4922
imp 10565 89
imp 10567 288
imp 10568 89
imp 10566 10569
imp 10570 89
imp 10571 2788
imp 2779 10572
imp 10564 10573
imp 10546 10574
imp 10408 10575
imp 10502 10576
imp 8457 10577
all 10578
all 10579
all 10580
all 10581
all 10582
= 2651 4931
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 2649 10588
imp 10589 89
+ 2671 8458
= 10591 8461
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10509 10599
imp 10600 89
imp 10601 89
imp 10590 10602
imp 10603 89
imp 10604 89
imp 8672 10605
imp 10606 89
imp 10607 89
imp 8662 10608
imp 10609 89
imp 10610 89
imp 8646 10611
imp 10612 89
= 2663 5119
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 2662 10618
imp 10619 89
+ 2706 8647
= 10621 8651
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 8936 10629
imp 10630 89
imp 10631 89
imp 10620 10632
imp 10633 89
imp 10634 89
imp 8922 10635
imp 10636 89
imp 10637 89
imp 8912 10638
imp 10639 89
imp 10640 89
imp 8896 10641
imp 10642 89
imp 10643 2732
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 1102
imp 10648 89
imp 10650 2740
imp 10651 89
imp 10649 10652
imp 10653 89
imp 10643 2757
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 2763
imp 10659 89
imp 10661 2766
imp 10662 89
imp 10660 10663
imp 10664 89
imp 10665 2790
imp 10654 10666
imp 2698 10667
imp 10613 10668
imp 8646 10669
all 10670
all 10671
all 10672
all 10673
all 10674
all 10675
+ 8899 1178
= 2624 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
+ 8649 1541
= 10689 2637
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
+ 8649 1543
= 2672 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 2670 10706
imp 10707 89
imp 10708 89
imp 2658 10709
imp 10710 89
imp 10711 89
imp 10697 10712
imp 10713 89
imp 10714 89
imp 10688 10715
imp 10716 89
imp 10717 89
imp 2623 10718
imp 10719 89
+ 9152 1163
= 1161 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
+ 8899 1176
= 10733 1179
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
= 2707 10677
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 1201 10749
imp 10750 89
imp 10751 89
imp 2705 10752
imp 10753 89
imp 10754 89
imp 10741 10755
imp 10756 89
imp 10757 89
imp 10732 10758
imp 10759 89
imp 10760 89
imp 1157 10761
imp 10762 89
imp 10763 2732
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 1102
imp 10768 89
imp 10770 2740
imp 10771 89
imp 10769 10772
imp 10773 89
imp 10763 2757
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 2763
imp 10779 89
imp 10781 2766
imp 10782 89
imp 10780 10783
imp 10784 89
imp 10785 2790
imp 10774 10786
imp 2698 10787
imp 10720 10788
imp 2623 10789
all 10790
all 10791
all 10792
all 10793
all 10794
all 10795
all 10796
spec 2803 2835 3169
spec 10797 1415 10798
spec 10676 1412 10799
spec 10583 1297 10800
spec 10466 1162 10801
spec 10331 616 10802
spec 10194 142 10803
spec 10061 17 10804
spec 9927 1 10805
mp 3889 10806 3169
mp 9800 10807 3169
mp 9761 10808 3169
mp 9757 10809 3169
mp 9737 10810 3169
mp 9681 10811 3169
mp 8162 10812 3169
refl 142
law 10814
subst 285 142 5894 10813 10815
* 9672 8404
= 10817 1
* 616 623
* 127 10819
* 17 10820
* 5 10821
* 1 10822
* 4624 469
* 10824 59
= 1 8401
= 8401 1
* 10821 64
* 623 794
* 142 10829
* 127 10830
* 10831 5815
= 10832 1
* 5 10820
* 1 10834
* 17 10835
* 17 10830
* 5 10837
* 127 10838
= 10839 1
* 17 10834
* 1 10841
* 127 10837
* 5 10843
= 10844 59
= 10843 1
* 5815 10820
spec 5819 10820 5822
* 69 10820
* 469 10830
* 1 10830
= 10850 10851
refl 10849
law 10853
subst 10852 69 5815 5827 10854
= 1 10850
spec 5833 10820 5834
subst 10856 10849 10841 10857 10854
subst 10846 10849 10847 10855 10858
subst 10846 10847 10822 10848 10859
refl 10842
law 10861
subst 10845 10841 10822 10860 10862
* 5668 10834
spec 5739 10834 5740
* 70 10834
* 163 10837
* 1 10837
= 10867 10868
refl 10866
law 10870
subst 10869 70 5668 5715 10871
= 1 10867
spec 5750 10834 5756
subst 10873 10866 10836 10874 10871
subst 10840 10866 10864 10872 10875
subst 10840 10864 10842 10865 10876
subst 10840 10842 10823 10863 10877
* 10820 64
* 17 10879
* 10830 5815
* 127 10881
= 10882 360
= 10881 1
* 5 10819
* 1 10885
* 127 10886
* 17 10829
* 5 10888
* 142 10889
= 10890 1
* 127 10885
* 1 10892
* 142 10888
* 5 10894
= 10895 59
= 10894 1
* 5670 10819
* 2153 1
* 17 1716
= 10899 10900
spec 5820 127 5821
spec 10901 10819 10902
* 163 10819
* 161 10829
* 1 10829
= 10905 10906
* 1 142
= 1716 10908
spec 66 127 3169
spec 10909 5 10910
refl 10904
law 10912
subst 10907 163 5670 10911 10913
= 1 10905
* 142 70
= 3581 10916
spec 5434 5 5435
spec 10917 10819 10918
subst 10915 10904 10892 10919 10913
subst 10897 10904 10898 10914 10920
subst 10897 10898 10834 10903 10921
refl 10893
law 10923
subst 10896 10892 10834 10922 10924
* 5692 10885
* 5 142
* 10927 1
* 5 1716
= 10928 10929
spec 85 127 5687
spec 10930 10885 10931
* 360 10885
* 1714 10888
* 1 10888
= 10934 10935
spec 10909 1 10910
refl 10933
law 10938
subst 10936 360 5692 10937 10939
= 1 10934
spec 5434 1 5435
spec 5753 10885 10942
subst 10941 10933 10887 10943 10939
subst 10891 10933 10926 10940 10944
subst 10891 10926 10893 10932 10945
subst 10891 10893 10835 10925 10946
* 10819 64
* 127 10948
* 10829 5815
* 142 10950
= 10951 1716
= 10950 1
* 5 623
* 1 10954
* 616 10955
* 17 794
* 5 10957
* 623 10958
= 10959 1
* 616 10954
* 1 10961
* 623 10957
* 5 10963
= 10964 59
= 10963 1
* 5683 623
* 17 623
* 10968 1
* 17 2451
= 10969 10970
spec 5820 616 5821
spec 10971 623 10972
* 1808 623
* 2706 794
* 1 794
= 10975 10976
* 1 623
= 2451 10978
spec 66 616 3169
spec 10979 5 10980
refl 10974
law 10982
subst 10977 1808 5683 10981 10983
= 1 10975
* 2706 1
* 623 70
= 10986 10987
* 794 59
= 10052 10989
all 10990
spec 86 616 3169
spec 10991 5 10992
spec 10988 623 10993
subst 10985 10974 10961 10994 10983
subst 10966 10974 10967 10984 10995
subst 10966 10967 10885 10973 10996
refl 10962
law 10998
subst 10965 10961 10885 10997 10999
* 5442 10954
* 10954 1
* 5 2451
= 11002 11003
spec 85 616 5687
spec 11004 10954 11005
* 1811 10954
* 2449 10957
* 1 10957
= 11008 11009
spec 10979 1 10980
refl 11007
law 11012
subst 11010 1811 5442 11011 11013
= 1 11008
spec 10991 1 10992
spec 5703 10954 11016
subst 11015 11007 10956 11017 11013
subst 10960 11007 11001 11014 11018
subst 10960 11001 10962 11006 11019
subst 10960 10962 10886 11000 11020
* 623 64
* 616 11022
* 794 5815
* 623 11024
= 11025 2451
= 11024 1
* 1 2449
* 5 4650
= 11029 59
= 1558 10976
spec 66 623 3169
spec 11031 5 11032
refl 11028
law 11034
subst 11030 2449 10954 11033 11035
* 10978 5
* 5 794
* 11038 1
* 5 1558
= 11039 11040
spec 85 623 5687
spec 11041 5 11042
* 2451 5
* 1556 17
= 11045 5668
spec 11031 1 11032
refl 11044
law 11048
subst 11046 2451 10978 11047 11049
= 1 11045
* 1068 59
= 9112 11052
all 11053
spec 86 623 3169
spec 11054 1 11055
spec 10990 5 11056
subst 11051 11044 11022 11057 11049
subst 11027 11044 11037 11050 11058
subst 11027 11037 11028 11043 11059
subst 11027 11028 10955 11036 11060
refl 11023
law 11062
subst 11026 11022 10955 11061 11063
* 10829 1
* 623 1558
= 11065 11066
spec 10991 623 10992
spec 11067 64 11068
subst 10953 11023 10956 11064 11069
subst 10953 10956 10886 11021 11070
refl 10949
law 11072
subst 10952 10948 10886 11071 11073
* 10830 1
* 142 11065
= 11075 11076
spec 5434 10819 5435
spec 11077 64 11078
subst 10884 10949 10887 11074 11079
subst 10884 10887 10835 10947 11080
refl 10880
law 11082
subst 10883 10879 10835 11081 11083
* 10831 1
* 127 11075
= 11085 11086
spec 5754 10820 5755
spec 11087 64 11088
subst 10833 10880 10836 11084 11089
subst 10833 10836 10823 10878 11090
* 10821 59
* 10831 69
= 11093 11085
= 70 5668
spec 66 5 3169
spec 11095 1 11096
refl 11092
law 11098
subst 11094 59 64 11097 11099
* 1 69
= 8401 11101
= 8395 1
* 10819 2158
* 10829 1810
= 11105 1
* 17 3252
* 616 11107
* 127 3173
* 623 11109
= 11110 1
* 616 3252
* 17 11112
* 623 3173
* 127 11114
= 11115 360
= 11114 1
* 127 616
* 11118 623
* 142 623
* 11120 1
* 142 2451
= 11121 11122
spec 5434 616 5435
spec 11123 623 11124
* 5674 623
* 623 142
* 11127 794
= 11128 10976
spec 10979 127 10980
refl 11126
law 11131
subst 11129 5674 11118 11130 11132
= 1 11128
* 11127 1
* 623 1716
= 11135 11136
spec 10991 127 10992
spec 11137 623 11138
subst 11134 11126 11112 11139 11132
subst 11117 11126 11119 11133 11140
subst 11117 11119 10820 11125 11141
refl 11113
law 11143
subst 11116 11112 10820 11142 11144
* 5804 3252
* 3252 1
* 127 2451
= 11147 11148
spec 5754 616 5755
spec 11149 3252 11150
* 1583 3252
* 8403 3173
* 1 3173
= 11153 11154
spec 10979 17 10980
refl 11152
law 11157
subst 11155 1583 5804 11156 11158
= 1 11153
* 623 360
= 9919 11161
spec 10991 17 10992
spec 11162 3252 11163
subst 11160 11152 11108 11164 11158
subst 11111 11152 11146 11159 11165
subst 11111 11146 11113 11151 11166
subst 11111 11113 10821 11145 11167
* 623 2158
* 616 11169
* 794 1810
* 623 11171
= 11172 2451
= 11171 1
* 17 8403
* 127 8859
= 11176 360
spec 11031 127 11032
refl 11175
law 11179
subst 11177 8403 3252 11178 11180
* 10968 127
* 127 794
* 11183 1
* 127 1558
= 11184 11185
spec 5754 623 5755
spec 11186 127 11187
* 2706 127
* 794 127
* 11190 142
= 11191 10908
spec 11031 17 11032
refl 11189
law 11194
subst 11192 2706 10968 11193 11195
= 1 11191
* 11190 1
* 794 360
= 11198 11199
spec 11054 17 11055
spec 11200 127 11201
subst 11197 11189 11169 11202 11195
subst 11174 11189 11182 11196 11203
subst 11174 11182 11175 11188 11204
subst 11174 11175 11107 11181 11205
refl 11170
law 11207
subst 11173 11169 11107 11206 11208
spec 11067 2158 11068
subst 11106 11170 11108 11209 11210
subst 11106 11108 10821 11168 11211
* 10819 469
* 10829 881
= 11214 11065
spec 10909 17 10910
refl 11213
law 11217
subst 11215 469 2158 11216 11218
* 1 881
= 8395 11220
spec 11031 616 11032
refl 10824
law 11223
subst 11221 4624 10819 11222 11224
subst 11103 11213 11104 11219 11225
subst 11103 11104 10821 11212 11226
refl 10825
law 11228
subst 11102 10824 10821 11227 11229
subst 10827 11092 10828 11100 11230
subst 10827 10828 10823 11091 11231
subst 10826 10825 10823 11232 11229
* 5 3252
* 1 5804
* 11234 11235
* 17 3173
* 11237 11234
= 11238 1
* 1 10821
* 5 11240
* 5 10831
* 17 11242
= 11243 1
* 64 10821
* 5815 1
* 5 70
= 11246 11247
spec 85 5 5687
spec 11248 10821 11249
* 59 10821
* 69 10831
* 1 10831
= 11252 11253
refl 11251
law 11255
subst 11254 59 64 11097 11256
= 1 11252
spec 5820 1 5821
spec 84 10821 11259
subst 11258 11251 11241 11260 11256
subst 11244 11251 11245 11257 11261
subst 11244 11245 10823 11250 11262
* 3252 11235
* 5 11264
* 3173 11234
* 17 11266
= 11267 70
= 11266 1
* 17 10819
* 1 11270
* 127 11271
* 127 10829
* 5 11273
* 142 11274
= 11275 1
* 127 11270
* 1 11277
* 142 11273
* 5 11279
= 11280 59
= 11279 1
* 2158 10819
* 1810 1
* 127 1716
= 11284 11285
spec 5754 127 5755
spec 11286 10819 11287
* 469 10819
* 881 10829
= 11290 10906
refl 11289
law 11292
subst 11291 469 2158 11216 11293
= 1 11290
* 881 1
* 142 360
= 11296 11297
spec 5434 17 5435
spec 11298 10819 11299
subst 11295 11289 11277 11300 11293
subst 11282 11289 11283 11294 11301
subst 11282 11283 10821 11288 11302
refl 11278
law 11304
subst 11281 11277 10821 11303 11305
* 5692 11270
spec 10930 11270 10931
* 360 11270
* 1714 11273
* 1 11273
= 11310 11311
refl 11309
law 11313
subst 11312 360 5692 10937 11314
= 1 11310
spec 5753 11270 10942
subst 11316 11309 11272 11317 11314
subst 11276 11309 11307 11315 11318
subst 11276 11307 11278 11308 11319
subst 11276 11278 11240 11306 11320
* 623 11235
* 127 11322
* 794 11234
* 142 11324
= 11325 1716
= 11324 1
* 623 5804
* 1 11328
* 794 3252
* 5 11330
= 11331 59
= 11330 1
* 17 4624
* 127 2671
= 11335 360
refl 11334
law 11337
subst 11336 4624 10819 11222 11338
* 10968 616
spec 11186 616 11187
* 2706 616
* 11190 623
= 11343 10978
refl 11342
law 11345
subst 11344 2706 10968 11193 11346
= 1 11343
spec 11200 616 11201
subst 11348 11342 11328 11349 11346
subst 11333 11342 11340 11347 11350
subst 11333 11340 11334 11341 11351
subst 11333 11334 11270 11339 11352
refl 11329
law 11354
subst 11332 11328 11270 11353 11355
* 10978 5804
spec 11041 5804 11042
* 2451 5804
* 1556 3252
* 1 3252
= 11360 11361
refl 11359
law 11363
subst 11362 2451 10978 11047 11364
= 1 11360
spec 10990 5804 11056
subst 11366 11359 11322 11367 11364
subst 11327 11359 11357 11365 11368
subst 11327 11357 11329 11358 11369
subst 11327 11329 11271 11356 11370
refl 11323
law 11372
subst 11326 11322 11271 11371 11373
* 3173 1
* 142 1558
= 11375 11376
spec 5434 623 5435
spec 11377 11235 11378
subst 11269 11323 11272 11374 11379
subst 11269 11272 11240 11321 11380
refl 11265
law 11382
subst 11268 11264 11240 11381 11383
* 11237 1
* 17 11375
= 11385 11386
spec 5820 3252 5821
spec 11387 11235 11388
subst 11239 11265 11241 11384 11389
subst 11239 11241 10823 11263 11390
* 11234 5894
* 11237 8404
= 11393 11385
= 8404 1
* 3252 5
= 11396 1
* 17 5442
* 127 10954
= 11399 1
* 5668 616
spec 5739 616 5740
* 70 616
* 163 623
= 11404 10978
refl 11403
law 11406
subst 11405 70 5668 5715 11407
= 1 11404
spec 5750 616 5756
subst 11409 11403 11398 11410 11407
subst 11400 11403 11401 11408 11411
subst 11400 11401 11235 11402 11412
* 127 2449
= 11414 360
refl 5883
law 11416
subst 11415 1811 5442 11011 11417
spec 11149 1 11150
subst 11397 5883 11398 11418 11419
subst 11397 11398 11235 11413 11420
= 8404 64
refl 5894
law 11423
subst 11422 1583 5804 11156 11424
subst 11395 5882 11235 11421 11425
refl 11392
law 11427
subst 11394 5894 11235 11426 11428
* 1 8404
= 10817 11430
= 9672 1
* 3173 17
= 11433 1
* 142 10957
= 11435 1
* 5670 623
spec 10901 623 10902
* 161 794
= 11439 10976
refl 11404
law 11441
subst 11440 163 5670 10911 11442
= 1 11439
spec 10917 623 10918
subst 11444 11404 11399 11445 11442
subst 11436 11404 11437 11443 11446
subst 11436 11437 11234 11438 11447
* 142 4650
= 11449 1716
refl 11414
law 11451
subst 11450 2449 10954 11033 11452
spec 11377 5 11378
subst 11434 11414 11399 11453 11454
subst 11434 11399 11234 11448 11455
= 9672 5668
refl 8404
law 11458
subst 11457 8403 3252 11178 11459
subst 11432 11396 11234 11456 11460
* 8404 5894
refl 11462
law 11463
subst 11431 8404 11234 11461 11464
subst 10818 11392 11236 11429 11465
subst 10818 11236 10823 11391 11466
subst 10818 10823 10825 11233 11467
subst 9674 5894 142 10816 11468
subst 8402 8404 274 9671 11469
subst 8397 59 794 8400 11470
subst 8391 469 1068 8394 11471
subst 8385 3265 1146 8388 11472
subst 8379 4624 1159 8382 11473
intro 11474
mp 8163 3169 3169
intro 11476
intro 11477
mp 8165 3169 11478
intro 11479
dne 11480
mp 8163 11475 11481
intro 11482
mp 8162 3169 3169
intro 11484
intro 11485
mp 8165 3169 11486
intro 11487
dne 11488
mp 8162 11483 11489
intro 11490
mp 8166 3169 3169
intro 11492
intro 11493
mp 8168 3169 11494
intro 11495
dne 11496
mp 8166 11491 11497
intro 11498
mp 8155 3169 3169
intro 11500
intro 11501
mp 8168 3169 11502
intro 11503
dne 11504
mp 8155 11499 11505
intro 11506
mp 8169 11507 3169
mp 8376 3169 11508
intro 11509
gen 11510
mp 8171 3169 11511
intro 11512
dne 11513
mp 8373 3169 11514
intro 11515
gen 11516
mp 8174 8370 11517
intro 11518
dne 11519
intro 11520
mp 7895 3169 3169
intro 11522
intro 11523
mp 7897 3169 11524
intro 11525
dne 11526
mp 7895 11521 11527
intro 11528
mp 7894 3169 3169
intro 11530
intro 11531
mp 7897 3169 11532
intro 11533
dne 11534
mp 7894 11529 11535
intro 11536
mp 7898 3169 3169
intro 11538
intro 11539
mp 7900 3169 11540
intro 11541
dne 11542
mp 7898 11537 11543
intro 11544
mp 7887 3169 3169
intro 11546
intro 11547
mp 7900 3169 11548
intro 11549
dne 11550
mp 7887 11545 11551
intro 11552
mp 7901 11553 3169
mp 8108 3169 11554
intro 11555
gen 11556
mp 7903 3169 11557
intro 11558
dne 11559
mp 8105 3169 11560
intro 11561
gen 11562
mp 7906 8102 11563
intro 11564
dne 11565
intro 11566
mp 7143 3169 3169
intro 11568
intro 11569
mp 7145 3169 11570
intro 11571
dne 11572
mp 7143 11567 11573
intro 11574
mp 7142 3169 3169
intro 11576
intro 11577
mp 7145 3169 11578
intro 11579
dne 11580
mp 7142 11575 11581
intro 11582
mp 7146 3169 3169
intro 11584
intro 11585
mp 7148 3169 11586
intro 11587
dne 11588
mp 7146 11583 11589
intro 11590
mp 7088 3169 3169
intro 11592
intro 11593
mp 7148 3169 11594
intro 11595
dne 11596
mp 7088 11591 11597
intro 11598
mp 7149 11599 3169
mp 7873 3169 11600
intro 11601
gen 11602
mp 7151 3169 11603
intro 11604
dne 11605
mp 7870 3169 11606
intro 11607
gen 11608
mp 7154 7867 11609
intro 11610
dne 11611
intro 11612
mp 6481 3169 3169
intro 11614
intro 11615
mp 6483 3169 11616
intro 11617
dne 11618
mp 6481 11613 11619
intro 11620
mp 6480 3169 3169
intro 11622
intro 11623
mp 6483 3169 11624
intro 11625
dne 11626
mp 6480 11621 11627
intro 11628
mp 6484 3169 3169
intro 11630
intro 11631
mp 6486 3169 11632
intro 11633
dne 11634
mp 6484 11629 11635
intro 11636
mp 6389 3169 3169
intro 11638
intro 11639
mp 6486 3169 11640
intro 11641
dne 11642
mp 6389 11637 11643
intro 11644
mp 6487 11645 3169
mp 7074 3169 11646
intro 11647
gen 11648
mp 6489 3169 11649
intro 11650
dne 11651
mp 7071 3169 11652
intro 11653
gen 11654
mp 6492 7069 11655
intro 11656
dne 11657
intro 11658
intro 11659
intro 11660
intro 11661
gen 11662
gen 11663
gen 11664
gen 11665
intro 11666
gen 11667
mp 6054 6375 11668
intro 11669
intro 11670
intro 11671
gen 11672
gen 11673
gen 11674
gen 11675
mp 3115 5936 11676
intro 11677
= 1 7070
= 127 17
= 142 1
mp 2767 3169 3169
intro 11682
intro 11683
mp 2769 3169 11684
intro 11685
dne 11686
= 3587 1068
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 6429 11692
imp 11693 89
= 2651 1068
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 2649 11699
imp 11700 89
= 5466 1204
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11701 11709
imp 11710 89
imp 11711 89
imp 11694 11712
imp 11713 89
imp 11714 89
imp 1187 11715
imp 11716 89
imp 11717 89
imp 1175 11718
imp 11719 89
imp 11720 89
imp 1157 11721
imp 11722 89
imp 930 89
imp 980 89
= 184 1146
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 347 11730
imp 11731 89
+ 469 1160
= 11733 1164
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
imp 1334 11741
imp 11742 89
imp 11743 89
imp 11732 11744
imp 11745 89
imp 11746 89
imp 1320 11747
imp 11748 89
imp 11749 89
imp 1310 11750
imp 11751 89
imp 11752 89
imp 1294 11753
imp 11754 89
= 184 3182
imp 11756 89
all 11757
imp 11758 89
imp 6512 89
imp 11759 11760
imp 11761 89
imp 11762 89
imp 11755 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 4887 1199
imp 11769 89
imp 11770 89
imp 11755 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11768 11776
imp 11725 11777
imp 11724 11778
imp 2655 11779
imp 11723 11780
imp 1157 11781
= 3859 1146
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 6556 11787
imp 11788 89
* 1146 127
+ 11790 1160
= 11791 1164
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11732 11799
imp 11800 89
imp 11801 89
imp 11789 11802
imp 11803 89
imp 11804 89
imp 1320 11805
imp 11806 89
imp 11807 89
imp 1310 11808
imp 11809 89
imp 11810 89
imp 1294 11811
imp 11812 89
imp 841 89
= 184 1159
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 347 11819
imp 11820 89
+ 469 1295
= 11822 1299
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 6438 11830
imp 11831 89
imp 11832 89
imp 11821 11833
imp 11834 89
imp 11835 89
imp 6425 11836
imp 11837 89
imp 11838 89
imp 6415 11839
imp 11840 89
imp 11841 89
imp 6403 11842
imp 11843 89
= 184 3473
imp 11845 89
all 11846
imp 11847 89
imp 7174 89
imp 11848 11849
imp 11850 89
imp 11851 89
imp 11844 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11729 1332
imp 11858 89
imp 11859 89
imp 11844 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11857 11865
imp 2438 11866
imp 11814 11867
imp 4887 11868
imp 11813 11869
imp 1294 11870
all 11871
= 769 1159
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 597 11877
imp 11878 89
+ 881 1295
= 11880 1299
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11821 11888
imp 11889 89
imp 11890 89
imp 11879 11891
imp 11892 89
imp 11893 89
imp 6425 11894
imp 11895 89
imp 11896 89
imp 6415 11897
imp 11898 89
imp 11899 89
imp 6403 11900
imp 11901 89
= 184 1162
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 347 11907
imp 11908 89
+ 469 1429
= 11910 1456
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 1454 11918
imp 11919 89
imp 11920 89
imp 11909 11921
imp 11922 89
imp 11923 89
imp 1440 11924
imp 11925 89
imp 11926 89
imp 1428 11927
imp 11928 89
imp 11929 89
imp 1411 11930
imp 11931 89
imp 11932 2514
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11932 2522
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11937 11942
imp 2438 11943
imp 2437 11944
imp 1786 11945
imp 11902 11946
imp 6403 11947
all 11948
all 11949
+ 1415 1811
= 2257 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
+ 1412 1688
= 11963 2271
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
+ 1412 1691
= 2290 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 2289 11980
imp 11981 89
imp 11982 89
imp 2286 11983
imp 11984 89
imp 11985 89
imp 11971 11986
imp 11987 89
imp 11988 89
imp 11962 11989
imp 11990 89
imp 11991 89
imp 2256 11992
imp 11993 89
+ 2835 2451
= 2450 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
+ 1415 1808
= 12007 2465
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
= 2480 11951
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 2479 12023
imp 12024 89
imp 12025 89
imp 2476 12026
imp 12027 89
imp 12028 89
imp 12015 12029
imp 12030 89
imp 12031 89
imp 12006 12032
imp 12033 89
imp 12034 89
imp 2448 12035
imp 12036 89
imp 12037 2514
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12037 2522
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12042 12047
imp 2438 12048
imp 2437 12049
imp 1786 12050
imp 11994 12051
imp 2256 12052
all 12053
all 12054
all 12055
spec 2537 794 3169
spec 12056 623 12057
spec 11950 616 12058
spec 11872 274 12059
spec 11782 142 12060
mp 2623 12061 3169
mp 2694 12062 3169
mp 2698 12063 3169
mp 2782 12064 3169
mp 2774 12065 3169
mp 2762 12066 3169
mp 2737 3169 12067
intro 12068
mp 2765 11687 12069
subst 874 17 51 12070 5265
mp 2741 3169 3169
intro 12072
intro 12073
mp 2743 3169 12074
intro 12075
dne 12076
mp 2739 12077 3169
subst 11681 51 17 12071 12078
mp 11680 3169 12079
intro 12080
mp 2764 3169 3169
intro 12082
intro 12083
mp 2769 3169 12084
intro 12085
dne 12086
imp 11776 11768
imp 11844 2564
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 11844 2573
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12093 12098
all 12099
= 2539 11972
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 2316 12108
imp 12109 89
imp 12110 89
imp 2289 12111
imp 12112 89
imp 12113 89
imp 11971 12114
imp 12115 89
imp 12116 89
imp 11962 12117
imp 12118 89
imp 12119 89
imp 2256 12120
imp 12121 89
imp 12122 2564
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12122 2573
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12127 12132
all 12133
all 12134
spec 2582 794 3169
spec 12135 623 12136
spec 12100 616 12137
spec 12088 142 12138
mp 2737 12139 3169
mp 2762 12087 12140
subst 874 17 142 12141 5265
mp 2738 3169 3169
intro 12143
intro 12144
mp 2743 3169 12145
intro 12146
dne 12147
mp 2737 12148 3169
subst 11681 142 17 12142 12149
mp 11680 3169 12150
intro 12151
mp 2739 12081 12152
intro 12153
dne 12154
subst 1103 127 17 12155 6300
subst 874 17 127 12156 5265
= 142 5267
mp 2776 3169 3169
intro 12159
intro 12160
mp 2778 3169 12161
intro 12162
dne 12163
mp 2774 12164 3169
subst 1131 5 51 12165 5371
* 142 51
* 12167 1
= 142 12168
mp 2783 3169 3169
intro 12170
intro 12171
mp 2785 3169 12172
intro 12173
dne 12174
mp 2782 12175 3169
subst 2235 1 51 12176 5424
* 12167 51
= 1 12178
* 127 51
* 12180 51
= 12178 1
spec 53 127 3169
= 12178 52
refl 12181
law 12185
subst 12184 12180 127 12183 12186
subst 12182 12180 127 12183 12187
subst 12179 12181 127 12188 12186
subst 12169 51 1 12177 12189
subst 12158 51 5 12166 12190
subst 11679 127 17 12157 12191
mp 2788 3169 12192
intro 12193
imp 11776 89
subst 285 142 274 3169 10815
+ 6439 1176
= 12197 1204
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 1201 12205
imp 12206 89
imp 12207 89
imp 11694 12208
imp 12209 89
imp 12210 89
imp 1187 12211
imp 12212 89
imp 12213 89
imp 1175 12214
imp 12215 89
imp 12216 89
imp 1157 12217
imp 12218 89
imp 1234 12195
imp 12219 12220
imp 12093 89
imp 499 12222
imp 11755 12223
all 12224
= 2357 11972
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
+ 1297 1714
= 12237 2370
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
+ 1297 1716
= 2385 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 2384 12254
imp 12255 89
imp 12256 89
imp 2381 12257
imp 12258 89
imp 12259 89
imp 12245 12260
imp 12261 89
imp 12262 89
imp 12236 12263
imp 12264 89
imp 12265 89
imp 2356 12266
imp 12267 89
imp 12127 89
imp 499 12269
imp 12268 12270
all 12271
all 12272
spec 2589 794 3169
spec 12273 623 12274
spec 12225 616 12275
spec 12221 274 12276
mp 2694 12277 3169
mp 2698 12278 3169
subst 12195 274 142 12196 12279
mp 2739 12077 12280
subst 1103 127 51 12281 6300
+ 10829 1541
= 12283 1544
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 2658 12291
imp 12292 89
imp 12293 89
imp 2670 12294
imp 12295 89
imp 12296 89
imp 2645 12297
imp 12298 89
imp 12299 89
imp 2635 12300
imp 12301 89
imp 12302 89
imp 2623 12303
imp 12304 89
= 2663 2650
imp 12306 89
all 12307
imp 12308 89
= 2651 2650
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12309 12314
imp 12315 89
imp 12316 89
imp 12305 12317
imp 12318 89
+ 4650 1176
= 12320 1204
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 1201 12328
imp 12329 89
imp 12330 89
imp 11701 12331
imp 12332 89
imp 12333 89
imp 1187 12334
imp 12335 89
imp 12336 89
imp 1175 12337
imp 12338 89
imp 12339 89
imp 1157 12340
imp 12341 89
= 2651 2745
imp 12343 89
all 12344
imp 12345 89
imp 12346 2754
imp 12347 89
imp 12348 89
imp 12342 12349
imp 12350 89
imp 12351 89
spec 12352 616 3169
* 17 1068
+ 12354 1176
= 12355 1204
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 11694 12363
imp 12364 89
imp 12365 89
imp 1201 12366
imp 12367 89
imp 12368 89
imp 1187 12369
imp 12370 89
imp 12371 89
imp 1175 12372
imp 12373 89
imp 12374 89
imp 1157 12375
imp 12376 89
imp 12219 12377
+ 2158 1160
= 12379 1164
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 11732 12387
imp 12388 89
imp 12389 89
imp 1334 12390
imp 12391 89
imp 12392 89
imp 1320 12393
imp 12394 89
imp 12395 89
imp 1310 12396
imp 12397 89
imp 12398 89
imp 1294 12399
imp 12400 89
imp 11755 12401
all 12402
= 2409 12246
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 2381 12411
imp 12412 89
imp 12413 89
imp 2384 12414
imp 12415 89
imp 12416 89
imp 12245 12417
imp 12418 89
imp 12419 89
imp 12236 12420
imp 12421 89
imp 12422 89
imp 2356 12423
imp 12424 89
imp 12268 12425
all 12426
all 12427
spec 2435 794 3169
spec 12428 623 12429
spec 12403 616 12430
spec 12378 274 12431
mp 2694 12432 3169
mp 12305 3169 12433
imp 5358 5332
imp 2655 12435
= 3587 5
imp 12437 89
all 12438
imp 12439 89
imp 123 12440
imp 5403 12441
all 12442
spec 140 667 3169
spec 12443 616 12444
spec 12436 900 12445
mp 2698 12446 3169
spec 117 616 3169
mp 5347 12447 12448
mp 12309 3169 12449
spec 107 900 3169
mp 12313 12450 12451
intro 12452
mp 12316 12434 12453
intro 12454
mp 12319 12353 12455
intro 12456
subst 11768 274 142 12196 12457
mp 2762 12087 12458
subst 874 17 142 12459 5265
= 616 6324
mp 2773 3169 3169
intro 12462
intro 12463
mp 2778 3169 12464
intro 12465
dne 12466
mp 2771 12467 3169
subst 1131 5 274 12468 5371
* 51 616
* 12470 1
= 616 12471
* 12470 51
= 1 12473
* 51 274
* 12475 51
= 12473 1
* 274 51
spec 53 274 3169
= 12473 52
spec 56 274 3169
refl 12476
law 12482
subst 12480 12475 274 12481 12483
subst 12477 12478 274 12479 12484
subst 12474 12476 274 12485 12483
subst 12472 51 1 12177 12486
subst 12461 274 5 12469 12487
subst 6304 274 142 12196 12488
subst 6304 142 17 12460 12489
subst 6157 51 127 12282 12490
mp 2788 3169 12491
intro 12492
mp 2774 12194 12493
intro 12494
dne 12495
mp 2788 3169 12496
intro 12497
subst 285 142 616 3169 10815
+ 6564 1160
= 12500 1164
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 1334 12508
imp 12509 89
imp 12510 89
imp 11789 12511
imp 12512 89
imp 12513 89
imp 1320 12514
imp 12515 89
imp 12516 89
imp 1310 12517
imp 12518 89
imp 12519 89
imp 1294 12520
imp 12521 89
= 3859 1068
imp 12523 89
all 12524
imp 12525 89
imp 12526 1199
imp 12527 89
imp 12528 89
imp 12522 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 1234 12535
imp 12219 12536
+ 161 1295
= 12538 1299
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 6438 12546
imp 12547 89
imp 12548 89
imp 11879 12549
imp 12550 89
imp 12551 89
imp 6425 12552
imp 12553 89
imp 12554 89
imp 6415 12555
imp 12556 89
imp 12557 89
imp 6403 12558
imp 12559 89
imp 12560 2597
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 499 12566
imp 11755 12567
all 12568
= 2317 11972
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 2316 12577
imp 12578 89
imp 12579 89
imp 2286 12580
imp 12581 89
imp 12582 89
imp 11971 12583
imp 12584 89
imp 12585 89
imp 11962 12586
imp 12587 89
imp 12588 89
imp 2256 12589
imp 12590 89
imp 12591 2597
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 499 12597
imp 12268 12598
all 12599
all 12600
spec 2608 794 3169
spec 12601 623 12602
spec 12569 616 12603
spec 12537 274 12604
mp 2694 12605 3169
mp 2698 12606 3169
subst 12195 616 142 12499 12607
mp 2739 12077 12608
subst 1103 127 51 12609 6300
imp 12309 89
imp 12313 12611
imp 12612 89
imp 12613 89
imp 2694 12614
imp 12615 89
= 3587 2745
imp 12617 89
all 12618
imp 12619 89
imp 12620 2754
imp 12621 89
imp 12622 89
imp 12219 12623
imp 12624 89
imp 12625 89
spec 12626 274 3169
mp 2694 3169 3169
mp 12313 3169 12451
mp 12309 12629 12449
intro 12630
mp 12613 12628 12631
intro 12632
mp 12616 12627 12633
intro 12634
subst 11768 616 142 12499 12635
mp 2762 12087 12636
subst 874 17 142 12637 5265
= 623 6324
= 274 616
= 616 1
imp 12641 89
imp 5332 12642
spec 204 274 3169
spec 12643 616 12644
mp 2698 12645 3169
subst 12641 142 616 3169 12196
mp 12640 12646 12647
intro 12648
mp 2774 12164 12649
subst 1131 5 51 12650 5371
= 623 6332
mp 2781 3169 3169
intro 12653
intro 12654
mp 2785 3169 12655
intro 12656
dne 12657
mp 2780 12658 3169
subst 2235 1 616 12659 5424
* 6331 623
= 1 12661
* 6331 616
= 12661 1
spec 56 616 3169
= 12661 10978
refl 12663
law 12667
subst 12666 6331 51 6356 12668
subst 12664 12470 616 12665 12669
subst 12662 12663 616 12670 12668
subst 12652 616 1 12660 12671
subst 12639 51 5 12651 12672
subst 6304 616 142 12499 12673
subst 6304 142 17 12638 12674
subst 6157 51 127 12610 12675
mp 2788 3169 12676
intro 12677
mp 2782 12498 12678
intro 12679
dne 12680
intro 12681
intro 12682
intro 12683
intro 12684
intro 12685
intro 12686
intro 12687
gen 12688
gen 12689
gen 12690
gen 12691
gen 12692
gen 12693
gen 12694
gen 12695
gen 12696
mp 2804 11678 12697
intro 12698
spec 196 17 3169
mp 2594 12700 3169
intro 12701
mp 542 3169 3169
intro 12703
intro 12704
mp 2595 3169 12705
intro 12706
dne 12707
mp 542 12702 12708
intro 12709
mp 2594 3169 3169
intro 12711
intro 12712
mp 2595 3169 12713
intro 12714
dne 12715
mp 2594 12710 12716
intro 12717
mp 2596 3169 3169
intro 12719
intro 12720
mp 2598 3169 12721
intro 12722
dne 12723
mp 2596 12718 12724
intro 12725
mp 2339 3169 3169
intro 12727
intro 12728
mp 2598 3169 12729
intro 12730
dne 12731
mp 2339 12726 12732
intro 12733
mp 2599 12734 3169
mp 89 3169 12735
intro 12736
gen 12737
mp 2601 3169 12738
intro 12739
dne 12740
intro 12741
intro 12742
intro 12743
gen 12744
gen 12745
gen 12746
gen 12747
mp 2609 12699 12748
intro 12749
+ 1810 1688
= 12751 2291
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 2286 12759
imp 12760 89
imp 12761 89
imp 2289 12762
imp 12763 89
imp 12764 89
imp 2279 12765
imp 12766 89
imp 12767 89
imp 2269 12768
imp 12769 89
imp 12770 89
imp 2256 12771
imp 12772 89
imp 2016 89
imp 597 12774
imp 12775 89
+ 881 1808
= 12777 2258
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 2476 12785
imp 12786 89
imp 12787 89
imp 12776 12788
imp 12789 89
imp 12790 89
imp 2473 12791
imp 12792 89
imp 12793 89
imp 2463 12794
imp 12795 89
imp 12796 89
imp 2448 12797
imp 12798 89
+ 161 1808
= 12800 2258
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 2479 12808
imp 12809 89
imp 12810 89
imp 12776 12811
imp 12812 89
imp 12813 89
imp 2473 12814
imp 12815 89
imp 12816 89
imp 2463 12817
imp 12818 89
imp 12819 89
imp 2448 12820
imp 12821 89
imp 12822 119
imp 12799 12823
= 247 616
imp 12825 89
all 12826
imp 12827 89
= 59 623
imp 12829 89
all 12830
imp 12831 89
imp 1151 980
imp 12832 12833
all 12834
imp 12835 89
imp 12828 12836
imp 12837 89
+ 1158 1556
= 12839 1585
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
+ 794 2449
+ 0 2451
= 12851 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
= 666 616
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 480 12865
imp 12866 89
imp 787 89
imp 347 12868
imp 12869 89
+ 7072 2449
= 12871 2452
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 12870 12879
imp 12880 89
imp 12881 89
imp 12867 12882
imp 12883 89
imp 12884 89
imp 12860 12885
imp 12886 89
imp 12887 89
imp 12850 12888
imp 12889 89
imp 12890 89
imp 12838 12891
imp 12892 89
imp 351 1612
imp 12894 89
+ 1202 2449
= 12896 2452
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12895 12904
imp 12905 89
imp 12906 89
imp 12867 12907
imp 12908 89
imp 12909 89
imp 12860 12910
imp 12911 89
imp 12912 89
imp 12850 12913
imp 12914 89
imp 12915 89
imp 12838 12916
imp 12917 89
imp 12918 119
imp 12893 12919
all 12920
= 769 623
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 597 12926
imp 12927 89
= 184 623
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 347 12933
imp 12934 89
+ 881 1556
= 12936 1585
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 12935 12944
imp 12945 89
imp 12946 89
imp 12928 12947
imp 12948 89
imp 12949 89
imp 1567 12950
imp 12951 89
imp 12952 89
imp 1555 12953
imp 12954 89
imp 12955 89
imp 1540 12956
imp 12957 89
+ 161 1556
= 12959 1585
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 1582 12967
imp 12968 89
imp 12969 89
imp 12928 12970
imp 12971 89
imp 12972 89
imp 1567 12973
imp 12974 89
imp 12975 89
imp 1555 12976
imp 12977 89
imp 12978 89
imp 1540 12979
imp 12980 89
imp 12981 119
imp 12958 12982
all 12983
all 12984
+ 1159 1811
= 2257 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
+ 1146 1688
= 12998 2271
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
+ 1146 1691
= 2290 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 2289 13015
imp 13016 89
imp 13017 89
imp 2286 13018
imp 13019 89
imp 13020 89
imp 13006 13021
imp 13022 89
imp 13023 89
imp 12997 13024
imp 13025 89
imp 13026 89
imp 2256 13027
imp 13028 89
= 2317 13007
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 2316 13037
imp 13038 89
imp 13039 89
imp 2286 13040
imp 13041 89
imp 13042 89
imp 13006 13043
imp 13044 89
imp 13045 89
imp 12997 13046
imp 13047 89
imp 13048 89
imp 2256 13049
imp 13050 89
imp 13051 119
imp 13029 13052
all 13053
all 13054
all 13055
spec 2345 142 3169
spec 13056 127 13057
spec 12985 5 13058
spec 12921 1 13059
spec 12824 17 13060
mp 2561 13061 3169
= 666 274
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 480 13067
imp 13068 89
+ 1202 1808
= 13070 2258
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 2479 13078
imp 13079 89
imp 13080 89
imp 13069 13081
imp 13082 89
imp 13083 89
imp 2473 13084
imp 13085 89
imp 13086 89
imp 2463 13087
imp 13088 89
imp 13089 89
imp 2448 13090
imp 13091 89
+ 2148 1808
= 13093 2258
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13069 13101
imp 13102 89
imp 13103 89
imp 2479 13104
imp 13105 89
imp 13106 89
imp 2473 13107
imp 13108 89
imp 13109 89
imp 2463 13110
imp 13111 89
imp 13112 89
imp 2448 13113
imp 13114 89
imp 13092 13115
+ 469 2449
= 13117 2452
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 12895 13125
imp 13126 89
imp 13127 89
imp 12870 13128
imp 13129 89
imp 13130 89
imp 12860 13131
imp 13132 89
imp 13133 89
imp 12850 13134
imp 13135 89
imp 13136 89
imp 12838 13137
imp 13138 89
+ 2158 2449
= 13140 2452
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
imp 12870 13148
imp 13149 89
imp 13150 89
imp 12895 13151
imp 13152 89
imp 13153 89
imp 12860 13154
imp 13155 89
imp 13156 89
imp 12850 13157
imp 13158 89
imp 13159 89
imp 12838 13160
imp 13161 89
imp 13139 13162
all 13163
= 2357 13007
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
+ 1068 1714
= 13176 2370
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
+ 1068 1716
= 2385 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 2384 13193
imp 13194 89
imp 13195 89
imp 2381 13196
imp 13197 89
imp 13198 89
imp 13184 13199
imp 13200 89
imp 13201 89
imp 13175 13202
imp 13203 89
imp 13204 89
imp 2356 13205
imp 13206 89
= 2409 13185
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 2381 13215
imp 13216 89
imp 13217 89
imp 2384 13218
imp 13219 89
imp 13220 89
imp 13184 13221
imp 13222 89
imp 13223 89
imp 13175 13224
imp 13225 89
imp 13226 89
imp 2356 13227
imp 13228 89
imp 13207 13229
all 13230
all 13231
spec 2435 142 3169
spec 13232 127 13233
spec 13164 17 13234
spec 13116 5 13235
mp 2313 13236 3169
mp 12773 13062 13237
subst 1985 1 17 13238 3169
mp 2594 12700 13239
intro 13240
mp 2562 3169 12705
intro 13242
dne 13243
mp 542 13241 13244
intro 13245
mp 1786 3169 3169
intro 13247
intro 13248
mp 2562 3169 13249
intro 13250
dne 13251
mp 1786 13246 13252
intro 13253
mp 2563 3169 3169
intro 13255
intro 13256
mp 2565 3169 13257
intro 13258
dne 13259
mp 2563 13254 13260
intro 13261
mp 2561 3169 3169
intro 13263
intro 13264
mp 2565 3169 13265
intro 13266
dne 13267
mp 2561 13262 13268
intro 13269
mp 2566 13270 3169
mp 89 3169 13271
intro 13272
gen 13273
mp 2568 3169 13274
intro 13275
dne 13276
intro 13277
intro 13278
intro 13279
gen 13280
gen 13281
gen 13282
gen 13283
mp 2590 12750 13284
intro 13285
= 769 665
imp 13287 89
all 13288
imp 13289 89
imp 13290 2511
imp 13291 89
imp 13292 89
imp 12822 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
spec 13296 1 3169
= 128 267
imp 13300 89
all 13301
imp 13302 89
= 769 5
imp 13304 89
all 13305
imp 13306 89
imp 739 13307
imp 2283 13308
= 666 17
imp 13310 89
all 13311
imp 13312 89
= 666 5
imp 13314 89
all 13315
imp 13316 89
imp 123 13317
imp 13313 13318
all 13319
spec 140 6 3169
spec 13320 17 13321
spec 13309 183 13322
mp 1786 13323 3169
spec 117 17 3169
mp 13303 13324 13325
mp 690 3169 13326
imp 739 201
imp 2071 13328
imp 123 13307
imp 1130 13330
all 13331
spec 140 208 3169
spec 13332 17 13333
spec 13329 183 13334
mp 542 13335 3169
mp 13303 13336 13325
mp 408 13327 13337
intro 13338
mp 2572 13263 13339
intro 13340
mp 2575 13299 13341
intro 13342
intro 13343
mp 542 13344 13244
intro 13345
mp 1786 13346 13252
intro 13347
mp 2563 13348 13260
intro 13349
mp 2561 13350 13268
intro 13351
mp 2566 13352 3169
mp 13298 3169 13353
intro 13354
gen 13355
mp 2568 3169 13356
intro 13357
dne 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 2583 13286 13364
intro 13365
= 769 616
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 597 13371
imp 13372 89
+ 161 2449
= 13374 2452
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 12895 13382
imp 13383 89
imp 13384 89
imp 13373 13385
imp 13386 89
imp 13387 89
imp 12860 13388
imp 13389 89
imp 13390 89
imp 12850 13391
imp 13392 89
imp 13393 89
imp 12838 13394
imp 13395 89
imp 2016 2477
imp 13397 89
imp 13398 89
imp 13396 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 874 89
spec 13402 1 3169
mp 2502 3169 3169
= 5 127
imp 13408 89
= 25 142
imp 13410 89
all 13411
imp 13412 89
imp 2029 13307
imp 136 13414
spec 225 5 3169
spec 13415 127 13416
= 769 6
imp 13418 89
all 13419
imp 13420 89
imp 13421 136
spec 374 5 3169
spec 13422 127 13423
mp 2506 13424 3169
mp 13413 13417 13425
mp 13409 13426 3169
mp 2071 3169 13427
spec 225 1 3169
spec 224 127 13429
spec 374 1 3169
spec 373 127 13431
mp 2510 13432 3169
mp 484 13430 13433
mp 13405 13434 3169
mp 1985 13428 13435
intro 13436
mp 2521 13407 13437
intro 13438
mp 2524 13406 13439
intro 13440
mp 13404 3169 13441
intro 13442
+ 3265 1808
= 13444 2258
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 12776 13452
imp 13453 89
imp 13454 89
imp 13069 13455
imp 13456 89
imp 13457 89
imp 2473 13458
imp 13459 89
imp 13460 89
imp 2463 13461
imp 13462 89
imp 13463 89
imp 2448 13464
imp 13465 89
+ 7072 1808
= 13467 2258
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 2476 13475
imp 13476 89
imp 13477 89
imp 13069 13478
imp 13479 89
imp 13480 89
imp 2473 13481
imp 13482 89
imp 13483 89
imp 2463 13484
imp 13485 89
imp 13486 89
imp 2448 13487
imp 13488 89
imp 1611 89
imp 1571 13490
imp 13491 89
+ 7868 2449
= 13493 2452
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13373 13501
imp 13502 89
imp 13503 89
imp 13492 13504
imp 13505 89
imp 13506 89
imp 12860 13507
imp 13508 89
imp 13509 89
imp 12850 13510
imp 13511 89
imp 13512 89
imp 12838 13513
imp 13514 89
+ 1583 2449
= 13516 2452
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 12895 13524
imp 13525 89
imp 13526 89
imp 13492 13527
imp 13528 89
imp 13529 89
imp 12860 13530
imp 13531 89
imp 13532 89
imp 12850 13533
imp 13534 89
imp 13535 89
imp 12838 13536
imp 13537 89
imp 13538 2028
imp 13515 13539
+ 8403 1556
= 13541 1585
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 12935 13549
imp 13550 89
imp 13551 89
imp 4623 13552
imp 13553 89
imp 13554 89
imp 1567 13555
imp 13556 89
imp 13557 89
imp 1555 13558
imp 13559 89
imp 13560 89
imp 1540 13561
imp 13562 89
+ 2706 1556
= 13564 1585
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 1582 13572
imp 13573 89
imp 13574 89
imp 4623 13575
imp 13576 89
imp 13577 89
imp 1567 13578
imp 13579 89
imp 13580 89
imp 1555 13581
imp 13582 89
imp 13583 89
imp 1540 13584
imp 13585 89
imp 13586 119
imp 13563 13587
all 13588
= 769 794
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 597 13594
imp 13595 89
= 184 794
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 347 13601
imp 13602 89
+ 881 1541
= 13604 1544
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13603 13612
imp 13613 89
imp 13614 89
imp 13596 13615
imp 13616 89
imp 13617 89
imp 2645 13618
imp 13619 89
imp 13620 89
imp 2635 13621
imp 13622 89
imp 13623 89
imp 2623 13624
imp 13625 89
+ 161 1541
= 13627 1544
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 4649 13635
imp 13636 89
imp 13637 89
imp 13596 13638
imp 13639 89
imp 13640 89
imp 2645 13641
imp 13642 89
imp 13643 89
imp 2635 13644
imp 13645 89
imp 13646 89
imp 2623 13647
imp 13648 89
imp 13649 119
imp 13626 13650
all 13651
all 13652
+ 1162 1811
= 2257 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
+ 1159 1688
= 13666 2271
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
+ 1159 1691
= 2290 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 2289 13683
imp 13684 89
imp 13685 89
imp 2286 13686
imp 13687 89
imp 13688 89
imp 13674 13689
imp 13690 89
imp 13691 89
imp 13665 13692
imp 13693 89
imp 13694 89
imp 2256 13695
imp 13696 89
= 2317 13675
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 2316 13705
imp 13706 89
imp 13707 89
imp 2286 13708
imp 13709 89
imp 13710 89
imp 13674 13711
imp 13712 89
imp 13713 89
imp 13665 13714
imp 13715 89
imp 13716 89
imp 2256 13717
imp 13718 89
imp 13719 119
imp 13697 13720
all 13721
all 13722
all 13723
spec 2345 274 3169
spec 13724 142 13725
spec 13653 127 13726
spec 13589 5 13727
spec 13540 17 13728
+ 2153 2449
= 13730 2452
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13373 13738
imp 13739 89
imp 13740 89
imp 12895 13741
imp 13742 89
imp 13743 89
imp 12860 13744
imp 13745 89
imp 13746 89
imp 12850 13747
imp 13748 89
imp 13749 89
imp 12838 13750
imp 13751 89
imp 13396 13752
+ 469 1556
= 13754 1585
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
imp 1582 13762
imp 13763 89
imp 13764 89
imp 12935 13765
imp 13766 89
imp 13767 89
imp 1567 13768
imp 13769 89
imp 13770 89
imp 1555 13771
imp 13772 89
imp 13773 89
imp 1540 13774
imp 13775 89
+ 2158 1556
= 13777 1585
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 12935 13785
imp 13786 89
imp 13787 89
imp 1582 13788
imp 13789 89
imp 13790 89
imp 1567 13791
imp 13792 89
imp 13793 89
imp 1555 13794
imp 13795 89
imp 13796 89
imp 1540 13797
imp 13798 89
imp 13776 13799
all 13800
= 2357 13675
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
+ 1146 1714
= 13813 2370
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
+ 1146 1716
= 2385 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 2384 13830
imp 13831 89
imp 13832 89
imp 2381 13833
imp 13834 89
imp 13835 89
imp 13821 13836
imp 13837 89
imp 13838 89
imp 13812 13839
imp 13840 89
imp 13841 89
imp 2356 13842
imp 13843 89
= 2409 13822
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 2381 13852
imp 13853 89
imp 13854 89
imp 2384 13855
imp 13856 89
imp 13857 89
imp 13821 13858
imp 13859 89
imp 13860 89
imp 13812 13861
imp 13862 89
imp 13863 89
imp 2356 13864
imp 13865 89
imp 13844 13866
all 13867
all 13868
spec 2435 274 3169
spec 13869 142 13870
spec 13801 5 13871
spec 13753 1 13872
mp 2502 13873 3169
subst 13752 1 127 3169 13874
mp 13489 13729 13875
mp 13466 13876 3169
mp 2066 3169 13877
intro 13878
dne 13879
mp 13404 3169 13880
intro 13881
mp 13405 13443 13882
intro 13883
dne 13884
intro 13885
mp 2510 3169 3169
intro 13887
intro 13888
mp 2512 3169 13889
intro 13890
dne 13891
mp 2510 13886 13892
intro 13893
mp 2506 3169 3169
intro 13895
intro 13896
mp 2512 3169 13897
intro 13898
dne 13899
mp 2506 13894 13900
intro 13901
mp 2513 3169 3169
intro 13903
intro 13904
mp 2515 3169 13905
intro 13906
dne 13907
mp 2513 13902 13908
intro 13909
intro 13407
intro 13911
mp 2515 3169 13912
intro 13913
dne 13914
mp 2502 13910 13915
intro 13916
mp 2516 13917 3169
mp 13404 3169 13918
intro 13919
gen 13920
mp 2518 3169 13921
intro 13922
dne 13923
intro 13924
intro 13925
intro 13926
intro 13927
intro 13928
intro 13929
gen 13930
gen 13931
gen 13932
gen 13933
gen 13934
mp 2538 13366 13935
intro 13936
mp 2356 3169 3169
mp 2368 3169 3169
mp 2378 3169 3169
mp 2384 3169 3169
mp 2381 3169 3169
= 12751 1927
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
+ 17 1688
= 13950 2291
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
subst 13957 59 64 11097 3169
subst 13949 127 127 6300 13958
mp 2416 13942 13959
intro 13960
mp 2419 13941 13961
intro 13962
mp 2422 13940 13963
intro 13964
mp 2425 13939 13965
intro 13966
mp 2428 13938 13967
intro 13968
intro 13969
mp 2393 3169 3169
intro 13971
intro 13972
mp 2395 3169 13973
intro 13974
dne 13975
mp 2393 13970 13976
intro 13977
intro 13941
intro 13979
mp 2395 3169 13980
intro 13981
dne 13982
mp 2384 13978 13983
intro 13984
mp 2396 3169 3169
intro 13986
intro 13987
mp 2398 3169 13988
intro 13989
dne 13990
mp 2396 13985 13991
intro 13992
intro 13942
intro 13994
mp 2398 3169 13995
intro 13996
dne 13997
mp 2381 13993 13998
intro 13999
mp 2399 3169 3169
intro 14001
intro 14002
mp 2401 3169 14003
intro 14004
dne 14005
mp 2399 14000 14006
intro 14007
intro 13940
intro 14009
mp 2401 3169 14010
intro 14011
dne 14012
mp 2378 14008 14013
intro 14014
mp 2402 3169 3169
intro 14016
intro 14017
mp 2404 3169 14018
intro 14019
dne 14020
mp 2402 14015 14021
intro 14022
intro 13939
intro 14024
mp 2404 3169 14025
intro 14026
dne 14027
mp 2368 14023 14028
intro 14029
mp 2405 3169 3169
intro 14031
intro 14032
mp 2407 3169 14033
intro 14034
dne 14035
mp 2405 14030 14036
intro 14037
intro 13938
intro 14039
mp 2407 3169 14040
intro 14041
dne 14042
mp 2356 14038 14043
intro 14044
mp 2408 14045 3169
intro 14046
gen 14047
gen 14048
gen 14049
gen 14050
mp 2436 13937 14051
intro 14052
+ 17 1811
= 5651 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 928 2028
imp 2016 14062
imp 14061 14063
+ 17 2451
= 3172 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 839 119
imp 787 14073
imp 14072 14074
all 14075
spec 1791 127 3169
spec 14076 5 14077
spec 14064 1 14078
+ 161 1691
= 2290 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 601 288
imp 488 14088
all 14089
imp 2138 2174
all 14091
+ 2153 1808
+ 2158 1811
= 14093 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
+ 127 1811
= 5651 14102
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14101 14109
imp 14092 14110
imp 12832 2174
all 14112
+ 2148 2449
+ 2158 2451
= 14114 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
+ 274 2449
+ 127 2451
= 14123 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14122 14131
imp 14113 14132
all 14133
imp 1534 2174
all 14135
+ 2153 1556
+ 2158 1558
= 14137 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
+ 127 1558
= 3233 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14145 14153
imp 14136 14154
all 14155
all 14156
spec 2228 127 3169
spec 14157 5 14158
spec 14134 1 14159
spec 14111 17 14160
imp 2065 89
imp 488 288
imp 390 14163
all 14164
imp 2241 14165
imp 13317 14166
imp 14162 14167
spec 2245 17 3169
spec 14168 127 14169
= 0 17
= 0 1
imp 14172 89
imp 351 14173
spec 204 0 3169
spec 14174 17 14175
mp 597 3169 3169
intro 14177
intro 14178
mp 2285 3169 14179
intro 14180
dne 14181
mp 597 14176 14182
subst 874 17 0 3169 5265
mp 14171 14183 14184
intro 14185
mp 2121 14170 14186
mp 2283 3169 3169
intro 14188
intro 14189
mp 2285 3169 14190
intro 14191
dne 14192
mp 2283 14187 14193
mp 2256 14194 3169
mp 14090 14161 14195
= 2270 14080
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
= 2464 14054
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
= 13444 14054
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14210 14217
imp 13451 14218
+ 3267 2449
= 14220 14124
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
= 14220 14065
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14072 14234
imp 14227 14235
all 14236
+ 127 1556
+ 17 1558
= 14238 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
= 3233 14239
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14246 14253
imp 14153 14254
all 14255
all 14256
spec 1946 127 3169
spec 14257 69 14258
spec 14237 142 14259
spec 14219 70 14260
mp 2298 14261 3169
= 13467 14054
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
+ 17 1808
+ 7072 1811
= 14270 14271
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14269 14278
+ 17 2449
= 14280 14124
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14072 14287
all 14288
spec 1736 127 3169
spec 14289 70 14290
spec 14279 142 14291
mp 2324 14292 3169
mp 14203 14262 14293
mp 14087 14196 14294
mp 1934 14079 14295
mp 2071 3169 3169
intro 14297
intro 14298
mp 2288 3169 14299
intro 14300
dne 14301
mp 2071 14296 14302
mp 1985 3169 3169
intro 14304
intro 14305
mp 2315 3169 14306
intro 14307
dne 14308
mp 1985 14303 14309
intro 14310
mp 2324 3169 3169
intro 14312
intro 14313
mp 2326 3169 14314
intro 14315
dne 14316
mp 2324 14311 14317
intro 14318
mp 2316 3169 3169
intro 14320
intro 14321
mp 2326 3169 14322
intro 14323
dne 14324
mp 2316 14319 14325
intro 14326
mp 2327 3169 3169
intro 14328
intro 14329
mp 2329 3169 14330
intro 14331
dne 14332
mp 2327 14327 14333
intro 14334
mp 2286 3169 3169
intro 14336
intro 14337
mp 2329 3169 14338
intro 14339
dne 14340
mp 2286 14335 14341
intro 14342
mp 2330 3169 3169
intro 14344
intro 14345
mp 2332 3169 14346
intro 14347
dne 14348
mp 2330 14343 14349
intro 14350
mp 2279 3169 3169
intro 14352
intro 14353
mp 2332 3169 14354
intro 14355
dne 14356
mp 2279 14351 14357
intro 14358
mp 2333 3169 3169
intro 14360
intro 14361
mp 2335 3169 14362
intro 14363
dne 14364
mp 2333 14359 14365
intro 14366
mp 2269 3169 3169
intro 14368
intro 14369
mp 2335 3169 14370
intro 14371
dne 14372
mp 2269 14367 14373
intro 14374
mp 2336 3169 3169
intro 14376
intro 14377
mp 2338 3169 14378
intro 14379
dne 14380
mp 2336 14375 14381
intro 14382
mp 2256 3169 3169
intro 14384
intro 14385
mp 2338 3169 14386
intro 14387
dne 14388
mp 2256 14383 14389
intro 14390
mp 2339 14391 3169
intro 14392
mp 2298 3169 3169
intro 14394
intro 14395
mp 2300 3169 14396
intro 14397
dne 14398
mp 2298 14393 14399
intro 14400
mp 2289 3169 3169
intro 14402
intro 14403
mp 2300 3169 14404
intro 14405
dne 14406
mp 2289 14401 14407
intro 14408
mp 2301 3169 3169
intro 14410
intro 14411
mp 2303 3169 14412
intro 14413
dne 14414
mp 2301 14409 14415
intro 14416
mp 2303 3169 14338
intro 14418
dne 14419
mp 2286 14417 14420
intro 14421
mp 2304 3169 3169
intro 14423
intro 14424
mp 2306 3169 14425
intro 14426
dne 14427
mp 2304 14422 14428
intro 14429
mp 2306 3169 14354
intro 14431
dne 14432
mp 2279 14430 14433
intro 14434
mp 2307 3169 3169
intro 14436
intro 14437
mp 2309 3169 14438
intro 14439
dne 14440
mp 2307 14435 14441
intro 14442
mp 2309 3169 14370
intro 14444
dne 14445
mp 2269 14443 14446
intro 14447
mp 2310 3169 3169
intro 14449
intro 14450
mp 2312 3169 14451
intro 14452
dne 14453
mp 2310 14448 14454
intro 14455
mp 2312 3169 14386
intro 14457
dne 14458
mp 2256 14456 14459
intro 14460
mp 2313 14461 3169
intro 14462
intro 14463
gen 14464
gen 14465
gen 14466
gen 14467
gen 14468
mp 2346 14053 14469
intro 14470
= 70 127
imp 14472 89
all 14473
imp 14474 89
= 666 127
imp 14476 89
all 14477
imp 14478 89
imp 136 13317
imp 14479 14480
= 1572 17
imp 14482 89
all 14483
imp 14484 89
= 1572 5
imp 14486 89
all 14487
imp 14488 89
imp 123 14489
imp 14485 14490
all 14491
spec 140 183 3169
spec 14492 5 14493
spec 14481 17 14494
mp 1130 14495 3169
imp 207 136
imp 1664 14497
spec 1650 5 3169
spec 14498 17 14499
mp 14475 14500 3169
mp 2121 14501 3169
mp 495 14496 14502
mp 2594 12700 14503
intro 14504
imp 1151 1131
imp 535 14506
= 247 17
imp 14508 89
all 14509
imp 14510 89
all 14507
imp 14512 89
imp 14511 14513
mp 14512 3169 3169
intro 14515
intro 14516
mp 14514 3169 14517
intro 14518
dne 14519
spec 14507 1 14520
mp 390 14521 3169
mp 1151 14522 3169
subst 601 1 5 14523 3169
mp 14475 14505 14524
intro 14525
dne 14526
intro 14527
intro 14528
gen 14529
intro 14530
intro 14531
intro 14532
gen 14533
gen 14534
mp 2246 14471 14535
intro 14536
= 1691 69
imp 14538 89
all 14539
imp 14540 89
= 1691 5
imp 14542 89
all 14543
imp 14544 89
imp 14541 14545
all 14546
+ 11118 2449
+ 1807 2451
= 14548 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
= 2451 163
imp 14557 89
all 14558
imp 14559 89
imp 14560 1647
all 14561
+ 616 69
+ 274 70
= 14563 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14562 14571
imp 14556 14572
all 14573
+ 3252 1556
+ 1810 1558
= 14575 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
= 1558 163
imp 14584 89
all 14585
imp 14586 89
imp 14587 1647
all 14588
+ 623 69
= 14590 1827
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14589 14597
imp 14583 14598
all 14599
all 14600
+ 1807 1541
+ 1810 1543
= 14602 14603
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
= 1543 163
imp 14611 89
all 14612
imp 14613 89
imp 14614 1647
all 14615
imp 14616 1834
imp 14610 14617
all 14618
all 14619
all 14620
spec 1840 127 3169
spec 14621 17 14622
spec 14601 5 14623
spec 14574 1 14624
spec 1836 127 14625
mp 2223 14626 3169
= 1691 5815
imp 14628 89
all 14629
imp 14630 89
imp 14631 14545
imp 14545 14631
imp 14633 89
imp 14632 14634
imp 2138 2197
all 14636
imp 390 14088
all 14638
imp 2162 390
imp 390 2162
imp 14641 89
imp 14640 14642
imp 14643 89
imp 14639 14644
spec 2211 1 3169
spec 2210 5 14646
spec 14645 142 14647
mp 14637 14648 3169
mp 14632 3169 3169
intro 14650
intro 14651
mp 14635 14649 14652
intro 14653
dne 14654
= 1811 5
imp 14656 89
all 14657
imp 14658 89
subst 14659 59 64 11097 3169
mp 14631 14655 14660
intro 14661
gen 14662
mp 14547 14627 14663
intro 14664
intro 14665
gen 14666
gen 14667
gen 14668
gen 14669
mp 2229 14537 14670
intro 14671
* 17 51
spec 53 17 3169
= 59 163
imp 14675 89
all 14676
imp 14677 89
imp 535 2184
imp 390 14679
all 14680
imp 14681 89
imp 2180 14682
imp 14683 89
imp 14684 89
imp 97 14685
imp 14686 89
= 55 127
imp 14688 89
all 14689
imp 14690 89
imp 601 2184
imp 535 14692
all 14693
imp 14694 89
imp 14691 14695
imp 14696 89
imp 14697 89
imp 2180 14698
imp 14699 89
= 59 161
imp 14701 89
all 14702
imp 14703 89
= 59 881
imp 14705 89
all 14706
imp 14707 89
= 59 12167
imp 14709 89
all 14710
imp 14711 89
imp 14708 14712
imp 14704 14713
imp 14700 14714
= 55 142
imp 14716 89
all 14717
imp 14718 89
imp 488 2184
imp 601 14720
all 14721
imp 14722 89
imp 14719 14723
imp 14724 89
imp 14725 89
imp 14691 14726
imp 14727 89
= 59 14673
imp 14729 89
all 14730
imp 14731 89
imp 2157 14732
imp 2162 14733
imp 14728 14734
all 14735
imp 2138 601
imp 488 14737
all 14738
imp 14739 89
imp 2130 14740
imp 14741 89
imp 14742 89
imp 2134 14743
imp 14744 89
imp 2152 2162
imp 2157 14746
imp 14745 14747
all 14748
all 14749
spec 2169 1 3169
spec 2168 5 14751
spec 14750 51 14752
spec 14736 17 14753
spec 14715 1 14754
spec 2195 1 3169
spec 2194 5 14756
mp 2199 14757 3169
mp 14687 14755 14758
= 5668 70
spec 14676 17 3169
= 1 163
refl 70
law 14763
subst 14762 70 5668 5715 14764
mp 14760 14761 14765
intro 14766
mp 14678 14759 14767
mp 2203 14768 3169
subst 1647 14673 17 14674 14769
intro 14770
mp 2204 3169 14771
= 70 142
imp 14773 89
all 14774
imp 14775 89
= 70 1714
imp 14777 89
all 14778
imp 14779 89
imp 14776 14780
spec 371 1 3169
spec 370 17 14782
spec 14781 5 14783
mp 535 14784 3169
intro 14785
mp 2205 14772 14786
intro 14787
intro 14788
gen 14789
gen 14790
gen 14791
mp 2212 14672 14792
intro 14793
spec 97 5 3169
mp 2180 3169 14795
spec 97 1 3169
mp 97 3169 14797
spec 2172 1 3169
spec 2171 51 14799
imp 601 2197
spec 14801 1 3169
mp 535 14802 3169
mp 390 14803 3169
mp 288 14800 14804
intro 14805
intro 14806
gen 14807
mp 2187 14798 14808
intro 14809
mp 2190 14796 14810
intro 14811
intro 14812
gen 14813
gen 14814
mp 2196 14794 14815
intro 14816
spec 92 5 3169
subst 1664 5 1 3169 14818
intro 14819
gen 14820
gen 14821
mp 2173 14817 14822
intro 14823
= 59 11118
imp 14825 89
all 14826
imp 14827 89
= 59 1807
imp 14829 89
all 14830
imp 14831 89
= 59 11120
imp 14833 89
all 14834
imp 14835 89
= 59 5622
imp 14837 89
all 14838
imp 14839 89
imp 14840 390
imp 14836 14841
all 14842
imp 14843 89
imp 14832 14844
imp 14845 89
imp 14846 89
imp 14828 14847
imp 14848 89
imp 14849 89
all 14850
* 274 794
= 59 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 1904
all 14857
imp 14858 89
imp 390 14859
imp 14860 89
imp 14861 89
imp 14836 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
spec 2105 10927 3169
spec 14867 5670 14868
= 70 1810
imp 14870 89
all 14871
imp 14872 89
= 360 1807
imp 14874 89
all 14875
imp 14876 89
= 360 11118
imp 14878 89
all 14879
imp 14880 89
mp 14846 3169 3169
intro 14882
intro 14883
mp 14848 3169 14884
intro 14885
dne 14886
mp 14843 3169 3169
intro 14888
intro 14889
mp 14845 14887 14890
intro 14891
dne 14892
spec 14842 17 14893
= 2148 2148
spec 14879 274 3169
refl 2148
law 14897
mp 14895 14896 14898
intro 14899
mp 14881 14894 14900
= 2153 2153
spec 14875 142 3169
refl 2153
law 14904
mp 14902 14903 14905
intro 14906
mp 14877 14901 14907
= 360 5373
imp 14909 89
all 14910
imp 14911 89
= 70 5373
imp 14913 89
all 14914
imp 14915 89
imp 1664 1796
imp 1951 14917
= 1691 17
imp 14919 89
all 14920
imp 14921 89
imp 1647 14545
imp 14922 14923
all 14924
spec 2110 17 3169
spec 14925 5 14926
spec 14918 1810 14927
= 360 5622
imp 14929 89
all 14930
imp 14931 89
= 360 11120
imp 14933 89
all 14934
imp 14935 89
* 274 623
= 59 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 535
imp 14856 14942
= 70 5622
imp 14944 89
all 14945
imp 14946 89
all 14943
imp 14948 89
imp 14947 14949
= 70 11120
imp 14951 89
all 14952
imp 14953 89
imp 14950 89
imp 14955 89
imp 14954 14956
mp 14955 3169 3169
intro 14958
intro 14959
mp 14957 3169 14960
intro 14961
dne 14962
mp 14948 3169 3169
intro 14964
intro 14965
mp 14950 14963 14966
intro 14967
dne 14968
spec 14943 17 14969
mp 14936 14970 3169
mp 14932 14971 3169
mp 364 14928 14972
* 274 616
= 59 14974
imp 14975 89
all 14976
imp 14977 89
* 1202 1
= 14979 1688
imp 14980 89
all 14981
imp 14982 89
imp 1647 14983
= 5894 1808
imp 14985 89
all 14986
imp 14987 89
imp 1647 14988
all 14989
spec 2119 127 3169
spec 14990 1 14991
spec 14984 142 14992
imp 12832 2138
imp 1534 14994
= 1691 616
imp 14996 89
all 14997
imp 14998 89
all 14995
imp 15000 89
imp 14999 15001
= 1691 623
imp 15003 89
all 15004
imp 15005 89
imp 15002 89
imp 15007 89
imp 15006 15008
mp 15007 3169 3169
intro 15010
intro 15011
mp 15009 3169 15012
intro 15013
dne 15014
mp 15000 3169 3169
intro 15016
intro 15017
mp 15002 15015 15018
intro 15019
dne 15020
spec 14995 1 15021
= 5751 11120
imp 15023 89
all 15024
imp 15025 89
= 142 0
imp 15027 89
imp 14983 1647
imp 15028 15029
= 274 0
imp 15031 89
imp 14988 1647
imp 15032 15033
all 15034
spec 2125 127 3169
spec 15035 1 15036
spec 15030 616 15037
mp 14162 15038 3169
= 1 1714
refl 360
law 15041
subst 15040 360 5 3169 15042
mp 14954 3169 3169
intro 15044
intro 15045
mp 14957 3169 15046
intro 15047
dne 15048
subst 14856 5 360 15043 15049
mp 15026 15039 15050
mp 12832 15022 15051
= 5751 5622
imp 15053 89
all 15054
imp 15055 89
spec 15030 274 15037
mp 14162 15057 3169
mp 14947 3169 3169
intro 15059
intro 15060
mp 14950 14963 15061
intro 15062
dne 15063
subst 14941 5 360 15043 15064
mp 15056 15058 15065
mp 2138 15052 15066
mp 488 14993 15067
subst 14978 360 5 3169 15068
mp 14916 14973 15069
mp 14912 3169 15070
intro 15071
gen 15072
mp 1663 14908 15073
intro 15074
dne 15075
mp 14873 3169 15076
intro 15077
gen 15078
mp 14851 14869 15079
intro 15080
dne 15081
mp 2162 3169 15082
intro 15083
= 1 2158
= 5692 0
subst 1131 5 0 3169 5371
spec 49 17 3169
subst 15086 0 5 15087 15088
refl 5815
law 15090
subst 15085 5815 0 15089 15091
spec 102 1 3169
subst 1647 0 5815 15092 15093
mp 2162 3169 15094
intro 15095
mp 2230 15084 15096
intro 15097
dne 15098
intro 15099
intro 15100
intro 15101
gen 15102
gen 15103
gen 15104
gen 15105
gen 15106
mp 2170 14824 15107
intro 15108
spec 362 1 3169
= 142 208
imp 15111 89
all 15112
spec 213 127 3169
mp 14162 15114 3169
= 163 17
* 163 208
= 15117 235
* 161 208
* 127 208
= 15119 15120
= 161 127
imp 15121 15122
* 7072 208
= 15124 236
= 7072 5
imp 15125 15126
all 15127
spec 244 163 3169
spec 15128 17 15129
spec 15123 1 15130
= 3581 360
* 161 274
= 15133 1
* 881 5
* 3265 17
= 15136 1
= 1691 5681
spec 66 142 3169
spec 15138 17 15139
subst 15137 161 2153 15140 3169
* 5 1810
= 1 15136
* 1810 5
* 5373 17
= 15145 1
* 127 10927
* 142 2148
= 15148 1
* 5670 142
spec 10901 142 10902
* 163 142
= 15133 5681
refl 15152
law 15154
subst 15153 163 5670 10911 15155
= 1 15133
spec 10917 142 10918
subst 15157 15152 15147 15158 15155
subst 15149 15152 15150 15156 15159
subst 15149 15150 15142 15151 15160
* 127 1714
* 142 1202
= 15163 1716
spec 15138 5 15139
refl 15162
law 15166
subst 15164 1714 10927 15165 15167
spec 5431 5 5436
subst 15146 15162 15147 15168 15169
subst 15146 15147 15142 15161 15170
= 15136 5668
spec 15138 127 15139
refl 15135
law 15174
subst 15172 881 1810 15173 15175
subst 15137 15144 15142 15171 15176
subst 15143 15135 15142 15177 15175
subst 15134 15150 15142 15151 15156
subst 15134 15142 15135 15178 15179
subst 15134 15135 2153 15141 15180
subst 15132 142 208 3169 15181
mp 15118 15131 15182
mp 15116 3169 15183
intro 15184
gen 15185
mp 15113 15115 15186
intro 15187
dne 15188
mp 1644 15110 15189
intro 15190
mp 364 3169 15191
intro 15192
gen 15193
mp 2115 3169 15194
intro 15195
dne 15196
intro 15197
intro 15198
gen 15199
gen 15200
gen 15201
mp 2126 15109 15202
intro 15203
= 11296 161
imp 15205 89
all 15206
imp 15207 89
spec 15206 1 3169
= 15135 1
* 142 163
= 15211 1716
refl 5832
law 15213
subst 15212 70 5 3169 15214
* 1 2158
= 1 15211
= 15211 1
* 127 5668
* 142 5670
= 15220 1
* 1 469
* 5 881
= 15223 59
refl 15222
law 15225
subst 15224 469 2158 11216 15226
* 5692 17
spec 10930 17 10931
* 360 17
* 1714 127
= 15231 5692
refl 15230
law 15233
subst 15232 360 5692 10937 15234
= 1 15231
spec 5753 17 10942
subst 15236 15230 15219 15237 15234
subst 15221 15230 15228 15235 15238
subst 15221 15228 15222 15229 15239
subst 15221 15222 15216 15227 15240
subst 15212 70 5668 5715 15214
subst 15218 15219 15216 15241 15242
subst 15217 5832 15216 15243 15214
= 15144 1
* 17 5692
= 15147 1
* 5668 127
spec 5739 127 5740
* 70 127
= 15152 10908
refl 15250
law 15252
subst 15251 70 5668 5715 15253
= 1 15152
spec 5750 127 5756
subst 15255 15250 15246 15256 15253
subst 15247 15250 15248 15254 15257
subst 15247 15248 15216 15249 15258
= 15162 360
refl 5818
law 15261
subst 15260 360 5692 10937 15262
spec 11286 1 11287
subst 15245 5818 15246 15263 15264
subst 15245 15246 15216 15259 15265
= 15135 64
refl 2112
law 15268
subst 15267 469 2158 11216 15269
subst 15210 5817 15216 15266 15270
subst 15210 15216 5832 15244 15271
subst 15210 5832 163 15215 15272
mp 2113 15209 15273
intro 15274
mp 15208 3169 15275
intro 15276
gen 15277
mp 1646 3169 15278
intro 15279
dne 15280
intro 15281
gen 15282
gen 15283
gen 15284
mp 2120 15204 15285
intro 15286
= 1716 17
imp 15288 89
all 15289
imp 15290 89
= 1691 127
imp 15292 89
all 15293
imp 15294 89
= 5752 17
spec 15293 59 3169
= 5639 1
* 1202 5
= 15299 1
= 15299 64
refl 5751
law 15302
subst 15301 1714 127 3169 15303
subst 15300 360 17 3169 15304
= 1 15299
= 14979 5641
all 5700
spec 86 142 3169
spec 15308 5 15309
spec 15307 1 15310
subst 15306 5751 5752 15311 15303
subst 15298 5751 17 15305 15312
mp 15296 15297 15313
intro 15314
mp 15295 3169 15315
intro 15316
gen 15317
mp 363 3169 15318
intro 15319
dne 15320
mp 15291 3169 15321
intro 15322
gen 15323
mp 363 3169 15324
intro 15325
dne 15326
intro 15327
intro 15328
gen 15329
gen 15330
gen 15331
mp 2111 15287 15332
intro 15333
= 25 17
imp 15335 89
all 15336
imp 15337 89
= 128 127
imp 15339 89
all 15340
imp 15341 89
imp 488 1904
all 15343
imp 15344 89
imp 390 15345
imp 15346 89
imp 15347 89
imp 601 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15342 15353
imp 13413 2100
all 15355
spec 2103 5 3169
spec 15356 5 15357
spec 15354 1 15358
spec 107 5 3169
mp 15338 15359 15360
gen 15361
gen 15362
mp 2106 15334 15363
intro 15364
= 25 267
imp 15366 89
all 15367
imp 15368 89
imp 15369 2100
all 15370
all 15371
imp 2103 15372
all 15373
= 25 0
imp 15375 89
all 15376
imp 15377 89
imp 15378 2100
all 15379
all 15380
ind 2103
imp 535 1842
all 15383
imp 15384 89
imp 92 15385
imp 15386 89
imp 15387 89
imp 390 15388
imp 15389 89
spec 2098 1 3169
= 70 17
imp 15392 89
all 15393
imp 15394 89
imp 535 535
imp 390 15396
all 15397
imp 15398 89
imp 15395 15399
imp 15400 89
imp 15401 89
imp 1647 15402
imp 15403 89
spec 1655 5 3169
mp 15378 15405 3169
subst 1131 5 0 15406 5371
spec 1850 1 3169
subst 15404 0 5 15407 15408
mp 15390 15391 15409
intro 15410
intro 15411
gen 15412
gen 15413
mp 15381 15382 15414
imp 1866 2235
= 1868 17
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 542 15421
imp 15422 89
imp 597 15423
imp 15424 89
imp 15416 15425
imp 15426 89
imp 15427 89
all 15428
spec 1902 1 3169
spec 1901 5 15430
imp 2091 89
all 15432
imp 15433 89
imp 1974 89
all 15435
= 25 274
imp 15437 89
all 15438
imp 15439 89
imp 15440 2100
= 25 616
imp 15442 89
all 15443
imp 15444 89
imp 15445 2100
all 15446
spec 15447 1 3169
spec 15441 17 15448
= 128 665
imp 15450 89
all 15451
imp 15452 89
spec 13329 267 13334
mp 15424 3169 3169
intro 15455
intro 15456
mp 15426 3169 15457
intro 15458
dne 15459
imp 14171 89
= 2 127
imp 15462 89
all 15463
imp 15464 89
imp 14173 351
imp 112 15466
spec 225 0 3169
spec 15467 17 15468
spec 112 17 3169
mp 15465 15469 15470
refl 0
law 15472
subst 206 0 17 3169 15473
mp 1866 3169 15474
intro 15475
mp 15461 15471 15476
mp 597 15460 15477
mp 15422 15478 12705
intro 15479
dne 15480
mp 542 15454 15481
mp 15453 15482 3169
mp 2510 13432 15483
mp 484 15449 15484
imp 2138 1958
all 15486
imp 15487 89
imp 601 15488
imp 15489 89
imp 15490 89
imp 488 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
spec 15494 1 3169
imp 15027 873
+ 1691 127
= 15499 142
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 2016 15504
imp 15505 89
imp 1571 15506
imp 15507 89
imp 15498 15508
imp 15509 89
imp 2138 390
imp 601 15511
all 15512
imp 15513 89
imp 488 15514
imp 15515 89
imp 15516 89
imp 535 15517
imp 15518 89
imp 15519 15493
imp 15510 15520
imp 15031 5269
+ 1811 17
= 15523 274
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 787 15528
imp 15529 89
imp 2662 15530
imp 15531 89
imp 15522 15532
imp 15533 89
imp 12832 390
imp 535 15535
all 15536
imp 15537 89
imp 2138 15538
imp 15539 89
imp 15540 89
imp 390 15541
imp 15542 89
imp 12832 15511
all 15544
imp 15545 89
imp 488 15546
imp 15547 89
imp 15548 89
imp 2138 15549
imp 15550 89
imp 15543 15551
imp 15534 15552
all 15553
= 616 0
imp 15555 2066
+ 2451 17
= 15557 127
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 12932 15562
imp 15563 89
imp 2649 15564
imp 15565 89
imp 15556 15566
imp 15567 89
imp 1534 390
imp 535 15569
all 15570
imp 15571 89
imp 12832 15572
imp 15573 89
imp 15574 89
imp 390 15575
imp 15576 89
imp 1534 1913
all 15578
imp 15579 89
imp 535 15580
imp 15581 89
imp 15582 89
imp 12832 15583
imp 15584 89
imp 15577 15585
imp 15568 15586
all 15587
all 15588
spec 2096 127 3169
spec 15589 17 15590
spec 15554 5 15591
spec 15521 1 15592
mp 2083 15593 3169
mp 1974 15594 3169
mp 2091 15497 15595
intro 15596
mp 15496 3169 15597
intro 15598
gen 15599
mp 15436 15485 15600
intro 15601
dne 15602
mp 15434 3169 15603
intro 15604
gen 15605
mp 15429 15431 15606
intro 15607
dne 15608
mp 2100 3169 15609
intro 15610
subst 15404 0 5 15087 15408
mp 15390 15391 15612
intro 15613
mp 2100 3169 15614
intro 15615
mp 2230 15611 15616
intro 15617
dne 15618
intro 15619
gen 15620
gen 15621
intro 15622
gen 15623
mp 15374 15415 15624
mp 2104 15365 15625
intro 15626
imp 488 15511
all 15628
imp 15629 89
imp 488 15630
imp 15631 89
imp 15632 89
imp 601 15633
imp 15634 89
imp 15635 15493
imp 2138 1904
all 15637
imp 15638 89
imp 390 15639
imp 15640 89
imp 15641 89
imp 488 15642
imp 15643 89
imp 535 15511
all 15645
imp 15646 89
imp 488 15647
imp 15648 89
imp 15649 89
imp 390 15650
imp 15651 89
imp 15644 15652
all 15653
spec 1924 17 3169
spec 15654 127 15655
spec 15636 1 15656
+ 142 1691
= 1926 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
+ 274 1811
= 5651 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15519 15635
imp 15673 15674
imp 488 15535
all 15676
imp 15677 89
imp 2138 15678
imp 15679 89
imp 15680 89
imp 601 15681
imp 15682 89
imp 15683 15543
imp 14131 15684
all 15685
imp 601 15569
all 15687
imp 15688 89
imp 12832 15689
imp 15690 89
imp 15691 89
imp 535 15692
imp 15693 89
imp 15694 15577
imp 14153 15695
all 15696
all 15697
spec 1979 127 3169
spec 15698 5 15699
spec 15686 17 15700
spec 15675 1 15701
imp 15027 874
+ 1691 5
= 15704 142
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 928 15709
imp 15710 89
imp 1571 15711
imp 15712 89
imp 15703 15713
imp 15714 89
= 14270 15666
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15715 15722
imp 1885 1103
= 1887 274
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 499 15729
imp 15730 89
imp 347 15731
imp 15732 89
imp 15724 15733
imp 15734 89
+ 616 360
= 1675 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15735 15743
all 15744
spec 2063 17 3169
spec 15745 127 15746
spec 15723 5 15747
mp 2083 15748 3169
mp 15665 15702 15749
mp 1974 15750 3169
mp 1966 15657 15751
intro 15752
intro 15753
gen 15754
gen 15755
gen 15756
gen 15757
mp 2097 15627 15758
intro 15759
imp 1866 206
+ 163 1
= 15762 142
imp 15763 89
imp 1985 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 597 15769
imp 15770 89
imp 15761 15771
imp 15772 89
imp 15773 89
all 15774
= 1852 274
imp 15776 89
imp 542 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 347 15782
imp 15783 89
imp 2003 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
spec 2011 17 3169
spec 15789 5 15790
= 1715 2386
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
spec 15796 1 3169
+ 5 70
* 17 0
+ 127 15801
= 15800 15802
spec 2055 0 3169
= 1675 1
+ 163 17
= 15806 1
* 127 0
+ 142 15808
= 1 15809
= 15809 1
+ 127 0
add0 127
law 15813
= 15809 143
mul0 17
law 15816
refl 15802
law 15818
subst 15815 15801 0 15817 15819
subst 15811 15812 127 15814 15820
subst 15810 15802 127 15821 15819
imp 1866 13408
+ 360 17
= 15824 142
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 1786 15829
imp 15830 89
imp 597 15831
imp 15832 89
imp 15823 15833
imp 15834 89
imp 2065 1885
= 162 274
imp 15837 89
imp 928 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 480 15843
imp 15844 89
imp 15836 15845
imp 15846 89
imp 2065 1103
+ 1716 5
= 15849 274
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 1985 15854
imp 15855 89
imp 480 15856
imp 15857 89
imp 15848 15858
imp 15859 89
imp 15860 15763
imp 15847 15861
imp 15027 1885
+ 1202 1
= 15864 616
imp 15865 89
imp 839 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 1571 15871
imp 15872 89
imp 15863 15873
imp 15874 89
imp 15027 285
= 15704 616
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 928 15881
imp 15882 89
imp 1571 15883
imp 15884 89
imp 15876 15885
imp 15886 89
imp 15887 2023
imp 15875 15888
all 15889
= 1986 623
imp 15891 89
imp 1985 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 597 15897
imp 15898 89
imp 1981 15899
imp 15900 89
imp 1866 980
= 1868 623
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 542 15907
imp 15908 89
imp 597 15909
imp 15910 89
imp 15902 15911
imp 15912 89
= 1852 616
imp 15913 15914
imp 15901 15915
all 15916
all 15917
spec 2051 127 3169
spec 15918 17 15919
spec 15890 1 15920
spec 15862 5 15921
mp 15773 15922 3169
mp 15835 15923 3169
subst 15807 127 15802 15822 15924
+ 5668 5
= 1 15806
= 15806 42
refl 1887
law 15929
subst 15928 70 5668 5715 15930
subst 15927 1887 15926 15931 15930
+ 5 5668
= 25 42
spec 15 5 3169
spec 15934 5668 15935
= 1675 25
refl 15800
law 15938
subst 15937 70 5668 5715 15939
subst 15805 15933 15926 15936 15940
subst 15805 15926 1887 15932 15941
subst 15805 1887 15802 15925 15942
mp 15803 15804 15943
intro 15944
mp 2057 15799 15945
intro 15946
mp 15798 3169 15947
intro 15948
gen 15949
mp 15775 15791 15950
intro 15951
dne 15952
intro 15953
gen 15954
gen 15955
gen 15956
mp 2064 15760 15957
intro 15958
imp 2065 1866
+ 881 1
= 15961 274
imp 15962 89
imp 928 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 480 15968
imp 15969 89
imp 15960 15970
imp 15971 89
imp 15860 1990
imp 15972 15973
imp 480 15974
imp 15887 2026
imp 15875 15976
imp 1571 15977
all 15978
imp 15914 89
imp 542 15980
imp 15981 89
imp 15913 15982
imp 15901 15983
imp 597 15984
all 15985
all 15986
spec 2045 127 3169
spec 15987 17 15988
spec 15979 5 15989
spec 15975 1 15990
mp 597 15991 15477
mp 1997 15992 3169
mp 1879 15993 3169
mp 1853 3169 3169
intro 15995
intro 15996
mp 1855 15994 15997
intro 15998
dne 15999
mp 1853 3169 16000
intro 16001
= 562 1
mp 1867 3169 3169
intro 16004
intro 16005
mp 1878 3169 16006
intro 16007
dne 16008
mp 1866 16009 3169
spec 3 1 3169
= 562 13
= 469 1
* 0 5
spec 49 5 3169
= 469 5668
refl 69
law 16017
subst 16016 17 0 3169 16018
subst 16013 16014 0 16015 16019
refl 1852
law 16021
subst 16012 69 0 16020 16022
subst 16003 2 1 16011 16023
subst 16003 1 127 16010 16024
mp 1853 3169 16025
intro 16026
mp 2121 16002 16027
intro 16028
dne 16029
intro 16030
intro 16031
gen 16032
gen 16033
gen 16034
gen 16035
mp 2052 15959 16036
intro 16037
mp 1994 3169 3169
intro 16039
intro 16040
mp 1996 3169 16041
intro 16042
dne 16043
mp 597 16044 3169
= 562 142
imp 16046 89
imp 2071 16047
imp 16048 89
= 2072 274
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 2071 16054
imp 16055 89
imp 2016 16051
imp 16057 89
+ 3265 1
= 16059 616
imp 16060 89
imp 839 16061
imp 16062 89
= 127 1
imp 2066 89
imp 16064 16065
+ 881 5
= 16067 274
imp 16068 89
imp 615 16069
imp 16070 89
+ 3265 17
= 16072 616
imp 16073 89
imp 13370 16074
imp 16075 89
+ 1688 1
= 16077 616
imp 16078 89
imp 839 16079
imp 16080 89
= 142 5
imp 16082 2029
imp 16083 89
imp 16081 16084
imp 16076 16085
= 666 623
imp 16087 89
all 16088
imp 16089 89
+ 3267 127
= 16091 623
imp 16092 89
imp 16090 16093
imp 16094 89
+ 1808 1
= 16096 623
imp 16097 89
imp 1067 16098
imp 16099 89
= 274 5
imp 16064 89
imp 16101 16102
imp 16103 89
imp 16100 16104
imp 16095 16105
all 16106
+ 4624 17
= 16108 794
imp 16109 89
imp 13593 16110
imp 16111 89
+ 2449 1
= 16113 794
imp 16114 89
imp 1234 16115
imp 16116 89
= 616 5
imp 16118 2029
imp 16119 89
imp 16117 16120
imp 16112 16121
all 16122
all 16123
= 769 1068
imp 16125 89
all 16126
imp 16127 89
+ 11190 17
= 16129 1068
imp 16130 89
imp 16128 16131
imp 16132 89
+ 1556 1
= 16134 1068
imp 16135 89
imp 1198 16136
imp 16137 89
imp 16138 2031
imp 16133 16139
all 16140
all 16141
all 16142
= 2017 1146
imp 16144 89
imp 2016 16145
imp 16146 89
= 2022 1146
imp 16148 89
imp 928 16149
imp 16150 89
imp 16151 2031
imp 16147 16152
all 16153
all 16154
all 16155
all 16156
spec 2038 274 3169
spec 16157 142 16158
spec 16143 127 16159
spec 16124 5 16160
spec 16107 1 16161
spec 16086 17 16162
mp 16071 16163 3169
mp 16058 16164 3169
mp 2066 3169 3169
intro 16166
intro 16167
mp 16066 16165 16168
intro 16169
dne 16170
subst 16063 5 17 16171 3169
intro 16172
mp 2016 3169 3169
mp 16050 16174 3169
intro 16175
mp 16058 16173 16176
mp 2021 3169 16177
intro 16178
gen 16179
mp 16052 3169 16180
intro 16181
dne 16182
intro 16183
mp 16053 3169 3169
intro 16185
intro 16186
mp 16055 3169 16187
intro 16188
dne 16189
mp 16053 16184 16190
intro 16191
mp 16055 3169 14299
intro 16193
dne 16194
mp 2071 16192 16195
intro 16196
imp 2065 5269
imp 480 16056
imp 16199 89
imp 16198 16200
mp 16199 3169 3169
intro 16202
intro 16203
mp 16201 3169 16204
intro 16205
dne 16206
mp 480 16207 3169
mp 16056 16197 16208
intro 16209
mp 1987 3169 3169
intro 16211
intro 16212
mp 1989 3169 16213
intro 16214
dne 16215
mp 1987 16210 16216
intro 16217
mp 1989 3169 14306
intro 16219
dne 16220
mp 1985 16218 16221
intro 16222
mp 1990 16223 3169
mp 16049 3169 16224
intro 16225
gen 16226
mp 1992 16045 16227
intro 16228
dne 16229
intro 16230
intro 16231
intro 16232
gen 16233
gen 16234
gen 16235
gen 16236
mp 2046 16038 16237
intro 16238
= 274 208
imp 16240 89
all 16241
spec 458 142 3169
= 338 267
imp 16244 89
all 16245
imp 16246 89
= 338 665
imp 16248 89
all 16249
imp 16250 89
imp 13317 351
imp 16251 16252
imp 123 351
imp 347 16254
all 16255
spec 140 51 3169
spec 16256 183 16257
spec 16253 142 16258
imp 112 342
spec 190 0 3169
spec 16260 17 16261
mp 15465 16262 15470
mp 16247 16259 16263
intro 16174
intro 16265
mp 2020 3169 16266
intro 16267
dne 16268
mp 2016 16264 16269
mp 1571 16243 16270
= 142 17
imp 2027 89
imp 16272 16273
imp 16274 89
= 666 6
imp 16276 89
all 16277
imp 16278 89
* 208 142
+ 16280 127
= 16281 616
imp 16282 89
imp 16279 16283
imp 16284 89
* 208 17
+ 16286 5
= 16287 616
imp 16288 89
imp 188 16289
imp 16290 89
= 128 274
imp 16292 89
all 16293
imp 16294 89
= 5851 127
imp 16296 89
all 16297
imp 16298 89
= 5313 5
imp 16300 89
all 16301
imp 16302 89
= 8 616
imp 16304 89
all 16305
imp 16306 89
= 274 1
imp 16307 16308
imp 16303 16309
spec 229 142 3169
spec 16310 17 16311
= 769 183
imp 16313 89
all 16314
imp 16315 89
* 6 127
+ 16317 17
= 16318 623
+ 58 142
= 16320 623
imp 16321 484
imp 16319 16322
imp 16316 16323
= 666 267
imp 16325 89
all 16326
imp 16327 89
* 183 5
+ 16329 127
= 16330 794
* 183 1
+ 16332 274
= 16333 794
imp 16334 219
imp 16331 16335
imp 16328 16336
all 16337
= 1572 665
imp 16339 89
all 16340
imp 16341 89
* 267 5
+ 16343 142
= 16344 1068
= 691 1068
imp 16346 219
imp 16345 16347
imp 16342 16348
all 16349
all 16350
= 673 1146
= 676 1146
imp 16353 219
imp 16352 16354
imp 671 16355
all 16356
all 16357
all 16358
= 673 1159
= 676 1159
imp 16361 219
imp 16360 16362
imp 671 16363
all 16364
all 16365
all 16366
all 16367
spec 685 616 3169
spec 16368 1 16369
spec 16359 5 16370
spec 16351 127 16371
spec 16338 17 16372
spec 16324 142 16373
mp 188 16374 3169
mp 16288 16375 3169
mp 16282 16376 3169
mp 16299 16312 16377
= 1572 183
imp 16379 89
all 16380
imp 16381 89
* 6 274
+ 16383 142
= 16384 623
+ 58 17
= 16386 623
imp 16387 16307
imp 16385 16388
imp 16382 16389
= 2663 267
imp 16391 89
all 16392
imp 16393 89
+ 16329 274
= 16395 794
+ 16332 127
= 16397 794
imp 16398 219
imp 16396 16399
imp 16394 16400
all 16401
= 2651 665
imp 16403 89
all 16404
imp 16405 89
+ 16343 616
= 16407 1068
imp 16408 16347
imp 16406 16409
all 16410
all 16411
spec 16359 127 16370
spec 16412 5 16413
spec 16402 142 16414
spec 16390 17 16415
mp 16279 16416 3169
mp 16282 16417 3169
mp 16288 16418 3169
mp 16295 16378 16419
mp 16272 3169 16420
+ 16280 5
= 16281 16422
= 5779 42
imp 16424 16272
= 5852 13
imp 16426 16101
all 16427
spec 46 127 3169
spec 16428 5 16429
spec 16425 16280 16430
= 16384 1
= 623 1
= 16318 16386
subst 285 142 17 16420 10815
refl 16287
law 16436
subst 16434 17 142 16435 16437
= 1 16318
subst 16439 16287 616 3169 16437
subst 16433 16287 16422 16438 16440
subst 16432 616 16422 16441 3169
mp 16423 16431 16442
mp 2027 16421 16443
intro 16444
intro 16445
mp 16288 3169 3169
intro 16447
intro 16448
mp 16290 3169 16449
intro 16450
dne 16451
mp 16288 16446 16452
intro 16453
mp 188 3169 3169
intro 16455
intro 16456
mp 16290 3169 16457
intro 16458
dne 16459
mp 188 16454 16460
intro 16461
+ 5692 17
= 16463 623
imp 16464 89
imp 13307 16465
imp 16466 89
subst 16467 274 208 3169 3169
mp 16291 16462 16468
intro 16469
mp 16282 3169 3169
intro 16471
intro 16472
mp 16284 3169 16473
intro 16474
dne 16475
mp 16282 16470 16476
intro 16477
mp 16279 3169 3169
intro 16479
intro 16480
mp 16284 3169 16481
intro 16482
dne 16483
mp 16279 16478 16484
intro 16485
+ 5681 142
= 16487 623
imp 16488 89
imp 14489 16489
imp 16490 89
subst 16491 274 208 3169 3169
mp 16285 16486 16492
mp 16275 3169 16493
intro 16494
gen 16495
mp 16242 16271 16496
intro 16497
dne 16498
intro 16499
intro 16500
gen 16501
gen 16502
gen 16503
gen 16504
gen 16505
gen 16506
mp 2039 16239 16507
intro 16508
= 1852 142
imp 16510 89
imp 542 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 351 16519
spec 1864 5 3169
spec 16520 1 16521
spec 15467 1 15468
spec 112 1 3169
mp 112 16523 16524
subst 206 0 1 3169 15473
mp 206 3169 16526
intro 16527
mp 14173 16525 16528
mp 351 16522 16529
imp 15775 89
imp 2065 206
imp 2026 89
all 16533
imp 16534 89
imp 480 16535
imp 16536 89
imp 16532 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
spec 16540 5 3169
imp 1990 15972
imp 2026 15875
all 16545
imp 15982 15901
all 16547
all 16548
spec 2001 127 3169
spec 16549 17 16550
spec 16546 5 16551
spec 16544 1 16552
mp 1856 16553 3169
mp 1997 16543 16554
intro 16555
mp 16542 3169 16556
intro 16557
gen 16558
mp 1858 3169 16559
intro 16560
dne 16561
mp 16531 3169 16562
intro 16563
gen 16564
mp 1861 16530 16565
intro 16566
dne 16567
mp 2010 3169 16568
intro 16569
= 0 0
imp 206 16571
* 5 0
+ 16573 1
= 16574 17
imp 16575 89
imp 499 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 351 16581
imp 16582 89
imp 16572 16583
imp 16584 89
spec 2008 0 3169
intro 15473
mp 16572 3169 16587
spec 14174 1 14175
mp 351 16589 3169
subst 2235 1 0 3169 5424
mp 14172 16590 16591
intro 16592
dne 16593
intro 16594
mp 16582 16588 16595
intro 16596
mp 16585 16586 16597
intro 16598
mp 2010 3169 16599
intro 16600
mp 207 16570 16601
intro 16602
dne 16603
gen 16604
gen 16605
mp 2012 16509 16606
intro 16607
= 338 183
imp 16609 89
all 16610
imp 16611 89
imp 201 351
imp 16612 16613
spec 16256 208 16257
spec 16614 17 16615
spec 16260 1 16261
mp 112 16617 16524
mp 342 16616 16618
mp 1855 3169 12705
intro 16620
dne 16621
mp 542 16619 16622
mp 597 14176 16623
mp 14171 16624 14184
intro 16625
dne 16626
intro 16627
mp 1981 3169 16628
spec 1991 1 3169
mp 1856 16630 3169
intro 16631
intro 16632
mp 1994 16629 16633
intro 16634
intro 16635
gen 16636
gen 16637
gen 16638
gen 16639
mp 2002 16608 16640
intro 16641
+ 127 69
+ 0 70
= 16643 16644
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
spec 1685 1 3169
spec 1684 5 16652
+ 142 69
= 16654 16644
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
= 16643 1827
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
+ 142 163
+ 274 360
= 16669 16670
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
+ 274 163
+ 17 360
= 16678 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
= 16669 16679
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16686 16693
imp 16677 16694
= 2369 1726
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
= 2369 1717
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 1724 16709
imp 16702 16710
all 16711
spec 1946 1 3169
spec 1945 5 16713
spec 16712 17 16714
spec 16695 0 16715
+ 127 70
= 16654 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
= 1675 16670
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16686 16731
spec 1736 1 3169
spec 1735 17 16733
spec 16732 5 16734
= 70 274
imp 16736 89
all 16737
imp 16738 89
+ 274 1808
= 16740 14054
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 16686
imp 16739 16748
= 360 616
imp 16750 89
all 16751
imp 16752 89
imp 14072 1724
imp 16753 16754
all 16755
spec 1956 1 3169
spec 1955 127 16757
spec 16756 17 16758
spec 16749 5 16759
mp 1963 3169 3169
intro 16761
intro 16762
mp 1965 3169 16763
intro 16764
dne 16765
mp 601 3169 3169
intro 16767
intro 16768
mp 1962 16766 16769
intro 16770
dne 16771
mp 601 16760 16772
mp 1708 16773 3169
mp 16724 16735 16774
mp 16668 16716 16775
spec 1744 1 3169
spec 1743 17 16777
mp 535 3169 3169
intro 16779
intro 16780
mp 1965 3169 16781
intro 16782
dne 16783
mp 535 16778 16784
mp 16661 16776 16785
mp 16651 16653 16786
mp 390 3169 16787
mp 601 3169 16772
imp 2138 535
imp 488 16790
all 16791
imp 16792 89
imp 16739 16793
imp 16794 89
imp 16795 89
imp 14776 16796
mp 16795 3169 3169
intro 16798
intro 16799
mp 16797 3169 16800
intro 16801
dne 16802
mp 16792 3169 3169
intro 16804
intro 16805
mp 16794 16803 16806
intro 16807
dne 16808
spec 16791 1 16809
= 1826 16644
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
spec 1684 127 16652
+ 616 163
= 16819 16670
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
= 16819 16679
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16686 16833
imp 16826 16834
+ 623 1714
= 16836 1726
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
= 16836 1717
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 1724 16850
imp 16843 16851
all 16852
spec 1945 127 16713
spec 16853 17 16854
spec 16835 0 16855
= 16654 14564
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
spec 16732 127 16734
= 70 616
imp 16865 89
all 16866
imp 16867 89
= 14123 14065
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 16686
imp 16868 16876
= 360 623
imp 16878 89
all 16879
imp 16880 89
imp 14246 1724
imp 16881 16882
all 16883
spec 1955 142 16757
spec 16884 17 16885
spec 16877 127 16886
mp 488 16887 3169
+ 142 1811
= 16740 16889
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
+ 616 2449
= 16897 14065
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
+ 616 2451
= 14280 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16904 16912
+ 17 1556
= 16914 14146
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 14246 16921
all 16922
spec 1736 142 3169
spec 16923 127 16924
spec 16913 17 16925
mp 16896 16926 3169
mp 15673 16888 16927
mp 16863 16864 16928
mp 1834 16856 16929
mp 535 16778 3169
mp 16661 16930 16931
mp 16817 16818 16932
mp 601 16810 16933
mp 488 16934 3169
intro 16935
intro 16936
gen 16937
mp 1968 16789 16938
intro 16939
mp 1971 16788 16940
intro 16941
intro 16942
intro 16943
gen 16944
gen 16945
gen 16946
gen 16947
mp 1980 16642 16948
intro 16949
+ 142 2451
= 14123 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
+ 616 1556
+ 274 1558
= 16959 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
* 623 469
+ 274 16968
= 16969 16951
imp 16970 89
all 16971
imp 16972 89
spec 16965 69 3169
* 616 69
+ 142 16975
+ 127 5895
= 16976 16977
spec 16971 70 3169
= 16969 1
* 1583 5
+ 142 16981
* 8403 17
+ 274 16983
= 16984 1
+ 127 5894
+ 142 8404
= 16987 1
+ 11235 127
* 623 163
+ 142 16990
= 1 16991
= 16991 1
+ 127 11235
spec 5780 11235 5781
= 16991 143
= 16990 1
* 616 5668
* 623 5670
= 16999 1
* 1 1583
* 5 8403
= 17002 59
refl 17001
law 17004
subst 17003 1583 5804 11156 17005
* 5442 17
spec 11004 17 11005
* 1811 17
* 2449 127
= 17010 5692
refl 17009
law 17012
subst 17011 1811 5442 11011 17013
= 1 17010
spec 5703 17 11016
subst 17015 17009 16998 17016 17013
subst 17000 17009 17007 17014 17017
subst 17000 17007 17001 17008 17018
subst 17000 17001 11235 17006 17019
= 16990 2451
refl 5895
law 17022
subst 17021 70 5668 5715 17023
subst 16997 16998 11235 17020 17024
refl 16977
law 17026
subst 16996 5895 11235 17025 17027
subst 16993 16994 16989 16995 17028
subst 16992 16977 16989 17029 17027
= 16987 143
refl 16986
law 17032
subst 17031 5894 11235 11426 17033
subst 16988 16994 16989 16995 17034
subst 16988 16989 16977 17030 17035
+ 142 64
= 5651 17037
= 1 8403
refl 1583
law 17040
subst 17039 1583 274 3169 17041
subst 17038 274 1583 17042 5785
subst 5777 16986 16977 17036 17043
subst 5849 1701 16977 17044 3169
+ 274 5668
= 16984 17046
refl 16982
law 17048
subst 17047 1583 274 3169 17049
subst 16985 1700 16977 17045 17050
* 5 5804
+ 17052 142
= 1 16984
+ 142 17052
spec 5853 17052 5854
= 16984 5851
= 16983 1
* 5804 5
* 3252 17
= 17060 1
* 17 5683
* 127 10968
= 17063 1
* 5815 616
spec 5819 616 5822
* 69 616
* 469 623
= 17068 10978
refl 17067
law 17070
subst 17069 69 5815 5827 17071
= 1 17068
spec 5833 616 5834
subst 17073 17067 17062 17074 17071
subst 17064 17067 17065 17072 17075
subst 17064 17065 17052 17066 17076
* 17 1808
* 127 2706
= 17079 360
refl 17078
law 17081
subst 17080 1808 5683 10981 17082
spec 11149 5 11150
subst 17061 17078 17062 17083 17084
subst 17061 17062 17052 17077 17085
= 16983 5668
refl 16981
law 17088
subst 17087 1583 5804 11156 17089
subst 17058 17059 17052 17086 17090
subst 17057 16981 17052 17091 17049
subst 16985 17055 17053 17056 17092
subst 17054 16982 17053 17093 17049
= 16969 5851
= 16968 1
* 616 5815
= 11169 1
* 5 1583
= 11175 70
refl 17099
law 17101
subst 17100 1583 5804 11156 17102
* 5683 17
spec 10971 17 10972
* 1808 17
= 11189 5692
refl 17106
law 17108
subst 17107 1808 5683 10981 17109
= 1 11189
spec 10988 17 10993
subst 17111 17106 17097 17112 17109
subst 17098 17106 17104 17110 17113
subst 17098 17104 17099 17105 17114
subst 17098 17099 17052 17103 17115
= 16968 2451
refl 16975
law 17118
subst 17117 69 5815 5827 17119
subst 17096 17097 17052 17116 17120
refl 16976
law 17122
subst 17095 16975 17052 17121 17123
subst 16980 17055 17053 17056 17124
subst 16980 17053 16982 17094 17125
subst 16980 16982 16977 17051 17126
mp 16978 16979 17127
intro 17128
mp 16973 16974 17129
intro 17130
mp 16967 3169 17131
intro 17132
gen 17133
mp 1704 3169 17134
intro 17135
dne 17136
mp 16958 3169 17137
intro 17138
gen 17139
mp 1707 3169 17140
intro 17141
dne 17142
mp 14109 3169 17143
intro 17144
gen 17145
mp 1950 3169 17146
intro 17147
dne 17148
intro 17149
intro 17150
gen 17151
gen 17152
gen 17153
gen 17154
mp 1957 16950 17155
intro 17156
= 16740 14102
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
= 16897 16951
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
+ 623 1556
= 17172 16960
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
+ 794 1541
+ 616 1543
= 17180 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
* 794 148
+ 623 17189
= 17190 16960
imp 17191 89
all 17192
imp 17193 89
spec 17186 150 3169
* 623 150
+ 616 17196
* 623 25
+ 142 17198
= 17197 17199
spec 17192 25 3169
= 17190 1
+ 616 8403
+ 17203 2449
+ 623 8859
+ 17205 4650
= 17206 1
+ 274 2706
+ 17208 2449
+ 616 11190
+ 17210 4650
= 17211 1
+ 14123 2706
+ 616 4650
+ 17214 11190
= 17215 1
+ 16951 2706
+ 274 1556
+ 17218 11190
= 17219 1
+ 10968 142
+ 10978 17221
* 794 150
+ 274 17223
= 1 17224
= 17224 1
+ 10978 10968
+ 142 17227
+ 11038 11183
+ 274 17229
= 17230 1
+ 142 10968
+ 10978 17232
+ 274 11183
+ 11038 17234
+ 11038 1
= 17235 17236
spec 5853 10968 5854
refl 17233
law 17239
subst 17237 17232 17221 17238 17240
+ 274 17236
+ 11038 5851
= 17242 17243
+ 616 8
+ 5 5313
= 17245 17246
all 17247
spec 34 142 3169
spec 17248 10978 17249
spec 17244 10968 17250
subst 17231 17233 17222 17241 17251
= 17224 5851
= 17223 1
* 623 42
* 794 1773
= 17256 1
+ 2451 2706
+ 1556 11190
= 17259 1
+ 10978 2706
+ 11038 11190
= 17262 17236
refl 17261
law 17264
subst 17263 2706 10968 11193 17265
+ 1 11190
= 17259 17267
refl 17258
law 17269
subst 17268 2451 10978 11047 17270
subst 17260 17261 17227 17266 17271
* 794 8
+ 1556 1558
= 17273 17274
* 1068 8
+ 1541 1543
= 17276 17277
all 17278
spec 74 623 3169
spec 17279 1 17280
spec 17275 17 17281
subst 17257 17258 17227 17272 17282
= 17223 1558
+ 1 127
= 128 17285
spec 15 17 3169
spec 17286 1 17287
refl 17198
law 17289
subst 17284 25 42 17288 17290
subst 17254 17255 17227 17283 17291
refl 17199
law 17293
subst 17253 17198 17227 17292 17294
subst 17226 17228 17222 17252 17295
subst 17225 17199 17222 17296 17294
+ 10978 142
+ 17298 10968
+ 11038 274
+ 17300 11183
= 17301 1
+ 17300 1
= 17303 17243
+ 12354 5
+ 17305 1
+ 12354 8
= 17306 17307
all 17308
spec 23 10978 3169
spec 17309 142 17310
spec 17304 10968 17311
subst 17302 17233 17222 17241 17312
+ 17298 2706
+ 17300 11190
= 17315 17303
refl 17314
law 17317
subst 17316 2706 10968 11193 17318
= 17219 17267
= 17218 1
+ 142 10978
spec 5853 10978 5854
= 17218 5851
refl 16951
law 17325
subst 17324 2451 10978 11047 17326
subst 17321 17322 17298 17323 17327
refl 17217
law 17329
subst 17320 16951 17298 17328 17330
subst 17220 17314 17299 17319 17331
subst 17220 17299 17222 17313 17332
subst 17220 17222 17199 17297 17333
= 17215 17267
refl 17213
law 17336
subst 17335 14123 16951 3169 17337
subst 17216 17217 17199 17334 17338
+ 10968 274
+ 10954 17340
= 1 17215
+ 10954 274
+ 17343 10968
+ 10957 616
+ 17345 11183
= 17346 1
+ 274 10968
+ 10954 17348
+ 616 11183
+ 10957 17350
+ 10957 1
= 17351 17352
+ 1 616
= 5313 17354
spec 15 274 3169
spec 17355 10968 17356
refl 17349
law 17358
subst 17353 17348 17340 17357 17359
+ 17345 1
+ 10957 5313
= 17361 17362
* 127 1068
+ 17364 5
+ 17365 1
+ 17364 8
= 17366 17367
all 17368
spec 23 10954 3169
spec 17369 274 17370
spec 17363 10968 17371
subst 17347 17349 17341 17360 17372
+ 17343 2706
+ 17345 11190
= 17375 17361
refl 17374
law 17377
subst 17376 2706 10968 11193 17378
= 17214 1
+ 274 10954
spec 17355 10954 17356
= 17214 5313
refl 14123
law 17384
subst 17383 2449 10954 11033 17385
subst 17380 17381 17343 17382 17386
subst 17335 14123 17343 17387 17337
subst 17216 17374 17344 17379 17388
subst 17216 17344 17341 17373 17389
subst 17342 17213 17341 17390 17337
+ 17340 10954
+ 11183 616
+ 17393 10957
= 17394 1
+ 10968 17343
+ 11183 17352
+ 11183 1
+ 10957 17398
= 17397 17399
* 142 1068
+ 17401 8
+ 17401 1
+ 5 17403
= 17402 17404
all 17405
spec 34 10968 3169
spec 17406 10954 17407
spec 17400 274 17408
+ 10968 17381
+ 616 10957
+ 11183 17411
= 17412 17398
refl 17410
law 17414
subst 17413 17381 17343 17382 17415
+ 17393 1
+ 11183 5313
= 17417 17418
+ 17401 5
+ 17420 1
= 17421 17402
all 17422
spec 23 10968 3169
spec 17423 274 17424
spec 17419 10954 17425
subst 17395 17410 17396 17416 17426
subst 17395 17396 17341 17409 17427
+ 17340 2449
+ 17393 4650
= 17430 17417
refl 17429
law 17432
subst 17431 2449 10954 11033 17433
+ 1 4650
= 17211 17435
= 17210 1
= 17210 5313
refl 17208
law 17439
subst 17438 2706 10968 11193 17440
subst 17437 17348 17340 17357 17441
refl 17209
law 17443
subst 17436 17208 17340 17442 17444
subst 17212 17429 17392 17434 17445
subst 17212 17392 17341 17428 17446
subst 17212 17341 17213 17391 17447
subst 17212 17213 17199 17339 17448
= 17206 17435
refl 17204
law 17451
subst 17450 17203 17208 3169 17452
subst 17207 17209 17199 17449 17453
+ 3252 616
+ 10954 17455
= 1 17206
+ 17455 10954
+ 3173 623
+ 17459 10957
= 17460 1
+ 10954 616
+ 3252 17462
+ 3173 17352
+ 3173 1
+ 10957 17465
= 17464 17466
+ 3234 8
+ 3234 1
+ 5 17469
= 17468 17470
all 17471
spec 34 3252 3169
spec 17472 10954 17473
spec 17467 616 17474
+ 616 10954
+ 3252 17476
+ 623 10957
+ 3173 17478
= 17479 17465
+ 1 623
= 5318 17481
spec 15 616 3169
spec 17482 10954 17483
refl 17477
law 17485
subst 17480 17476 17462 17484 17486
+ 17459 1
+ 3173 5318
= 17488 17489
+ 3234 5
+ 17491 1
= 17492 17468
all 17493
spec 23 3252 3169
spec 17494 616 17495
spec 17490 10954 17496
subst 17461 17477 17463 17487 17497
subst 17461 17463 17456 17475 17498
+ 17455 2449
+ 17459 4650
= 17501 17488
refl 17500
law 17503
subst 17502 2449 10954 11033 17504
= 17205 1
+ 616 3252
spec 17482 3252 17483
= 17205 5318
refl 17203
law 17510
subst 17509 8403 3252 11178 17511
subst 17506 17507 17455 17508 17512
subst 17450 17203 17455 17513 17452
subst 17207 17500 17458 17505 17514
subst 17207 17458 17456 17499 17515
subst 17457 17204 17456 17516 17452
+ 10954 3252
+ 616 17518
+ 10957 3173
+ 623 17520
= 17521 1
+ 10954 17507
+ 623 3173
+ 10957 17524
= 17525 17352
refl 17523
law 17527
subst 17526 17507 17455 17508 17528
+ 623 17352
+ 10957 5318
= 17530 17531
+ 794 8
+ 5 5350
= 17533 17534
all 17535
spec 34 616 3169
spec 17536 10954 17537
spec 17532 3252 17538
subst 17522 17523 17456 17529 17539
= 17190 5318
= 17189 1
* 623 1773
* 794 1687
= 17544 1
+ 2449 8403
+ 4650 8859
= 17547 1
+ 10954 8403
+ 10957 8859
= 17550 17352
refl 17549
law 17552
subst 17551 8403 3252 11178 17553
+ 1 8859
= 17547 17555
refl 17546
law 17557
subst 17556 2449 10954 11033 17558
subst 17548 17549 17518 17554 17559
* 794 25
+ 4650 1558
= 17561 17562
spec 17279 5 17280
spec 17563 127 17564
subst 17545 17546 17518 17560 17565
= 17189 1558
spec 5780 5 5781
refl 17196
law 17569
subst 17567 150 1773 17568 17570
subst 17542 17543 17518 17566 17571
refl 17197
law 17573
subst 17541 17196 17518 17572 17574
subst 17202 17519 17456 17540 17575
subst 17202 17456 17204 17517 17576
subst 17202 17204 17199 17454 17577
mp 17200 17201 17578
intro 17579
mp 17194 17195 17580
intro 17581
mp 17188 3169 17582
intro 17583
gen 17584
mp 16954 3169 17585
intro 17586
dne 17587
mp 17179 3169 17588
intro 17589
gen 17590
mp 16957 3169 17591
intro 17592
dne 17593
mp 17171 3169 17594
intro 17595
gen 17596
mp 1704 3169 17597
intro 17598
dne 17599
mp 17164 3169 17600
intro 17601
gen 17602
mp 1707 3169 17603
intro 17604
dne 17605
intro 17606
intro 17607
gen 17608
gen 17609
gen 17610
gen 17611
mp 1947 17157 17612
intro 17613
mp 1909 3169 3169
intro 17615
intro 17616
mp 1911 3169 17617
intro 17618
dne 17619
mp 390 3169 3169
intro 17621
intro 17622
mp 1908 17620 17623
intro 17624
dne 17625
mp 390 3169 17626
mp 1911 3169 16781
intro 17628
dne 17629
mp 535 3169 17630
imp 601 535
imp 488 17632
all 17633
imp 17634 89
imp 14475 17635
imp 17636 89
imp 17637 89
imp 14776 17638
mp 17637 3169 3169
intro 17640
intro 17641
mp 17639 3169 17642
intro 17643
dne 17644
mp 17634 3169 3169
intro 17646
intro 17647
mp 17636 17645 17648
intro 17649
dne 17650
spec 17633 1 17651
mp 601 17652 3169
mp 535 17653 3169
intro 17654
intro 17655
gen 17656
mp 1915 17631 17657
intro 17658
mp 1918 17627 17659
intro 17660
intro 17661
gen 17662
gen 17663
gen 17664
mp 1925 17614 17665
intro 17666
imp 1879 89
all 17668
imp 17669 89
imp 15860 89
all 17671
imp 17672 89
spec 17671 1 3169
imp 1990 15860
imp 2026 15887
all 17676
imp 15982 15913
all 17678
all 17679
spec 1883 127 3169
spec 17680 17 17681
spec 17677 5 17682
spec 17675 1 17683
mp 1856 17684 3169
mp 1879 17674 17685
intro 17686
mp 17673 3169 17687
intro 17688
gen 17689
mp 1858 3169 17690
intro 17691
dne 17692
mp 17670 3169 17693
intro 17694
gen 17695
mp 1861 16530 17696
intro 17697
dne 17698
mp 1901 3169 17699
intro 17700
= 5 5
imp 206 17702
+ 59 17
= 17704 17
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 201 17709
imp 17710 89
imp 351 17711
imp 17712 89
imp 17703 17713
imp 17714 89
spec 1899 5 3169
intro 5371
mp 17703 3169 17717
mp 17712 17718 16595
intro 17719
mp 17715 17716 17720
intro 17721
mp 1901 3169 17722
intro 17723
mp 207 17701 17724
intro 17725
dne 17726
gen 17727
gen 17728
mp 1903 17667 17729
intro 17730
mp 1867 3169 16628
mp 542 3169 16622
spec 1870 5 3169
mp 1855 3169 15997
intro 17735
dne 17736
mp 1853 17734 17737
intro 17738
mp 1872 17733 17739
intro 17740
intro 17741
mp 1876 17732 17742
intro 17743
intro 17744
gen 17745
gen 17746
gen 17747
gen 17748
mp 1884 17731 17749
intro 17750
spec 458 1 3169
mp 351 17752 3169
imp 15769 89
all 17754
imp 17755 89
imp 15782 89
all 17757
imp 17758 89
subst 1131 5 208 3169 5371
= 7 183
imp 17761 89
all 17762
imp 17763 89
+ 16332 5
= 17765 142
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17764 17770
imp 17771 89
imp 17772 89
all 17773
spec 421 1 3169
spec 420 17 17775
+ 16343 1
= 17777 274
imp 17778 89
imp 2510 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
+ 672 1
= 17788 616
imp 17789 89
imp 1034 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
spec 17796 1 3169
imp 690 17767
imp 17800 89
spec 17782 5 3169
mp 690 3169 3169
mp 17766 17803 3169
intro 17804
mp 17801 17802 17805
intro 17806
mp 17784 17799 17807
intro 17808
mp 17798 3169 17809
intro 17810
gen 17811
mp 17768 3169 17812
intro 17813
dne 17814
intro 17815
mp 17769 3169 3169
intro 17817
intro 17818
mp 17771 3169 17819
intro 17820
dne 17821
mp 17769 17816 17822
intro 17823
mp 17764 3169 3169
intro 17825
intro 17826
mp 17771 3169 17827
intro 17828
dne 17829
mp 17764 17824 17830
intro 17831
mp 17772 17832 3169
mp 17787 3169 17833
intro 17834
gen 17835
mp 17774 17776 17836
intro 17837
dne 17838
subst 17759 208 5 17760 17839
mp 17756 3169 17840
intro 17841
gen 17842
mp 211 17753 17843
intro 17844
dne 17845
intro 17846
gen 17847
gen 17848
mp 1865 17751 17849
intro 17850
mp 102 3169 15093
spec 92 1 3169
mp 92 3169 17853
intro 3169
intro 17855
gen 17856
mp 1844 17854 17857
intro 17858
mp 1847 17852 17859
intro 17860
gen 17861
mp 1851 17851 17862
intro 17863
imp 147 89
= 128 142
imp 17866 89
all 17867
= 5851 5
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
= 8 274
imp 17874 89
all 17875
imp 17876 89
imp 17873 17877
spec 221 127 3169
spec 17878 17 17879
mp 17865 17880 3169
= 16678 15736
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 1647
imp 1647 17888
imp 17890 89
imp 17889 17891
= 143 274
+ 616 1714
+ 623 1716
= 17894 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17902 1664
imp 1664 17902
imp 17904 89
imp 17903 17905
imp 17906 89
imp 17893 17907
+ 623 1688
= 17909 1701
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 1796
imp 1796 17916
imp 17918 89
imp 17917 17919
imp 17920 89
imp 17869 17921
all 17922
imp 14109 14545
imp 14545 14109
imp 17925 89
imp 17924 17926
imp 17927 89
imp 120 17928
all 17929
all 17930
spec 1805 5 3169
spec 17931 127 17932
spec 17923 142 17933
spec 17908 1 17934
mp 17866 17935 3169
mp 17890 3169 3169
intro 17937
intro 17938
mp 17892 17936 17939
intro 17940
dne 17941
= 2451 1714
imp 17943 89
all 17944
imp 17945 89
imp 17946 1664
spec 17947 1 3169
+ 5373 2449
+ 5622 2451
= 17949 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 1823
imp 1823 17957
imp 17959 89
imp 17958 17960
+ 2158 70
= 17962 2153
= 5661 1807
+ 14974 1556
+ 14937 1558
= 17965 17966
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
= 2451 5
imp 17974 89
all 17975
imp 17976 89
imp 17973 17977
imp 17977 17973
imp 17979 89
imp 17978 17980
imp 17981 89
imp 17964 17982
+ 5373 1
= 17984 5
+ 10819 1541
+ 127 1543
= 17986 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
= 1558 5
imp 17995 89
all 17996
imp 17997 89
imp 17994 17998
imp 17998 17994
imp 18000 89
imp 17999 18001
imp 18002 89
imp 17985 18003
all 18004
+ 142 1176
= 18006 5467
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
= 1543 5
imp 18014 89
all 18015
imp 18016 89
imp 18013 18017
imp 18017 18013
imp 18019 89
imp 18018 18020
imp 18021 89
imp 120 18022
all 18023
all 18024
spec 1805 274 3169
spec 18025 2158 18026
spec 18005 2153 18027
spec 17983 70 18028
+ 1810 163
= 18030 1
* 17 128
+ 142 5
* 127 18033
= 18034 360
refl 18032
law 18036
subst 18035 128 142 3169 18037
+ 5668 2158
= 1 18034
= 18034 1
* 17 17285
+ 5 142
* 127 18043
= 18044 1
+ 70 2158
+ 163 1810
= 18047 5662
refl 18046
law 18049
subst 18048 70 5668 5715 18050
* 127 8
+ 163 360
= 18052 18053
spec 5771 1 5772
spec 18054 127 18055
subst 18045 18046 18039 18051 18056
spec 5780 1 5781
subst 18035 128 17285 18058 18037
subst 18041 18042 18039 18057 18059
subst 18040 18032 18039 18060 18037
+ 2158 5668
spec 5663 5668 5664
= 18030 5661
refl 17962
law 18065
subst 18064 70 5668 5715 18066
subst 18031 18062 18039 18063 18067
subst 18031 18039 18032 18061 18068
subst 18031 18032 2153 18038 18069
mp 17963 18029 18070
mp 17958 3169 3169
intro 18072
intro 18073
mp 17961 18071 18074
intro 18075
dne 18076
+ 14937 1556
= 18078 14239
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
= 16914 17966
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18085 18092
+ 127 1541
= 18094 3244
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
= 3255 17987
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18101 18108
all 18109
spec 1736 274 3169
spec 18110 2153 18111
spec 18093 2158 18112
mp 5631 18113 3169
mp 17957 18077 18114
mp 1823 17948 18115
mp 1647 17942 18116
mp 17888 3169 18117
intro 18118
gen 18119
mp 17868 17881 18120
intro 18121
dne 18122
mp 16863 16864 18123
mp 1834 3169 18124
intro 18125
imp 16826 1647
imp 1647 16826
imp 18128 89
imp 18127 18129
= 5851 142
+ 616 1716
= 16836 18132
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 1664
imp 1664 18139
imp 18141 89
imp 18140 18142
imp 18143 89
imp 18131 18144
+ 794 1688
= 18146 1701
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 1796
imp 1796 18153
imp 18155 89
imp 18154 18156
imp 18157 89
imp 16300 18158
all 18159
spec 17931 142 17932
spec 18160 127 18161
spec 18145 1 18162
mp 144 18163 3169
mp 18128 3169 3169
intro 18165
intro 18166
mp 18130 18164 18167
intro 18168
dne 18169
imp 5631 1823
imp 1823 5631
imp 18172 89
imp 18171 18173
+ 2153 70
= 18175 2158
= 5866 1810
+ 14974 1558
= 18078 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 17977
imp 17977 18185
imp 18187 89
imp 18186 18188
imp 18189 89
imp 18177 18190
+ 5622 1
= 18192 5
* 616 794
+ 18194 1541
= 18195 17987
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
imp 18202 17998
imp 17998 18202
imp 18204 89
imp 18203 18205
imp 18206 89
imp 18193 18207
all 18208
spec 18025 2153 18026
spec 18209 2158 18210
spec 18191 70 18211
+ 1807 163
= 18213 1
* 17 143
* 127 579
= 18216 360
refl 18215
law 18218
subst 18217 143 127 3169 18219
+ 5668 2153
= 1 18216
= 18216 1
* 17 5779
+ 5 274
* 127 18225
= 18226 1
+ 70 2153
+ 163 1807
= 18229 5812
refl 18228
law 18231
subst 18230 70 5668 5715 18232
spec 18054 142 18055
subst 18227 18228 18221 18233 18234
spec 5853 1 5854
subst 18217 143 5779 18236 18219
subst 18223 18224 18221 18235 18237
subst 18222 18215 18221 18238 18219
+ 2153 5668
spec 5867 5668 5868
= 18213 5866
refl 18175
law 18243
subst 18242 70 5668 5715 18244
subst 18214 18240 18221 18241 18245
subst 18214 18221 18215 18239 18246
subst 18214 18215 2158 18220 18247
mp 18176 18212 18248
mp 18171 3169 3169
intro 18250
intro 18251
mp 18174 18249 18252
intro 18253
dne 18254
mp 5631 18255 3169
mp 1823 17948 18256
mp 1647 18170 18257
mp 16826 3169 18258
intro 18259
gen 18260
mp 146 3169 18261
intro 18262
dne 18263
mp 1834 3169 18264
intro 18265
mp 17865 18126 18266
intro 18267
dne 18268
intro 18269
intro 18270
gen 18271
gen 18272
gen 18273
gen 18274
gen 18275
mp 1841 17864 18276
intro 18277
+ 148 1691
= 1700 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 1796
imp 1796 18286
imp 18288 89
imp 18287 18289
+ 274 17
+ 18291 1811
= 16740 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 14545
imp 14545 18299
imp 18301 89
imp 18300 18302
imp 18303 89
+ 1746 2451
= 3172 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 14659
imp 14659 18312
imp 18314 89
imp 18313 18315
imp 18316 89
all 18317
spec 1761 127 3169
spec 18318 17 18319
spec 18304 1 18320
mp 18287 3169 3169
intro 18322
intro 18323
mp 18290 18321 18324
intro 18325
dne 18326
= 1 150
refl 25
law 18329
subst 18328 25 5 3169 18330
subst 16747 5 25 18331 3169
mp 18286 18327 18332
intro 18333
mp 1797 3169 18334
mp 18288 3169 3169
intro 18336
intro 18337
mp 18290 18321 18338
intro 18339
dne 18340
mp 1796 18341 3169
subst 16747 25 5 3169 18342
intro 18343
mp 1798 18335 18344
intro 18345
intro 18346
gen 18347
gen 18348
gen 18349
gen 18350
mp 1806 18278 18351
intro 18352
imp 386 2028
imp 136 18354
spec 229 5 3169
spec 18355 1 18356
= 769 18043
imp 18358 89
all 18359
imp 18360 89
imp 18361 136
imp 1941 18362
+ 127 1808
= 18364 14054
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
= 184 18225
imp 18372 89
all 18373
imp 18374 89
imp 18375 123
imp 18371 18376
all 18377
spec 1781 17 3169
spec 18378 5 18379
spec 18363 1 18380
mp 1724 18381 3169
= 128 1773
imp 18383 89
all 18384
imp 18385 89
spec 13309 42 13322
mp 1786 18387 3169
spec 18384 1 3169
mp 15934 18389 17288
intro 18390
mp 18386 18388 18391
mp 1777 18382 18392
mp 123 18357 18393
= 7 1690
imp 18395 89
all 18396
imp 18397 89
= 184 18043
imp 18399 89
all 18400
imp 18401 89
imp 18402 123
imp 1934 18403
spec 18378 1 18379
spec 18404 5 18405
= 13950 15658
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 1941 18413
= 14270 14102
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18371 18421
all 18422
spec 1736 17 3169
spec 18423 5 18424
spec 18414 1 18425
mp 1724 18426 3169
mp 1733 18406 18427
= 128 1690
imp 18429 89
all 18430
imp 18431 89
+ 5 17
spec 13329 18433 13334
mp 542 18434 3169
= 18 18433
spec 18430 5 3169
spec 17286 5 17287
mp 18436 18437 18438
intro 18439
mp 18432 18435 18440
mp 18398 18428 18441
mp 219 18394 18442
intro 18443
intro 18444
intro 18445
gen 18446
gen 18447
gen 18448
mp 1792 18353 18449
intro 18450
= 184 17
imp 18452 89
all 18453
imp 18454 89
spec 196 5 3169
+ 1773 1
= 18457 17
imp 18458 89
all 18459
imp 18460 89
= 769 1687
imp 18462 89
all 18463
imp 18464 89
+ 1687 1
= 18466 5
imp 18467 89
all 18468
imp 18469 89
imp 18470 13307
imp 18465 18471
spec 13320 42 13321
spec 18472 5 18473
mp 1777 18474 3169
imp 201 18470
imp 1934 18476
+ 17 274
+ 18478 1
= 18479 5
imp 18480 89
all 18481
imp 18482 89
imp 201 18483
imp 18371 18484
all 18485
spec 1771 17 3169
spec 18486 1 18487
spec 18477 5 18488
mp 1733 18489 18427
imp 394 542
spec 663 5 3169
spec 18491 1 18492
mp 215 18493 3169
mp 499 18490 18494
mp 18461 18475 18495
mp 18455 18456 18496
intro 18497
dne 18498
intro 18499
intro 18500
gen 18501
gen 18502
gen 18503
mp 1782 18451 18504
intro 18505
= 25 183
imp 18507 89
all 18508
imp 18509 89
imp 13307 136
imp 13303 18511
= 143 17
imp 18513 89
all 18514
imp 18515 89
imp 123 739
imp 18516 18517
all 18518
spec 140 5 3169
spec 18519 6 18520
spec 18512 1 18521
spec 117 5 3169
mp 18510 18522 18523
mp 201 18524 3169
+ 127 142
+ 18526 1
= 18527 17
imp 18528 89
all 18529
imp 18530 89
= 174 17
imp 18532 89
all 18533
imp 18534 89
= 18527 150
imp 18536 89
all 18537
imp 18538 89
+ 142 274
+ 18540 1
= 18541 148
imp 18542 89
all 18543
imp 18544 89
= 149 5
imp 18546 89
all 18547
imp 18548 89
= 18541 5
imp 18550 89
all 18551
imp 18552 89
imp 18549 18553
imp 18545 18554
+ 274 616
+ 18556 1
= 18557 17
imp 18558 89
all 18559
imp 18560 89
= 18557 5
imp 18562 89
all 18563
imp 18564 89
imp 123 18565
imp 18561 18566
all 18567
spec 140 1690 3169
spec 18568 25 18569
spec 18555 5 18570
= 143 142
imp 18572 89
all 18573
imp 18574 89
= 18541 18033
imp 18576 89
all 18577
imp 18578 89
imp 17872 18579
imp 18575 18580
= 5851 274
imp 18582 89
all 18583
imp 18584 89
+ 18291 1
= 18586 579
imp 18587 89
all 18588
imp 18589 89
imp 123 18590
imp 18585 18591
all 18592
= 5313 127
imp 18594 89
all 18595
imp 18596 89
+ 616 17
+ 18598 1
= 18599 150
imp 18600 89
all 18601
imp 18602 89
imp 123 18603
imp 18597 18604
all 18605
all 18606
spec 159 17 3169
spec 18607 17 18608
spec 18593 127 18609
spec 18581 1 18610
spec 107 17 3169
mp 15342 18611 18612
imp 207 17872
imp 14545 18614
spec 1650 127 3169
spec 18615 1 18616
mp 1796 18617 18333
mp 207 18618 3169
mp 739 18613 18619
mp 18539 18571 18620
= 150 1
imp 18622 18549
spec 125 25 3169
spec 18623 5 18624
mp 120 18625 3169
mp 18535 18621 18626
intro 18627
imp 13317 16102
spec 204 17 3169
spec 18629 5 18630
mp 1130 18631 3169
+ 17 0
= 15812 1
= 15812 128
refl 18633
law 18636
subst 18635 0 1 16591 18637
subst 18634 25 5 3169 18638
= 1 15812
add0 17
law 18641
subst 18640 18633 17 18642 18637
subst 16064 18633 5 18639 18643
mp 37 18632 18644
intro 18645
mp 207 18628 18646
mp 18531 3169 18647
intro 18648
gen 18649
mp 122 18525 18650
intro 18651
dne 18652
intro 18653
intro 18654
gen 18655
gen 18656
gen 18657
mp 1772 18506 18658
intro 18659
= 1725 2370
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
= 13950 2271
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 1796
spec 1685 17 3169
spec 18675 1 18676
+ 1746 1714
+ 15812 1716
= 18678 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
+ 1690 1688
+ 18633 1691
= 18687 18688
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
= 1926 2271
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18695 18702
+ 1687 1808
+ 1690 1811
= 18704 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 14109
all 18713
+ 1687 2449
+ 1690 2451
= 18715 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
+ 142 2449
= 18724 14124
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18723 18731
all 18732
all 18733
spec 1712 17 3169
spec 18734 1 18735
spec 18714 0 18736
spec 18703 5 18737
+ 142 127
+ 18739 1688
= 18740 1927
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
+ 5 0
= 1 18633
add0 5
law 18750
refl 18748
law 18752
subst 18749 18748 5 18751 18753
refl 8
law 18755
spec 18414 8 18425
mp 1754 18757 3169
subst 18413 8 8 18756 18758
subst 18747 5 18748 18754 18759
mp 18686 18738 18760
mp 18667 18677 18761
intro 18762
mp 1755 3169 18763
= 18678 1726
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
+ 18739 1691
= 13950 18772
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 18747 18779
spec 18423 8 18424
spec 18780 5 18781
+ 142 0
+ 18783 1691
= 13950 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18702 18695
imp 14109 18712
all 18793
imp 18731 18723
all 18795
all 18796
spec 1741 17 3169
spec 18797 1 18798
spec 18794 0 18799
spec 18792 5 18800
imp 1796 18674
spec 1744 17 3169
spec 18802 1 18803
mp 1664 18804 3169
mp 18667 18801 18805
subst 18791 8 8 18756 18806
subst 18747 18748 5 18751 18807
mp 18771 18782 18808
intro 18809
mp 1756 18764 18810
intro 18811
gen 18812
gen 18813
gen 18814
mp 1762 18660 18815
intro 18816
= 1715 2370
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
+ 17 15808
= 18825 1676
imp 18826 89
all 18827
imp 18828 89
spec 18822 0 3169
+ 5 15801
= 18831 16644
spec 18827 1 3169
= 18825 1
= 163 1
+ 0 163
= 1 18836
= 18836 1
+ 0 5668
spec 3 5668 3169
= 18836 2
refl 16644
law 18842
subst 18841 70 5668 5715 18843
subst 18838 18839 5668 18840 18844
subst 18837 16644 5668 18845 18843
subst 18835 5668 16644 18846 5715
subst 14762 70 5 3169 14764
subst 2028 70 16644 18847 18848
= 18825 25
refl 18831
law 18851
subst 18850 15801 0 15817 18852
subst 18834 18748 5 18751 18853
subst 18834 5 16644 18849 18854
mp 18832 18833 18855
intro 18856
mp 18829 18830 18857
intro 18858
mp 18824 3169 18859
intro 18860
gen 18861
mp 1646 3169 18862
intro 18863
dne 18864
intro 18865
gen 18866
gen 18867
mp 1745 18817 18868
intro 18869
+ 127 274
+ 18871 1808
+ 18526 1811
= 18872 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
+ 142 616
+ 18881 2449
+ 18540 2451
= 18882 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
+ 18871 1583
= 18891 18873
imp 18892 89
all 18893
imp 18894 89
spec 18888 5 3169
spec 18893 1 3169
= 18891 1
+ 17 1700
+ 127 5647
= 18900 1
+ 17 1701
+ 127 5651
= 18903 1
+ 5681 1690
+ 18526 1808
= 1 18906
= 18906 1
+ 1690 5681
+ 18526 5683
= 18910 1
+ 17 5725
+ 127 5764
+ 5683 128
= 18913 18914
+ 142 8
+ 5 143
= 18916 18917
all 18918
spec 34 17 3169
spec 18919 5681 18920
spec 18915 127 18921
+ 17 5778
+ 142 5683
+ 127 18924
= 18925 128
refl 18923
law 18927
subst 18926 5778 5725 5782 18928
+ 127 143
= 18527 18930
+ 18033 1
= 18932 18916
all 18933
spec 23 17 3169
spec 18934 127 18935
spec 18931 5681 18936
subst 18911 18923 18912 18929 18937
subst 18911 18912 18905 18922 18938
= 18906 18527
refl 1692
law 18941
subst 18940 1691 5681 5694 18942
subst 18908 18909 18905 18939 18943
subst 18907 1692 18905 18944 18942
= 18903 128
refl 18902
law 18947
subst 18946 1701 5725 5787 18948
subst 18904 18912 18905 18922 18949
subst 18904 18905 1692 18945 18950
= 18900 128
refl 18899
law 18953
subst 18952 1700 1701 3169 18954
subst 18901 18902 1692 18951 18955
+ 5801 1687
= 1 18900
+ 17 5802
+ 127 5842
+ 5804 128
= 18960 18961
spec 18919 5801 18920
spec 18962 142 18963
subst 18952 1700 5802 5861 18954
subst 18901 18959 18957 18964 18965
subst 18958 18899 18957 18966 18954
+ 1687 5801
+ 18871 5804
= 18969 1
+ 17 5850
+ 274 5804
+ 127 18972
= 18973 128
refl 18971
law 18975
subst 18974 5850 5802 5855 18976
+ 18871 1
+ 127 5851
= 18978 18979
spec 18934 142 18935
spec 18980 5801 18981
subst 18970 18971 18959 18977 18982
subst 18970 18959 18957 18964 18983
= 18891 18978
refl 1689
law 18986
subst 18985 1688 5801 5857 18987
subst 18898 18968 18957 18984 18988
subst 18898 18957 18899 18967 18989
subst 18898 18899 1692 18956 18990
mp 1693 18897 18991
intro 18992
mp 18895 18896 18993
intro 18994
mp 18890 3169 18995
intro 18996
gen 18997
mp 1704 3169 18998
intro 18999
dne 19000
mp 18880 3169 19001
intro 19002
gen 19003
mp 1707 3169 19004
intro 19005
dne 19006
intro 19007
gen 19008
gen 19009
gen 19010
gen 19011
mp 1742 18870 19012
intro 19013
spec 15671 1 3169
= 1717 1715
spec 15660 5 3169
+ 142 1202
= 1 19018
refl 1715
law 19020
subst 19019 1715 1717 3169 19021
mp 19016 19017 19022
intro 19023
mp 15662 19015 19024
intro 19025
mp 15673 3169 19026
intro 19027
gen 19028
mp 1720 3169 19029
intro 19030
dne 19031
mp 15665 3169 19032
intro 19033
gen 19034
mp 1723 3169 19035
intro 19036
dne 19037
intro 19038
gen 19039
gen 19040
gen 19041
mp 1737 19014 19042
intro 19043
+ 274 2451
= 16897 19045
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
= 5647 16889
imp 19053 89
all 19054
imp 19055 89
spec 19050 5 3169
spec 19054 1 3169
= 18899 18902
+ 1 5647
+ 1 5651
= 19060 19061
= 5647 5651
imp 19062 19063
+ 1 17203
= 19065 13
= 17203 5
imp 19066 19067
all 19068
spec 46 1700 3169
spec 19069 1701 19070
spec 19064 17 19071
= 1 18903
subst 19073 18902 18905 18950 18948
subst 18908 18905 18902 19074 18944
subst 18898 1692 18902 19075 3169
= 1 18891
subst 19077 1689 18957 18989 18987
subst 18901 18957 1689 19078 18966
subst 18901 1689 18902 19076 19079
mp 19059 19072 19080
mp 1702 19058 19081
intro 19082
mp 19056 19057 19083
intro 19084
mp 19052 3169 19085
intro 19086
gen 19087
mp 1695 3169 19088
intro 19089
dne 19090
mp 16896 3169 19091
intro 19092
gen 19093
mp 1698 3169 19094
intro 19095
dne 19096
intro 19097
gen 19098
gen 19099
gen 19100
gen 19101
mp 1713 19044 19102
intro 19103
+ 127 161
= 1716 19105
imp 19106 89
all 19107
imp 19108 89
= 1716 161
imp 19110 89
all 19111
imp 19112 89
= 1691 18033
imp 19114 89
all 19115
imp 19116 89
= 1691 142
imp 19118 89
all 19119
imp 19120 89
imp 19117 19121
imp 14545 19122
= 1811 18
imp 19124 89
all 19125
imp 19126 89
= 1811 17
imp 19128 89
all 19129
imp 19130 89
imp 19127 19131
imp 14659 19132
all 19133
spec 1673 127 3169
spec 19134 17 19135
spec 19123 163 19136
= 163 163
spec 19111 5 3169
refl 163
law 19140
mp 19138 19139 19141
intro 19142
mp 19113 19137 19143
= 360 1675
spec 19107 1 3169
= 1714 1
= 1 19105
refl 1675
law 19149
subst 19148 1675 1676 3169 19150
+ 0 1714
= 1 19152
= 19152 1
+ 0 5692
spec 3 5692 3169
= 19152 2
refl 1676
law 19158
subst 19157 360 5692 10937 19159
subst 19154 19155 5692 19156 19160
subst 19153 1676 5692 19161 19159
subst 19147 5692 1676 19162 10937
subst 19147 1676 1675 19151 19163
mp 19145 19146 19164
intro 19165
mp 19109 19144 19166
mp 1951 3169 19167
intro 19168
gen 19169
mp 1679 3169 19170
intro 19171
dne 19172
mp 364 3169 19173
intro 19174
gen 19175
mp 1682 3169 19176
intro 19177
dne 19178
intro 19179
gen 19180
gen 19181
mp 1686 19104 19182
intro 19183
= 360 18433
imp 19185 89
all 19186
imp 19187 89
= 1716 18
imp 19189 89
all 19190
imp 19191 89
imp 19192 1796
imp 15291 19193
= 1691 18
imp 19195 89
all 19196
imp 19197 89
imp 19198 14545
imp 14922 19199
all 19200
spec 1668 17 3169
spec 19201 1 19202
spec 19194 5 19203
mp 1664 19204 3169
spec 15934 1 15935
subst 1796 8 13 19206 3169
mp 19188 19205 19207
intro 19208
intro 19209
gen 19210
gen 19211
gen 19212
mp 1674 19184 19213
intro 19214
= 1716 1746
imp 19216 89
all 19217
+ 18739 1
= 19219 142
imp 19220 89
all 19221
imp 19222 89
spec 102 142 3169
subst 14659 0 17 14184 19224
intro 19225
= 128 0
imp 19227 89
all 19228
imp 19229 89
spec 1655 17 3169
+ 0 142
= 18527 19232
imp 19233 89
all 19234
imp 19235 89
+ 0 5
= 18932 19237
imp 19238 89
all 19239
imp 19240 89
= 143 0
imp 19242 89
all 19243
imp 19244 89
imp 19241 19245
+ 579 1
= 19247 18
imp 19248 89
all 19249
imp 19250 89
= 5851 17
imp 19252 89
all 19253
imp 19254 89
imp 19251 19255
all 19256
spec 181 17 3169
spec 19257 0 19258
spec 19246 127 19259
= 19219 19232
imp 19261 89
all 19262
imp 19263 89
= 18527 18739
imp 19265 89
all 19266
imp 19267 89
+ 274 142
= 18541 19269
imp 19270 89
all 19271
imp 19272 89
+ 19269 1
= 19274 5
imp 19275 89
all 19276
imp 19277 89
imp 19278 18553
imp 19273 19279
+ 0 127
spec 18568 1746 18569
spec 19280 19281 19282
= 1690 1746
= 18526 1
imp 19285 18553
spec 125 1690 3169
spec 19286 1746 19287
= 1 18739
spec 5780 17 5781
refl 1746
law 19291
subst 19289 1746 1690 19290 19292
mp 19284 19288 19293
mp 19268 19283 19294
= 143 19232
imp 19296 89
all 19297
imp 19298 89
= 19274 274
imp 19300 89
all 19301
imp 19302 89
imp 17872 19278
imp 19303 19304
+ 616 274
+ 19306 1
= 19307 17
imp 19308 89
all 19309
imp 19310 89
= 19307 5
imp 19312 89
all 19313
imp 19314 89
imp 123 19315
imp 19311 19316
all 19317
spec 140 1746 3169
spec 19318 127 19319
spec 19305 19281 19320
mp 19223 19321 3169
= 127 19281
imp 11681 17872
spec 125 127 3169
spec 19324 19281 19325
= 1 19232
spec 3 127 3169
refl 19281
law 19329
subst 19327 19281 127 19328 19330
mp 19323 19326 19331
mp 19299 19322 19332
mp 19264 19295 19333
mp 19236 19260 19334
mp 19230 19231 19335
mp 1866 19226 19336
intro 19337
= 16077 142
imp 19339 89
all 19340
imp 19341 89
= 19219 1688
imp 19343 89
all 19344
imp 19345 89
= 19274 1583
imp 19347 89
all 19348
imp 19349 89
+ 1583 1
= 19351 5
imp 19352 89
all 19353
imp 19354 89
imp 19355 19278
imp 19350 19356
spec 19318 1716 19319
spec 19357 127 19358
= 1746 1716
= 18739 1
imp 19361 19278
spec 125 1746 3169
spec 19362 1716 19363
= 1 1688
refl 1716
law 19366
subst 19365 1716 1746 3169 19367
mp 19360 19364 19368
mp 19346 19359 19369
= 15864 142
imp 19371 89
all 19372
imp 19373 89
= 16077 1202
imp 19375 89
all 19376
imp 19377 89
= 19351 5674
imp 19379 89
all 19380
imp 19381 89
+ 5674 1
= 19383 5
imp 19384 89
all 19385
imp 19386 89
imp 19387 19355
imp 19382 19388
+ 8403 1
= 19390 17
imp 19391 89
all 19392
imp 19393 89
= 19390 5
imp 19395 89
all 19396
imp 19397 89
imp 123 19398
imp 19394 19399
all 19400
spec 140 1716 3169
spec 19401 1714 19402
spec 19389 127 19403
= 5313 616
imp 19405 89
all 19406
imp 19407 89
= 19351 1808
imp 19409 89
all 19410
imp 19411 89
imp 123 19412
imp 19408 19413
= 5318 623
imp 19415 89
all 19416
imp 19417 89
+ 2706 1
= 19419 2449
imp 19420 89
all 19421
imp 19422 89
imp 123 19423
imp 19418 19424
all 19425
= 5350 127
imp 19427 89
all 19428
imp 19429 89
+ 4650 1
= 19431 163
imp 19432 89
all 19433
imp 19434 89
imp 123 19435
imp 19430 19436
all 19437
all 19438
spec 172 142 3169
spec 19439 142 19440
spec 19426 1 19441
spec 19414 5 19442
spec 107 142 3169
mp 18585 19443 19444
imp 394 386
spec 221 5 3169
spec 19446 1 19447
mp 215 19448 3169
mp 219 19445 19449
mp 19378 19404 19450
= 1714 127
= 1202 1
imp 19453 19387
spec 125 1714 3169
spec 19454 127 19455
mp 19452 19456 3169
mp 19374 19451 19457
mp 19342 19370 19458
mp 19223 19338 19459
mp 15295 3169 19460
intro 19461
= 1811 142
imp 19463 89
all 19464
imp 19465 89
spec 19464 1 3169
= 15658 18739
+ 1 1808
= 19469 5779
= 1808 142
imp 19470 19471
+ 1 2706
= 19473 13
= 2706 5
imp 19474 19475
all 19476
spec 46 1691 3169
spec 19477 127 19478
spec 19472 142 19479
= 16740 1
+ 1202 1691
+ 5674 1808
= 19483 1
* 274 25
* 616 150
= 19486 1
= 19486 1811
refl 19485
law 19489
subst 19488 25 5 3169 19490
subst 19487 1688 18739 3169 19491
= 1 19486
* 616 128
+ 5674 1811
= 19494 19495
* 623 8
+ 2449 2451
= 19497 19498
all 19499
spec 74 274 3169
spec 19500 17 19501
spec 19496 1 19502
subst 19493 19485 19482 19503 19490
subst 19484 19485 18739 19492 19504
= 16740 19469
= 1 5674
refl 1202
law 19508
subst 19507 1202 142 3169 19509
refl 15658
law 19511
subst 19506 142 1202 19510 19512
subst 19481 19482 18739 19505 19513
mp 19468 19480 19514
mp 15292 19467 19515
intro 19516
mp 19466 3169 19517
intro 19518
gen 19519
mp 122 3169 19520
intro 19521
dne 19522
mp 15295 3169 19523
intro 19524
mp 215 19462 19525
intro 19526
dne 19527
mp 15295 3169 19528
intro 19529
gen 19530
mp 19218 3169 19531
intro 19532
dne 19533
mp 15291 3169 19534
intro 19535
gen 19536
mp 363 3169 19537
intro 19538
dne 19539
intro 19540
intro 19541
gen 19542
gen 19543
gen 19544
mp 1669 19215 19545
intro 19546
spec 229 1 3169
spec 228 0 19548
mp 1654 19549 3169
mp 112 19550 16524
intro 19551
gen 19552
mp 1656 19547 19553
intro 19554
= 15762 17
imp 19556 89
all 19557
imp 19558 89
= 128 163
imp 19560 89
all 19561
imp 19562 89
= 143 161
imp 19564 89
all 19565
imp 19566 89
= 162 5
imp 19568 89
all 19569
imp 19570 89
imp 19571 739
imp 19567 19572
imp 123 17872
imp 19255 19574
all 19575
spec 140 17 3169
spec 19576 70 19577
spec 19573 5 19578
= 143 1714
imp 19580 89
all 19581
imp 19582 89
imp 351 19583
spec 381 17 3169
spec 19584 1 19585
mp 351 19586 16529
mp 19563 19579 19587
imp 18835 19571
spec 125 70 3169
spec 19589 5 19590
mp 1644 19591 3169
mp 19559 19588 19592
intro 19593
= 163 360
subst 19595 1 0 3169 14764
subst 18835 15801 0 15817 19596
subst 2028 70 0 19597 18848
mp 1885 3169 19598
intro 19599
mp 207 19594 19600
mp 132 3169 19601
intro 19602
gen 19603
mp 1646 3169 19604
intro 19605
dne 19606
intro 19607
intro 19608
gen 19609
gen 19610
mp 1651 19555 19611
intro 19612
imp 1234 3458
all 19614
imp 19615 89
imp 3022 19616
imp 19617 89
imp 19618 89
imp 262 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
+ 2706 1541
= 19628 1544
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 4649 19636
imp 19637 89
imp 19638 89
imp 2670 19639
imp 19640 89
imp 19641 89
imp 2645 19642
imp 19643 89
imp 19644 89
imp 2635 19645
imp 19646 89
imp 19647 89
imp 2623 19648
imp 19649 89
imp 2698 1580
imp 19651 89
imp 19652 89
imp 19650 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 1103
imp 19658 89
imp 19660 288
imp 19661 89
imp 19659 19662
imp 19663 89
= 127 59
imp 19665 89
imp 19664 19666
imp 19667 89
imp 19668 89
imp 19627 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
= 666 3122
imp 19678 89
all 19679
imp 19680 89
+ 3127 142
= 17 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19681 19687
imp 19688 89
imp 1198 2935
all 19690
imp 19691 89
imp 19689 19692
imp 19693 89
imp 19694 89
imp 262 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 2655 1235
imp 19704 89
imp 19705 89
imp 12342 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 285
imp 19711 89
imp 19713 288
imp 19714 89
imp 19712 19715
imp 19716 89
= 142 59
imp 19718 89
imp 19717 19719
imp 19720 89
imp 19721 89
imp 19703 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
* 900 127
s 19731
= 184 19732
imp 19733 89
all 19734
imp 19735 89
* 1 19732
+ 19737 17
= 142 19738
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
imp 19736 19743
imp 19744 89
s 900
* 19746 127
s 19747
= 294 19748
imp 19749 89
all 19750
imp 19751 89
* 1 19748
+ 19753 69
= 142 19754
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 19752 19759
imp 19760 89
imp 19761 89
imp 19717 19762
imp 19763 89
imp 19764 89
imp 19745 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
= 666 665
imp 19773 89
all 19774
imp 19775 89
spec 1383 127 3169
spec 107 267 3169
mp 19776 19777 19778
imp 1331 3706
all 19780
imp 19781 89
imp 3281 19782
imp 19783 89
imp 19784 89
imp 262 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 6466 89
imp 6429 19794
imp 19795 89
+ 6439 1160
= 19797 1164
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 1334 19805
imp 19806 89
imp 19807 89
imp 19796 19808
imp 19809 89
imp 19810 89
imp 1320 19811
imp 19812 89
imp 19813 89
imp 1310 19814
imp 19815 89
imp 19816 89
imp 1294 19817
imp 19818 89
imp 11691 1199
imp 19820 89
imp 19821 89
imp 19819 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 980
imp 19827 89
imp 19829 288
imp 19830 89
imp 19828 19831
imp 19832 89
imp 19833 6482
imp 19834 89
imp 19835 89
imp 19793 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 1486 3977
all 19845
imp 19846 89
imp 6538 19847
imp 19848 89
imp 19849 89
imp 262 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 6591 89
imp 6556 19859
imp 19860 89
+ 6564 1295
= 19862 1299
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
imp 6438 19870
imp 19871 89
imp 19872 89
imp 19861 19873
imp 19874 89
imp 19875 89
imp 6425 19876
imp 19877 89
imp 19878 89
imp 6415 19879
imp 19880 89
imp 19881 89
imp 6403 19882
imp 19883 89
imp 11786 1332
imp 19885 89
imp 19886 89
imp 19884 19887
imp 19888 89
imp 19889 89
all 19890
imp 19891 89
imp 19892 930
imp 19892 89
imp 19894 288
imp 19895 89
imp 19893 19896
imp 19897 89
imp 19898 7144
imp 19899 89
imp 19900 89
imp 19858 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 3307 19782
imp 19910 89
imp 19911 89
imp 262 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
= 274 70
imp 19921 89
imp 19833 19922
imp 19923 89
imp 19924 89
imp 19920 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
spec 19907 5 3169
spec 19928 1 3169
= 274 255
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 253 19937
imp 19938 89
= 274 3059
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 3058 19944
imp 19945 89
= 794 276
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 273 19951
imp 19952 89
= 794 303
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 301 19958
imp 19959 89
imp 19960 89
imp 3447 19961
imp 19962 89
imp 19963 89
imp 19953 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 1234 19972
all 19973
imp 19974 89
imp 19946 19975
imp 19976 89
imp 19977 89
imp 19939 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
spec 19701 127 3169
* 51 127
s 19985
= 247 19986
imp 19987 89
all 19988
imp 19989 89
* 1 19986
+ 19991 51
= 142 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 19990 19997
imp 19998 89
* 267 616
s 20000
= 184 20001
imp 20002 89
all 20003
imp 20004 89
* 1 20001
+ 20006 17
= 623 20007
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
imp 20005 20012
imp 20013 89
* 295 616
s 20015
= 294 20016
imp 20017 89
all 20018
imp 20019 89
* 1 20016
+ 20021 69
= 623 20022
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 20020 20027
imp 20028 89
imp 20029 89
imp 1501 20030
imp 20031 89
imp 20032 89
imp 20014 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 1067 20041
all 20042
imp 20043 89
imp 19745 20044
imp 20045 89
imp 20046 89
imp 19999 20047
imp 20048 89
spec 19981 17 3169
mp 19999 3169 3169
mp 19745 3169 3169
= 7 2650
imp 20053 89
all 20054
imp 20055 89
* 267 623
s 20057
= 184 20058
imp 20059 89
all 20060
imp 20061 89
* 1 20058
+ 20063 17
= 794 20064
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 20062 20069
imp 20070 89
* 295 623
s 20072
= 294 20073
imp 20074 89
all 20075
imp 20076 89
* 1 20073
+ 20078 69
= 794 20079
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
imp 20077 20084
imp 20085 89
imp 20086 89
imp 3447 20087
imp 20088 89
imp 20089 89
imp 20071 20090
imp 20091 89
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 2753 20098
spec 20099 1 3169
imp 5358 201
imp 13600 20101
spec 13332 616 13333
spec 20102 900 20103
mp 1067 20104 3169
mp 5347 20105 12448
mp 20056 20100 20106
intro 20107
gen 20108
mp 20043 20052 20109
intro 20110
mp 20046 20051 20111
intro 20112
mp 20049 20050 20113
intro 20114
mp 19983 19984 20115
intro 20116
mp 19703 3169 20117
mp 19717 3169 3169
= 1572 19748
imp 20120 89
all 20121
imp 20122 89
+ 19753 274
= 142 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
* 5937 142
s 20132
= 2663 20133
imp 20134 89
all 20135
imp 20136 89
* 1 20133
+ 20138 616
= 274 20139
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
imp 20137 20144
imp 20145 89
= 7 20133
imp 20147 89
all 20148
imp 20149 89
+ 20138 5
= 274 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20150 20156
imp 20157 89
imp 20158 16308
imp 20146 20159
* 6493 274
s 20161
= 184 20162
imp 20163 89
all 20164
imp 20165 89
* 1 20162
+ 20167 17
= 616 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 20166 20173
imp 20174 89
= 7 20162
imp 20176 89
all 20177
imp 20178 89
+ 20167 5
= 616 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20179 20185
imp 20186 89
imp 20187 119
imp 20175 20188
all 20189
= 7 20001
imp 20191 89
all 20192
imp 20193 89
+ 20006 5
= 623 20195
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20194 20200
imp 20201 89
imp 20202 119
imp 20014 20203
all 20204
all 20205
= 794 721
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 720 20211
imp 20212 89
imp 20213 119
imp 19953 20214
all 20215
all 20216
all 20217
spec 734 127 3169
spec 20218 17 20219
spec 20206 667 20220
spec 20190 142 20221
spec 20160 59 20222
mp 20131 20223 3169
mp 19761 20224 3169
mp 19718 20119 20225
intro 20226
mp 19721 20118 20227
intro 20228
mp 19724 19932 20229
intro 20230
mp 19930 19931 20231
intro 20232
intro 20233
mp 19761 3169 3169
intro 20235
intro 20236
mp 19763 3169 20237
intro 20238
dne 20239
mp 19761 20234 20240
intro 20241
intro 20119
intro 20243
mp 19763 3169 20244
intro 20245
dne 20246
mp 19717 20242 20247
intro 20248
mp 19764 3169 3169
intro 20250
intro 20251
mp 19766 3169 20252
intro 20253
dne 20254
mp 19764 20249 20255
intro 20256
intro 20052
intro 20258
mp 19766 3169 20259
intro 20260
dne 20261
mp 19745 20257 20262
intro 20263
mp 19767 20264 3169
mp 19909 3169 20265
intro 20266
gen 20267
mp 19769 3169 20268
intro 20269
dne 20270
mp 19844 3169 20271
intro 20272
gen 20273
mp 19772 19779 20274
intro 20275
dne 20276
intro 20277
mp 1384 3169 3169
intro 20279
intro 20280
mp 1386 3169 20281
intro 20282
dne 20283
mp 1384 20278 20284
intro 20285
mp 1030 3169 3169
intro 20287
intro 20288
mp 1386 3169 20289
intro 20290
dne 20291
mp 1030 20286 20292
intro 20293
mp 1387 3169 3169
intro 20295
intro 20296
mp 1389 3169 20297
intro 20298
dne 20299
mp 1387 20294 20300
intro 20301
mp 262 3169 3169
intro 20303
intro 20304
mp 1389 3169 20305
intro 20306
dne 20307
mp 262 20302 20308
intro 20309
mp 1390 20310 3169
mp 19730 3169 20311
intro 20312
gen 20313
mp 1392 3169 20314
intro 20315
dne 20316
mp 19677 3169 20317
intro 20318
gen 20319
mp 1395 3169 20320
intro 20321
dne 20322
intro 20323
gen 20324
gen 20325
gen 20326
gen 20327
gen 20328
mp 1643 19613 20329
intro 20330
s 6302
= 666 20332
imp 20333 89
all 20334
imp 20335 89
* 1 20332
+ 20337 142
= 127 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20336 20343
imp 20344 89
= 7 20332
imp 20346 89
all 20347
imp 20348 89
+ 20337 5
= 127 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20349 20355
imp 20356 89
imp 20357 16064
imp 20345 20358
= 184 19986
imp 20360 89
all 20361
imp 20362 89
+ 19991 17
= 142 20364
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 20363 20369
imp 20370 89
= 7 19986
imp 20372 89
all 20373
imp 20374 89
+ 19991 5
= 142 20376
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20375 20381
imp 20382 89
imp 20383 119
imp 20371 20384
all 20385
= 616 276
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 273 20391
imp 20392 89
= 616 721
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
imp 720 20398
imp 20399 89
imp 20400 119
imp 20393 20401
all 20402
all 20403
all 20404
spec 734 5 3169
spec 20405 1 20406
spec 732 0 20407
spec 20386 17 20408
spec 20359 51 20409
mp 978 20410 3169
mp 262 20411 3169
intro 20412
mp 1262 3169 3169
intro 20414
intro 20415
mp 1264 3169 20416
intro 20417
dne 20418
mp 1262 20413 20419
intro 20420
mp 978 3169 3169
intro 20422
intro 20423
mp 1264 3169 20424
intro 20425
dne 20426
mp 978 20421 20427
intro 20428
mp 1265 3169 3169
intro 20430
intro 20431
mp 1267 3169 20432
intro 20433
dne 20434
mp 1265 20429 20435
intro 20436
mp 1267 3169 20305
intro 20438
dne 20439
mp 262 20437 20440
intro 20441
mp 1268 20442 3169
mp 2766 3169 20443
intro 20444
gen 20445
mp 1270 3169 20446
intro 20447
dne 20448
mp 2775 3169 20449
intro 20450
gen 20451
mp 1273 3169 20452
intro 20453
dne 20454
intro 20455
gen 20456
gen 20457
gen 20458
gen 20459
mp 1279 20331 20460
intro 20461
imp 16316 1131
imp 16316 89
imp 20464 288
imp 20465 89
imp 20463 20466
imp 20467 89
imp 1048 20468
all 20469
imp 1139 20470
all 20471
= 184 0
imp 20473 89
all 20474
imp 20475 89
imp 20476 2235
imp 20476 89
imp 20478 288
imp 20479 89
imp 20477 20480
imp 20481 89
imp 1011 20482
all 20483
ind 1139
= 2 17
imp 20486 89
all 20487
imp 20488 89
= 769 0
imp 20490 89
all 20491
imp 20492 89
imp 112 13307
imp 20493 20494
spec 13320 0 13321
spec 20495 5 20496
mp 20476 20497 3169
spec 112 5 3169
mp 20489 20498 20499
mp 18455 18456 20500
intro 20501
mp 20476 20502 3169
intro 20503
dne 20504
intro 20505
mp 20477 3169 20506
imp 266 947
all 20508
imp 20509 89
imp 978 20510
imp 20511 89
imp 20512 89
imp 262 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 288
spec 1013 5 3169
spec 20522 1 20523
mp 1011 20524 3169
intro 20525
mp 20479 20507 20526
intro 20527
intro 20528
gen 20529
mp 20484 20485 20530
= 769 886
imp 20532 89
all 20533
imp 20534 89
+ 891 127
= 17 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 20535 20541
imp 20542 89
imp 20543 907
imp 20544 89
imp 20545 89
imp 262 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 2771 285
imp 2774 288
imp 20556 89
imp 20555 20557
imp 20558 89
imp 20559 1111
imp 20560 89
imp 20561 89
imp 3054 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20554 20570
imp 1034 1087
all 20572
imp 20573 89
imp 1030 20574
imp 20575 89
imp 20576 89
imp 262 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 1067 3085
all 20586
imp 20587 89
imp 1063 20588
imp 20589 89
imp 20590 89
imp 262 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
= 127 616
imp 20600 980
imp 20600 89
imp 20602 288
imp 20603 89
imp 20601 20604
imp 20605 89
imp 20606 1111
imp 20607 89
imp 20608 89
imp 20599 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20585 20617
all 20618
spec 1125 17 3169
spec 20619 5 20620
spec 20571 1 20621
mp 1048 20622 3169
imp 16328 13408
imp 16328 89
imp 20625 2775
imp 20626 89
imp 20624 20627
imp 20628 89
imp 16342 2763
imp 16342 89
imp 20631 2766
imp 20632 89
imp 20630 20633
imp 20634 89
= 1572 142
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
= 142 127
imp 20641 89
imp 18131 89
all 20643
imp 20644 89
imp 16308 89
imp 20646 5326
imp 16303 20647
spec 225 142 3169
spec 20648 127 20649
= 2663 6
imp 20651 89
all 20652
imp 20653 89
imp 20654 16303
spec 374 142 3169
spec 20655 127 20656
mp 16342 20657 3169
mp 20645 20650 20658
subst 285 142 127 3169 10815
mp 1102 3169 20660
intro 20661
mp 20642 20659 20662
mp 20639 3169 20663
intro 20664
mp 16342 20665 3169
intro 20666
dne 20667
intro 20668
mp 20630 3169 20669
= 69 1
= 64 6331
imp 20639 5269
imp 20640 2775
imp 20674 89
imp 20673 20675
imp 3066 3043
imp 20677 89
imp 20678 89
imp 262 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
= 2663 274
imp 20688 89
all 20689
imp 20690 89
imp 20691 285
imp 20691 89
imp 20693 288
imp 20694 89
imp 20692 20695
imp 20696 89
imp 20687 20697
spec 20698 5 3169
mp 1101 20699 3169
mp 20674 3169 3169
intro 20701
intro 20702
mp 20676 20700 20703
intro 20704
dne 20705
mp 20640 20706 3169
subst 1131 5 51 20707 5371
= 55 6331
mp 1106 3169 3169
intro 20710
intro 20711
mp 1108 3169 20712
intro 20713
dne 20714
mp 1105 20715 3169
subst 2235 1 51 20716 5424
refl 6331
law 20718
subst 20709 51 1 20717 20719
subst 20672 51 5 20708 20720
subst 20671 6331 51 6356 20721
subst 16064 59 51 20722 3169
intro 20723
mp 20632 20670 20724
intro 20725
mp 20635 3169 20726
intro 20727
* 51 142
spec 56 142 3169
= 64 12475
= 55 12475
mp 1104 3169 3169
intro 20733
intro 20734
mp 1108 3169 20735
intro 20736
dne 20737
mp 1102 20738 3169
subst 2235 1 142 20739 5424
refl 20729
law 20741
subst 20732 142 1 20740 20742
subst 20731 51 5 20708 20743
subst 20671 20729 142 20730 20744
subst 16064 59 142 20745 3169
intro 20746
mp 20630 3169 20747
subst 1034 127 142 3169 19778
mp 16342 3169 20749
intro 20750
dne 20751
intro 20752
mp 20632 20748 20753
intro 20754
mp 20635 3169 20755
intro 20756
mp 1105 20728 20757
intro 20758
dne 20759
mp 20635 3169 20760
intro 20761
spec 53 142 3169
= 64 12478
mp 20673 3169 3169
intro 20765
intro 20766
mp 20676 20700 20767
intro 20768
dne 20769
mp 20639 20770 3169
subst 1131 5 142 20771 5371
= 1691 12478
imp 5326 20646
spec 204 142 3169
spec 20774 127 20775
mp 20639 20776 3169
subst 1103 127 142 3169 6300
mp 20641 20777 20778
intro 20779
mp 1105 20715 20780
subst 2235 1 51 20781 5424
refl 12167
law 20783
subst 20773 51 1 20782 20784
subst 20764 142 5 20772 20785
subst 20671 12167 142 20763 20786
subst 16064 59 142 20787 3169
intro 20788
mp 20630 3169 20789
= 143 665
imp 20791 89
all 20792
imp 20793 89
imp 17872 5326
imp 20691 20795
spec 5335 127 5336
spec 20796 267 20797
mp 20639 20798 3169
spec 117 127 3169
mp 20794 20799 20800
mp 16342 3169 20801
intro 20802
dne 20803
intro 20804
mp 20632 20790 20805
intro 20806
mp 20635 3169 20807
intro 20808
mp 20640 20762 20809
intro 20810
dne 20811
intro 20812
mp 1110 3169 3169
intro 20814
intro 20815
mp 1112 3169 20816
intro 20817
dne 20818
mp 1110 20813 20819
intro 20820
mp 1109 3169 3169
intro 20822
intro 20823
mp 1112 3169 20824
intro 20825
dne 20826
mp 1109 20821 20827
intro 20828
mp 1113 3169 3169
intro 20830
intro 20831
mp 1115 3169 20832
intro 20833
dne 20834
mp 1113 20829 20835
intro 20836
mp 1101 3169 3169
intro 20838
intro 20839
mp 1115 3169 20840
intro 20841
dne 20842
mp 1101 20837 20843
intro 20844
mp 1116 20845 3169
mp 20635 3169 20846
intro 20847
gen 20848
mp 1118 3169 20849
intro 20850
dne 20851
mp 20629 3169 20852
intro 20853
gen 20854
mp 1121 20623 20855
intro 20856
dne 20857
intro 20858
gen 20859
intro 20860
gen 20861
mp 20472 20531 20862
gen 20863
mp 1141 20462 20864
intro 20865
imp 20559 19666
imp 20867 89
imp 20868 89
imp 3054 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 1198 3085
all 20878
imp 20879 89
imp 19689 20880
imp 20881 89
imp 20882 89
imp 262 20883
imp 20884 89
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 12640 980
imp 12640 89
imp 20893 288
imp 20894 89
imp 20892 20895
imp 20896 89
imp 20897 19719
imp 20898 89
imp 20899 89
imp 20891 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20897 19762
imp 20909 89
imp 20910 89
imp 19745 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
spec 1035 127 3169
mp 19776 20919 19778
imp 1331 3837
all 20921
imp 20922 89
imp 3281 20923
imp 20924 89
imp 20925 89
imp 262 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
= 616 623
imp 20935 930
imp 20935 89
imp 20937 288
imp 20938 89
imp 20936 20939
imp 20940 89
imp 20941 6482
imp 20942 89
imp 20943 89
imp 20934 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 1486 4108
all 20953
imp 20954 89
imp 6538 20955
imp 20956 89
imp 20957 89
imp 262 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
= 623 794
imp 20967 841
imp 20967 89
imp 20969 288
imp 20970 89
imp 20968 20971
imp 20972 89
imp 20973 7144
imp 20974 89
imp 20975 89
imp 20966 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 3307 20923
imp 20985 89
imp 20986 89
imp 262 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20941 19922
imp 20996 89
imp 20997 89
imp 20995 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
spec 20982 5 3169
spec 21001 1 3169
imp 3029 19961
imp 21006 89
imp 21007 89
imp 19953 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 1234 21016
all 21017
imp 21018 89
imp 19946 21019
imp 21020 89
imp 21021 89
imp 19939 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
spec 20889 127 3169
imp 1076 20030
imp 21029 89
imp 21030 89
imp 20014 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 1067 21039
all 21040
imp 21041 89
imp 19745 21042
imp 21043 89
imp 21044 89
imp 19999 21045
imp 21046 89
spec 21025 17 3169
imp 3029 20087
imp 21049 89
imp 21050 89
imp 20071 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 2753 21059
spec 21060 1 3169
mp 20056 21061 20106
intro 21062
gen 21063
mp 21041 20052 21064
intro 21065
mp 21044 20051 21066
intro 21067
mp 21047 21048 21068
intro 21069
mp 21027 21028 21070
intro 21071
mp 20891 3169 21072
mp 20897 3169 3169
mp 19718 21074 20225
intro 21075
mp 20899 21073 21076
intro 21077
mp 20902 21005 21078
intro 21079
mp 21003 21004 21080
intro 21081
intro 21082
mp 20909 3169 20237
intro 21084
dne 21085
mp 19761 21083 21086
intro 21087
intro 21074
intro 21089
mp 20909 3169 21090
intro 21091
dne 21092
mp 20897 21088 21093
intro 21094
mp 20910 3169 3169
intro 21096
intro 21097
mp 20912 3169 21098
intro 21099
dne 21100
mp 20910 21095 21101
intro 21102
mp 20912 3169 20259
intro 21104
dne 21105
mp 19745 21103 21106
intro 21107
mp 20913 21108 3169
mp 20984 3169 21109
intro 21110
gen 21111
mp 20915 3169 21112
intro 21113
dne 21114
mp 20952 3169 21115
intro 21116
gen 21117
mp 20918 20920 21118
intro 21119
dne 21120
intro 21121
mp 1036 3169 3169
intro 21123
intro 21124
mp 1038 3169 21125
intro 21126
dne 21127
mp 1036 21122 21128
intro 21129
mp 1038 3169 20289
intro 21131
dne 21132
mp 1030 21130 21133
intro 21134
mp 1039 3169 3169
intro 21136
intro 21137
mp 1041 3169 21138
intro 21139
dne 21140
mp 1039 21135 21141
intro 21142
mp 1041 3169 20305
intro 21144
dne 21145
mp 262 21143 21146
intro 21147
mp 1042 21148 3169
mp 20908 3169 21149
intro 21150
gen 21151
mp 1044 3169 21152
intro 21153
dne 21154
mp 20877 3169 21155
intro 21156
gen 21157
mp 1047 3169 21158
intro 21159
dne 21160
intro 21161
gen 21162
gen 21163
gen 21164
mp 1126 20866 21165
intro 21166
mp 999 3169 3169
intro 21168
intro 21169
mp 1001 3169 21170
intro 21171
dne 21172
mp 999 20413 21173
intro 21174
mp 1001 3169 20424
intro 21176
dne 21177
mp 978 21175 21178
intro 21179
mp 1002 3169 3169
intro 21181
intro 21182
mp 1004 3169 21183
intro 21184
dne 21185
mp 1002 21180 21186
intro 21187
mp 1004 3169 20305
intro 21189
dne 21190
mp 262 21188 21191
intro 21192
mp 1005 21193 3169
mp 2766 3169 21194
intro 21195
gen 21196
mp 1007 3169 21197
intro 21198
dne 21199
mp 2775 3169 21200
intro 21201
gen 21202
mp 1010 3169 21203
intro 21204
dne 21205
intro 21206
gen 21207
gen 21208
mp 1014 21167 21209
intro 21210
imp 1048 89
all 21212
imp 21213 89
imp 964 21214
all 21215
imp 1011 89
all 21217
imp 21218 89
ind 964
spec 21217 51 3169
spec 336 1 3169
mp 336 21221 21222
intro 21223
mp 21219 21220 21224
imp 20554 89
all 21226
imp 21227 89
imp 880 89
all 21229
imp 21230 89
= 51 17
imp 2066 21232
= 51 51
imp 16065 21234
imp 21235 89
imp 21233 21236
imp 21237 89
spec 21229 51 3169
dne 16167
intro 21240
mp 21233 3169 21241
refl 51
law 21243
intro 21244
mp 21235 21242 21245
intro 21246
mp 21238 21239 21247
intro 21248
mp 21231 3169 21249
intro 21250
= 17 17
imp 2066 21252
imp 16065 2766
imp 21254 89
imp 21253 21255
imp 21256 89
spec 21229 17 3169
intro 5265
mp 21253 3169 21259
mp 21254 21260 21241
intro 21261
mp 21257 21258 21262
intro 21263
mp 21231 3169 21264
intro 21265
mp 16065 21251 21266
intro 21267
dne 21268
* 19746 5
s 21270
= 769 21271
imp 21272 89
all 21273
imp 21274 89
* 1 21271
+ 21276 127
= 17 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21275 21282
imp 21283 89
imp 20056 1087
all 21285
imp 21286 89
imp 21284 21287
imp 21288 89
imp 21289 89
imp 262 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
spec 21299 59 3169
= 1572 1050
imp 21303 89
all 21304
imp 21305 89
+ 1055 274
= 17 21307
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 21306 21312
imp 21313 89
imp 21314 1090
imp 21315 89
imp 21316 89
imp 262 21317
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
s 7072
+ 21326 1
= 21327 21271
imp 21328 89
all 21329
imp 21330 89
+ 21276 7072
= 17 21332
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
imp 21331 21337
imp 21338 89
imp 21339 21287
imp 21340 89
imp 21341 89
imp 262 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 1109 21350
imp 21325 21351
= 883 5939
imp 21353 89
all 21354
imp 21355 89
+ 5944 881
= 17 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21356 21362
imp 21363 89
imp 21364 6007
imp 21365 89
imp 21366 89
imp 262 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 20559 21375
imp 3054 21376
all 21377
imp 839 3085
all 21379
imp 21380 89
imp 835 21381
imp 21382 89
imp 21383 89
imp 262 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
imp 904 3085
all 21393
imp 21394 89
imp 899 21395
imp 21396 89
imp 21397 89
imp 262 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 986 21406
imp 21392 21407
all 21408
all 21409
spec 923 127 3169
spec 21410 17 21411
spec 21378 5 21412
spec 21352 1 21413
mp 872 21414 3169
mp 880 21415 3169
mp 918 21302 21416
intro 21417
mp 21301 3169 21418
intro 21419
gen 21420
mp 21230 21269 21421
intro 21422
dne 21423
mp 21228 3169 21424
intro 21425
gen 21426
mp 963 3169 21427
intro 21428
dne 21429
intro 21430
gen 21431
mp 21216 21225 21432
gen 21433
mp 966 21211 21434
intro 21435
s 3265
+ 21437 1
= 21438 21271
imp 21439 89
all 21440
imp 21441 89
+ 21276 3265
= 17 21443
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
imp 21442 21448
imp 21449 89
imp 21450 21287
imp 21451 89
imp 21452 89
imp 262 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
s 3267
+ 21462 1
= 21463 5939
imp 21464 89
all 21465
imp 21466 89
+ 5944 3267
= 17 21468
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
imp 21467 21473
imp 21474 89
imp 21475 6007
imp 21476 89
imp 21477 89
imp 262 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
= 7 501
imp 21487 89
all 21488
imp 21489 89
* 1 501
+ 21491 5
= 616 21492
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
imp 21490 21497
imp 21498 89
imp 21499 446
imp 11759 21500
all 21501
all 21502
imp 21503 89
imp 21475 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
all 21510
imp 632 446
imp 11848 21512
all 21513
all 21514
imp 21515 89
imp 6508 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
= 1068 796
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 793 21529
imp 21530 89
imp 21531 446
imp 787 21532
all 21533
all 21534
imp 21535 89
imp 783 21536
imp 21537 89
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
all 21544
all 21545
spec 819 5 3169
spec 21546 1 21547
spec 817 665 21548
spec 21524 469 21549
s 4624
+ 21551 1
= 21552 6495
imp 21553 89
all 21554
imp 21555 89
+ 6500 4624
= 17 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
imp 6512 3085
all 21565
imp 21566 89
imp 21564 21567
imp 21568 89
imp 21569 89
imp 262 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
s 2671
+ 21579 1
= 21580 7157
imp 21581 89
all 21582
imp 21583 89
+ 7162 2671
= 17 21585
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 21584 21590
imp 21591 89
imp 7174 3837
all 21593
imp 21594 89
imp 21592 21595
imp 21596 89
imp 21597 89
imp 262 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
= 127 255
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 253 21611
imp 21612 89
= 127 21557
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 21556 21618
imp 21619 89
= 616 303
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
imp 301 21625
imp 21626 89
imp 21627 89
imp 3074 21628
imp 21629 89
imp 21630 89
imp 20393 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 6512 21639
all 21640
imp 21641 89
imp 21620 21642
imp 21643 89
imp 21644 89
imp 21613 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
spec 21604 5 3169
spec 21648 1 3169
= 338 2650
imp 21653 89
all 21654
imp 21655 89
= 338 2745
imp 21657 89
all 21658
imp 21659 89
s 20729
= 7 21661
imp 21662 89
all 21663
imp 21664 89
* 1 21661
+ 21666 5
= 274 21667
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 21665 21672
imp 21673 89
imp 21674 20357
imp 21660 21675
spec 21502 0 3169
spec 21676 51 21677
spec 342 616 3169
mp 21656 21678 21679
mp 19999 21680 3169
mp 262 3169 21681
mp 21475 3169 3169
imp 3029 20030
imp 21684 89
imp 21685 89
imp 20014 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
all 21692
imp 3074 20087
imp 21694 89
imp 21695 89
imp 20071 21696
imp 21697 89
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 1198 21704
spec 21705 1 3169
mp 1234 21706 3169
* 665 274
s 21708
= 184 21709
imp 21710 89
all 21711
imp 21712 89
* 1 21709
+ 21714 17
= 616 21715
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
imp 21713 21720
imp 21721 89
= 127 1159
imp 21723 3068
imp 21723 89
imp 21725 288
imp 21726 89
imp 21724 21727
imp 21728 89
* 1015 274
s 21730
= 294 21731
imp 21732 89
all 21733
imp 21734 89
* 1 21731
+ 21736 69
= 616 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21735 21742
imp 21743 89
imp 21744 89
imp 21729 21745
imp 21746 89
imp 21747 89
imp 21722 21748
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
* 667 616
s 21757
= 184 21758
imp 21759 89
all 21760
imp 21761 89
* 1 21758
+ 21763 17
= 623 21764
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
imp 21762 21769
imp 21770 89
imp 9730 1405
imp 9730 89
imp 21773 288
imp 21774 89
imp 21772 21775
imp 21776 89
* 884 616
s 21778
= 294 21779
imp 21780 89
all 21781
imp 21782 89
* 1 21779
+ 21784 69
= 623 21785
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 21783 21790
imp 21791 89
imp 21792 89
imp 21777 21793
imp 21794 89
imp 21795 89
imp 21771 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 21801 89
all 21802
imp 21803 89
= 769 21709
imp 21805 89
all 21806
imp 21807 89
+ 21714 127
= 616 21809
imp 21810 89
all 21811
imp 21812 89
imp 21813 89
imp 21808 21814
imp 21815 89
s 163
+ 21817 1
= 21818 21731
imp 21819 89
all 21820
imp 21821 89
+ 21736 163
= 616 21823
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
imp 21822 21828
imp 21829 89
imp 21830 89
imp 21729 21831
imp 21832 89
imp 21833 89
imp 21816 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
spec 21802 5 3169
spec 21837 1 3169
= 769 3473
imp 21842 89
all 21843
imp 21844 89
= 666 3588
imp 21846 89
all 21847
imp 21848 89
* 665 623
s 21850
= 7 21851
imp 21852 89
all 21853
imp 21854 89
* 1 21851
+ 21856 5
= 794 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21855 21862
imp 21863 89
= 7 21709
imp 21865 89
all 21866
imp 21867 89
+ 21714 5
= 616 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
imp 21864 21876
imp 21849 21877
= 184 3373
imp 21879 89
all 21880
imp 21881 89
* 183 794
s 21883
= 7 21884
imp 21885 89
all 21886
imp 21887 89
* 1 21884
+ 21889 5
= 1068 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 21888 21895
imp 21896 89
imp 21897 632
imp 21882 21898
all 21899
spec 21900 17 3169
spec 21878 5 21901
mp 21845 21902 3169
mp 20014 21903 3169
mp 283 3169 21904
mp 3029 3169 3169
+ 295 1
= 21907 3473
imp 21908 89
all 21909
imp 21910 89
+ 1015 1
= 21912 3588
imp 21913 89
all 21914
imp 21915 89
* 1015 623
s 21917
= 7 21918
imp 21919 89
all 21920
imp 21921 89
* 1 21918
+ 21923 5
= 794 21924
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 21922 21929
imp 21930 89
= 7 21731
imp 21932 89
all 21933
imp 21934 89
+ 21736 5
= 616 21936
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
imp 21935 21941
imp 21942 89
imp 21931 21943
imp 21916 21944
spec 21900 183 3169
spec 21945 59 21946
= 769 1146
imp 21948 89
all 21949
imp 21950 89
= 21912 6
imp 21952 89
all 21953
imp 21954 89
imp 13317 21955
spec 190 183 3169
spec 21956 1068 21957
mp 21951 21958 3169
mp 21911 21947 21959
mp 20029 21960 3169
mp 310 21906 21961
intro 21962
mp 3031 21905 21963
intro 21964
mp 3034 21841 21965
intro 21966
mp 21839 21840 21967
intro 21968
intro 21969
mp 20029 3169 3169
intro 21971
intro 21972
mp 21684 3169 21973
intro 21974
dne 21975
mp 20029 21970 21976
intro 21977
intro 21906
intro 21979
mp 21684 3169 21980
intro 21981
dne 21982
mp 3029 21978 21983
intro 21984
mp 21685 3169 3169
intro 21986
intro 21987
mp 21687 3169 21988
intro 21989
dne 21990
mp 21685 21985 21991
intro 21992
mp 20014 3169 3169
intro 21994
intro 21995
mp 21687 3169 21996
intro 21997
dne 21998
mp 20014 21993 21999
intro 22000
mp 21688 22001 3169
mp 21804 3169 22002
intro 22003
gen 22004
mp 21690 3169 22005
intro 22006
dne 22007
mp 21756 3169 22008
intro 22009
gen 22010
mp 21693 21707 22011
intro 22012
dne 22013
intro 22014
= 8 794
imp 22016 89
all 22017
imp 22018 89
spec 224 623 13429
spec 373 623 13431
mp 2753 22021 3169
mp 22019 22020 22022
mp 11724 22023 3169
mp 1234 22015 22024
mp 3040 3169 22025
intro 22026
= 184 504
imp 22028 89
all 22029
imp 22030 89
* 1 504
+ 22032 17
= 616 22033
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 22031 22038
imp 22039 89
* 295 274
s 22041
= 294 22042
imp 22043 89
all 22044
imp 22045 89
* 1 22042
+ 22047 69
= 616 22048
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 22046 22053
imp 22054 89
imp 22055 89
imp 3074 22056
imp 22057 89
imp 22058 89
imp 22040 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
subst 2235 1 623 3169 5424
* 3182 127
s 22069
= 3587 22070
imp 22071 89
all 22072
imp 22073 89
* 1 22070
+ 22075 794
= 142 22076
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
imp 22074 22081
imp 22082 89
= 794 1068
imp 22084 1070
imp 22084 89
imp 22086 288
imp 22087 89
imp 22085 22088
imp 22089 89
s 1556
+ 22091 1
* 7155 127
s 22093
= 22092 22094
imp 22095 89
all 22096
imp 22097 89
* 1 22094
+ 22099 1556
= 142 22100
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
imp 22098 22105
imp 22106 89
imp 22107 89
imp 22090 22108
imp 22109 89
imp 22110 89
imp 22083 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
* 3473 142
s 22117
= 184 22118
imp 22119 89
all 22120
imp 22121 89
* 1 22118
+ 22123 17
= 274 22124
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
imp 22122 22129
imp 22130 89
= 1068 1146
imp 22132 1288
imp 22132 89
imp 22134 288
imp 22135 89
imp 22133 22136
imp 22137 89
* 7189 142
s 22139
= 294 22140
imp 22141 89
all 22142
imp 22143 89
* 1 22140
+ 22145 69
= 274 22146
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 22144 22151
imp 22152 89
imp 22153 89
imp 22138 22154
imp 22155 89
imp 22156 89
imp 22131 22157
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
imp 22162 89
spec 22163 616 3169
* 2745 17
s 22165
= 2651 22166
imp 22167 89
all 22168
imp 22169 89
* 1 22166
+ 22171 623
= 127 22172
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22170 22177
imp 22178 89
= 274 794
imp 20967 22180
imp 20969 9906
imp 22182 89
imp 22181 22183
imp 22184 89
* 6493 17
s 22186
= 21552 22187
imp 22188 89
all 22189
imp 22190 89
* 1 22187
+ 22192 4624
= 127 22193
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
imp 22191 22198
imp 22199 89
imp 22200 89
imp 22185 22201
imp 22202 89
imp 22203 89
imp 22179 22204
imp 22205 89
spec 22114 274 3169
* 2745 142
s 22208
= 2651 22209
imp 22210 89
all 22211
imp 22212 89
* 1 22209
+ 22214 623
= 274 22215
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
imp 22213 22220
imp 22221 89
= 3859 3182
imp 22223 89
all 22224
imp 22225 89
* 3182 274
s 22227
= 7 22228
imp 22229 89
all 22230
imp 22231 89
* 1 22228
+ 22233 5
= 616 22234
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 22232 22239
imp 22240 89
= 7 22070
imp 22242 89
all 22243
imp 22244 89
+ 22075 5
= 142 22246
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
imp 22245 22251
imp 22252 89
imp 22241 22253
imp 22226 22254
= 274 747
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 745 22260
imp 22261 89
imp 632 22262
imp 11848 22263
all 22264
spec 22265 623 3169
spec 22255 616 22266
spec 107 2650 3169
mp 12620 22267 22268
mp 22222 22269 3169
mp 22179 3169 22270
mp 22185 3169 3169
mp 22200 22272 3169
intro 22273
mp 22203 22271 22274
intro 22275
mp 22206 22207 22276
intro 22277
mp 22116 22164 22278
intro 22279
subst 22067 623 1 22068 22280
mp 3040 3169 22281
intro 22282
mp 11724 22027 22283
intro 22284
dne 22285
intro 22286
gen 22287
mp 6006 21683 22288
intro 22289
mp 21477 21682 22290
intro 22291
mp 21480 21652 22292
intro 22293
mp 21650 21651 22294
intro 22295
intro 22296
mp 21503 3169 3169
intro 22298
intro 22299
mp 21505 3169 22300
intro 22301
dne 22302
mp 21503 22297 22303
intro 22304
intro 21683
intro 22306
mp 21505 3169 22307
intro 22308
dne 22309
mp 21475 22305 22310
intro 22311
mp 21506 22312 3169
mp 21606 3169 22313
intro 22314
gen 22315
mp 21508 3169 22316
intro 22317
dne 22318
mp 21578 3169 22319
intro 22320
gen 22321
mp 21511 21550 22322
intro 22323
dne 22324
intro 22325
mp 860 3169 3169
intro 22327
intro 22328
mp 862 3169 22329
intro 22330
dne 22331
mp 860 22326 22332
intro 22333
mp 835 3169 3169
intro 22335
intro 22336
mp 862 3169 22337
intro 22338
dne 22339
mp 835 22334 22340
intro 22341
mp 863 3169 3169
intro 22343
intro 22344
mp 865 3169 22345
intro 22346
dne 22347
mp 863 22342 22348
intro 22349
mp 865 3169 20305
intro 22351
dne 22352
mp 262 22350 22353
intro 22354
mp 866 22355 3169
mp 21486 3169 22356
intro 22357
gen 22358
mp 868 3169 22359
intro 22360
dne 22361
mp 21461 3169 22362
intro 22363
gen 22364
mp 871 3169 22365
intro 22366
dne 22367
intro 22368
intro 22369
gen 22370
gen 22371
gen 22372
gen 22373
mp 924 21436 22374
intro 22375
imp 484 390
imp 351 22377
all 22378
= 18586 5
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
imp 22379 22384
imp 22385 89
imp 22386 89
imp 351 22387
imp 22388 89
imp 22389 89
all 22390
+ 616 127
+ 22392 1
= 22393 5
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 393 22398
imp 22399 89
imp 22400 89
imp 351 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
spec 403 128 3169
spec 22406 5 22407
imp 21897 446
imp 12932 22409
all 22410
all 22411
imp 22412 89
imp 835 22413
imp 22414 89
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 803 754
imp 787 22422
all 22423
all 22424
imp 22425 89
all 22426
imp 17877 390
imp 351 22428
all 22429
imp 21897 754
imp 12932 22431
all 22432
all 22433
imp 22434 89
all 22435
imp 22436 89
imp 16303 22437
imp 22430 22438
imp 351 22439
* 183 1068
s 22441
= 7 22442
imp 22443 89
all 22444
imp 22445 89
* 1 22442
+ 22447 5
= 1146 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22446 22453
imp 22454 89
imp 22455 754
imp 615 22456
all 22457
all 22458
imp 22459 89
all 22460
imp 22461 89
imp 5322 22462
imp 393 22463
imp 351 22464
all 22465
= 1159 625
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 622 22471
imp 22472 89
imp 22473 754
imp 615 22474
all 22475
all 22476
imp 22477 89
all 22478
imp 22479 89
imp 5358 22480
imp 393 22481
imp 351 22482
all 22483
all 22484
spec 767 142 3169
spec 22485 127 22486
spec 22466 17 22487
spec 22440 1 22488
mp 351 22489 3169
mp 22379 22490 3169
= 5851 18291
imp 22492 89
all 22493
imp 22494 89
= 5313 22392
imp 22496 89
all 22497
imp 22498 89
imp 22397 16303
imp 22499 22500
= 5318 17
imp 22502 89
all 22503
imp 22504 89
imp 123 5322
imp 22505 22506
all 22507
spec 140 142 3169
spec 22508 18033 22509
spec 22501 1 22510
= 18033 18033
spec 22493 5 3169
refl 18033
law 22514
mp 22512 22513 22515
intro 22516
mp 22495 22511 22517
mp 22383 22518 3169
mp 17872 22491 22519
imp 22455 446
imp 13600 22521
all 22522
all 22523
imp 22524 89
imp 21314 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
* 667 127
s 22534
= 666 22535
imp 22536 89
all 22537
imp 22538 89
* 1 22535
+ 22540 142
= 5 22541
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
imp 22539 22546
imp 22547 89
= 142 21492
imp 22549 89
all 22550
imp 22551 89
imp 22552 89
imp 21490 22553
imp 22554 89
= 127 21492
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 21490 22560
imp 22561 89
imp 22555 22562
imp 12932 22563
all 22564
all 22565
imp 22566 89
imp 22548 22567
imp 22568 89
imp 22569 89
all 22570
imp 17877 535
imp 351 22572
all 22573
imp 16307 601
imp 351 22575
all 22576
* 900 142
s 22578
= 184 22579
imp 22580 89
all 22581
imp 22582 89
* 1 22579
+ 22584 17
= 5 22585
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
imp 22583 22590
imp 22591 89
= 274 625
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
imp 622 22597
imp 22598 89
imp 22599 639
imp 13600 22600
all 22601
all 22602
imp 22603 89
imp 22592 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 386 22609
imp 22577 22610
imp 597 22611
imp 386 488
imp 351 22613
all 22614
= 5 22033
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 22031 22620
imp 22621 89
= 616 796
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 793 22627
imp 22628 89
= 127 796
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
imp 793 22634
imp 22635 89
imp 22629 22636
imp 615 22637
all 22638
all 22639
imp 22640 89
imp 22622 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 484 22646
imp 22615 22647
imp 480 22648
all 22649
spec 655 1 3169
spec 654 5 22651
spec 22650 127 22652
spec 22612 17 22653
mp 347 22654 3169
mp 22574 22655 3169
= 22393 17
imp 22657 89
all 22658
imp 22659 89
= 128 22392
imp 22661 89
all 22662
imp 22663 89
+ 623 142
= 143 22665
imp 22666 89
all 22667
imp 22668 89
+ 22665 1
= 22670 5
imp 22671 89
all 22672
imp 22673 89
imp 22674 739
imp 22669 22675
spec 19576 18291 19577
spec 22676 5 22677
= 18478 18291
spec 22662 274 3169
spec 17286 274 17287
mp 22679 22680 22681
intro 22682
mp 22664 22678 22683
mp 22660 22684 3169
mp 132 22656 22685
* 183 1146
s 22687
= 7 22688
imp 22689 89
all 22690
imp 22691 89
* 1 22688
+ 22693 5
= 1159 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 22692 22699
imp 22700 89
imp 22701 446
imp 4887 22702
all 22703
all 22704
imp 22705 89
imp 2819 22706
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
all 22712
imp 22713 89
spec 22712 1 3169
imp 21897 22562
imp 12932 22716
all 22717
all 22718
imp 22719 89
imp 22548 22720
imp 22721 89
spec 22528 17 3169
mp 22548 3169 3169
= 274 20195
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 20194 22729
imp 22730 89
= 142 20195
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
imp 20194 22736
imp 22737 89
imp 22731 22738
imp 13593 22739
= 274 796
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
imp 793 22745
imp 22746 89
imp 22629 22747
imp 4887 22748
all 22749
spec 22750 5 3169
spec 22740 1 22751
mp 12932 22752 3169
* 267 1068
s 22754
= 7 22755
imp 22756 89
all 22757
imp 22758 89
* 1 22755
+ 22760 5
= 1146 22761
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
imp 22759 22766
imp 22767 89
imp 22768 22731
imp 13593 22769
imp 22701 22629
imp 4887 22771
all 22772
spec 22773 5 3169
spec 22770 1 22774
mp 12932 22775 3169
mp 21897 22776 3169
mp 22555 22753 22777
intro 22778
intro 22779
gen 22780
gen 22781
mp 22719 22724 22782
intro 22783
mp 22722 22723 22784
intro 22785
mp 22530 22715 22786
intro 22787
intro 22788
mp 22566 3169 3169
intro 22790
intro 22791
mp 22568 3169 22792
intro 22793
dne 22794
mp 22566 22789 22795
intro 22796
intro 22724
intro 22798
mp 22568 3169 22799
intro 22800
dne 22801
mp 22548 22797 22802
intro 22803
mp 22569 22804 3169
mp 22714 3169 22805
intro 22806
gen 22807
mp 22571 22686 22808
intro 22809
dne 22810
mp 22533 3169 22811
intro 22812
gen 22813
mp 22427 22520 22814
intro 22815
dne 22816
intro 22817
mp 22383 3169 3169
intro 22819
intro 22820
mp 22385 3169 22821
intro 22822
dne 22823
mp 22383 22818 22824
intro 22825
mp 22379 3169 3169
intro 22827
intro 22828
mp 22385 3169 22829
intro 22830
dne 22831
mp 22379 22826 22832
intro 22833
mp 22386 3169 3169
intro 22835
intro 22836
mp 22388 3169 22837
intro 22838
dne 22839
mp 22386 22834 22840
intro 22841
mp 351 3169 3169
intro 22843
intro 22844
mp 22388 3169 22845
intro 22846
dne 22847
mp 351 22842 22848
intro 22849
mp 22389 22850 3169
mp 22421 3169 22851
intro 22852
gen 22853
mp 22391 22408 22854
intro 22855
dne 22856
gen 22857
gen 22858
gen 22859
gen 22860
mp 820 22376 22861
intro 22862
imp 803 22562
imp 2071 22864
all 22865
all 22866
imp 22867 89
all 22868
imp 22869 89
imp 386 22870
all 22871
spec 22871 5 3169
mp 15338 22873 15360
intro 22874
imp 2506 22864
all 22876
all 22877
imp 22878 89
all 22879
imp 22880 89
imp 542 22881
imp 22871 22882
all 22883
imp 20476 755
all 22885
all 22886
imp 22887 89
all 22888
imp 22889 89
imp 20489 22890
ind 22871
= 0 439
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 428 22897
imp 22898 89
imp 21499 22899
imp 20476 22900
all 22901
all 22902
spec 22888 0 3169
dne 20502
intro 22905
intro 22906
gen 22907
gen 22908
mp 22903 22904 22909
intro 22910
intro 22911
mp 22891 22892 22912
mp 386 3169 3169
= 184 667
imp 22915 89
all 22916
imp 22917 89
imp 21897 639
imp 22918 22919
all 22920
all 22921
imp 22922 89
all 22923
imp 22924 89
imp 20202 89
all 22926
imp 803 89
all 22928
imp 22929 89
= 1068 439
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 428 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
all 22940
spec 456 274 3169
spec 22941 142 22942
spec 22930 5 22943
= 184 900
imp 22945 89
all 22946
imp 22947 89
imp 22455 22636
imp 22948 22949
all 22950
all 22951
imp 22952 89
all 22953
imp 22954 89
= 5 21715
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
imp 21713 22960
imp 22961 89
imp 22747 22636
imp 787 22963
all 22964
all 22965
imp 22966 89
imp 22962 22967
imp 22968 89
imp 22969 89
all 22970
imp 17877 2138
imp 351 22972
all 22973
= 5 21764
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 21762 22979
imp 22980 89
= 616 21890
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 21888 22986
imp 22987 89
= 127 21890
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
imp 21888 22993
imp 22994 89
imp 22988 22995
imp 12932 22996
all 22997
all 22998
imp 22999 89
imp 22981 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 17877 23005
imp 22974 23006
imp 1571 23007
imp 386 12832
imp 351 23009
all 23010
= 5 20064
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 20062 23016
imp 23017 89
= 623 22448
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
imp 22446 23023
imp 23024 89
= 127 22448
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 22446 23030
imp 23031 89
imp 23025 23032
imp 615 23033
all 23034
all 23035
imp 23036 89
imp 23018 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 16307 23042
imp 23011 23043
imp 2662 23044
all 23045
= 794 625
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 622 23051
imp 23052 89
imp 23053 639
imp 615 23054
all 23055
all 23056
imp 23057 89
imp 611 23058
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 386 23063
imp 604 23064
imp 597 23065
all 23066
all 23067
spec 655 5 3169
spec 23068 127 23069
spec 23046 17 23070
spec 23008 1 23071
mp 480 23072 3169
= 8 623
imp 23074 89
all 23075
imp 23076 89
imp 23077 2138
imp 351 23078
spec 23079 1 3169
mp 351 23080 3169
= 143 616
imp 23082 89
all 23083
imp 23084 89
imp 17872 123
imp 15440 23086
spec 140 1 3169
spec 139 127 23088
spec 23087 274 23089
mp 484 23090 3169
mp 23085 23091 3169
mp 16307 23081 23092
intro 23093
intro 23094
gen 23095
mp 491 23073 23096
= 5318 142
imp 23098 89
all 23099
imp 23100 89
= 25 794
imp 23102 89
all 23103
imp 23104 89
imp 5358 123
imp 23105 23106
spec 139 616 23088
spec 23107 127 23108
imp 21864 22019
= 8 1068
imp 23111 89
all 23112
imp 23113 89
imp 21897 23114
all 23115
= 1146 439
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
imp 428 23121
imp 23122 89
= 8 1146
imp 23124 89
all 23125
imp 23126 89
imp 23123 23127
all 23128
all 23129
spec 660 616 3169
spec 23130 274 23131
spec 23116 17 23132
spec 23110 1 23133
mp 20202 23134 3169
mp 23077 23109 23135
mp 23101 23136 3169
mp 484 23097 23137
= 184 2650
imp 23139 89
all 23140
imp 23141 89
imp 22701 22995
imp 23142 23143
all 23144
all 23145
imp 23146 89
all 23147
imp 23148 89
spec 23147 1 3169
imp 2772 89
* 267 794
s 23152
= 7 23153
imp 23154 89
all 23155
imp 23156 89
* 1 23153
+ 23158 5
= 616 23159
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
imp 23157 23164
imp 23165 89
= 142 23159
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
imp 23157 23171
imp 23172 89
imp 23166 23173
imp 12925 23174
= 274 22448
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 22446 23180
imp 23181 89
imp 23025 23182
imp 13600 23183
all 23184
spec 23185 5 3169
spec 23175 1 23186
mp 787 23187 3169
* 267 1146
s 23189
= 7 23190
imp 23191 89
all 23192
imp 23193 89
* 1 23190
+ 23195 5
= 1159 23196
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
imp 23194 23201
imp 23202 89
imp 23203 23166
imp 12925 23204
* 183 1159
s 23206
= 7 23207
imp 23208 89
all 23209
imp 23210 89
* 1 23207
+ 23212 5
= 1162 23213
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
imp 23211 23218
imp 23219 89
imp 23220 23025
imp 13600 23221
all 23222
spec 23223 5 3169
spec 23205 1 23224
mp 787 23225 3169
mp 22455 23226 3169
mp 22747 23188 23227
intro 23228
spec 13415 274 13416
spec 13422 274 13423
mp 22948 23231 3169
mp 15445 23230 23232
mp 23151 23233 3169
mp 787 23229 23234
mp 22636 3169 23235
intro 23236
* 6 794
s 23238
= 184 23239
imp 23240 89
all 23241
imp 23242 89
* 1 23239
+ 23244 17
= 142 23245
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
imp 23243 23250
imp 23251 89
subst 1131 5 274 3169 5371
* 900 1068
s 23254
= 7 23255
imp 23256 89
all 23257
imp 23258 89
* 1 23255
+ 23260 5
= 1146 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 23259 23266
imp 23267 89
* 2650 794
s 23269
= 7 23270
imp 23271 89
all 23272
imp 23273 89
* 1 23270
+ 23275 5
= 142 23276
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
imp 23274 23281
imp 23282 89
= 666 23255
imp 23284 89
all 23285
imp 23286 89
+ 23260 142
= 1146 23288
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
imp 23287 23293
imp 23294 89
* 2650 1146
s 23296
= 1572 23297
imp 23298 89
all 23299
imp 23300 89
* 1 23297
+ 23302 274
= 1159 23303
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
imp 23301 23308
imp 23309 89
= 7 23297
imp 23311 89
all 23312
imp 23313 89
+ 23302 5
= 1159 23315
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
imp 23314 23320
imp 23321 89
imp 23322 11681
imp 23310 23323
* 2745 1159
s 23325
= 184 23326
imp 23327 89
all 23328
imp 23329 89
* 1 23326
+ 23331 17
= 1162 23332
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
imp 23330 23337
imp 23338 89
= 7 23326
imp 23340 89
all 23341
imp 23342 89
+ 23331 5
= 1162 23344
imp 23345 89
all 23346
imp 23347 89
imp 23348 89
imp 23343 23349
imp 23350 89
imp 23351 119
imp 23339 23352
all 23353
* 267 1162
s 23355
= 184 23356
imp 23357 89
all 23358
imp 23359 89
* 1 23356
+ 23361 17
= 1297 23362
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
imp 23360 23367
imp 23368 89
= 7 23356
imp 23370 89
all 23371
imp 23372 89
+ 23361 5
= 1297 23374
imp 23375 89
all 23376
imp 23377 89
imp 23378 89
imp 23373 23379
imp 23380 89
imp 23381 119
imp 23369 23382
all 23383
all 23384
= 1412 276
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
imp 273 23390
imp 23391 89
= 1412 721
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 720 23397
imp 23398 89
imp 23399 119
imp 23392 23400
all 23401
all 23402
all 23403
spec 734 1068 3169
spec 23404 794 23405
spec 23385 274 23406
spec 23354 127 23407
spec 23324 1 23408
mp 23295 23409 3169
mp 23268 23410 3169
subst 23283 127 1 23411 3169
intro 23412
* 6 1146
s 23414
= 184 23415
imp 23416 89
all 23417
imp 23418 89
* 1 23415
+ 23420 17
= 1159 23421
imp 23422 89
all 23423
imp 23424 89
imp 23425 89
imp 23419 23426
imp 23427 89
subst 980 274 5 23253 9670
subst 23428 5 274 23429 3169
mp 23268 23413 23430
subst 23252 274 5 23253 23431
mp 22636 3169 23432
intro 23433
mp 23151 23237 23434
intro 23435
dne 23436
intro 23437
intro 23438
gen 23439
gen 23440
mp 22952 23150 23441
intro 23442
intro 23443
mp 22966 3169 3169
intro 23445
intro 23446
mp 22968 3169 23447
intro 23448
dne 23449
mp 22966 23444 23450
intro 23451
mp 22962 3169 3169
intro 23453
intro 23454
mp 22968 3169 23455
intro 23456
dne 23457
mp 22962 23452 23458
intro 23459
mp 22969 23460 3169
mp 23149 3169 23461
intro 23462
gen 23463
mp 22971 23138 23464
intro 23465
dne 23466
mp 22955 3169 23467
intro 23468
gen 23469
mp 22927 22944 23470
intro 23471
dne 23472
mp 22925 3169 23473
intro 23474
gen 23475
mp 22869 22914 23476
intro 23477
dne 23478
intro 23479
imp 201 123
imp 18510 23481
spec 139 208 23088
spec 23482 17 23483
spec 117 1 3169
mp 117 23484 23485
mp 542 23486 3169
mp 386 23480 23487
intro 23488
intro 23489
gen 23490
mp 22884 22913 23491
mp 22872 22875 23492
intro 23493
intro 23494
intro 23495
gen 23496
gen 23497
gen 23498
gen 23499
mp 768 22863 23500
intro 23501
+ 574 5
= 23503 274
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
imp 720 23508
imp 23509 89
+ 574 17
= 23511 274
imp 23512 89
all 23513
imp 23514 89
imp 23515 89
imp 273 23516
imp 23517 89
* 21709 1
+ 23519 127
= 23520 616
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
imp 21808 23525
imp 23526 89
+ 23519 5
= 23528 616
imp 23529 89
all 23530
imp 23531 89
imp 23532 89
imp 21868 23533
imp 23534 89
imp 23535 2028
imp 23527 23536
* 21758 1
+ 23538 17
= 23539 623
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
imp 21762 23544
imp 23545 89
= 7 21758
imp 23547 89
all 23548
imp 23549 89
+ 23538 5
= 23551 623
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 23550 23556
imp 23557 89
imp 23558 119
imp 23546 23559
all 23560
= 691 794
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 690 23566
imp 23567 89
= 410 794
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 408 23573
imp 23574 89
imp 23575 119
imp 23568 23576
all 23577
all 23578
spec 710 142 3169
spec 23579 423 23580
spec 23561 5 23581
spec 23537 1 23582
imp 21876 23535
* 618 1
+ 23585 5
= 23586 623
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 622 23591
imp 23592 89
imp 632 23593
all 23594
= 794 439
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
imp 428 23600
imp 23601 89
= 430 794
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
imp 428 23607
imp 23608 89
imp 23602 23609
all 23610
all 23611
spec 715 142 3169
spec 23612 127 23613
spec 23595 17 23614
spec 23584 5 23615
mp 283 23616 3169
mp 23518 23583 23617
spec 23584 1 23615
mp 728 23619 3169
mp 23510 23618 23620
intro 23621
intro 23622
gen 23623
gen 23624
gen 23625
gen 23626
gen 23627
mp 735 23502 23628
intro 23629
mp 428 3169 3169
intro 23631
intro 23632
mp 445 3169 23633
intro 23634
dne 23635
mp 428 3169 23636
mp 443 3169 3169
intro 23638
intro 23639
mp 445 3169 23640
intro 23641
dne 23642
spec 23513 1 3169
* 269 5
+ 23645 17
= 23646 1
subst 285 142 439 3169 10815
= 23646 42
= 574 275
spec 66 424 3169
spec 23650 1 23651
refl 430
law 23653
subst 23649 429 438 23652 23654
subst 23647 439 142 23648 23655
mp 431 23644 23656
intro 23657
mp 23515 3169 23658
intro 23659
gen 23660
mp 442 23643 23661
intro 23662
dne 23663
mp 434 23637 23664
intro 23665
intro 23666
gen 23667
gen 23668
gen 23669
gen 23670
mp 716 23630 23671
intro 23672
imp 677 89
all 23674
+ 672 17
= 673 23676
= 5779 17285
imp 23678 20641
spec 16428 17 16429
spec 23679 672 23680
* 667 17
+ 23682 142
= 23683 1
* 667 1
+ 23685 127
+ 23682 127
= 23686 23687
= 769 667
imp 23689 89
all 23690
imp 23691 89
= 666 900
imp 23693 89
all 23694
imp 23695 89
+ 821 127
= 23697 616
+ 23685 142
= 23699 616
imp 23700 219
imp 23698 23701
imp 23696 23702
= 1572 2650
imp 23704 89
all 23705
imp 23706 89
+ 1049 142
= 23708 623
* 900 1
+ 23710 274
= 23711 623
imp 23712 219
imp 23709 23713
imp 23707 23714
all 23715
+ 2805 274
= 23717 794
* 2650 1
+ 23719 17
= 23720 794
imp 23721 219
imp 23718 23722
imp 2749 23723
all 23724
all 23725
= 666 3182
imp 23727 89
all 23728
imp 23729 89
+ 3121 127
= 23731 1068
* 2745 1
+ 23733 17
= 23734 1068
imp 23735 219
imp 23732 23736
imp 23730 23737
all 23738
all 23739
all 23740
all 16359
spec 685 274 3169
spec 23742 142 23743
spec 23741 17 23744
spec 23726 127 23745
spec 23716 1 23746
spec 23703 5 23747
mp 23692 23748 3169
mp 677 23749 3169
mp 674 23750 3169
mp 123 18357 23751
= 1572 900
imp 23753 89
all 23754
imp 23755 89
= 23683 616
= 23686 616
imp 23758 386
imp 23757 23759
imp 23756 23760
+ 1049 274
= 23762 623
+ 23710 142
= 23764 623
imp 23765 219
imp 23763 23766
imp 12309 23767
all 23768
+ 2805 616
= 23770 794
imp 23771 23722
imp 12346 23772
all 23773
all 23774
spec 23741 127 23744
spec 23775 17 23776
spec 23769 5 23777
spec 23761 1 23778
mp 671 23779 3169
mp 674 23780 3169
mp 677 23781 3169
mp 219 23752 23782
subst 1131 5 1 23783 5371
subst 2235 1 5 23784 5424
refl 23676
law 23786
subst 23688 5 1 23785 23787
= 1 23697
refl 676
law 23790
subst 23789 676 274 3169 23791
subst 12641 676 23676 23788 23792
subst 23684 274 23676 23793 3169
mp 23677 23681 23794
mp 11680 3169 23795
intro 23796
gen 23797
mp 23675 3169 23798
intro 23799
dne 23800
mp 37 3169 23801
intro 23802
gen 23803
mp 694 3169 23804
intro 23805
dne 23806
intro 23807
mp 702 3169 3169
intro 23809
intro 23810
mp 704 3169 23811
intro 23812
dne 23813
mp 702 23808 23814
intro 23815
mp 408 3169 3169
intro 23817
intro 23818
mp 704 3169 23819
intro 23820
dne 23821
mp 408 23816 23822
intro 23823
mp 705 23824 3169
intro 23825
mp 695 3169 3169
intro 23827
intro 23828
mp 697 3169 23829
intro 23830
dne 23831
mp 695 23826 23832
intro 23833
intro 17803
intro 23835
mp 697 3169 23836
intro 23837
dne 23838
mp 690 23834 23839
intro 23840
mp 698 23841 3169
intro 23842
intro 23843
gen 23844
gen 23845
gen 23846
gen 23847
mp 711 23673 23848
intro 23849
s 23683
+ 23851 1
= 23852 23683
imp 23853 89
all 23854
imp 23855 89
spec 196 673 3169
+ 23697 1
= 23858 23683
imp 23859 89
all 23860
imp 23861 89
= 23852 23697
imp 23863 89
all 23864
imp 23865 89
+ 19731 274
s 23867
+ 23868 1
* 900 17
+ 23870 142
= 23869 23871
imp 23872 89
all 23873
imp 23874 89
+ 23871 1
= 23876 5
imp 23877 89
all 23878
imp 23879 89
= 23869 5
imp 23881 89
all 23882
imp 23883 89
imp 23880 23884
imp 23875 23885
* 2650 142
+ 23887 616
s 23888
+ 23889 1
= 23890 17
imp 23891 89
all 23892
imp 23893 89
= 23890 5
imp 23895 89
all 23896
imp 23897 89
imp 123 23898
imp 23894 23899
all 23900
s 673
spec 140 23902 3169
spec 23901 676 23903
spec 23886 673 23904
+ 23682 667
+ 23906 1
= 23907 23697
imp 23908 89
all 23909
imp 23910 89
= 23852 23906
imp 23912 89
all 23913
imp 23914 89
+ 19731 900
= 23869 23916
imp 23917 89
all 23918
imp 23919 89
+ 23916 1
= 23921 5
imp 23922 89
all 23923
imp 23924 89
imp 23925 23884
imp 23920 23926
+ 672 665
spec 23901 23928 23903
spec 23927 676 23929
+ 23682 665
+ 23931 1
= 23932 23906
imp 23933 89
all 23934
imp 23935 89
= 23852 23931
imp 23937 89
all 23938
imp 23939 89
+ 19731 667
= 23869 23941
imp 23942 89
all 23943
imp 23944 89
+ 23941 1
= 23946 5
imp 23947 89
all 23948
imp 23949 89
imp 23950 23884
imp 23945 23951
+ 672 267
spec 23901 23953 23903
spec 23952 23928 23954
= 23902 23953
= 23851 1
imp 23957 23884
spec 125 23902 3169
spec 23958 23953 23959
= 1 23931
addS 672 127
law 23962
refl 23953
law 23964
subst 23961 23953 23902 23963 23965
mp 23956 23960 23966
mp 23940 23955 23967
+ 23682 1
= 23969 23682
imp 23970 89
all 23971
imp 23972 89
+ 19731 1
= 23974 19731
imp 23975 89
all 23976
imp 23977 89
+ 19731 5
= 23946 23979
imp 23980 89
all 23981
imp 23982 89
imp 14489 23983
imp 23978 23984
+ 23887 1
= 23986 23887
imp 23987 89
all 23988
imp 23989 89
+ 23887 17
+ 23991 1
+ 23887 5
= 23992 23993
imp 23994 89
all 23995
imp 23996 89
imp 123 23997
imp 23990 23998
all 23999
* 2745 274
+ 24001 1
= 24002 127
imp 24003 89
all 24004
imp 24005 89
+ 24001 17
+ 24007 1
= 24008 150
imp 24009 89
all 24010
imp 24011 89
imp 123 24012
imp 24006 24013
all 24014
all 24015
spec 159 672 3169
spec 24016 672 24017
spec 24000 267 24018
spec 23985 665 24019
spec 107 672 3169
mp 23973 24020 24021
mp 671 24022 3169
mp 23936 23968 24023
mp 23915 23930 24024
+ 821 1
= 24026 23697
imp 24027 89
all 24028
imp 24029 89
= 23907 821
imp 24031 89
all 24032
imp 24033 89
= 23921 23870
imp 24035 89
all 24036
imp 24037 89
+ 23870 1
= 24039 5
imp 24040 89
all 24041
imp 24042 89
imp 24043 23925
imp 24038 24044
+ 23887 2650
+ 24046 1
= 24047 17
imp 24048 89
all 24049
imp 24050 89
= 24047 5
imp 24052 89
all 24053
imp 24054 89
imp 123 24055
imp 24051 24056
all 24057
spec 140 23928 3169
spec 24058 675 24059
spec 24045 676 24060
* 667 183
+ 24062 1
= 24063 821
imp 24064 89
all 24065
imp 24066 89
= 23907 24062
imp 24068 89
all 24069
imp 24070 89
* 900 267
= 23921 24072
imp 24073 89
all 24074
imp 24075 89
+ 24072 1
= 24077 5
imp 24078 89
all 24079
imp 24080 89
imp 24081 23925
imp 24076 24082
* 665 6
spec 24058 24084 24059
spec 24083 675 24085
= 23928 24084
= 23906 1
imp 24088 23925
spec 125 23928 3169
spec 24089 24084 24090
= 1 24062
mulS 665 5
law 24093
refl 24084
law 24095
subst 24092 24084 23928 24094 24096
mp 24087 24091 24097
mp 24071 24086 24098
= 1572 667
imp 24100 89
all 24101
imp 24102 89
= 2663 900
imp 24104 89
all 24105
imp 24106 89
= 24077 1049
imp 24108 89
all 24109
imp 24110 89
imp 13307 24111
imp 24107 24112
* 2650 17
+ 24114 1
= 24115 2805
imp 24116 89
all 24117
imp 24118 89
imp 123 24119
imp 12313 24120
all 24121
= 3587 127
imp 24123 89
all 24124
imp 24125 89
+ 22165 1
= 24127 163
imp 24128 89
all 24129
imp 24130 89
imp 123 24131
imp 24126 24132
all 24133
all 24134
spec 172 665 3169
spec 24135 665 24136
spec 24122 6 24137
spec 24113 1 24138
spec 107 665 3169
mp 24103 24139 24140
mp 201 24141 3169
mp 24067 24099 24142
mp 24034 24061 24143
= 676 676
spec 24028 17 3169
mp 24145 24146 23791
intro 24147
mp 24030 24144 24148
mp 23911 24025 24149
mp 23866 23905 24150
= 676 673
= 23697 1
imp 24153 23880
spec 125 676 3169
spec 24154 673 24155
= 1 23683
refl 673
law 24158
subst 24157 673 274 3169 24159
subst 24153 274 673 24160 3169
mp 24152 24156 24161
mp 23862 24151 24162
mp 23856 23857 24163
intro 24164
imp 219 89
spec 663 1 3169
spec 662 5 24167
mp 24166 24168 3169
mp 201 24165 24169
intro 24170
dne 24171
intro 24172
intro 24173
intro 24174
gen 24175
gen 24176
gen 24177
gen 24178
gen 24179
gen 24180
mp 686 23850 24181
intro 24182
spec 224 5 13429
mp 219 24184 19449
imp 2028 136
spec 125 5 3169
spec 24186 1 24187
subst 2235 1 5 3169 5424
mp 119 24188 24189
mp 123 3169 24190
intro 24191
mp 2438 24185 24192
intro 24193
gen 24194
gen 24195
mp 664 24183 24196
intro 24197
+ 5 438
= 24199 142
spec 15438 438 3169
* 5 269
+ 17 24202
= 24203 1
spec 15934 438 15935
subst 24204 439 142 23648 24205
mp 24200 24201 24206
intro 24207
mp 15440 3169 24208
intro 24209
gen 24210
mp 442 23643 24211
intro 24212
dne 24213
intro 24214
gen 24215
gen 24216
gen 24217
gen 24218
mp 661 24198 24219
intro 24220
s 16383
* 24222 1
* 21709 17
s 24224
= 24223 24225
imp 24226 89
all 24227
imp 24228 89
imp 1985 24229
all 24230
imp 24231 89
all 24232
imp 219 488
imp 351 24234
all 24235
* 6 616
s 24237
* 24238 1
* 20001 17
s 24240
= 24239 24241
imp 24242 89
all 24243
imp 24244 89
imp 542 24245
all 24246
imp 24247 89
all 24248
imp 24249 89
imp 24236 24250
imp 480 24251
spec 559 17 3169
spec 24252 5 24253
mp 597 24254 3169
mp 604 24255 3169
= 5 21809
imp 24257 89
all 24258
imp 24259 89
imp 24260 89
imp 21808 24261
imp 24262 89
imp 803 22636
imp 787 24264
all 24265
all 24266
imp 24267 89
imp 24263 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
s 23645
* 268 274
+ 24275 17
* 24274 24276
+ 274 24277
= 24278 276
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
imp 273 24283
imp 24284 89
* 21758 127
s 24286
* 21757 623
+ 24288 142
* 24287 24289
+ 623 24290
= 24291 625
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 622 24296
imp 24297 89
imp 632 24298
imp 615 24299
all 24300
all 24301
imp 24302 89
imp 24285 24303
imp 24304 89
s 429
* 423 142
+ 24307 5
* 24306 24308
+ 142 24309
spec 24271 24310 3169
= 25 268
imp 24312 89
all 24313
imp 24314 89
imp 136 13421
spec 190 5 3169
spec 24316 423 24317
= 143 268
imp 24319 89
all 24320
imp 24321 89
imp 17872 136
imp 16295 24323
spec 18519 127 18520
spec 24324 423 24325
mp 13413 24326 3169
+ 20729 1
= 24328 268
imp 24329 89
all 24330
imp 24331 89
= 143 20729
imp 24333 89
all 24334
imp 24335 89
= 5851 12475
imp 24337 89
all 24338
imp 24339 89
+ 12475 1
= 24341 5
imp 24342 89
all 24343
imp 24344 89
imp 24345 17872
imp 24340 24346
= 5313 17
imp 24348 89
all 24349
imp 24350 89
imp 123 16303
imp 24351 24352
all 24353
spec 140 127 3169
spec 24354 19985 24355
spec 24347 423 24356
= 127 19985
spec 19324 19985 19325
= 1 20729
spec 56 127 3169
refl 19985
law 24362
subst 24360 19985 127 24361 24363
mp 24358 24359 24364
mp 24336 24357 24365
= 24341 672
imp 24367 89
all 24368
imp 24369 89
imp 17872 24370
imp 16251 24371
= 338 667
imp 24373 89
all 24374
imp 24375 89
+ 6302 1
= 24377 821
imp 24378 89
all 24379
imp 24380 89
imp 123 24381
imp 24376 24382
all 24383
= 24377 163
imp 24385 89
all 24386
imp 24387 89
imp 123 24388
imp 597 24389
all 24390
all 24391
spec 172 51 3169
spec 24392 183 24393
spec 24384 127 24394
spec 24372 127 24395
spec 342 17 3169
mp 16247 24396 24397
spec 107 127 3169
mp 18575 24398 24399
mp 24332 24366 24400
mp 24322 24327 24401
mp 24315 24318 24402
mp 273 3169 24403
* 1 24308
+ 24405 142
* 24406 424
+ 24407 5
= 24310 24408
spec 24280 24406 3169
s 574
* 24411 24276
+ 274 24412
* 1 24276
+ 24414 274
* 24415 269
+ 24416 17
= 24413 24417
s 23519
* 21708 616
+ 24420 5
* 24419 24421
+ 616 24422
* 1 24421
+ 24424 616
* 24425 21709
+ 24426 5
= 24423 24427
all 24428
s 23538
* 21757 17
+ 24431 5
* 24430 24432
+ 17 24433
* 1 24432
+ 24435 17
* 24436 21758
+ 24437 5
= 24434 24438
all 24439
all 24440
spec 572 423 3169
spec 24441 142 24442
spec 24429 5 24443
spec 24418 1 24444
mp 24409 24410 24445
intro 24446
mp 24282 24404 24447
intro 24448
mp 24285 3169 24449
= 23585 24290
imp 24451 89
all 24452
imp 24453 89
* 20058 1
= 24455 5
imp 24456 89
all 24457
imp 24458 89
+ 794 5
= 24460 20064
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 20062 24465
imp 24466 89
imp 24459 24467
imp 20071 24468
+ 24420 127
* 24225 24470
* 665 794
s 24472
= 184 24473
imp 24474 89
all 24475
imp 24476 89
* 1 24473
+ 24478 17
= 1068 24479
imp 24480 89
all 24481
imp 24482 89
imp 24483 89
imp 24477 24484
imp 24485 89
* 24473 1
= 24487 5
imp 24488 89
all 24489
imp 24490 89
+ 1068 5
= 24492 24479
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
imp 24477 24497
imp 24498 89
imp 24491 24499
imp 24486 24500
all 24501
= 184 22755
imp 24503 89
all 24504
imp 24505 89
+ 22760 17
= 1146 24507
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 24506 24512
imp 24513 89
* 22755 1
= 24515 5
imp 24516 89
all 24517
imp 24518 89
+ 1146 5
= 24520 24507
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
imp 24506 24525
imp 24526 89
imp 24519 24527
imp 24514 24528
all 24529
all 24530
= 1159 276
imp 24532 89
all 24533
imp 24534 89
imp 24535 89
imp 273 24536
imp 24537 89
+ 1159 5
= 24539 276
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 273 24544
imp 24545 89
imp 578 24546
imp 24538 24547
all 24548
all 24549
all 24550
spec 592 616 3169
spec 24551 274 24552
spec 24531 5 24553
spec 24502 1 24554
spec 24469 24471 24555
mp 632 24556 3169
= 23585 24287
imp 24558 89
all 24559
imp 24560 89
* 900 623
s 24562
* 24563 142
s 24564
= 24455 24565
imp 24566 89
all 24567
imp 24568 89
* 24565 5
= 24455 24570
imp 24571 89
all 24572
imp 24573 89
imp 24569 24574
= 24487 17
imp 24576 89
all 24577
imp 24578 89
= 24487 69
imp 24580 89
all 24581
imp 24582 89
imp 24579 24583
all 24584
spec 371 24222 3169
spec 24585 24225 24586
spec 24575 24470 24587
* 6 623
s 24589
* 24590 1
= 24591 24565
imp 24592 89
all 24593
imp 24594 89
imp 839 24595
spec 24596 5 3169
mp 615 24597 3169
mp 24561 24588 24598
mp 24454 24557 24599
intro 24600
intro 24601
gen 24602
gen 24603
mp 24302 24450 24604
intro 24605
mp 24305 24311 24606
intro 24607
mp 24273 3169 24608
intro 24609
gen 24610
mp 24233 24256 24611
intro 24612
dne 24613
intro 24614
intro 24615
intro 24616
gen 24617
gen 24618
gen 24619
gen 24620
mp 656 24221 24621
intro 24622
mp 273 3169 3169
intro 24624
intro 24625
mp 282 3169 24626
intro 24627
dne 24628
mp 273 3169 24629
mp 280 3169 3169
intro 24631
intro 24632
mp 282 3169 24633
intro 24634
dne 24635
= 18598 21809
imp 24637 89
all 24638
imp 24639 89
= 23519 17
imp 24641 89
all 24642
+ 623 127
+ 21763 142
= 24644 24645
imp 24646 89
all 24647
imp 24648 89
* 8 21709
+ 24650 127
= 18598 24651
spec 24647 8 3169
* 18 21758
+ 24654 142
= 17285 24655
* 5 21709
+ 24657 127
refl 616
law 24659
subst 930 616 24658 3169 24660
* 17 21758
+ 24662 142
+ 24663 1
= 24664 24655
* 21758 5
= 1 24666
refl 23519
law 24668
subst 24667 23519 17 3169 24669
subst 874 17 23519 24670 5265
+ 24663 24666
= 24672 1
* 1 5373
* 5 5373
+ 5801 127
+ 24675 24676
+ 5 24677
+ 5681 24678
+ 24674 24679
+ 1 24680
= 1 24655
= 24655 1
+ 24675 5801
+ 5 24684
+ 5681 24685
+ 24674 24686
+ 1 24687
+ 24688 127
* 5 14974
* 17 14974
+ 24691 5804
+ 17 24692
+ 5683 24693
+ 24690 24694
+ 5 24695
+ 24696 142
= 24697 1
+ 24687 127
+ 1 24699
+ 24695 142
+ 5 24701
= 24702 8
= 24701 1
+ 24686 127
+ 24674 24705
+ 24694 142
+ 24690 24707
+ 24690 1
= 24708 24709
= 24707 1
+ 24685 127
+ 5681 24712
+ 24693 142
+ 5683 24714
= 24715 5764
= 24714 1
+ 24684 127
+ 5 24718
+ 24692 142
+ 17 24720
= 24721 25
+ 24692 1
+ 24691 5842
= 24723 24724
+ 10820 5
+ 24726 1
+ 10820 8
= 24727 24728
all 24729
spec 23 24675 3169
spec 24730 5801 24731
spec 24725 127 24732
refl 24719
law 24734
subst 24722 24718 24677 24733 24735
+ 24693 1
+ 17 24723
= 24737 24738
+ 127 8
= 174 24740
all 24741
spec 23 5 3169
spec 24742 24684 24743
spec 24739 127 24744
subst 24717 24719 24678 24736 24745
refl 24713
law 24747
subst 24716 24712 24678 24746 24748
+ 24694 1
+ 5683 24737
= 24750 24751
+ 10968 5
+ 24753 1
+ 10968 8
= 24754 24755
all 24756
spec 23 5681 3169
spec 24757 24685 24758
spec 24752 127 24759
subst 24711 24713 24679 24749 24760
refl 24706
law 24762
subst 24710 24705 24679 24761 24763
+ 24695 1
+ 24690 24750
= 24765 24766
+ 11270 5
+ 24768 1
+ 11270 8
= 24769 24770
all 24771
spec 23 24674 3169
spec 24772 24686 24773
spec 24767 127 24774
subst 24704 24706 24680 24764 24775
refl 24700
law 24777
subst 24703 24699 24680 24776 24778
+ 24696 1
+ 5 24765
= 24780 24781
spec 23 1 3169
spec 22 24687 24783
spec 24782 127 24784
subst 24698 24700 24681 24779 24785
= 24655 5779
= 24654 1
+ 5373 274
+ 51 24789
* 13 24790
+ 14974 616
+ 51 24792
* 18433 24793
= 24794 1
+ 24674 5681
+ 1 24796
+ 24797 24685
+ 24690 5683
+ 5 24799
+ 24800 24693
= 24801 1
+ 24796 24685
+ 1 24803
+ 24799 24693
+ 5 24805
= 24806 8
+ 24799 1
+ 24690 5764
= 24808 24809
spec 24772 5681 24773
spec 24810 24685 24811
refl 24804
law 24813
subst 24807 24803 24687 24812 24814
+ 24800 1
+ 5 24808
= 24816 24817
spec 22 24796 24783
spec 24818 24685 24819
subst 24802 24804 24688 24815 24820
* 1 24790
* 5 24790
+ 24822 24823
* 5 24793
* 17 24793
+ 24825 24826
= 24827 1
+ 24797 24823
+ 24800 24826
= 24830 24816
= 24826 1
* 5 51
* 5 24789
+ 24833 24834
* 17 24792
+ 14673 24836
= 24837 1
+ 5 24834
+ 17 24836
= 24840 25
+ 14974 1
* 17 24842
+ 24691 70
= 24843 24844
all 18054
spec 74 5 3169
spec 24846 5373 24847
spec 24845 274 24848
refl 24839
law 24850
subst 24841 24834 24684 24849 24851
+ 1 24836
= 24837 24853
spec 53 5 3169
refl 24835
law 24856
subst 24854 24833 5 24855 24857
subst 24838 24839 24685 24852 24858
* 17 338
+ 14673 70
= 24860 24861
spec 24846 51 24847
spec 24862 24789 24863
subst 24832 24835 24685 24859 24864
refl 24829
law 24866
subst 24831 24823 24685 24865 24867
+ 1 24826
= 24827 24869
= 24825 1
* 1 24789
+ 52 24872
* 5 24792
+ 24833 24874
= 24875 1
+ 1 24872
+ 5 24874
= 24878 8
* 5 24842
+ 24690 59
= 24880 24881
spec 74 1 3169
spec 73 5373 24883
spec 24882 274 24884
refl 24877
law 24886
subst 24879 24872 24796 24885 24887
+ 1 24874
= 24875 24889
spec 53 1 3169
refl 24873
law 24892
subst 24890 52 1 24891 24893
subst 24876 24877 24797 24888 24894
* 5 338
+ 24833 59
= 24896 24897
spec 73 51 24883
spec 24898 24789 24899
subst 24871 24873 24797 24895 24900
refl 24824
law 24902
subst 24870 24822 24797 24901 24903
subst 24828 24829 24798 24868 24904
* 18433 1
+ 59 70
= 24906 24907
spec 80 1 3169
spec 79 5 24909
spec 24908 24790 24910
subst 24795 24824 24798 24905 24911
subst 24795 24798 24688 24821 24912
* 13 21709
* 18433 21758
= 24915 24906
= 21758 1
+ 24789 51
+ 24792 51
= 24919 1
+ 51 274
+ 5373 24921
+ 14974 338
+ 51 24842
= 24923 24924
+ 10819 8
+ 10819 1
+ 5 24927
= 24926 24928
all 24929
spec 34 5373 3169
spec 24930 51 24931
spec 24925 274 24932
+ 274 51
+ 5373 24934
+ 616 51
+ 14974 24936
= 24937 24842
spec 17355 51 17356
refl 24935
law 24940
subst 24938 24934 24921 24939 24941
+ 24792 1
+ 14974 5313
= 24943 24944
+ 10819 5
+ 24946 1
= 24947 24926
all 24948
spec 23 5373 3169
spec 24949 274 24950
spec 24945 51 24951
subst 24920 24935 24922 24942 24952
subst 24920 24922 24790 24933 24953
s 24789
= 1 24919
+ 24789 0
s 24957
+ 24792 0
s 24959
= 24960 208
add0 24789
law 24962
refl 24958
law 24964
subst 24961 24957 24789 24963 24965
addS 24789 0
law 24967
subst 24920 24958 24955 24966 24968
refl 24918
law 24970
subst 24956 24918 24955 24969 24971
= 21758 208
= 21757 1
+ 51 142
* 24975 274
* 24921 616
= 24977 1
+ 274 5373
spec 17355 5373 17356
+ 12475 5373
+ 12470 14974
+ 1 14974
= 24982 24983
refl 24981
law 24985
subst 24984 12475 274 12481 24986
* 24921 1
+ 55 1691
= 24988 24989
+ 51 5
* 24991 1
+ 55 59
= 24992 24993
all 24994
spec 80 51 3169
spec 24995 142 24996
spec 24990 274 24997
subst 24978 24981 24979 24987 24998
subst 24978 24979 24789 24980 24999
= 21757 5442
= 667 1
+ 142 51
spec 5853 51 5854
= 1 24934
= 24934 1
s 18783
+ 274 0
s 25008
= 25009 208
add0 142
law 25011
refl 25007
law 25013
subst 25010 18783 142 25012 25014
addS 142 0
law 25016
subst 25006 25007 665 25015 25017
refl 25003
law 25019
subst 25005 25003 665 25018 25020
subst 25002 25003 24975 25004 25021
refl 21708
law 25023
subst 25001 665 24975 25022 25024
subst 24974 24976 24789 25000 25025
refl 21709
law 25027
subst 24973 21708 24789 25026 25028
subst 24917 24955 24918 24972 25029
subst 24917 24918 24790 24954 25030
refl 24914
law 25032
subst 24916 21709 24790 25031 25033
= 24654 21763
refl 24650
law 25036
subst 25035 8 13 19206 25037
subst 24788 24914 24791 25034 25038
subst 24788 24791 24688 24913 25039
refl 24651
law 25041
subst 24787 24650 24688 25040 25042
subst 24683 24689 24681 24786 25043
subst 24682 24651 24681 25044 25042
+ 24678 24797
+ 5804 142
+ 24691 25047
+ 17 25048
+ 25049 24800
= 25050 1
+ 5681 24677
+ 24674 25052
+ 1 25053
+ 5 25054
+ 5683 25048
+ 24690 25056
+ 5 25057
+ 17 25058
= 25059 1
+ 5 25053
+ 1 25061
+ 17 25057
+ 5 25063
= 25064 8
= 25063 1
+ 5 25052
+ 24674 25067
+ 17 25056
+ 24690 25069
= 25070 24709
+ 17 5764
+ 5683 25
= 25072 25073
+ 5 128
= 24740 25075
all 25076
spec 34 5 3169
spec 25077 5681 25078
spec 25074 24677 25079
refl 25068
law 25081
subst 25071 25067 24679 25080 25082
+ 17 24709
+ 24690 25
= 25084 25085
spec 25077 24674 25078
spec 25086 25052 25087
subst 25066 25068 24680 25083 25088
refl 25062
law 25090
subst 25065 25061 24680 25089 25091
spec 25077 1 25078
spec 32 25053 25093
subst 25060 25062 24681 25092 25094
+ 24677 24797
+ 5 25096
+ 25048 24800
+ 17 25098
= 25099 25
= 25098 1
+ 5681 24676
+ 24674 25102
+ 1 25103
+ 24675 25104
+ 5683 25047
+ 24690 25106
+ 5 25107
+ 24691 25108
= 25109 1
+ 24675 25103
+ 1 25111
+ 24691 25107
+ 5 25113
= 25114 8
= 25113 1
+ 24675 25102
+ 24674 25117
+ 24691 25106
+ 24690 25119
= 25120 24709
+ 24691 5764
+ 24691 1
+ 5683 25123
= 25122 25124
+ 10820 1
+ 5 25126
= 24728 25127
all 25128
spec 34 24675 3169
spec 25129 5681 25130
spec 25125 24676 25131
refl 25118
law 25133
subst 25121 25117 25052 25132 25134
+ 24691 24709
+ 24690 25123
= 25136 25137
spec 25129 24674 25130
spec 25138 25102 25139
subst 25116 25118 25053 25135 25140
refl 25112
law 25142
subst 25115 25111 25053 25141 25143
+ 24691 8
+ 5 25123
= 25145 25146
spec 25129 1 25130
spec 25147 25103 25148
subst 25110 25112 25054 25144 25149
+ 24676 24797
+ 24675 25151
+ 25047 24800
+ 24691 25153
= 25154 25123
= 25153 1
+ 24674 5725
+ 1 25157
+ 5801 25158
+ 24690 5727
+ 5 25160
+ 5804 25161
= 25162 1
+ 5801 25157
+ 1 25164
+ 5804 25160
+ 5 25166
= 25167 8
= 25166 1
+ 5801 5725
+ 24674 25170
+ 5804 5727
+ 24690 25172
= 25173 24709
+ 5804 5764
+ 5683 5842
= 25175 25176
+ 3252 8
+ 3252 1
+ 5 25179
= 25178 25180
all 25181
spec 34 5801 3169
spec 25182 5681 25183
spec 25177 127 25184
refl 25171
law 25186
subst 25174 25170 25102 25185 25187
+ 5804 24709
+ 24690 5842
= 25189 25190
spec 25182 24674 25183
spec 25191 5725 25192
subst 25169 25171 25103 25188 25193
refl 25165
law 25195
subst 25168 25164 25103 25194 25196
+ 5804 8
+ 5 5842
= 25198 25199
spec 25182 1 25183
spec 25200 25157 25201
subst 25163 25165 25104 25197 25202
+ 127 24797
+ 5801 25204
+ 142 24800
+ 5804 25206
= 25207 5842
= 25206 1
+ 127 24796
+ 1 25210
+ 142 24799
+ 5 25212
= 25213 8
= 25212 1
+ 24674 5778
+ 24690 18924
= 25217 24709
refl 25216
law 25219
subst 25218 5778 5725 5782 25220
+ 142 24709
+ 24690 143
= 25222 25223
+ 274 8
+ 5 5851
= 25225 25226
all 25227
spec 34 127 3169
spec 25228 24674 25229
spec 25224 5681 25230
subst 25215 25216 25157 25221 25231
refl 25211
law 25233
subst 25214 25210 25157 25232 25234
spec 25228 1 25229
spec 18918 24796 25236
subst 25209 25211 25158 25235 25237
refl 25205
law 25239
subst 25208 25204 25158 25238 25240
+ 25047 1
+ 5804 143
= 25242 25243
+ 3252 5
+ 25245 1
= 25246 25178
all 25247
spec 23 5801 3169
spec 25248 127 25249
spec 25244 24797 25250
subst 25156 25205 25159 25241 25251
subst 25156 25159 25104 25203 25252
refl 25152
law 25254
subst 25155 25151 25104 25253 25255
+ 25048 1
+ 24691 25242
= 25257 25258
spec 24730 24676 24731
spec 25259 24797 25260
subst 25101 25152 25105 25256 25261
subst 25101 25105 25054 25150 25262
refl 25097
law 25264
subst 25100 25096 25054 25263 25265
+ 25049 1
+ 17 25257
= 25267 25268
spec 24742 24677 24743
spec 25269 24797 25270
subst 25051 25097 25055 25266 25271
subst 25051 25055 24681 25095 25272
+ 24678 23519
+ 25049 24666
= 25275 25267
= 24666 1
* 24790 1
* 24793 5
= 25279 1
* 24789 1
+ 55 25281
* 24792 5
+ 248 25283
= 25284 1
+ 1 25281
+ 5 25283
= 25287 8
= 25283 1
+ 5374 1691
* 14974 5
+ 25291 1808
= 25292 1
+ 24674 1691
+ 24690 1808
= 25295 24709
refl 25294
law 25297
subst 25296 1691 5681 5694 25298
= 25292 19469
= 25291 1
* 142 5681
* 274 5683
= 25303 1
* 10908 274
* 5801 1
* 5 1691
= 25306 25307
spec 85 142 5687
spec 25308 274 25309
* 1716 274
* 1688 616
= 25312 5442
spec 15138 1 15139
refl 25311
law 25315
subst 25313 1716 10908 25314 25316
= 1 25312
spec 15308 1 15309
spec 5433 274 25319
subst 25318 25311 25302 25320 25316
subst 25304 25311 25305 25317 25321
subst 25304 25305 24674 25310 25322
* 274 1808
= 25324 1691
refl 5430
law 25326
subst 25325 1691 5681 5694 25327
* 14974 1
* 274 1811
= 25329 25330
spec 15308 274 15309
spec 25331 1 25332
subst 25301 5430 25302 25328 25333
subst 25301 25302 24674 25323 25334
refl 25290
law 25336
subst 25300 5374 24674 25335 25337
subst 25293 25294 24796 25299 25338
* 24792 1
+ 25329 1811
= 25340 25341
* 24946 1
* 10819 1
+ 25344 59
= 25343 25345
all 25346
spec 80 5373 3169
spec 25347 274 25348
spec 25342 1 25349
subst 25289 25290 24796 25339 25350
refl 25286
law 25352
subst 25288 25281 24796 25351 25353
+ 1 25283
= 25284 25355
spec 56 1 3169
refl 25282
law 25358
subst 25356 55 1 25357 25359
subst 25285 25286 24797 25354 25360
* 24793 1
+ 55 25340
= 25362 25363
spec 24995 24789 24996
spec 25364 1 25365
subst 25280 25282 24797 25361 25366
= 24666 64
subst 25368 21709 24790 25031 24669
subst 25277 25278 24797 25367 25369
refl 25274
law 25371
subst 25276 23519 24797 25370 25372
+ 1 24666
= 24672 25374
= 24663 1
= 24663 5779
= 24662 1
= 24662 70
refl 24657
law 25380
subst 25379 21709 24790 25031 25381
subst 25378 24823 24685 24865 25382
refl 24658
law 25384
subst 25377 24657 24685 25383 25385
subst 25376 24712 24678 24746 25386
+ 24658 23519
refl 25388
law 25389
subst 25375 24658 24678 25387 25390
subst 24673 25274 25046 25373 25391
subst 24673 25046 24681 25273 25392
subst 24673 24681 24651 25045 25393
subst 24665 23519 17 24671 25394
subst 24656 24658 616 24661 25395
mp 24652 24653 25396
intro 25397
mp 24649 3169 25398
intro 25399
gen 25400
mp 24643 3169 25401
intro 25402
dne 25403
mp 24640 3169 25404
intro 25405
gen 25406
mp 279 24636 25407
intro 25408
dne 25409
mp 583 24630 25410
intro 25411
intro 25412
intro 25413
gen 25414
gen 25415
gen 25416
gen 25417
gen 25418
mp 593 24623 25419
intro 25420
* 770 2017
+ 127 25422
= 25423 1
* 1 5670
* 127 127
* 17 25426
* 1 25427
+ 17 2158
+ 5 25429
+ 25428 25430
+ 15216 25431
+ 25425 25432
+ 64 25433
* 5 2017
+ 25435 127
* 25436 665
+ 25437 17
= 1 25438
= 25438 1
+ 25428 25429
+ 15216 25441
+ 25425 25442
+ 64 25443
+ 25444 5
* 5 2153
* 142 142
* 127 25447
* 5 25448
+ 127 1810
+ 25449 25450
+ 15142 25451
+ 25446 25452
+ 5815 25453
+ 25454 17
= 25455 1
+ 25443 5
+ 64 25457
+ 25453 17
+ 5815 25459
+ 5815 1
= 25460 25461
= 25459 1
+ 25442 5
+ 25425 25464
+ 25452 17
+ 25446 25466
+ 25446 1
= 25467 25468
= 25466 1
+ 25441 5
+ 15216 25471
+ 25451 17
+ 15142 25473
+ 15142 1
= 25474 25475
= 25473 1
+ 25429 5
+ 25428 25478
+ 25450 17
+ 25449 25480
+ 25449 1
= 25481 25482
= 25480 1
+ 5 2158
+ 17 25485
+ 127 25
+ 17 128
= 25487 25488
spec 18919 5 18920
spec 25489 2158 25490
+ 2158 5
+ 17 25492
+ 1810 17
+ 127 25494
= 25495 128
spec 5663 5 5664
refl 25493
law 25498
subst 25496 25492 25485 25497 25499
+ 25450 1
+ 127 5661
= 25501 25502
spec 18934 2158 18935
spec 25503 5 25504
subst 25484 25493 25486 25500 25505
subst 25484 25486 25430 25491 25506
refl 25479
law 25508
subst 25483 25478 25430 25507 25509
+ 25451 1
+ 25449 25501
= 25511 25512
* 274 274
* 142 25514
* 17 25515
+ 25516 5
+ 25517 1
+ 25516 8
= 25518 25519
all 25520
spec 23 25428 3169
spec 25521 25429 25522
spec 25513 5 25523
subst 25477 25479 25431 25510 25524
refl 25472
law 25526
subst 25476 25471 25431 25525 25527
+ 25452 1
+ 15142 25511
= 25529 25530
* 17 5373
+ 25532 5
+ 25533 1
+ 25532 8
= 25534 25535
all 25536
spec 23 15216 3169
spec 25537 25441 25538
spec 25531 5 25539
subst 25470 25472 25432 25528 25540
refl 25465
law 25542
subst 25469 25464 25432 25541 25543
+ 25453 1
+ 25446 25529
= 25545 25546
* 17 1807
+ 25548 5
+ 25549 1
+ 25548 8
= 25550 25551
all 25552
spec 23 25425 3169
spec 25553 25442 25554
spec 25547 5 25555
subst 25463 25465 25433 25544 25556
refl 25458
law 25558
subst 25462 25457 25433 25557 25559
+ 25454 1
+ 5815 25545
= 25561 25562
+ 25492 1
+ 2158 8
= 25564 25565
all 25566
spec 23 64 3169
spec 25567 25443 25568
spec 25563 5 25569
subst 25456 25458 25434 25560 25570
= 25438 42
= 25437 1
+ 15216 17
+ 64 25574
+ 51 127
* 25575 25576
+ 15142 127
+ 5815 25578
* 25579 24975
= 25580 1
+ 64 25425
+ 25582 25442
+ 5815 25446
+ 25584 1
+ 5815 25468
= 25585 25586
spec 25567 25425 25568
spec 25587 25442 25588
* 64 25576
* 25574 25576
+ 25590 25591
* 5815 24975
* 25578 24975
+ 25593 25594
= 25595 1
+ 25582 25591
+ 25584 25594
= 25598 25585
= 25594 1
+ 15216 25428
+ 25601 25429
+ 15142 25449
+ 25603 1
+ 15142 25482
= 25604 25605
spec 25537 25428 25538
spec 25606 25429 25607
* 15216 25576
* 17 25576
+ 25609 25610
* 15142 24975
* 127 24975
+ 25612 25613
= 25614 1
+ 25601 25610
+ 25603 25613
= 25617 25604
= 25613 1
+ 14673 2158
+ 12180 1810
= 25621 5662
refl 25620
law 25623
subst 25622 14673 17 14674 25624
* 127 338
+ 12180 360
= 25626 25627
spec 5771 51 5772
spec 25628 127 25629
subst 25619 25620 25429 25625 25630
refl 25616
law 25632
subst 25618 25610 25429 25631 25633
+ 1 25613
= 25614 25635
= 25612 1
* 15216 51
* 15216 127
+ 25638 25639
* 15142 51
* 15142 142
+ 25641 25642
= 25643 1
+ 15216 25639
+ 15142 25642
= 25646 25475
= 25642 1
* 2158 127
* 1 25649
* 1810 142
* 5 25651
= 25652 59
spec 11286 127 11287
refl 25650
law 25655
subst 25653 25649 25427 25654 25656
* 15142 1
* 5 11284
= 25658 25659
spec 85 2158 5687
spec 25660 127 25661
subst 25648 25650 25428 25657 25662
refl 25645
law 25664
subst 25647 25639 25428 25663 25665
+ 1 25642
= 25643 25667
spec 53 15216 3169
refl 25640
law 25670
subst 25668 25638 15216 25669 25671
subst 25644 25645 25601 25666 25672
* 15142 338
+ 25641 25658
= 25674 25675
* 25532 8
* 25532 5
* 25532 1
+ 25678 25679
= 25677 25680
all 25681
spec 74 15216 3169
spec 25682 51 25683
spec 25676 127 25684
subst 25637 25640 25601 25673 25685
refl 25611
law 25687
subst 25636 25609 25601 25686 25688
subst 25615 25616 25602 25634 25689
* 25578 1
+ 25658 360
= 25691 25692
* 25533 1
+ 25679 59
= 25694 25695
all 25696
spec 80 15216 3169
spec 25697 17 25698
spec 25693 25576 25699
subst 25600 25611 25602 25690 25700
subst 25600 25602 25442 25608 25701
refl 25597
law 25703
subst 25599 25591 25442 25702 25704
+ 1 25594
= 25595 25706
= 25593 1
* 64 51
* 64 127
+ 25709 25710
* 5815 51
* 5815 142
+ 25712 25713
= 25714 1
+ 64 25710
+ 5815 25713
= 25717 25461
spec 11248 127 11249
refl 25716
law 25720
subst 25718 25710 25425 25719 25721
+ 1 25713
= 25714 25723
spec 53 64 3169
refl 25711
law 25726
subst 25724 25709 64 25725 25727
subst 25715 25716 25582 25722 25728
* 5815 338
+ 25712 11246
= 25730 25731
* 2158 8
* 2158 5
+ 25734 5817
= 25733 25735
all 25736
spec 74 64 3169
spec 25737 51 25738
spec 25732 127 25739
subst 25708 25711 25582 25729 25740
refl 25592
law 25742
subst 25707 25590 25582 25741 25743
subst 25596 25597 25583 25705 25744
* 25579 1
+ 11246 25691
= 25746 25747
* 25492 1
+ 5817 59
= 25749 25750
all 25751
spec 80 64 3169
spec 25752 25574 25753
spec 25748 25576 25754
subst 25581 25592 25583 25745 25755
subst 25581 25583 25444 25589 25756
* 25575 267
* 25579 665
= 25759 25746
= 665 1
+ 127 51
spec 5780 51 5781
= 1 25003
= 25003 1
s 15812
= 25007 208
refl 25766
law 25768
subst 25767 15812 127 15814 25769
addS 127 0
law 25771
subst 25765 25766 267 25770 25772
refl 25762
law 25774
subst 25764 25762 267 25773 25775
subst 25761 25762 25576 25763 25776
refl 25758
law 25778
subst 25760 267 25576 25777 25779
* 1 665
= 25437 25781
= 25436 1
+ 64 15216
+ 25784 17
+ 5815 15142
+ 25786 1
+ 5815 25475
= 25787 25788
spec 25567 15216 25568
spec 25789 17 25790
= 25436 17285
= 25435 1
* 1 25485
* 5 25
+ 5815 59
= 25795 25796
spec 73 5 24883
spec 25797 2158 25798
= 25435 59
= 2017 1
= 2017 42
refl 562
law 25803
subst 25802 469 2158 11216 25804
subst 25801 25492 25485 25497 25805
refl 565
law 25807
subst 25800 562 25485 25806 25808
subst 25793 25794 25784 25799 25809
refl 566
law 25811
subst 25792 565 25784 25810 25812
subst 25783 25785 25575 25791 25813
refl 567
law 25815
subst 25782 566 25575 25814 25816
subst 25573 25758 25577 25780 25817
subst 25573 25577 25444 25757 25818
refl 568
law 25820
subst 25572 567 25444 25819 25821
subst 25440 25445 25434 25571 25822
subst 25439 568 25434 25823 25821
+ 25428 25485
+ 15216 25825
+ 25425 25826
+ 64 25827
+ 17 25828
+ 17 1810
+ 25449 25830
+ 15142 25831
+ 25446 25832
+ 5815 25833
+ 127 25834
= 25835 1
+ 17 25827
+ 64 25837
+ 127 25833
+ 5815 25839
= 25840 25461
= 25839 1
+ 17 25826
+ 25425 25843
+ 127 25832
+ 25446 25845
= 25846 25468
= 25845 1
+ 17 25825
+ 15216 25849
+ 127 25831
+ 15142 25851
= 25852 25475
= 25851 1
+ 25428 25486
+ 127 25830
+ 25449 25856
= 25857 25482
refl 25855
law 25859
subst 25858 25486 25430 25491 25860
+ 127 25482
+ 25449 128
= 25862 25863
spec 18919 25428 18920
spec 25864 25485 25865
subst 25854 25855 25431 25861 25866
refl 25850
law 25868
subst 25853 25849 25431 25867 25869
+ 127 25475
+ 15142 128
= 25871 25872
spec 18919 15216 18920
spec 25873 25825 25874
subst 25848 25850 25432 25870 25875
refl 25844
law 25877
subst 25847 25843 25432 25876 25878
+ 127 25468
+ 25446 128
= 25880 25881
spec 18919 25425 18920
spec 25882 25826 25883
subst 25842 25844 25433 25879 25884
refl 25838
law 25886
subst 25841 25837 25433 25885 25887
+ 127 25461
+ 5815 128
= 25889 25890
spec 18919 64 18920
spec 25891 25827 25892
subst 25836 25838 25434 25888 25893
= 25423 128
= 25422 1
+ 1 5692
+ 51 25897
* 25898 25485
+ 5 10927
+ 51 25900
* 25901 25830
= 25902 1
+ 25425 25601
+ 64 25904
+ 25485 25905
+ 25446 25603
+ 5815 25907
+ 25830 25908
= 25909 1
+ 25428 2158
+ 15216 25911
+ 25425 25912
+ 64 25913
+ 5 25914
+ 25449 1810
+ 15142 25916
+ 25446 25917
+ 5815 25918
+ 17 25919
= 25920 1
+ 5 25913
+ 64 25922
+ 17 25918
+ 5815 25924
= 25925 25461
= 25924 1
+ 5 25912
+ 25425 25928
+ 17 25917
+ 25446 25930
= 25931 25468
= 25930 1
+ 5 25911
+ 15216 25934
+ 17 25916
+ 15142 25936
= 25937 25475
+ 17 25482
+ 25449 25
= 25939 25940
spec 25077 25428 25078
spec 25941 2158 25942
refl 25935
law 25944
subst 25938 25934 25825 25943 25945
+ 17 25475
+ 15142 25
= 25947 25948
spec 25077 15216 25078
spec 25949 25911 25950
subst 25933 25935 25826 25946 25951
refl 25929
law 25953
subst 25932 25928 25826 25952 25954
+ 17 25468
+ 25446 25
= 25956 25957
spec 25077 25425 25078
spec 25958 25912 25959
subst 25927 25929 25827 25955 25960
refl 25923
law 25962
subst 25926 25922 25827 25961 25963
+ 17 25461
+ 5815 25
= 25965 25966
spec 25077 64 25078
spec 25967 25913 25968
subst 25921 25923 25828 25964 25969
+ 2158 25905
+ 5 25971
+ 1810 25908
+ 17 25973
= 25974 25
= 25973 1
+ 2158 25904
+ 64 25977
+ 1810 25907
+ 5815 25979
= 25980 25461
= 25979 1
+ 2158 25601
+ 25425 25983
+ 1810 25603
+ 25446 25985
= 25986 25468
= 25985 1
+ 2158 25428
+ 15216 25989
+ 1810 25449
+ 15142 25991
= 25992 25475
spec 5663 25428 5664
refl 25990
law 25995
subst 25993 25989 25911 25994 25996
+ 1810 25475
+ 15142 5661
= 25998 25999
+ 5373 8
+ 5 17984
= 26001 26002
all 26003
spec 34 2158 3169
spec 26004 15216 26005
spec 26000 25428 26006
subst 25988 25990 25912 25997 26007
refl 25984
law 26009
subst 25987 25983 25912 26008 26010
+ 1810 25468
+ 25446 5661
= 26012 26013
spec 26004 25425 26005
spec 26014 25601 26015
subst 25982 25984 25913 26011 26016
refl 25978
law 26018
subst 25981 25977 25913 26017 26019
+ 1810 25461
+ 5815 5661
= 26021 26022
spec 26004 64 26005
spec 26023 25904 26024
subst 25976 25978 25914 26020 26025
refl 25972
law 26027
subst 25975 25971 25914 26026 26028
+ 25830 1
+ 17 5661
= 26030 26031
spec 24742 2158 24743
spec 26032 25905 26033
subst 25910 25972 25915 26029 26034
subst 25910 25915 25828 25970 26035
* 51 25485
* 25897 25485
+ 26037 26038
* 51 25830
* 25900 25830
+ 26040 26041
= 26042 1
+ 25485 26038
+ 25830 26041
= 26045 26030
= 26041 1
+ 25425 25428
+ 25784 26048
+ 25446 25449
+ 25786 26050
= 26051 1
+ 15216 26048
+ 64 26053
+ 15142 26050
+ 5815 26055
= 26056 25461
+ 15142 25468
+ 25446 25475
= 26058 26059
+ 25532 1
+ 5 26061
= 25535 26062
all 26063
spec 34 15216 3169
spec 26064 25425 26065
spec 26060 25428 26066
refl 26054
law 26068
subst 26057 26053 25904 26067 26069
spec 25789 26048 25790
subst 26052 26054 25905 26070 26071
* 5692 25485
+ 25794 26073
* 5 25830
* 10927 25830
+ 26075 26076
= 26077 1
+ 25784 26073
+ 25786 26076
= 26080 25787
= 26076 1
* 5692 5
* 5692 2158
+ 26083 26084
* 10927 17
* 10927 1810
+ 26086 26087
= 26088 1
+ 25425 26084
+ 25446 26087
= 26091 25468
= 26087 1
* 127 2158
* 1 26094
* 142 1810
* 5 26096
= 26097 59
= 26096 1
* 469 127
* 881 142
= 26101 10908
refl 26100
law 26103
subst 26102 469 2158 11216 26104
= 1 26101
spec 11298 127 11299
subst 26106 26100 26094 26107 26104
subst 26099 26100 25649 26105 26108
subst 26099 25649 25427 25654 26109
refl 26095
law 26111
subst 26098 26094 25427 26110 26112
spec 10930 2158 10931
subst 26093 26095 25428 26113 26114
refl 26090
law 26116
subst 26092 26084 25428 26115 26117
+ 1 26087
= 26088 26119
= 26086 1
* 1 163
* 5 161
= 26123 59
refl 26122
law 26125
subst 26124 163 5670 10911 26126
spec 10930 5 10931
subst 26121 26122 25425 26127 26128
refl 26085
law 26130
subst 26120 26083 25425 26129 26131
subst 26089 26090 26048 26118 26132
* 10927 25
+ 26086 10928
= 26134 26135
* 2148 8
* 2148 5
* 2148 1
+ 26138 26139
= 26137 26140
all 26141
spec 74 5692 3169
spec 26142 5 26143
spec 26136 2158 26144
subst 26082 26085 26048 26133 26145
refl 26079
law 26147
subst 26081 26073 26048 26146 26148
+ 1 26076
= 26077 26150
refl 26074
law 26152
subst 26151 25794 25784 25799 26153
subst 26078 26079 26049 26149 26154
* 25900 1
+ 59 10928
= 26156 26157
spec 79 5692 24909
spec 26158 25485 26159
subst 26047 26074 26049 26155 26160
subst 26047 26049 25905 26072 26161
refl 26044
law 26163
subst 26046 26038 25905 26162 26164
+ 1 26041
= 26042 26166
= 26040 1
* 51 2158
+ 248 26169
* 51 1810
+ 6302 26171
= 26172 1
+ 5 26169
+ 17 26171
= 26175 25
spec 56 2158 3169
refl 26174
law 26178
subst 26176 26169 2158 26177 26179
+ 1 26171
= 26172 26181
spec 56 5 3169
refl 26170
law 26184
subst 26182 248 5 26183 26185
subst 26173 26174 25485 26180 26186
* 51 25
+ 6302 55
= 26188 26189
* 51 8
+ 248 55
= 26191 26192
all 26193
spec 74 51 3169
spec 26194 5 26195
spec 26190 2158 26196
subst 26168 26170 25485 26187 26197
refl 26039
law 26199
subst 26167 26037 25485 26198 26200
subst 26043 26044 25906 26165 26201
* 25901 1
+ 55 26156
= 26203 26204
spec 24995 25897 24996
spec 26205 25485 26206
subst 25903 26039 25906 26202 26207
subst 25903 25906 25828 26036 26208
* 25898 562
* 25901 2017
= 26211 26203
refl 26210
law 26213
subst 26212 562 25485 25806 26214
* 1 2017
= 25422 26216
= 770 1
+ 25897 51
+ 25900 51
= 26220 1
+ 51 5692
+ 1 26222
+ 5 338
+ 51 8
= 26224 26225
spec 34 1 3169
spec 33 51 26227
spec 26226 5692 26228
+ 5692 51
+ 1 26230
+ 10927 51
+ 5 26232
= 26233 8
+ 10927 1
+ 1 10927
= 26235 26236
spec 15 5692 3169
spec 26237 51 26238
refl 26231
law 26240
subst 26234 26230 26222 26239 26241
+ 25900 1
+ 5 26235
= 26243 26244
spec 22 5692 24783
spec 26245 51 26246
subst 26221 26231 26223 26242 26247
subst 26221 26223 25898 26229 26248
s 25897
= 1 26220
+ 25897 0
s 26252
+ 25900 0
s 26254
= 26255 208
add0 25897
law 26257
refl 26253
law 26259
subst 26256 26252 25897 26258 26260
addS 25897 0
law 26262
subst 26221 26253 26250 26261 26263
refl 26219
law 26265
subst 26251 26219 26250 26264 26266
= 770 208
= 672 1
* 25576 1
* 24975 5
= 26271 1
+ 55 360
+ 248 1714
= 26274 1
+ 1 360
+ 5 1714
= 26277 8
refl 26276
law 26279
subst 26278 360 5692 10937 26280
+ 1 1714
= 26274 26282
refl 26273
law 26284
subst 26283 55 1 25357 26285
subst 26275 26276 25897 26281 26286
* 24975 1
+ 55 1716
= 26288 26289
spec 24995 127 24996
spec 26290 1 26291
subst 26272 26273 25897 26287 26292
= 672 64
refl 409
law 26295
subst 26294 267 25576 25777 26296
subst 26269 26270 25897 26293 26297
refl 561
law 26299
subst 26268 409 25897 26298 26300
subst 26218 26250 26219 26267 26301
subst 26218 26219 25898 26249 26302
refl 563
law 26304
subst 26217 561 25898 26303 26305
subst 25896 26210 25899 26215 26306
subst 25896 25899 25828 26209 26307
refl 564
law 26309
subst 25895 563 25828 26308 26310
subst 25424 25829 25434 25894 26311
subst 25424 25434 568 25824 26312
gen 26313
gen 26314
gen 26315
gen 26316
mp 573 25421 26317
intro 26318
imp 542 24229
all 26320
imp 26321 89
all 26322
imp 26323 89
imp 219 26324
all 26325
spec 26325 1 3169
spec 107 1 3169
mp 107 26327 26328
intro 26329
imp 408 24229
all 26331
imp 26332 89
all 26333
imp 26334 89
imp 499 26335
imp 26325 26336
all 26337
imp 266 551
all 26339
imp 26340 89
all 26341
imp 26342 89
imp 112 26343
ind 26325
s 16317
* 26346 1
* 424 0
s 26348
= 26347 26349
imp 26350 89
all 26351
imp 26352 89
imp 266 26353
all 26354
spec 26341 0 3169
spec 196 1 3169
imp 112 201
imp 20476 26358
spec 13332 0 13333
spec 26359 1 26360
mp 266 26361 3169
mp 112 26362 16524
mp 195 26357 26363
intro 26364
dne 26365
intro 26366
gen 26367
mp 26355 26356 26368
intro 26369
intro 26370
mp 26344 26345 26371
spec 23482 5 23483
mp 117 26373 23485
mp 499 26374 3169
mp 219 3169 26375
* 21758 17
s 26377
= 24239 26378
imp 26379 89
all 26380
imp 26381 89
imp 2510 26382
all 26383
imp 26384 89
all 26385
imp 26386 89
* 504 5
= 26388 24419
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
all 26393
* 618 5
= 26395 24430
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 1985 26402
imp 18575 26403
imp 22974 26404
imp 1571 26405
imp 16307 12832
imp 351 26407
all 26408
* 789 5
s 24455
= 26410 26411
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
imp 499 26418
imp 15440 26419
imp 26409 26420
imp 2662 26421
all 26422
imp 484 1534
imp 351 26424
all 26425
* 21884 5
* 23153 1
s 26428
= 26427 26429
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
all 26434
imp 26435 89
imp 499 26436
imp 495 26437
imp 26426 26438
imp 2649 26439
all 26440
all 26441
spec 520 127 3169
spec 26442 17 26443
spec 26423 17 26444
spec 26406 5 26445
mp 480 26446 3169
mp 491 26447 3169
mp 15342 26448 18612
mp 1786 26449 3169
* 24563 17
s 26451
= 24591 26452
imp 26453 89
all 26454
imp 26455 89
imp 1034 26456
all 26457
imp 26458 89
all 26459
imp 26460 89
* 23239 1
* 23270 17
s 26463
= 26462 26464
imp 26465 89
all 26466
imp 26467 89
imp 904 26468
all 26469
imp 26470 89
all 26471
imp 26472 89
* 142 26452
+ 26474 17
* 24563 26475
s 26476
= 24591 26477
imp 26478 89
all 26479
imp 26480 89
imp 1034 26481
all 26482
* 17 24419
+ 26484 1
spec 26471 26485 3169
* 21884 1
= 26487 5
imp 26488 89
all 26489
imp 26490 89
s 24666
* 24287 26492
* 127 26492
+ 26494 5
* 21758 26495
s 26496
= 1 26477
* 24563 1
s 26499
* 142 26500
+ 26501 1
* 24563 26502
s 26503
* 24565 26500
= 26504 26505
* 23270 1
s 26507
* 5 26508
+ 26509 1
* 23270 26510
s 26511
* 23270 5
s 26513
* 26514 26508
= 26512 26515
all 26516
spec 530 21758 3169
spec 26517 127 26518
spec 26506 5 26519
refl 26497
law 26521
subst 26498 26497 26493 26520 26522
imp 1103 89
* 24565 26452
= 24591 26525
imp 26526 89
all 26527
imp 26528 89
* 23270 274
s 26530
= 26487 26531
imp 26532 89
all 26533
imp 26534 89
* 26531 5
= 26487 26536
imp 26537 89
all 26538
imp 26539 89
imp 26535 26540
= 24515 17
imp 26542 89
all 26543
imp 26544 89
= 24515 69
imp 26546 89
all 26547
imp 26548 89
imp 26545 26549
all 26550
* 208 616
s 26552
spec 371 26553 3169
spec 26551 24287 26554
spec 26541 26492 26555
= 26462 26531
imp 26557 89
all 26558
imp 26559 89
imp 839 26560
spec 26561 1 3169
spec 224 142 13429
spec 373 142 13431
mp 1034 26564 3169
mp 17877 26563 26565
mp 26524 26566 3169
mp 928 26562 26567
mp 24595 26556 26568
mp 26529 3169 26569
intro 26570
* 23270 127
s 26572
* 26531 26573
= 26462 26574
imp 26575 89
all 26576
imp 26577 89
subst 2235 1 142 3169 5424
* 900 794
s 26580
* 26581 1
= 26582 5
imp 26583 89
all 26584
imp 26585 89
* 26492 24287
= 1 26525
* 24565 1
* 1 24565
= 26589 26590
spec 66 24287 3169
spec 26591 26492 26592
refl 26493
law 26594
subst 26588 26493 26587 26593 26595
* 667 623
s 26597
* 26598 1
= 26599 26452
imp 26600 89
all 26601
imp 26602 89
= 26582 26573
imp 26604 89
all 26605
imp 26606 89
* 26573 5
= 26582 26608
imp 26609 89
all 26610
imp 26611 89
imp 26607 26612
* 2650 1068
s 26614
* 26615 1
= 26616 17
imp 26617 89
all 26618
imp 26619 89
= 26616 69
imp 26621 89
all 26622
imp 26623 89
imp 26620 26624
all 26625
* 665 616
s 26627
spec 371 26628 3169
spec 26626 26492 26629
spec 26613 24287 26630
* 26628 17
= 26632 26492
spec 26601 17 3169
mp 26633 26634 3169
intro 26635
mp 26603 26631 26636
subst 26586 26587 26493 26596 26637
subst 26578 142 1 26579 26638
mp 26529 3169 26639
intro 26640
mp 26524 26571 26641
intro 26642
dne 26643
subst 26491 26493 26497 26523 26644
intro 26645
gen 26646
mp 26483 26486 26647
intro 26648
mp 26473 3169 26649
intro 26650
gen 26651
mp 26391 3169 26652
intro 26653
dne 26654
mp 26461 3169 26655
intro 26656
gen 26657
mp 26394 26450 26658
intro 26659
dne 26660
mp 26387 3169 26661
intro 26662
gen 26663
mp 26323 26376 26664
intro 26665
dne 26666
intro 26667
intro 26668
gen 26669
mp 26338 26372 26670
mp 26326 26330 26671
intro 26672
intro 26673
gen 26674
gen 26675
mp 560 26319 26676
intro 26677
* 17 21817
+ 26679 5
* 127 26680
s 26681
= 26682 1
* 5 1158
* 1 26684
+ 5668 5815
+ 26685 26686
+ 51 26687
s 469
* 26689 21817
= 1 26690
= 26690 1
+ 51 5815
+ 51 5668
* 26693 26694
+ 51 2158
+ 51 5670
* 26696 26697
= 26698 1
+ 26685 5815
+ 26694 26700
* 5 25427
+ 26702 2158
+ 26697 26703
= 26704 1
+ 5668 26700
+ 51 26706
+ 5670 26703
+ 51 26708
= 26709 338
+ 26702 1
+ 5670 26711
+ 5670 1
+ 26702 26713
= 26712 26714
+ 2153 8
+ 2153 1
+ 5 26717
= 26716 26718
all 26719
spec 34 5668 3169
spec 26720 26685 26721
spec 26715 5815 26722
refl 26707
law 26724
subst 26710 26706 26687 26723 26725
+ 26697 1
+ 51 26713
= 26727 26728
+ 24991 1
= 26730 26225
all 26731
spec 23 51 3169
spec 26732 5668 26733
spec 26729 26700 26734
subst 26705 26707 26688 26726 26735
* 51 26694
* 5815 26694
+ 26737 26738
* 51 26697
* 2158 26697
+ 26740 26741
= 26742 1
+ 26694 26738
+ 26697 26741
= 26745 26727
= 26741 1
+ 5815 26685
+ 2158 1
+ 1 2158
= 26749 26750
spec 15 5815 3169
spec 26751 26685 26752
* 5815 5668
+ 25712 26754
* 2158 51
* 2158 5670
+ 26756 26757
= 26758 1
+ 5815 26754
+ 2158 26757
= 26761 26749
= 26757 1
* 1 1158
* 5 26764
* 5 25426
* 17 26766
= 26767 1
* 64 1158
spec 11248 1158 11249
* 59 1158
* 69 25426
* 1 25426
= 26772 26773
refl 26771
law 26775
subst 26774 59 64 11097 26776
= 1 26772
spec 84 1158 11259
subst 26778 26771 26765 26779 26776
subst 26768 26771 26769 26777 26780
subst 26768 26769 26685 26770 26781
* 17 5668
* 5 26783
* 127 5670
* 17 26785
= 26786 70
= 26785 1
* 5668 17
spec 5739 17 5740
* 70 17
* 163 127
= 26792 5692
refl 26791
law 26794
subst 26793 70 5668 5715 26795
= 1 26792
spec 5750 17 5756
subst 26797 26791 26783 26798 26795
subst 26788 26791 26789 26796 26799
subst 26788 26789 26764 26790 26800
refl 26784
law 26802
subst 26787 26783 26764 26801 26803
spec 5819 5668 5822
subst 26763 26784 26765 26804 26805
subst 26763 26765 26685 26782 26806
refl 26760
law 26808
subst 26762 26754 26685 26807 26809
+ 1 26757
= 26758 26811
spec 53 5815 3169
refl 26755
law 26814
subst 26812 25712 5815 26813 26815
subst 26759 26760 26748 26810 26816
* 2158 338
+ 26756 5817
= 26818 26819
* 1810 8
+ 15144 11284
= 26821 26822
all 26823
spec 74 5815 3169
spec 26824 51 26825
spec 26820 5668 26826
subst 26747 26755 26748 26817 26827
subst 26747 26748 26700 26753 26828
refl 26744
law 26830
subst 26746 26738 26700 26829 26831
+ 1 26741
= 26742 26833
= 26740 1
* 51 5668
+ 6331 26836
* 51 5670
+ 6331 26838
= 26839 1
+ 51 26836
+ 51 26838
= 26842 338
spec 56 5668 3169
refl 26841
law 26845
subst 26843 26836 5668 26844 26846
+ 1 26838
= 26839 26848
refl 26837
law 26850
subst 26849 6331 51 6356 26851
subst 26840 26841 26694 26847 26852
* 51 338
+ 6331 55
= 26854 26855
spec 26194 51 26195
spec 26856 5668 26857
subst 26835 26837 26694 26853 26858
refl 26739
law 26860
subst 26834 26737 26694 26859 26861
subst 26743 26744 26701 26832 26862
* 26696 1
+ 55 5817
= 26864 26865
spec 24995 5815 24996
spec 26866 26694 26867
subst 26699 26739 26701 26863 26868
subst 26699 26701 26688 26736 26869
* 26693 522
* 26696 21817
= 26872 26864
= 21817 1
+ 5668 51
+ 1 5670
= 26713 26876
spec 15 5668 3169
spec 26877 51 26878
s 5668
+ 5670 51
= 1 26881
= 26881 1
+ 5668 0
s 26884
+ 5670 0
s 26886
= 26887 208
add0 5668
law 26889
refl 26885
law 26891
subst 26888 26884 5668 26890 26892
addS 5668 0
law 26894
subst 26883 26885 26880 26893 26895
refl 26875
law 26897
subst 26882 26875 26880 26896 26898
= 21817 208
refl 522
law 26901
subst 26900 70 5668 5715 26902
subst 26874 26880 26875 26899 26903
subst 26874 26875 26694 26879 26904
refl 26871
law 26906
subst 26873 522 26694 26905 26907
* 1 21817
= 26690 26909
= 26689 1
+ 5815 51
spec 26751 51 26752
s 5815
+ 2158 51
= 1 26915
= 26915 1
+ 5815 0
s 26918
+ 2158 0
s 26920
= 26921 208
add0 5815
law 26923
refl 26919
law 26925
subst 26922 26918 5815 26924 26926
addS 5815 0
law 26928
subst 26917 26919 26914 26927 26929
refl 26912
law 26931
subst 26916 26912 26914 26930 26932
= 26689 208
refl 293
law 26935
subst 26934 69 5815 5827 26936
subst 26911 26914 26912 26933 26937
subst 26911 26912 26693 26913 26938
refl 527
law 26940
subst 26910 293 26693 26939 26941
subst 26692 26871 26695 26908 26942
subst 26692 26695 26688 26870 26943
subst 26691 527 26688 26944 26941
+ 26687 51
+ 5670 2158
+ 26702 26947
+ 26948 51
= 26949 1
+ 51 26686
+ 26685 26951
+ 26702 338
+ 51 26711
= 26953 26954
* 17 25448
+ 26956 8
+ 26956 1
+ 5 26958
= 26957 26959
all 26960
spec 34 26685 3169
spec 26961 51 26962
spec 26955 26686 26963
+ 26686 51
+ 26685 26965
+ 26947 51
+ 26702 26967
= 26968 26711
= 26967 1
+ 5668 26693
+ 5670 338
= 26972 26728
spec 26720 51 26721
spec 26973 5815 26974
+ 5668 26912
+ 5670 26915
= 26977 26713
refl 26976
law 26979
subst 26978 26912 26693 26913 26980
+ 26947 1
+ 5670 26749
= 26982 26983
+ 2153 5
+ 26985 1
= 26986 26716
all 26987
spec 23 5668 3169
spec 26988 5815 26989
spec 26984 51 26990
subst 26970 26976 26971 26981 26991
subst 26970 26971 26951 26975 26992
refl 26966
law 26994
subst 26969 26965 26951 26993 26995
+ 26948 1
+ 26702 26982
= 26997 26998
+ 26956 5
+ 27000 1
= 27001 26957
all 27002
spec 23 26685 3169
spec 27003 26686 27004
spec 26999 51 27005
subst 26950 26966 26952 26996 27006
subst 26950 26952 26688 26964 27007
s 26687
= 1 26949
+ 26687 0
s 27011
+ 26948 0
s 27013
= 27014 208
add0 26687
law 27016
refl 27012
law 27018
subst 27015 27011 26687 27017 27019
addS 26687 0
law 27021
subst 26950 27012 27009 27020 27022
refl 26946
law 27024
subst 27010 26946 27009 27023 27025
= 26682 208
= 26681 1
* 1 5815
+ 27029 5
+ 1 27030
* 17 27031
* 5 2158
+ 27033 17
+ 5 27034
* 127 27035
= 27036 1
* 17 27030
+ 70 27038
* 127 27034
+ 163 27040
= 27041 1
+ 5668 27038
+ 5670 27040
= 27044 26713
= 27040 1
* 17 27029
+ 27047 69
* 127 27033
+ 27049 469
= 27050 1
+ 26685 69
+ 26702 469
= 27053 26711
refl 27052
law 27055
subst 27054 69 5815 5827 27056
+ 1 469
= 27050 27058
= 27049 1
* 17 5815
* 1 27061
* 5 26094
= 27063 59
= 26094 1
* 5815 17
spec 5819 17 5822
* 69 17
= 26100 5692
refl 27068
law 27070
subst 27069 69 5815 5827 27071
= 1 26100
spec 5833 17 5834
subst 27073 27068 27061 27074 27071
subst 27065 27068 27066 27072 27075
subst 27065 27066 26684 27067 27076
refl 27062
law 27078
subst 27064 27061 26684 27077 27079
* 5668 5815
spec 5739 5815 5740
* 70 5815
* 163 2158
= 27084 15216
refl 27083
law 27086
subst 27085 70 5668 5715 27087
= 1 27084
spec 5750 5815 5756
subst 27089 27083 27047 27090 27087
subst 27060 27083 27081 27088 27091
subst 27060 27081 27062 27082 27092
subst 27060 27062 26685 27080 27093
refl 27048
law 27095
subst 27059 27047 26685 27094 27096
subst 27051 27052 26700 27057 27097
+ 27033 1
* 127 27099
+ 27049 360
= 27100 27101
spec 5771 27029 5772
spec 27102 5 27103
subst 27046 27048 26700 27098 27104
refl 27043
law 27106
subst 27045 27038 26700 27105 27107
+ 1 27040
= 27041 27109
refl 27039
law 27111
subst 27110 70 5668 5715 27112
subst 27042 27043 26706 27108 27113
spec 18054 27030 18055
subst 27037 27039 26706 27114 27115
subst 27037 26706 26687 26723 27116
= 26681 360
= 26680 1
+ 27030 1
+ 27034 5
= 27121 1
+ 27029 13
+ 27033 8
+ 5 27099
= 27124 27125
* 17 1810
+ 27127 8
+ 27127 1
+ 5 27129
= 27128 27130
all 27131
spec 34 27029 3169
spec 27132 1 27133
spec 27126 5 27134
+ 27029 8
+ 27033 18
= 27137 27099
refl 27136
law 27139
subst 27138 8 13 19206 27140
+ 27034 1
+ 27033 25
= 27142 27143
+ 27127 5
+ 27145 1
= 27146 27128
all 27147
spec 23 27029 3169
spec 27148 5 27149
spec 27144 1 27150
subst 27122 27136 27123 27141 27151
subst 27122 27123 27031 27135 27152
= 26680 13
= 26679 1
* 5 26694
* 17 26697
= 27157 1
+ 5 27029
spec 15934 27029 15935
* 5 5668
+ 24833 27161
* 17 5670
+ 14673 27163
= 27164 1
+ 5 27161
+ 17 27163
= 27167 25
= 27163 1
* 64 17
spec 11248 17 11249
* 59 17
* 69 127
= 27173 5692
refl 27172
law 27175
subst 27174 59 64 11097 27176
= 1 27173
spec 84 17 11259
subst 27178 27172 27161 27179 27176
subst 27169 27172 27170 27177 27180
subst 27169 27170 27029 27171 27181
refl 27166
law 27183
subst 27168 27161 27029 27182 27184
+ 1 27163
= 27164 27186
refl 27162
law 27188
subst 27187 24833 5 24855 27189
subst 27165 27166 27159 27185 27190
spec 24862 5668 24863
subst 27158 27162 27159 27191 27192
subst 27158 27159 27030 27160 27193
= 26679 70
refl 523
law 27196
subst 27195 522 26694 26905 27197
subst 27155 27156 27030 27194 27198
refl 524
law 27200
subst 27154 523 27030 27199 27201
subst 27119 27120 27031 27153 27202
refl 525
law 27204
subst 27118 524 27031 27203 27205
subst 27028 27032 26687 27117 27206
refl 526
law 27208
subst 27027 525 26687 27207 27209
subst 26683 27009 26946 27026 27210
subst 26683 26946 26688 27008 27211
subst 26683 26688 527 26945 27212
gen 27213
gen 27214
gen 27215
mp 531 26678 27216
intro 27217
* 20001 5
* 26628 1
s 27220
= 27219 27221
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
= 58 274
imp 27229 89
all 27230
spec 22973 208 3169
spec 342 1 3169
mp 342 27232 27233
imp 17868 89
spec 13329 127 13334
+ 208 5
= 27237 17
spec 540 5 3169
+ 6 17
= 27240 1
+ 51 13
+ 183 5
= 1 27243
= 27243 1
+ 51 17
+ 27246 5
= 27247 1
+ 51 18
= 27249 338
refl 26225
law 27251
subst 27250 8 13 19206 27252
+ 27246 1
+ 51 25
= 27254 27255
spec 26732 5 26733
spec 27256 1 27257
subst 27248 26225 27242 27253 27258
= 27243 13
= 183 1
+ 5 51
spec 15934 51 15935
+ 17 51
= 1 27264
= 27264 1
s 18748
s 18633
= 27268 208
refl 27267
law 27270
subst 27269 18748 5 18751 27271
addS 5 0
law 27273
subst 27266 27267 6 27272 27274
refl 27262
law 27276
subst 27265 27262 6 27275 27277
subst 27261 27262 24991 27263 27278
refl 7
law 27280
subst 27260 6 24991 27279 27281
subst 27245 26730 27242 27259 27282
subst 27244 7 27242 27283 27281
+ 338 5
spec 26732 1 26733
spec 26731 5 27286
= 27240 42
= 6 1
+ 1 51
spec 15 1 3169
spec 14 51 27291
= 1 27262
= 27262 1
+ 1 0
s 27295
= 27267 208
add0 1
law 27298
refl 27296
law 27300
subst 27297 27295 1 27299 27301
addS 1 0
law 27303
subst 27294 27296 208 27302 27304
refl 27290
law 27306
subst 27293 27290 208 27305 27307
subst 27289 27290 338 27292 27308
refl 27237
law 27310
subst 27288 208 338 27309 27311
subst 27241 27285 27242 27287 27312
subst 27241 27242 7 27284 27313
subst 27241 7 17 3169 27314
mp 27238 27239 27315
intro 27316
mp 542 27236 27317
mp 27235 27318 3169
mp 1985 27234 27319
* 21851 5
s 26599
= 27321 27322
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
* 20001 1
* 20000 20000
* 20000 27331
s 27332
= 27330 27333
imp 27334 89
all 27335
= 338 20000
imp 27337 89
all 27338
imp 27339 89
spec 467 500 3169
= 338 672
imp 27342 89
all 27343
imp 27344 89
imp 351 27345
imp 16251 27346
spec 358 183 3169
spec 27347 274 27348
mp 16247 27349 24397
mp 2662 27350 3169
mp 27340 27341 27351
* 667 794
s 27353
* 27354 5
s 26582
= 27355 27356
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
all 27361
imp 27362 89
* 665 17
* 665 21850
* 27364 27365
+ 27366 5
* 21851 27367
= 27368 27322
imp 27369 89
all 27370
imp 27371 89
* 267 20000
* 16343 27373
+ 27374 1
spec 27361 27375 3169
* 20001 27375
* 26628 27374
s 27378
= 27377 27379
spec 27370 27374 3169
= 27368 1
* 20001 27374
+ 27383 27330
* 21851 27366
+ 27385 27321
= 27386 1
+ 27383 27333
* 21850 21850
* 21850 27389
s 27390
+ 27385 27391
= 27392 1
* 617 27374
s 27394
+ 27383 27395
* 20057 27366
s 27397
+ 27385 27398
= 27399 1
+ 20001 617
* 27401 27374
s 27402
+ 21851 20057
* 27404 27366
s 27405
* 1 27366
s 27407
= 27406 27408
= 1 26598
= 26598 1
+ 267 183
* 27412 616
s 27413
+ 665 267
* 27415 623
s 27416
= 27417 1
+ 20000 617
s 27419
= 1 27404
+ 21851 1
+ 21850 1
s 27423
= 27422 27424
spec 11 20000 3169
spec 27425 617 27426
refl 27401
law 27428
subst 27421 27401 27420 27427 27429
= 27417 208
* 27415 1
+ 675 409
= 27432 27433
+ 667 5
* 27435 1
+ 23685 59
= 27436 27437
all 27438
spec 80 267 3169
spec 27439 183 27440
spec 27434 616 27441
refl 27414
law 27443
subst 27431 27413 27419 27442 27444
subst 27418 27420 27401 27430 27445
s 10978
= 26598 27447
+ 267 17
s 27449
= 1 27415
addS 267 17
law 27452
refl 27412
law 27454
subst 27451 27412 27450 27453 27455
= 667 208
+ 665 127
= 1 27458
refl 27449
law 27460
subst 27459 27449 142 3169 27461
refl 665
law 27463
subst 27457 142 27449 27462 27464
subst 25002 27450 27412 27456 27465
refl 26628
law 27467
subst 27448 665 27412 27466 27468
subst 27411 27414 27401 27446 27469
subst 27410 26628 27401 27470 27468
refl 27403
law 27472
subst 27409 27401 26628 27471 27473
+ 27383 27394
s 27475
+ 27385 27397
s 27477
= 27478 208
= 1 27405
* 27404 1
* 21851 1
* 20057 1
+ 27482 27483
= 27481 27484
+ 27354 5
* 27486 1
* 27354 1
+ 27488 59
= 27487 27489
all 27490
spec 80 20001 3169
spec 27491 617 27492
spec 27485 27374 27493
refl 27402
law 27495
subst 27480 27402 27475 27494 27496
refl 27476
law 27498
subst 27479 27475 27402 27497 27499
addS 27383 27394
law 27501
subst 27400 27476 27403 27500 27502
subst 27400 27403 27379 27474 27503
+ 27385 208
= 27392 27505
= 1 27397
= 27397 1
* 183 16343
* 616 27373
* 27509 27510
* 623 27365
* 1 27512
= 27513 27390
* 267 27364
= 1 27515
= 27515 1
* 267 16329
* 267 17
* 665 27519
= 27520 675
refl 27518
law 27522
subst 27521 16329 616 3169 27523
+ 27033 5670
+ 5815 27525
+ 5 27526
= 1 27520
= 27520 1
+ 5 5815
* 25576 27530
* 24975 25429
= 27532 1
+ 27530 27525
+ 25429 1
+ 17 26749
= 27535 27536
spec 24742 5815 24743
spec 27537 27525 27538
* 51 27530
* 127 27530
+ 27540 27541
* 51 25429
* 142 25429
+ 27543 27544
= 27545 1
+ 27530 27541
+ 25429 27544
= 27548 27535
= 27544 1
+ 5670 27033
+ 1 2153
= 26717 27552
spec 15 5670 3169
spec 27553 27033 27554
* 127 5815
+ 163 27556
* 142 2158
+ 161 27558
= 27559 1
+ 5670 27556
+ 2153 27558
= 27562 26717
= 27558 1
* 5 469
* 17 881
= 27566 70
refl 27565
law 27568
subst 27567 469 2158 11216 27569
* 5670 17
spec 10901 17 10902
* 163 17
* 161 127
= 27574 5692
refl 27573
law 27576
subst 27575 163 5670 10911 27577
= 1 27574
spec 10917 17 10918
subst 27579 27573 27556 27580 27577
subst 27564 27573 27571 27578 27581
subst 27564 27571 27565 27572 27582
subst 27564 27565 27033 27570 27583
refl 27561
law 27585
subst 27563 27556 27033 27584 27586
+ 1 27558
= 27559 27588
refl 27557
law 27590
subst 27589 163 5670 10911 27591
subst 27560 27561 27551 27587 27592
* 142 25
+ 161 1716
= 27594 27595
* 274 8
+ 1688 1691
= 27597 27598
all 27599
spec 74 127 3169
spec 27600 5 27601
spec 27596 5815 27602
subst 27550 27557 27551 27593 27603
subst 27550 27551 27525 27555 27604
refl 27547
law 27606
subst 27549 27541 27525 27605 27607
+ 1 27544
= 27545 27609
= 27543 1
* 51 5815
+ 248 27612
+ 6302 26169
= 27614 1
+ 5 27612
+ 17 26169
= 27617 25
spec 56 5815 3169
refl 27616
law 27620
subst 27618 27612 5815 27619 27621
+ 1 26169
= 27614 27623
refl 27613
law 27625
subst 27624 248 5 26183 27626
subst 27615 27616 27530 27622 27627
spec 26190 5815 26196
subst 27611 27613 27530 27628 27629
refl 27542
law 27631
subst 27610 27540 27530 27630 27632
subst 27546 27547 27534 27608 27633
spec 26290 27530 26291
subst 27533 27542 27534 27634 27635
subst 27533 27534 27527 27539 27636
* 25576 16329
* 24975 27519
= 27639 26288
= 27519 1
* 27246 5
* 25576 17
= 27643 1
+ 248 69
+ 6302 469
= 27646 1
+ 5 69
+ 17 469
= 27649 25
refl 27648
law 27651
subst 27650 69 5815 5827 27652
= 27646 27058
refl 27645
law 27655
subst 27654 248 5 26183 27656
subst 27647 27648 27530 27653 27657
= 26270 26273
spec 24995 17 24996
spec 27659 5 27660
subst 27644 27645 27530 27658 27661
= 27519 5668
= 267 1
spec 17286 51 17287
= 1 25762
= 25762 1
= 25766 208
refl 27268
law 27669
subst 27668 18633 17 18642 27670
addS 17 0
law 27672
subst 27667 27268 183 27671 27673
refl 27264
law 27675
subst 27666 27264 183 27674 27676
subst 27664 27264 27246 27665 27677
refl 16329
law 27679
subst 27663 183 27246 27678 27680
subst 27641 27642 27530 27662 27681
refl 27638
law 27683
subst 27640 16329 27530 27682 27684
* 1 27519
= 27520 27686
subst 27687 267 25576 25777 27523
subst 27529 27638 27531 27685 27688
subst 27529 27531 27527 27637 27689
subst 27528 27518 27527 27690 27523
+ 5 5670
* 27246 27692
+ 17 2153
* 25576 27694
= 27695 1
+ 5815 27033
+ 27692 27697
+ 2158 27127
+ 27694 27699
= 27700 1
+ 5670 27697
+ 5 27702
+ 2153 27699
+ 17 27704
= 27705 25
= 27704 1
+ 5815 27551
+ 2153 27127
+ 2158 27709
= 27710 26749
refl 27708
law 27712
subst 27711 27551 27525 27555 27713
+ 2153 26749
+ 2158 26717
= 27715 27716
+ 1807 8
+ 5 5866
= 27718 27719
all 27720
spec 34 5670 3169
spec 27721 5815 27722
spec 27717 27033 27723
subst 27707 27708 27526 27714 27724
refl 27703
law 27726
subst 27706 27702 27526 27725 27727
+ 27694 1
+ 17 26717
= 27729 27730
spec 24742 5670 24743
spec 27731 27697 27732
subst 27701 27703 27527 27728 27733
* 51 27692
* 17 27692
+ 27735 27736
* 51 27694
* 127 27694
+ 27738 27739
= 27740 1
+ 27692 27736
+ 27694 27739
= 27743 27729
= 27739 1
+ 69 27163
* 127 2153
+ 469 27747
= 27748 1
+ 5815 27163
+ 2158 27747
= 27751 26749
= 27747 1
* 5815 127
spec 5819 127 5822
* 469 142
= 27756 10908
refl 27173
law 27758
subst 27757 69 5815 5827 27759
= 1 27756
spec 5833 127 5834
subst 27761 27173 27163 27762 27759
subst 27753 27173 27754 27760 27763
subst 27753 27754 27033 27755 27764
refl 27750
law 27766
subst 27752 27163 27033 27765 27767
+ 1 27747
= 27748 27769
refl 27746
law 27771
subst 27770 69 5815 5827 27772
subst 27749 27750 27697 27768 27773
* 127 25
+ 469 360
= 27775 27776
spec 5771 5 5772
spec 27777 5670 27778
subst 27745 27746 27697 27774 27779
refl 27742
law 27781
subst 27744 27736 27697 27780 27782
+ 1 27739
= 27740 27784
= 27738 1
+ 248 26838
* 51 2153
+ 6302 27788
= 27789 1
+ 5 26838
+ 17 27788
= 27792 25
spec 56 5670 3169
refl 27791
law 27795
subst 27793 26838 5670 27794 27796
+ 1 27788
= 27789 27798
refl 27787
law 27800
subst 27799 248 5 26183 27801
subst 27790 27791 27692 27797 27802
spec 26190 5670 26196
subst 27786 27787 27692 27803 27804
refl 27737
law 27806
subst 27785 27735 27692 27805 27807
subst 27741 27742 27698 27783 27808
spec 27659 27692 27660
subst 27696 27737 27698 27809 27810
subst 27696 27698 27527 27734 27811
* 27246 16343
* 25576 27364
= 27814 26270
= 27364 1
* 25576 5
* 24975 17
= 27818 1
+ 248 163
+ 6302 161
= 27821 1
+ 5 163
+ 17 161
= 27824 25
refl 27823
law 27826
subst 27825 163 5670 10911 27827
+ 1 161
= 27821 27829
refl 27820
law 27831
subst 27830 248 5 26183 27832
subst 27822 27823 27692 27828 27833
spec 26290 5 26291
subst 27819 27820 27692 27834 27835
= 27364 5668
refl 16343
law 27838
subst 27837 267 25576 25777 27839
subst 27816 27817 27692 27836 27840
refl 27813
law 27842
subst 27815 16343 27692 27841 27843
* 1 27364
= 27515 27845
refl 27509
law 27847
subst 27846 183 27246 27678 27848
subst 27517 27813 27693 27844 27849
subst 27517 27693 27527 27812 27850
subst 27517 27527 27518 27691 27851
subst 27517 27518 20000 27524 27852
subst 27516 27509 20000 27853 27848
* 21850 1
= 27855 27390
= 1 27512
= 27512 1
* 616 267
* 27859 20000
* 623 665
* 27861 21850
* 1 21850
= 27862 27863
spec 10979 267 10980
refl 27860
law 27866
subst 27864 27859 20000 27865 27867
= 1 27862
* 27861 1
* 623 675
= 27870 27871
spec 10991 267 10992
spec 27872 20000 27873
subst 27869 27860 27510 27874 27867
subst 27858 27860 27331 27868 27875
refl 27510
law 27877
subst 27857 27510 27331 27876 27878
refl 27332
law 27880
subst 27856 27331 27510 27879 27881
subst 27514 20000 27509 27854 27882
* 27364 1
* 20057 27884
* 27515 2451
= 27885 27886
* 24472 59
* 672 1558
= 27888 27889
all 27890
* 23682 59
* 821 70
= 27892 27893
all 27894
all 27895
spec 475 183 3169
spec 27896 616 27897
spec 27891 16343 27898
spec 27887 27373 27899
subst 27508 27511 27332 27883 27900
refl 27394
law 27902
subst 27507 27394 27332 27901 27903
refl 27388
law 27905
subst 27506 27332 27394 27904 27906
subst 27393 27396 27379 27504 27907
+ 27385 1
= 27386 27909
refl 27384
law 27911
subst 27910 27330 27333 3169 27912
subst 27387 27388 27379 27908 27913
+ 27366 1
* 21851 27915
+ 27385 27482
= 27916 27917
* 27354 8
+ 27355 27488
= 27919 27920
all 27921
spec 74 20001 3169
spec 27922 27374 27923
spec 27918 1 27924
subst 27382 27384 27379 27914 27925
mp 27380 27381 27926
intro 27927
mp 27372 27376 27928
intro 27929
mp 27363 3169 27930
intro 27931
gen 27932
mp 27336 27352 27933
intro 27934
dne 27935
mp 27329 3169 27936
intro 27937
gen 27938
mp 27231 27320 27939
intro 27940
dne 27941
mp 27228 3169 27942
intro 27943
gen 27944
mp 498 3169 27945
intro 27946
dne 27947
intro 27948
intro 27949
intro 27950
intro 27951
gen 27952
gen 27953
gen 27954
gen 27955
mp 521 27218 27956
intro 27957
* 881 69
= 27959 1
* 127 83
* 127 69
* 142 27962
= 27963 1
* 127 11247
* 161 163
= 1 27966
spec 10917 70 10918
refl 471
law 27969
subst 27967 471 27965 27968 27970
= 27963 1716
= 27962 1
* 17 163
= 1 27974
= 27974 1
= 27974 70
refl 11247
law 27978
subst 27977 70 5668 5715 27979
subst 27976 27161 27029 27182 27980
subst 27975 11247 27029 27981 27979
* 17 64
= 27556 1
= 27565 59
refl 11101
law 27986
subst 27985 69 5815 5827 27987
spec 5739 5 5740
* 70 5
= 27573 5668
refl 27990
law 27992
subst 27991 70 5668 5715 27993
= 1 27573
spec 5750 5 5756
subst 27995 27990 27983 27996 27993
subst 27984 27990 6156 27994 27997
subst 27984 6156 11101 27989 27998
subst 27984 11101 27029 27988 27999
= 27962 360
refl 83
law 28002
subst 28001 59 64 11097 28003
subst 27973 27983 27029 28000 28004
subst 27973 27029 11247 27982 28005
refl 27961
law 28007
subst 27972 83 11247 28006 28008
subst 27964 27965 471 27971 28009
spec 11298 59 11299
subst 27960 27961 471 28010 28011
gen 28012
gen 28013
gen 28014
gen 28015
mp 476 27958 28016
intro 28017
* 17 1158
s 28019
= 16332 28020
imp 28021 89
all 28022
imp 28023 89
s 59
* 6 28025
= 28026 462
spec 28022 28025 3169
s 64
* 208 28029
* 1 1
* 1 28031
s 28032
= 28030 28033
s 6
* 6 5
s 28036
* 28035 28037
= 28038 1
+ 28031 28032
+ 28031 28040
+ 28031 28041
+ 1 28042
+ 1 28043
+ 1 28044
+ 51 28045
+ 51 28046
* 208 208
* 208 28048
s 28049
* 6 6
* 6 28051
s 28052
= 1 28053
= 28053 1
+ 28046 51
+ 460 461
+ 460 28057
+ 460 28058
+ 5 28059
+ 5 28060
+ 5 28061
+ 51 28062
+ 28063 51
= 28064 1
+ 28045 51
+ 51 28066
+ 28062 51
+ 51 28068
= 28069 338
= 28068 1
+ 51 28044
+ 1 28072
spec 26226 28044 26228
+ 28044 51
+ 1 28075
+ 28061 51
+ 5 28077
= 28078 8
= 28077 1
+ 51 28043
+ 1 28081
spec 26226 28043 26228
+ 28043 51
+ 1 28084
+ 28060 51
+ 5 28086
= 28087 8
= 28086 1
+ 51 28042
+ 1 28090
spec 26226 28042 26228
+ 28042 51
+ 1 28093
+ 28059 51
+ 5 28095
= 28096 8
= 28095 1
+ 51 28041
+ 28031 28099
+ 460 338
+ 460 1
+ 51 28102
= 28101 28103
+ 1158 8
+ 1158 1
+ 5 28106
= 28105 28107
all 28108
spec 34 28031 3169
spec 28109 51 28110
spec 28104 28041 28111
+ 28041 51
+ 28031 28113
+ 28058 51
+ 460 28115
= 28116 28102
= 28115 1
+ 51 28040
+ 28031 28119
spec 28104 28040 28111
+ 28040 51
+ 28031 28122
+ 28057 51
+ 460 28124
= 28125 28102
= 28124 1
+ 51 28032
+ 28031 28128
spec 28104 28032 28111
+ 28032 51
+ 28031 28131
+ 461 51
+ 460 28133
= 28134 28102
+ 461 1
+ 1 461
= 28136 28137
spec 15 28032 3169
spec 28138 51 28139
refl 28132
law 28141
subst 28135 28131 28128 28140 28142
+ 28057 1
+ 460 28136
= 28144 28145
+ 1158 5
+ 28147 1
= 28148 28105
all 28149
spec 23 28031 3169
spec 28150 28032 28151
spec 28146 51 28152
subst 28127 28132 28129 28143 28153
subst 28127 28129 28119 28130 28154
refl 28123
law 28156
subst 28126 28122 28119 28155 28157
+ 28058 1
+ 460 28144
= 28159 28160
spec 28150 28040 28151
spec 28161 51 28162
subst 28118 28123 28120 28158 28163
subst 28118 28120 28099 28121 28164
refl 28114
law 28166
subst 28117 28113 28099 28165 28167
+ 28059 1
+ 460 28159
= 28169 28170
spec 28150 28041 28151
spec 28171 51 28172
subst 28098 28114 28100 28168 28173
subst 28098 28100 28090 28112 28174
refl 28094
law 28176
subst 28097 28093 28090 28175 28177
+ 28060 1
+ 5 28169
= 28179 28180
spec 22 28042 24783
spec 28181 51 28182
subst 28089 28094 28091 28178 28183
subst 28089 28091 28081 28092 28184
refl 28085
law 28186
subst 28088 28084 28081 28185 28187
+ 28061 1
+ 5 28179
= 28189 28190
spec 22 28043 24783
spec 28191 51 28192
subst 28080 28085 28082 28188 28193
subst 28080 28082 28072 28083 28194
refl 28076
law 28196
subst 28079 28075 28072 28195 28197
+ 28062 1
+ 5 28189
= 28199 28200
spec 22 28044 24783
spec 28201 51 28202
subst 28071 28076 28073 28198 28203
subst 28071 28073 28046 28074 28204
refl 28067
law 28206
subst 28070 28066 28046 28205 28207
+ 28063 1
+ 51 28199
= 28209 28210
spec 26732 28045 26733
spec 28211 51 28212
subst 28065 28067 28047 28208 28213
s 28046
= 1 28064
+ 28046 0
s 28217
+ 28063 0
s 28219
= 28220 208
add0 28046
law 28222
refl 28218
law 28224
subst 28221 28217 28046 28223 28225
addS 28046 0
law 28227
subst 28065 28218 28215 28226 28228
refl 28056
law 28230
subst 28216 28056 28215 28229 28231
= 28053 208
= 28052 1
+ 1 28031
+ 1 28235
+ 51 28236
* 338 28237
+ 5 460
+ 5 28239
+ 51 28240
* 24991 28241
= 28242 1
+ 1 28041
+ 28237 28244
+ 5 28058
+ 28241 28246
= 28247 1
+ 28236 28244
+ 51 28249
+ 28240 28246
+ 51 28251
= 28252 338
= 28251 1
+ 28235 28244
+ 1 28255
+ 28239 28246
+ 5 28257
= 28258 8
= 28257 1
+ 28031 28244
+ 1 28261
+ 460 28246
+ 5 28263
= 28264 8
+ 460 8
+ 5 28102
= 28266 28267
spec 28109 1 28110
spec 28268 28041 28269
refl 28262
law 28271
subst 28265 28261 28043 28270 28272
+ 28239 1
= 28274 28267
spec 22 28031 24783
spec 28275 28244 28276
subst 28260 28262 28044 28273 28277
refl 28256
law 28279
subst 28259 28255 28044 28278 28280
+ 28240 1
+ 5 28274
= 28282 28283
spec 22 28235 24783
spec 28284 28244 28285
subst 28254 28256 28045 28281 28286
refl 28250
law 28288
subst 28253 28249 28045 28287 28289
+ 28241 1
+ 51 28282
= 28291 28292
spec 26732 28236 26733
spec 28293 28244 28294
subst 28248 28250 28046 28290 28295
* 51 28237
* 1 28237
+ 28297 28298
* 51 28241
* 5 28241
+ 28300 28301
= 28302 1
+ 28237 28298
+ 28241 28301
= 28305 28291
= 28301 1
* 1 28236
+ 52 28308
* 5 28240
+ 24833 28310
= 28311 1
+ 1 28308
+ 5 28310
= 28314 8
= 28310 1
* 1 28235
+ 28031 28317
* 5 28239
+ 460 28319
= 28320 28102
* 5 8
+ 460 59
= 28322 28323
spec 73 1 24883
spec 28324 28031 28325
refl 28318
law 28327
subst 28321 28317 28040 28326 28328
spec 28324 28235 28325
subst 28316 28318 28041 28329 28330
refl 28313
law 28332
subst 28315 28308 28041 28331 28333
+ 1 28310
= 28311 28335
refl 28309
law 28337
subst 28336 52 1 24891 28338
subst 28312 28313 28244 28334 28339
spec 24898 28236 24899
subst 28307 28309 28244 28340 28341
refl 28304
law 28343
subst 28306 28298 28244 28342 28344
+ 1 28301
= 28302 28346
= 28300 1
* 51 28236
+ 6331 28349
* 51 28240
+ 6331 28351
= 28352 1
+ 51 28349
+ 51 28351
= 28355 338
= 28351 1
* 51 28235
+ 55 28358
* 51 28239
+ 248 28360
= 28361 1
+ 1 28358
+ 5 28360
= 28364 8
= 28360 1
* 51 28031
+ 55 28367
* 51 460
+ 248 28369
= 28370 1
+ 1 28367
+ 5 28369
= 28373 8
spec 56 28031 3169
refl 28372
law 28376
subst 28374 28367 28031 28375 28377
+ 1 28369
= 28370 28379
refl 28368
law 28381
subst 28380 55 1 25357 28382
subst 28371 28372 28235 28378 28383
spec 26194 1 26195
spec 26193 28031 28385
subst 28366 28368 28235 28384 28386
refl 28363
law 28388
subst 28365 28358 28235 28387 28389
+ 1 28360
= 28361 28391
refl 28359
law 28393
subst 28392 55 1 25357 28394
subst 28362 28363 28236 28390 28395
spec 26193 28235 28385
subst 28357 28359 28236 28396 28397
refl 28354
law 28399
subst 28356 28349 28236 28398 28400
+ 1 28351
= 28352 28402
refl 28350
law 28404
subst 28403 6331 51 6356 28405
subst 28353 28354 28237 28401 28406
spec 26856 28236 26857
subst 28348 28350 28237 28407 28408
refl 28299
law 28410
subst 28347 28297 28237 28409 28411
subst 28303 28304 28245 28345 28412
spec 24995 1 24996
spec 24994 28237 28414
subst 28243 28299 28245 28413 28415
subst 28243 28245 28046 28296 28416
* 338 28048
* 24991 28051
= 28419 24992
= 28051 1
* 338 338
* 24991 24991
= 28423 1
+ 338 28235
spec 26731 28235 27286
* 1 338
+ 26854 28427
* 51 24991
* 5 24991
+ 28429 28430
= 28431 1
+ 338 28427
+ 24991 28430
= 28434 26730
= 28430 1
+ 52 28031
+ 24833 460
+ 1 460
= 28438 28439
refl 28437
law 28441
subst 28440 52 1 24891 28442
spec 24898 1 24899
subst 28436 28437 28235 28443 28444
refl 28433
law 28446
subst 28435 28427 28235 28445 28447
+ 1 28430
= 28431 28449
= 28429 1
+ 6331 248
= 28452 1
+ 51 55
+ 51 248
= 28455 338
refl 28454
law 28457
subst 28456 55 1 25357 28458
+ 1 248
= 28452 28460
refl 26855
law 28462
subst 28461 6331 51 6356 28463
subst 28453 28454 338 28459 28464
spec 26856 1 26857
subst 28451 26855 338 28465 28466
refl 28428
law 28468
subst 28450 26854 338 28467 28469
subst 28432 28433 28425 28448 28470
spec 24994 338 28414
subst 28424 28428 28425 28471 28472
subst 28424 28425 28237 28426 28473
* 338 208
* 24991 6
= 28476 24992
refl 28475
law 28478
subst 28477 208 338 27309 28479
* 1 6
= 28051 28481
refl 28048
law 28483
subst 28482 208 338 27309 28484
subst 28421 28475 28422 28480 28485
subst 28421 28422 28237 28474 28486
refl 28418
law 28488
subst 28420 28048 28237 28487 28489
* 1 28051
= 28052 28491
refl 28049
law 28493
subst 28492 208 338 27309 28494
subst 28234 28418 28238 28490 28495
subst 28234 28238 28046 28417 28496
refl 28050
law 28498
subst 28233 28049 28046 28497 28499
subst 28055 28215 28056 28232 28500
subst 28055 28056 28047 28214 28501
subst 28054 28050 28047 28502 28499
+ 51 338
+ 51 28235
* 28504 28505
+ 51 24991
+ 51 28239
* 28507 28508
= 28509 1
+ 1 28244
+ 51 28511
+ 28505 28512
+ 5 28246
+ 51 28514
+ 28508 28515
= 28516 1
+ 28235 28512
+ 51 28518
+ 28239 28515
+ 51 28520
= 28521 338
= 28520 1
+ 28031 28512
+ 1 28524
+ 460 28515
+ 5 28526
= 28527 8
= 28526 1
+ 28031 28511
+ 51 28530
+ 460 28514
+ 51 28532
= 28533 338
= 28532 1
spec 28268 28244 28269
subst 28535 28262 28044 28273 28536
refl 28531
law 28538
subst 28534 28530 28044 28537 28539
spec 28104 28511 28111
subst 28529 28531 28072 28540 28541
refl 28525
law 28543
subst 28528 28524 28072 28542 28544
spec 28275 28512 28276
subst 28523 28525 28073 28545 28546
subst 28523 28073 28046 28074 28547
refl 28519
law 28549
subst 28522 28518 28046 28548 28550
+ 28508 1
+ 51 28274
= 28552 28553
spec 26732 28235 26733
spec 28554 28512 28555
subst 28517 28519 28047 28551 28556
* 51 28505
* 338 28505
+ 28558 28559
* 51 28508
* 24991 28508
+ 28561 28562
= 28563 1
+ 28505 28559
+ 28508 28562
= 28566 28552
= 28562 1
+ 1 28040
+ 28505 28569
+ 5 28057
+ 28508 28571
= 28572 1
+ 28235 28569
+ 51 28574
+ 28239 28571
+ 51 28576
= 28577 338
= 28576 1
+ 28031 28569
+ 1 28580
+ 460 28571
+ 5 28582
= 28583 8
spec 28268 28040 28269
refl 28581
law 28586
subst 28584 28580 28244 28585 28587
spec 28275 28569 28276
subst 28579 28581 28511 28588 28589
refl 28575
law 28591
subst 28578 28574 28511 28590 28592
spec 28554 28569 28555
subst 28573 28575 28512 28593 28594
* 1 28505
+ 28558 28596
* 5 28508
+ 28561 28598
= 28599 1
+ 28505 28596
+ 28508 28598
= 28602 28552
= 28598 1
+ 52 28317
+ 24833 28319
= 28606 1
+ 1 28317
+ 5 28319
= 28609 8
refl 28608
law 28611
subst 28610 28317 28040 28326 28612
+ 1 28319
= 28606 28614
refl 28605
law 28616
subst 28615 52 1 24891 28617
subst 28607 28608 28569 28613 28618
spec 24898 28235 24899
subst 28604 28605 28569 28619 28620
refl 28601
law 28622
subst 28603 28596 28569 28621 28623
+ 1 28598
= 28599 28625
= 28561 1
+ 6331 28358
+ 6331 28360
= 28629 1
+ 51 28358
+ 51 28360
= 28632 338
refl 28631
law 28634
subst 28633 28358 28235 28387 28635
= 28629 28391
refl 28628
law 28638
subst 28637 6331 51 6356 28639
subst 28630 28631 28505 28636 28640
spec 26856 28235 26857
subst 28627 28628 28505 28641 28642
refl 28597
law 28644
subst 28626 28558 28505 28643 28645
subst 28600 28601 28570 28624 28646
spec 24994 28505 28414
subst 28568 28597 28570 28647 28648
subst 28568 28570 28512 28595 28649
refl 28565
law 28651
subst 28567 28559 28512 28650 28652
+ 1 28562
= 28563 28654
refl 28560
law 28656
subst 28655 28558 28505 28643 28657
subst 28564 28565 28513 28653 28658
* 28507 1
+ 55 24992
= 28660 28661
spec 24995 338 24996
spec 28662 28505 28663
subst 28510 28560 28513 28659 28664
subst 28510 28513 28047 28557 28665
* 208 1
s 28667
* 28504 28668
* 28507 28037
= 28670 28660
= 28037 1
+ 28235 51
+ 28239 51
= 28674 1
+ 51 28031
+ 1 28676
spec 26226 28031 26228
+ 28031 51
+ 1 28679
+ 460 51
+ 5 28681
= 28682 8
= 28102 28439
spec 15 28031 3169
spec 28684 51 28685
refl 28680
law 28687
subst 28683 28679 28676 28686 28688
spec 28275 51 28276
subst 28675 28680 28677 28689 28690
subst 28675 28677 28505 28678 28691
s 28235
= 1 28674
+ 28235 0
s 28695
+ 28239 0
s 28697
= 28698 208
add0 28235
law 28700
refl 28696
law 28702
subst 28699 28695 28235 28701 28703
addS 28235 0
law 28705
subst 28675 28696 28693 28704 28706
refl 28673
law 28708
subst 28694 28673 28693 28707 28709
= 28037 208
= 28036 1
* 338 1
* 24991 5
= 28714 1
+ 55 28031
+ 248 460
= 28717 28439
refl 28716
law 28719
subst 28718 55 1 25357 28720
spec 24994 1 28414
subst 28715 28716 28235 28721 28722
= 28036 64
refl 28667
law 28725
subst 28724 208 338 27309 28726
subst 28712 28713 28235 28723 28727
refl 28668
law 28729
subst 28711 28667 28235 28728 28730
subst 28672 28693 28673 28710 28731
subst 28672 28673 28505 28692 28732
refl 28669
law 28734
subst 28671 28668 28505 28733 28735
* 1 28037
= 28038 28737
s 208
= 28035 1
+ 338 51
+ 24991 51
= 28742 1
+ 51 27290
+ 51 27262
= 28745 338
refl 28744
law 28747
subst 28746 27290 338 27292 28748
spec 26731 51 27286
subst 28743 28744 28504 28749 28750
s 338
= 1 28742
+ 338 0
s 28754
+ 24991 0
s 28756
= 28757 208
add0 338
law 28759
refl 28755
law 28761
subst 28758 28754 338 28760 28762
addS 338 0
law 28764
subst 28743 28755 28752 28763 28765
refl 28741
law 28767
subst 28753 28741 28752 28766 28768
= 28035 208
refl 28739
law 28771
subst 28770 208 338 27309 28772
subst 28740 28752 28741 28769 28773
subst 28740 28741 28504 28751 28774
* 28739 28668
refl 28776
law 28777
subst 28738 28739 28504 28775 28778
subst 28039 28669 28506 28736 28779
subst 28039 28506 28047 28666 28780
subst 28039 28047 28050 28503 28781
subst 28034 208 5 17760 28782
mp 28027 28028 28783
intro 28784
mp 28024 3169 28785
intro 28786
gen 28787
mp 211 17753 28788
intro 28789
dne 28790
intro 28791
gen 28792
mp 468 28018 28793
intro 28794
spec 213 1 3169
mp 207 28796 16593
intro 28797
gen 28798
mp 459 28795 28799
intro 28800
imp 437 89
all 28802
= 23503 17
imp 28804 89
all 28805
imp 28806 89
imp 28807 89
imp 720 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
* 208 5
spec 421 28814 3169
spec 28813 17 28815
imp 728 89
all 28817
imp 28818 89
spec 28817 1 3169
imp 23510 728
* 501 1
+ 28822 5
= 28823 616
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
imp 21490 28828
imp 28829 89
imp 28830 21499
all 28831
= 430 623
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
imp 428 28837
imp 28838 89
= 623 439
imp 28840 89
all 28841
imp 28842 89
imp 28843 89
imp 428 28844
imp 28845 89
imp 28839 28846
all 28847
all 28848
spec 450 127 3169
spec 28849 17 28850
spec 28832 5 28851
spec 28821 1 28852
mp 437 28853 3169
mp 446 28820 28854
intro 28855
mp 28819 3169 28856
intro 28857
gen 28858
mp 28803 28816 28859
intro 28860
dne 28861
gen 28862
gen 28863
gen 28864
mp 457 28801 28865
intro 28866
mp 436 3169 23633
intro 28868
dne 28869
mp 428 3169 28870
mp 434 3169 3169
intro 28872
intro 28873
mp 436 3169 28874
intro 28875
dne 28876
spec 278 1 3169
= 1 23646
subst 28879 430 142 3169 23654
subst 16308 430 439 23655 28880
mp 440 28878 28881
intro 28882
mp 280 3169 28883
intro 28884
gen 28885
mp 433 28877 28886
intro 28887
dne 28888
mp 443 28871 28889
intro 28890
intro 28891
gen 28892
gen 28893
gen 28894
gen 28895
mp 451 28867 28896
intro 28897
= 410 183
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
imp 408 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 420 28908
all 28909
= 17765 0
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
imp 17764 28915
imp 28916 89
imp 28917 89
all 28918
imp 28919 89
ind 420
+ 58 0
= 28922 0
imp 28923 89
all 28924
imp 28925 89
imp 28926 89
imp 342 28927
imp 28928 89
spec 28918 0 3169
mp 342 3169 27233
* 208 0
+ 28932 0
= 28933 0
spec 28924 0 3169
* 6 0
+ 28936 0
= 28937 1
mul0 208
law 28939
add0 28932
law 28941
subst 28938 28932 0 28940 28942
mp 28934 28935 28943
intro 28944
mp 28926 28931 28945
intro 28946
mp 28929 28930 28947
intro 28948
mp 28920 28921 28949
+ 675 5
= 28951 267
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
imp 2510 28956
imp 28957 89
imp 28958 89
all 28959
imp 28960 89
mp 414 3169 3169
intro 28962
intro 28963
mp 416 3169 28964
intro 28965
dne 28966
+ 23685 5
= 28968 665
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
imp 1034 28973
imp 28974 89
imp 28975 89
all 28976
imp 28977 89
= 6 267
imp 28979 89
s 183
+ 28981 1
= 28982 665
imp 28983 89
all 28984
imp 28985 89
+ 675 183
= 28987 267
imp 28988 89
all 28989
imp 28990 89
imp 28991 89
imp 28986 28992
imp 28993 89
spec 28976 6 3169
imp 27261 89
= 21907 5
imp 28997 89
all 28998
imp 28999 89
imp 28996 29000
imp 13307 29001
spec 225 6 3169
spec 29002 267 29003
mp 2506 29004 3169
mp 28980 29005 3169
mp 28986 3169 29006
+ 409 6
= 29008 183
spec 28989 1 3169
+ 672 183
= 29011 1
s 410
s 23676
= 29014 208
refl 29013
law 29016
subst 29015 410 17 3169 29017
addS 409 5
law 29019
subst 29012 29013 183 29018 29020
mp 29009 29010 29021
intro 29022
mp 28991 29007 29023
intro 29024
mp 28994 28995 29025
intro 29026
mp 28978 3169 29027
intro 29028
+ 675 0
= 29030 267
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
imp 16251 29035
imp 29036 89
spec 28976 0 3169
spec 342 127 3169
mp 16251 3169 29039
* 267 208
+ 29041 0
= 29042 183
spec 29032 208 3169
+ 24084 0
= 29045 1
+ 409 267
= 23928 1
+ 64 1
+ 64 183
= 29049 29050
= 1 665
= 1 183
refl 6
law 29054
subst 29053 6 267 3169 29055
refl 267
law 29057
subst 29052 267 6 29056 29058
+ 58 6
refl 29060
law 29061
subst 29051 6 267 29059 29062
subst 29048 29008 183 29021 29063
mulS 267 1
law 29065
add0 29041
law 29067
subst 29046 29041 29047 29066 29068
subst 29046 29047 183 29064 29069
mp 29043 29044 29070
intro 29071
mp 29034 29040 29072
intro 29073
mp 29037 29038 29074
intro 29075
mp 28978 3169 29076
intro 29077
mp 28980 29029 29078
intro 29079
dne 29080
mp 28978 3169 29081
intro 29082
gen 29083
mp 413 28967 29084
intro 29085
dne 29086
intro 29087
mp 416 3169 23819
intro 29089
dne 29090
mp 408 29088 29091
mp 28961 3169 29092
intro 29093
gen 29094
mp 419 3169 29095
intro 29096
dne 29097
intro 29098
gen 29099
mp 28910 28950 29100
gen 29101
mp 422 28898 29102
intro 29103
= 8 267
imp 29105 89
all 29106
imp 29107 89
imp 29108 390
imp 351 29109
all 29110
imp 29111 394
imp 29112 89
imp 29113 89
imp 351 29114
imp 29115 89
imp 29116 89
all 29117
imp 29118 89
imp 402 29119
all 29120
imp 1654 390
imp 351 29122
all 29123
imp 29124 215
imp 29125 89
imp 29126 89
imp 351 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
ind 402
= 59 183
imp 29134 89
all 29135
imp 29136 89
imp 1654 29137
imp 351 29138
all 29139
imp 117 89
imp 29140 29141
imp 29142 89
imp 29143 89
imp 342 29144
imp 29145 89
spec 29130 208 3169
= 338 0
imp 29148 89
all 29149
imp 29150 89
spec 196 0 3169
spec 16256 1 16257
spec 16255 0 29153
mp 351 29154 3169
mp 1654 29155 3169
mp 29151 29152 29156
intro 29157
dne 29158
intro 29159
intro 29160
gen 29161
mp 29140 3169 29162
mp 117 29163 23485
intro 29164
mp 29143 28931 29165
intro 29166
mp 29146 29147 29167
intro 29168
mp 29132 29133 29169
= 8 665
imp 29171 89
all 29172
imp 29173 89
imp 29174 390
imp 351 29175
all 29176
imp 739 89
imp 29177 29178
imp 29179 89
imp 29180 89
imp 351 29181
imp 29182 89
imp 29183 89
all 29184
imp 29185 89
* 5 183
= 338 29187
imp 29188 89
all 29189
imp 29190 89
* 17 267
= 59 29192
imp 29193 89
all 29194
imp 29195 89
imp 29108 29196
imp 351 29197
all 29198
= 128 29187
imp 29200 89
all 29201
imp 29202 89
imp 29203 89
imp 29199 29204
imp 29205 89
imp 29206 89
imp 29191 29207
imp 29208 89
spec 29184 28481 3169
spec 358 1 3169
spec 357 6 29211
mp 351 29212 3169
spec 342 5 3169
mp 16612 29213 29214
mp 29191 3169 29215
imp 29053 89
= 70 163
imp 29218 89
all 29219
imp 29220 89
imp 14475 29221
spec 370 5 14782
spec 29222 183 29223
imp 484 535
imp 351 29225
spec 29226 1 3169
mp 351 29227 3169
spec 373 17 13431
spec 224 183 13429
mp 29108 29230 3169
mp 29217 29231 3169
mp 408 29229 29232
mp 386 29228 29233
mp 390 29224 29234
mp 29196 3169 29235
intro 29236
= 64 29187
spec 29194 5 3169
= 5668 29192
subst 2235 1 183 3169 5424
* 1 267
= 409 29242
spec 66 183 3169
spec 29243 5 29244
subst 29240 183 1 29241 29245
mp 29238 29239 29246
intro 29247
mp 29196 3169 29248
intro 29249
mp 29217 29237 29250
intro 29251
dne 29252
intro 29253
intro 29254
gen 29255
mp 29199 3169 29256
= 8 29187
imp 29258 89
all 29259
imp 29260 89
spec 19576 1 19577
spec 18518 28481 29262
mp 136 29263 3169
spec 381 1 3169
spec 380 6 29265
mp 16612 29266 29214
mp 29261 29264 29267
mp 29203 29257 29268
intro 29269
mp 29206 29216 29270
intro 29271
mp 29209 29210 29272
intro 29273
intro 29274
mp 136 3169 3169
intro 29276
intro 29277
mp 395 3169 29278
intro 29279
dne 29280
mp 136 29275 29281
intro 29282
mp 393 3169 3169
intro 29284
intro 29285
mp 395 3169 29286
intro 29287
dne 29288
mp 393 29283 29289
intro 29290
mp 396 3169 3169
intro 29292
intro 29293
mp 398 3169 29294
intro 29295
dne 29296
mp 396 29291 29297
intro 29298
mp 398 3169 22845
intro 29300
dne 29301
mp 351 29299 29302
intro 29303
mp 399 29304 3169
mp 29186 3169 29305
intro 29306
gen 29307
mp 401 3169 29308
intro 29309
dne 29310
intro 29311
gen 29312
mp 29121 29170 29313
gen 29314
mp 404 29104 29315
intro 29316
+ 14673 1
= 29318 69
imp 29319 89
all 29320
imp 29321 89
= 25 14673
imp 29323 89
all 29324
imp 29325 89
= 128 12180
imp 29327 89
all 29328
imp 29329 89
+ 12180 1
= 29331 5
imp 29332 89
all 29333
imp 29334 89
imp 29335 136
imp 29330 29336
spec 18519 24833 18520
spec 29337 59 29338
= 5 24833
spec 24186 24833 24187
= 1 14673
refl 24833
law 29343
subst 29342 24833 5 24855 29344
mp 29340 29341 29345
mp 29326 29339 29346
= 29331 163
imp 29348 89
all 29349
imp 29350 89
imp 351 29351
imp 15342 29352
= 162 1714
imp 29354 89
all 29355
imp 29356 89
imp 123 29357
imp 18575 29358
all 29359
= 15864 163
imp 29361 89
all 29362
imp 29363 89
imp 123 29364
imp 16299 29365
all 29366
all 29367
spec 172 5 3169
spec 29368 5 29369
spec 29360 51 29370
spec 29353 1 29371
mp 15338 29372 15360
mp 351 29373 3169
mp 29322 29347 29374
intro 29375
gen 29376
gen 29377
mp 382 29317 29378
intro 29379
+ 27264 1
= 29381 27262
imp 29382 89
all 29383
imp 29384 89
= 18932 18
imp 29386 89
all 29387
imp 29388 89
imp 29389 18516
all 29390
spec 181 5 3169
spec 29391 1 29392
spec 179 51 29393
= 184 27262
imp 29395 89
all 29396
imp 29397 89
= 29381 183
imp 29399 89
all 29400
imp 29401 89
+ 25762 1
= 29403 267
imp 29404 89
all 29405
imp 29406 89
= 29403 5
imp 29408 89
all 29409
imp 29410 89
imp 13307 29411
imp 29407 29412
+ 25003 1
= 29414 17
imp 29415 89
all 29416
imp 29417 89
= 29414 5
imp 29419 89
all 29420
imp 29421 89
imp 123 29422
imp 29418 29423
all 29424
spec 140 27262 3169
spec 29425 6 29426
spec 29413 27290 29427
= 27262 6
imp 27266 29411
spec 125 27262 3169
spec 29430 6 29431
subst 29053 6 24991 27279 29055
subst 27266 24991 6 29433 27263
mp 29429 29432 29434
mp 29402 29428 29435
= 7 27262
imp 29437 89
all 29438
imp 29439 89
imp 201 13307
imp 16316 29441
spec 13320 208 13321
spec 29442 27290 29443
mp 188 29444 3169
= 208 27290
imp 27289 201
spec 125 208 3169
spec 29447 27290 29448
subst 27293 27290 338 27292 27307
subst 27289 338 27290 29450 27309
mp 29446 29449 29451
mp 29440 29445 29452
mp 29398 29436 29453
mp 29385 29394 29454
intro 29455
gen 29456
gen 29457
mp 375 29380 29458
intro 29459
= 1716 469
imp 29461 89
all 29462
imp 29463 89
* 127 64
= 29465 69
spec 29462 64 3169
* 142 5815
= 29468 1
* 360 5
* 1714 17
= 29471 5668
refl 29470
law 29473
subst 29472 360 17 3169 29474
= 1 29471
spec 5753 5 10942
subst 29476 29470 29465 29477 29474
subst 29469 29470 69 29475 29478
mp 29466 29467 29479
intro 29480
mp 29464 3169 29481
intro 29482
gen 29483
mp 363 3169 29484
intro 29485
dne 29486
intro 29487
gen 29488
gen 29489
gen 29490
mp 372 29460 29491
intro 29492
+ 6331 1
= 29494 69
imp 29495 89
all 29496
imp 29497 89
= 338 6331
imp 29499 89
all 29500
imp 29501 89
= 29494 5
imp 29503 89
all 29504
imp 29505 89
imp 29506 351
imp 29502 29507
spec 16256 6331 16257
spec 29508 59 29509
= 51 6331
= 51 1
imp 29512 351
spec 125 51 3169
spec 29513 6331 29514
= 1 6331
subst 29516 6331 51 6356 20719
mp 29511 29515 29517
mp 29502 29510 29518
= 29494 163
imp 29520 89
all 29521
imp 29522 89
imp 351 29523
imp 597 29524
= 24377 1714
imp 29526 89
all 29527
imp 29528 89
imp 123 29529
imp 480 29530
all 29531
spec 24392 5 24393
spec 29532 51 29533
spec 29525 1 29534
mp 347 29535 3169
mp 351 29536 3169
mp 29498 29519 29537
intro 29538
intro 29539
gen 29540
gen 29541
mp 359 29493 29542
intro 29543
gen 16618
mp 343 29544 29545
intro 29546
= 51 255
imp 29548 89
all 29549
imp 29550 89
imp 29551 89
imp 253 29552
imp 29553 89
= 51 276
imp 29555 89
all 29556
imp 29557 89
imp 29558 89
imp 273 29559
imp 29560 89
imp 2763 1103
imp 2763 89
imp 29563 288
imp 29564 89
imp 29562 29565
imp 29566 89
= 51 303
imp 29568 89
all 29569
imp 29570 89
imp 29571 89
imp 301 29572
imp 29573 89
imp 29574 89
imp 29567 29575
imp 29576 89
imp 29577 89
imp 29561 29578
imp 29579 89
imp 29580 89
all 29581
imp 29582 89
imp 29583 89
all 29584
imp 29585 89
imp 266 29586
all 29587
imp 29588 89
imp 29554 29589
imp 29590 89
imp 29591 89
imp 29554 29592
imp 29593 89
imp 29594 89
all 29595
imp 29596 89
spec 334 51 3169
s 6331
= 247 29599
imp 29600 89
all 29601
imp 29602 89
* 1 29599
+ 29604 51
= 51 29605
imp 29606 89
all 29607
imp 29608 89
imp 29609 89
imp 29603 29610
imp 29611 89
* 267 51
s 29613
= 184 29614
imp 29615 89
all 29616
imp 29617 89
* 1 29614
+ 29619 17
= 51 29620
imp 29621 89
all 29622
imp 29623 89
imp 29624 89
imp 29618 29625
imp 29626 89
* 295 51
s 29628
= 294 29629
imp 29630 89
all 29631
imp 29632 89
* 1 29629
+ 29634 69
= 51 29635
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
imp 29633 29640
imp 29641 89
imp 29642 89
imp 880 29643
imp 29644 89
imp 29645 89
imp 29627 29646
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
all 29652
imp 29653 89
imp 266 29654
all 29655
imp 29656 89
imp 29612 29657
imp 29658 89
imp 29659 89
imp 29612 29660
imp 29661 89
spec 29595 51 3169
= 246 29599
= 246 1
imp 29665 2234
spec 125 246 3169
spec 29666 29599 29667
+ 51 51
= 1 29599
= 29599 1
= 1 29669
= 29669 1
+ 51 0
s 29674
= 29675 208
add0 51
law 29677
refl 29675
law 29679
subst 29676 29674 51 29678 29680
addS 51 0
law 29682
subst 29673 29675 246 29681 29683
refl 29669
law 29685
subst 29672 29669 246 29684 29686
= 29599 208
refl 29599
law 29689
subst 29688 6331 51 6356 29690
subst 29671 246 29669 29687 29691
subst 29670 29599 29669 29692 29690
subst 29665 29669 29599 29693 29687
mp 29664 29668 29694
mp 29603 3169 29695
* 0 29599
+ 29697 51
= 51 29698
spec 29607 0 3169
= 1 29698
= 29698 1
+ 0 51
spec 3 51 3169
= 29698 27290
= 29697 1
* 0 29669
spec 49 29669 3169
= 29697 48
refl 29697
law 29710
subst 29709 29599 29669 29692 29711
subst 29706 29707 0 29708 29712
refl 29698
law 29714
subst 29705 29697 0 29713 29715
subst 29702 29703 51 29704 29716
subst 29701 29698 51 29717 29715
mp 29699 29700 29718
intro 29719
mp 29609 29696 29720
intro 29721
mp 29612 3169 29722
mp 29656 29723 26368
intro 29724
mp 29659 29723 29725
intro 29726
mp 29662 29663 29727
intro 29728
mp 29597 29598 29729
intro 29730
gen 29731
mp 337 29547 29732
intro 29733
imp 132 89
= 236 235
= 235 15120
imp 29737 873
imp 27235 29738
= 15120 236
imp 29740 2027
imp 18516 29741
all 29742
spec 241 5 3169
spec 29743 17 29744
spec 29739 1 29745
imp 29178 484
spec 221 17 3169
spec 29747 5 29748
mp 29735 29749 3169
mp 495 29746 29750
* 127 6
= 1 29752
refl 235
law 29754
subst 29753 235 236 3169 29755
mp 29736 29751 29756
subst 1131 5 17 29757 5371
mp 37 3169 29758
intro 29759
= 15120 235
imp 29761 11680
imp 147 29762
* 142 208
= 29764 236
imp 29765 16082
imp 19255 29766
all 29767
spec 241 17 3169
spec 29768 5 29769
spec 29763 1 29770
mp 132 29771 3169
mp 237 29772 3169
mp 37 3169 29773
intro 29774
mp 29735 29760 29775
intro 29776
dne 29777
intro 29778
gen 29779
gen 29780
gen 29781
mp 245 29734 29782
intro 29783
= 28481 0
= 142 143
= 1 18783
refl 15812
law 29788
subst 29787 15812 127 15814 29789
subst 29786 0 1 16591 29790
subst 11681 128 17 3169 29791
intro 29792
= 29049 0
= 25461 0
imp 29795 206
spec 233 64 3169
spec 29796 1 29797
+ 5815 5
= 29799 1
= 1 29187
mulS 1 5
law 29802
refl 28481
law 29804
subst 29801 28481 29049 29803 29805
subst 29800 28481 0 3169 29806
mp 29794 29798 29807
mp 206 29793 29808
intro 29809
+ 29752 28481
+ 29752 0
= 29811 29812
+ 1 29187
= 29814 27295
= 29187 0
imp 29815 29816
+ 1 29192
= 29818 13
= 29192 5
imp 29819 29820
all 29821
spec 46 28481 3169
spec 29822 0 29823
spec 29817 29752 29824
* 142 183
+ 29826 29187
= 29827 1
* 128 6
* 18033 183
= 29830 1
* 17 6
* 127 183
= 29833 1
+ 29826 0
= 1 29835
add0 29752
law 29837
refl 29812
law 29839
subst 29836 29812 29752 29838 29840
= 1 29826
refl 29752
law 29843
subst 29842 29752 29832 3169 29844
subst 29834 29752 29812 29841 29845
* 1 183
= 29830 29847
refl 29829
law 29849
subst 29848 128 17 3169 29850
subst 29831 29832 29812 29846 29851
+ 5670 127
+ 64 29853
+ 1 29854
= 1 29830
* 17285 24991
* 18043 27246
= 29858 1
+ 1 64
+ 29860 29853
+ 27530 1
+ 5 25461
= 29862 29863
spec 22 64 24783
spec 29864 29853 29865
* 1 24991
* 127 24991
+ 29867 29868
* 5 27246
* 142 27246
+ 29870 29871
= 29872 1
+ 29860 29868
+ 27530 29871
= 29875 29862
= 29871 1
+ 127 5670
spec 5780 5670 5781
+ 12180 163
+ 12167 161
= 29881 1
+ 127 163
+ 142 161
= 29884 143
refl 29883
law 29886
subst 29885 163 5670 10911 29887
= 29881 27829
refl 29880
law 29890
subst 29889 12180 127 12183 29891
subst 29882 29883 29878 29888 29892
* 142 338
+ 12167 1716
= 29894 29895
spec 27600 51 27601
spec 29896 5 29897
subst 29877 29880 29878 29893 29898
subst 29877 29878 29853 29879 29899
refl 29874
law 29901
subst 29876 29868 29853 29900 29902
+ 1 29871
= 29872 29904
= 29870 1
+ 52 64
+ 24833 5815
+ 1 5815
= 29908 29909
refl 29907
law 29911
subst 29910 52 1 24891 29912
spec 24898 5 24899
subst 29906 29907 29860 29913 29914
refl 29869
law 29916
subst 29905 29867 29860 29915 29917
subst 29873 29874 29861 29903 29918
* 18043 1
+ 59 1716
= 29920 29921
spec 79 127 24909
spec 29922 24991 29923
subst 29859 29869 29861 29919 29924
subst 29859 29861 29855 29866 29925
* 17285 6
* 18043 183
= 29928 29920
refl 29927
law 29930
subst 29929 6 24991 27279 29931
subst 29848 128 17285 18058 29850
subst 29831 29927 29857 29932 29933
subst 29831 29857 29855 29926 29934
subst 29856 29829 29855 29935 29850
+ 29853 29860
+ 2153 142
+ 29938 27530
= 29939 1
+ 64 127
+ 1 29941
+ 5670 29942
+ 5815 142
+ 5 29944
+ 2153 29945
= 29946 1
+ 5670 29941
+ 1 29948
+ 2153 29944
+ 5 29950
= 29951 8
+ 2153 25461
+ 5815 26717
= 29953 29954
spec 27721 64 27722
spec 29955 127 29956
refl 29949
law 29958
subst 29952 29948 29854 29957 29959
spec 27721 1 27722
spec 26719 29941 29961
subst 29947 29949 29855 29960 29962
+ 127 29860
+ 5670 29964
+ 142 27530
+ 2153 29966
= 29967 26717
= 29966 1
+ 127 64
+ 1 29970
+ 142 5815
+ 5 29972
= 29973 8
spec 5780 64 5781
refl 29971
law 29976
subst 29974 29970 29941 29975 29977
spec 18918 64 25236
subst 29969 29971 29942 29978 29979
refl 29965
law 29981
subst 29968 29964 29942 29980 29982
+ 29938 1
+ 2153 143
= 29984 29985
+ 1807 5
+ 29987 1
= 29988 27718
all 29989
spec 23 5670 3169
spec 29990 127 29991
spec 29986 29860 29992
subst 29940 29965 29943 29983 29993
subst 29940 29943 29855 29963 29994
+ 29853 28481
+ 29938 29187
= 29997 29984
= 29187 1
= 29187 59
subst 30000 6 24991 27279 29805
subst 29999 29867 29860 29915 30001
refl 29996
law 30003
subst 29998 28481 29860 30002 30004
= 29827 29814
= 29826 1
= 29826 1716
subst 30008 6 24991 27279 29844
subst 30007 29868 29853 29900 30009
refl 29811
law 30011
subst 30006 29752 29853 30010 30012
subst 29828 29996 29937 30005 30013
subst 29828 29937 29855 29995 30014
subst 29828 29855 29829 29936 30015
subst 29828 29829 29812 29852 30016
mp 29813 29825 30017
mp 29785 29810 30018
mp 11680 3169 30019
intro 30020
gen 30021
mp 131 3169 30022
intro 30023
dne 30024
intro 30025
intro 30026
gen 30027
gen 30028
gen 30029
mp 242 29784 30030
intro 30031
+ 5 208
= 30033 0
= 208 0
imp 30034 30035
imp 232 30036
all 30037
= 27295 0
imp 30039 16571
ind 232
mp 30040 30041 16587
= 9 0
nz 8
law 30044
s 18
= 30046 1
+ 17 6
= 1 30048
addS 5 1
law 30050
refl 30033
law 30052
subst 30049 30033 9 30051 30053
subst 30047 30033 0 3169 30054
mp 30043 30045 30055
intro 30056
dne 30057
intro 30058
intro 30059
gen 30060
mp 30038 30042 30061
gen 30062
mp 234 30032 30063
intro 30064
spec 13320 1 13321
spec 13331 5 30066
spec 13415 1 13416
mp 123 30068 3169
mp 202 30069 3169
mp 201 30067 30070
mp 219 30071 3169
mp 18455 18456 30072
intro 30073
dne 30074
intro 30075
intro 30076
gen 30077
gen 30078
mp 230 30065 30079
intro 30080
mp 207 28796 3169
spec 14477 1 3169
+ 665 5
= 30084 1
= 1 148
refl 150
law 30087
subst 30086 150 17 3169 30088
subst 874 17 150 30089 5265
= 30084 143
+ 51 17285
+ 127 208
+ 142 6
= 1 30094
= 30094 1
+ 127 338
+ 142 24991
= 30098 1
+ 51 128
+ 51 18033
= 30101 338
refl 30100
law 30103
subst 30102 128 17285 18058 30104
+ 142 338
+ 51 143
= 30106 30107
spec 25228 51 25229
spec 30108 1 30109
subst 30099 30100 30092 30105 30110
= 30094 143
refl 30093
law 30113
subst 30112 208 338 27309 30114
subst 30096 30097 30092 30111 30115
subst 30095 30093 30092 30116 30114
+ 25576 1
+ 24975 5
= 30119 1
+ 24975 1
= 30121 30107
spec 26732 127 26733
spec 30122 1 30123
subst 30120 30100 30092 30105 30124
= 30084 13
refl 769
law 30127
subst 30126 267 25576 25777 30128
subst 30085 30118 30092 30125 30129
subst 30085 30092 30093 30117 30130
subst 30091 208 5 17760 30131
subst 30085 150 17 30090 30132
mp 1127 30083 30133
intro 30134
mp 14479 3169 30135
intro 30136
gen 30137
mp 211 30082 30138
intro 30139
dne 30140
mp 1130 3169 30141
intro 30142
= 127 128
subst 30144 0 1 16591 18643
subst 16064 25 5 3169 30145
mp 37 3169 30146
intro 30147
dne 30148
mp 1130 3169 30149
intro 30150
mp 207 30143 30151
intro 30152
dne 30153
mp 1130 3169 30154
intro 30155
gen 30156
mp 122 3169 30157
intro 30158
dne 30159
intro 30160
intro 30161
gen 30162
gen 30163
mp 226 30081 30164
intro 30165
imp 201 89
= 8 183
imp 30168 89
all 30169
imp 30170 89
imp 30167 30171
all 30172
imp 221 30173
all 30174
imp 112 89
imp 30176 1654
all 30177
ind 221
mp 112 3169 16524
intro 30180
dne 30181
intro 30182
gen 30183
mp 30178 30179 30184
spec 190 1 3169
spec 189 17 30186
spec 29747 1 3169
imp 739 16279
spec 190 17 3169
spec 30189 1 30190
mp 136 30191 3169
subst 13317 208 5 17760 30192
mp 1130 3169 30193
intro 30194
mp 394 30188 30195
mp 386 30187 30196
subst 29174 208 5 17760 30197
mp 15369 3169 30198
intro 30199
gen 30200
mp 211 30082 30201
intro 30202
dne 30203
mp 30171 3169 30204
intro 30205
spec 112 6 3169
subst 29108 0 1 16591 30207
mp 30171 3169 30208
intro 30209
mp 207 30206 30210
intro 30211
dne 30212
intro 30213
gen 30214
intro 30215
gen 30216
mp 30175 30185 30217
mp 222 30166 30218
intro 30219
imp 30035 89
= 6 208
imp 30222 89
all 30223
imp 30224 89
imp 30221 30225
imp 213 30226
all 30227
imp 16571 89
= 0 208
imp 30230 89
all 30231
imp 30232 89
imp 30229 30233
ind 213
mp 16571 3169 15473
intro 30236
dne 30237
intro 30238
mp 30234 30235 30239
= 208 208
spec 30223 1 3169
refl 208
law 30243
mp 30241 30242 30244
intro 30245
intro 30246
intro 30247
gen 30248
mp 30228 30240 30249
mp 214 30220 30250
intro 30251
mp 201 30067 3169
spec 125 1 3169
spec 124 5 30254
subst 1131 5 1 3169 5371
mp 2235 30255 30256
mp 219 30253 30257
mp 18455 18456 30258
intro 30259
intro 30260
gen 30261
gen 30262
mp 205 30252 30263
intro 30264
nz 1
law 30266
= 30033 18748
+ 1 6
= 30269 27295
= 6 0
imp 30270 30271
+ 1 183
= 30273 13
= 183 5
imp 30274 30275
all 30276
spec 46 208 3169
spec 30277 0 30278
spec 30272 5 30279
= 30048 1
subst 27245 5 18748 18754 3169
+ 17 24991
= 30283 1
+ 17 338
= 30285 27255
spec 25077 51 25078
spec 30286 1 30287
subst 30284 26225 27242 27253 30288
= 30048 25
subst 30290 208 338 27309 30053
subst 30281 26224 27242 30289 30291
subst 30281 27242 7 27284 30292
subst 30281 7 18748 30282 30293
mp 30268 30280 30294
mp 30035 30267 30295
mp 89 3169 30296
intro 30297
gen 30298
mp 194 3169 30299
intro 30300
dne 30301
intro 30302
gen 30303
mp 197 30265 30304
intro 30305
spec 16314 1 3169
+ 267 5
= 30308 208
subst 1131 5 25 18331 5371
= 30308 1
+ 51 42
s 25
s 150
= 1 30314
= 30314 1
+ 42 51
+ 1773 51
= 30318 1
+ 1 27246
spec 26226 17 26228
+ 1 27264
+ 5 25762
= 30323 8
refl 30322
law 30325
subst 30324 27264 27246 27665 30326
= 18457 25075
spec 22 17 24783
spec 30328 51 30329
subst 30319 30322 30320 30327 30330
subst 30319 30320 30312 30321 30331
s 42
= 1 30318
+ 42 0
s 30335
+ 1773 0
s 30337
= 30338 208
add0 42
law 30340
refl 30336
law 30342
subst 30339 30335 42 30341 30343
addS 42 0
law 30345
subst 30319 30336 30333 30344 30346
refl 30317
law 30348
subst 30334 30317 30333 30347 30349
= 30314 208
refl 30313
law 30352
subst 30351 25 42 17288 30353
subst 30316 30333 30317 30350 30354
subst 30316 30317 30312 30332 30355
subst 30315 30313 30312 30356 30353
+ 25576 5
= 30358 1
+ 51 150
= 30360 338
refl 27255
law 30362
subst 30361 25 42 17288 30363
= 30118 30100
spec 26732 17 26733
spec 30365 1 30366
subst 30359 27255 30312 30364 30367
= 30308 13
refl 184
law 30370
subst 30369 183 27246 27678 30371
subst 30311 27254 30312 30368 30372
subst 30311 30312 30313 30357 30373
subst 30309 25 5 30310 30374
mp 185 30307 30375
intro 30376
mp 16316 3169 30377
intro 30378
gen 30379
mp 122 3169 30380
intro 30381
dne 30382
intro 30383
gen 30384
gen 30385
mp 191 30306 30386
intro 30387
spec 145 1 3169
+ 128 5
= 30390 18
= 18932 128
= 18033 127
imp 30392 30393
= 18586 8
= 18291 5
imp 30395 30396
all 30397
spec 40 128 3169
spec 30398 17 30399
spec 30394 5 30400
+ 18033 17
= 30402 1
+ 1 1773
+ 148 5
= 1 30405
= 30405 1
+ 1687 5
= 30408 1
+ 5 17285
spec 32 127 25093
+ 17 18033
= 30412 25
refl 25075
law 30414
subst 30413 128 17285 18058 30415
+ 17 143
= 18466 30417
spec 24742 127 24743
spec 30418 1 30419
subst 30409 25075 30410 30416 30420
subst 30409 30410 30404 30411 30421
= 30405 13
refl 174
law 30424
subst 30423 150 1773 17568 30425
subst 30407 18457 30404 30422 30426
subst 30406 174 30404 30427 30425
+ 17285 5
+ 18043 17
= 30430 1
+ 1 150
+ 5 148
= 30433 8
refl 30432
law 30435
subst 30434 150 1773 17568 30436
+ 18043 1
= 30438 18917
spec 22 127 24783
spec 30439 5 30440
subst 30431 30432 30404 30437 30441
= 30402 42
refl 30390
law 30444
subst 30443 128 17285 18058 30445
subst 30403 30429 30404 30442 30446
subst 30403 30404 174 30428 30447
subst 30403 174 18 3169 30448
mp 30391 30401 30449
mp 129 30389 30450
intro 30451
mp 147 3169 30452
intro 30453
gen 30454
mp 177 3169 30455
intro 30456
dne 30457
intro 30458
gen 30459
gen 30460
gen 30461
mp 182 30388 30462
intro 30463
+ 7072 1
= 30465 161
imp 30466 89
all 30467
imp 30468 89
+ 7868 1
= 30470 7072
imp 30471 89
all 30472
imp 30473 89
+ 5670 1716
+ 7072 30475
= 30476 161
spec 30472 30475 3169
+ 2153 64
+ 7868 30479
= 30480 5692
= 1 18598
refl 579
law 30483
subst 30482 579 142 3169 30484
subst 285 142 579 30485 10815
* 18598 5
+ 2153 30487
+ 7868 30488
* 18598 1
= 30489 30490
= 1 18033
refl 128
law 30493
subst 30492 128 17 3169 30494
subst 874 17 128 30495 5265
= 30489 1
+ 5670 1807
+ 5681 30498
+ 64 30499
* 579 128
* 18598 18033
= 1 30502
= 30502 1
* 18225 17285
+ 17 616
* 30506 18043
= 30507 1
+ 64 5670
+ 5681 1807
+ 30509 30510
+ 5815 2153
+ 5683 5622
+ 30512 30513
= 30514 1
+ 5670 30510
+ 64 30516
+ 2153 30513
+ 5815 30518
= 30519 25461
+ 2153 5764
+ 5683 26717
= 30521 30522
spec 27721 5681 27722
spec 30523 1807 30524
refl 30517
law 30526
subst 30520 30516 30499 30525 30527
+ 30512 1
= 30529 29954
spec 25567 5670 25568
spec 30530 30510 30531
subst 30515 30517 30500 30528 30532
* 5 17285
* 274 17285
+ 30534 30535
* 17 18043
* 616 18043
+ 30537 30538
= 30539 1
+ 30509 30535
+ 30512 30538
= 30542 30529
= 30538 1
+ 1691 7072
+ 1808 7868
= 30546 1
+ 5681 7072
+ 5683 7868
= 30549 5764
spec 5443 127 5444
refl 30548
law 30552
subst 30550 7072 1807 30551 30553
+ 1 7868
= 30546 30555
refl 30545
law 30557
subst 30556 1691 5681 5694 30558
subst 30547 30548 30510 30554 30559
* 616 8
+ 1808 1811
= 30561 30562
spec 19500 1 19501
spec 30563 127 30564
subst 30544 30545 30510 30560 30565
refl 30541
law 30567
subst 30543 30535 30510 30566 30568
+ 1 30538
= 30539 30570
= 30537 1
+ 59 5670
+ 69 2153
= 30574 27552
refl 30573
law 30576
subst 30575 59 64 11097 30577
spec 24846 1 24847
spec 72 127 30579
subst 30572 30573 30509 30578 30580
refl 30536
law 30582
subst 30571 30534 30509 30581 30583
subst 30540 30541 30511 30569 30584
* 30506 1
+ 70 1811
= 30586 30587
* 150 1
+ 360 59
= 30589 30590
all 30591
spec 80 5 3169
spec 30592 274 30593
spec 30588 17285 30594
subst 30508 30536 30511 30585 30595
subst 30508 30511 30500 30533 30596
* 18225 128
* 30506 18033
= 30599 30586
refl 30598
law 30601
subst 30600 128 17285 18058 30602
* 1 18033
= 30502 30604
spec 17355 5 17356
refl 30501
law 30607
subst 30605 579 18225 30606 30608
subst 30504 30598 30505 30603 30609
subst 30504 30505 30500 30597 30610
subst 30503 30501 30500 30611 30608
+ 5681 5670
+ 64 30613
+ 1807 30614
+ 5683 2153
+ 5815 30616
+ 5622 30617
= 30618 1
+ 1807 30613
+ 64 30620
+ 5622 30616
+ 5815 30622
= 30623 25461
= 30622 1
+ 1807 5670
+ 5681 30626
+ 5622 2153
+ 5683 30628
= 30629 5764
+ 1 5622
= 18192 30631
spec 15 1807 3169
spec 30632 5670 30633
refl 30627
law 30635
subst 30630 30626 30498 30634 30636
+ 5622 5764
+ 5683 18192
= 30638 30639
+ 14937 8
+ 14937 1
+ 5 30642
= 30641 30643
all 30644
spec 34 1807 3169
spec 30645 5681 30646
spec 30640 5670 30647
subst 30625 30627 30499 30637 30648
refl 30621
law 30650
subst 30624 30620 30499 30649 30651
+ 5622 25461
+ 5815 18192
= 30653 30654
spec 30645 64 30646
spec 30655 30613 30656
subst 30619 30621 30500 30652 30657
* 579 1
+ 5670 30659
+ 1807 30660
+ 5622 30488
= 30662 18192
= 30488 1
+ 64 5681
+ 5670 30665
+ 5815 5683
+ 2153 30667
= 30668 1
+ 5670 5681
+ 64 30670
+ 2153 5683
+ 5815 30672
= 30673 25461
spec 27553 5681 27554
refl 30671
law 30676
subst 30674 30670 30613 30675 30677
spec 29955 5681 29956
subst 30669 30671 30614 30678 30679
= 30488 26717
= 30487 1
* 18225 1
* 30506 5
= 30684 1
+ 59 1691
+ 69 1808
= 30687 1
+ 64 1691
+ 5815 1808
= 30690 25461
refl 30689
law 30692
subst 30691 1691 5681 5694 30693
= 30687 19469
refl 30686
law 30696
subst 30695 59 64 11097 30697
subst 30688 30689 30665 30694 30698
spec 30588 1 30594
subst 30685 30686 30665 30699 30700
= 30487 64
refl 30659
law 30703
subst 30702 579 18225 30606 30704
subst 30682 30683 30665 30701 30705
refl 30660
law 30707
subst 30681 30659 30665 30706 30708
subst 30664 30666 30614 30680 30709
refl 30661
law 30711
subst 30663 30660 30614 30710 30712
+ 1 30488
= 30489 30714
+ 7072 30660
refl 30716
law 30717
subst 30715 7072 1807 30551 30718
subst 30497 30661 30615 30713 30719
subst 30497 30615 30500 30658 30720
subst 30497 30500 30501 30612 30721
subst 30491 128 17 30496 30722
subst 30481 579 142 30486 30723
mp 30477 30478 30724
intro 30725
mp 30474 3169 30726
intro 30727
gen 30728
mp 131 3169 30729
intro 30730
dne 30731
mp 30469 3169 30732
intro 30733
gen 30734
mp 146 3169 30735
intro 30736
dne 30737
intro 30738
intro 30739
gen 30740
gen 30741
gen 30742
gen 30743
mp 173 30464 30744
intro 30745
+ 274 127
+ 30747 1
= 30748 148
imp 30749 89
all 30750
imp 30751 89
+ 616 142
+ 30753 1
= 30754 30747
imp 30755 89
all 30756
imp 30757 89
+ 30747 8
= 30759 148
spec 30756 8 3169
+ 30753 18
= 30762 17285
= 30762 18599
= 30762 1
+ 5 18871
+ 1 30766
+ 579 128
+ 18598 18033
= 1 30769
= 30769 1
+ 18225 17285
+ 30506 18043
= 30773 1
+ 1 18871
+ 5 30775
spec 32 18871 25093
+ 274 17285
+ 5 30778
+ 616 18043
+ 17 30780
= 30781 25
= 30780 1
+ 1 30747
+ 5 30753
= 30785 8
spec 17355 127 17356
refl 30784
law 30788
subst 30786 30747 18871 30787 30789
+ 623 8
+ 5 5318
= 30791 30792
all 30793
spec 34 274 3169
spec 30794 1 30795
spec 17247 127 30796
subst 30783 30784 30775 30790 30797
refl 30779
law 30799
subst 30782 30778 30775 30798 30800
+ 30506 1
+ 17 5313
= 30802 30803
spec 24742 274 24743
spec 30804 17285 30805
subst 30774 30779 30776 30801 30806
subst 30774 30776 30767 30777 30807
+ 18225 128
+ 30506 18033
= 30810 30802
refl 30809
law 30812
subst 30811 128 17285 18058 30813
+ 1 18033
= 30769 30815
refl 30768
law 30817
subst 30816 579 18225 30606 30818
subst 30771 30809 30772 30814 30819
subst 30771 30772 30767 30808 30820
subst 30770 30768 30767 30821 30818
+ 18871 13
+ 18881 18433
= 30824 1
+ 1 18225
+ 127 30826
+ 5 30506
+ 142 30828
= 30829 1
+ 127 18225
+ 1 30831
+ 142 30506
+ 5 30833
= 30834 8
+ 142 25
= 30836 30417
spec 25228 5 25229
spec 30837 274 30838
refl 30832
law 30840
subst 30835 30831 30766 30839 30841
spec 18918 18225 25236
subst 30830 30832 30767 30842 30843
+ 274 13
+ 127 30845
+ 616 18433
+ 142 30847
= 30848 143
= 30847 1
+ 1 579
+ 5 18598
= 30852 8
refl 30851
law 30854
subst 30853 579 18225 30606 30855
spec 17247 5 30796
subst 30850 30851 30826 30856 30857
refl 30846
law 30859
subst 30849 30845 30826 30858 30860
+ 18881 1
+ 142 5313
= 30862 30863
= 19247 25225
all 30865
spec 23 127 3169
spec 30866 274 30867
spec 30864 13 30868
subst 30825 30846 30827 30861 30869
subst 30825 30827 30767 30844 30870
+ 18871 8
+ 18881 18
= 30873 30862
refl 30872
law 30875
subst 30874 8 13 19206 30876
+ 1 18
= 30762 30878
refl 30759
law 30880
subst 30879 30747 18871 30787 30881
subst 30765 30872 30823 30877 30882
subst 30765 30823 30767 30871 30883
subst 30765 30767 30768 30822 30884
subst 30764 128 17 30496 30885
subst 30763 579 142 30486 30886
mp 30760 30761 30887
intro 30888
mp 30758 3169 30889
intro 30890
gen 30891
mp 131 3169 30892
intro 30893
dne 30894
mp 30752 3169 30895
intro 30896
gen 30897
mp 146 3169 30898
intro 30899
dne 30900
intro 30901
intro 30902
gen 30903
gen 30904
gen 30905
gen 30906
mp 160 30746 30907
intro 30908
= 18916 17
spec 16297 8 3169
+ 274 18
= 30912 1
= 30912 13
= 1 18291
subst 30915 18033 127 3169 22515
subst 1103 127 18033 30916 6300
+ 1 18043
+ 18291 5
= 1 30919
= 30919 1
+ 18478 5
= 30922 1
+ 5 5779
spec 32 142 25093
+ 17 579
= 30926 25
refl 18917
law 30928
subst 30927 143 5779 18236 30929
+ 17 5851
= 18479 30931
spec 24742 142 24743
spec 30932 1 30933
subst 30923 18917 30924 30930 30934
subst 30923 30924 30918 30925 30935
= 30919 13
spec 5853 5 5854
refl 18932
law 30939
subst 30937 18033 18043 30938 30940
subst 30921 30438 30918 30936 30941
subst 30920 18932 30918 30942 30940
+ 142 13
+ 274 18433
= 30945 1
+ 5 18291
= 30947 8
refl 30815
law 30949
subst 30948 18033 18043 30938 30950
spec 17248 1 17249
spec 25227 5 30952
subst 30946 30815 30918 30951 30953
= 30912 5851
refl 18916
law 30956
subst 30955 8 13 19206 30957
subst 30913 30944 30918 30954 30958
subst 30913 30918 18932 30943 30959
subst 30914 18033 127 30917 30960
subst 30913 128 17 30496 30961
mp 30910 30911 30962
intro 30963
mp 16299 3169 30964
intro 30965
gen 30966
mp 131 3169 30967
intro 30968
dne 30969
mp 18516 3169 30970
intro 30971
gen 30972
mp 131 3169 30973
intro 30974
dne 30975
intro 30976
intro 30977
gen 30978
gen 30979
gen 30980
mp 141 30909 30981
intro 30982
= 18748 1
spec 121 0 3169
= 18633 1
subst 30986 5 1 3169 18751
mp 30984 30985 30987
intro 30988
intro 30989
gen 30990
gen 30991
mp 126 30983 30992
intro 30993
= 27290 208
spec 115 51 3169
= 1 6
subst 30997 208 338 27309 30244
subst 27294 338 208 30998 27292
mp 30995 30996 30999
intro 31000
gen 31001
mp 118 30994 31002
intro 31003
spec 110 1 3169
mp 3 31005 16011
intro 31006
gen 31007
mp 113 31004 31008
intro 31009
= 27295 1
spec 105 0 3169
mp 31011 31012 27299
intro 31013
gen 31014
mp 108 31010 31015
intro 31016
* 1 0
= 31018 0
spec 100 0 3169
mul0 1
law 31021
mp 31019 31020 31022
intro 31023
gen 31024
mp 103 31017 31025
intro 31026
spec 95 1 3169
mp 56 31028 25357
intro 31029
gen 31030
mp 98 31027 31031
intro 31032
spec 90 51 3169
mp 53 31034 24891
intro 31035
gen 31036
mp 93 31033 31037
intro 31038
* 69 208
* 17 236
= 31040 31041
imp 84 31042
all 31043
* 59 0
* 5 31018
= 31045 31046
ind 84
* 69 0
= 31049 1
= 15801 70
= 1 16573
refl 31018
law 31053
subst 31052 31018 0 31022 31054
refl 16573
law 31056
subst 31051 0 31018 31055 31057
= 1 15801
mul0 5
law 31060
subst 31059 16573 0 31061 31057
subst 14172 16573 31046 31058 31062
mul0 59
law 31064
subst 31050 0 31046 31063 31065
mp 31047 31048 31066
* 469 6
= 31068 1
+ 82 69
* 469 5
+ 31071 469
= 31072 1
+ 83 69
+ 27962 469
= 31075 1
+ 59 5
* 17 31077
+ 69 17
* 127 31079
= 31080 360
= 1 29832
mulS 5 1
law 31083
refl 236
law 31085
subst 31082 236 31077 31084 31086
refl 31078
law 31088
subst 31081 31077 236 31087 31089
= 1 31080
* 127 1852
+ 27962 360
= 31092 31093
spec 5771 59 5772
spec 31094 5 31095
subst 31091 31078 31074 31096 31089
subst 31076 31078 31041 31090 31097
= 31072 27058
refl 31070
law 31100
subst 31099 82 83 3169 31101
subst 31073 31074 31041 31098 31102
mulS 69 1
law 31104
subst 31069 31070 31041 31103 31105
intro 31106
gen 31107
mp 31044 31067 31108
gen 31109
gen 31110
mp 87 31039 31111
intro 31112
* 1746 5
= 31114 1
* 1 18
* 5 1746
= 31117 1
+ 5668 64
+ 5670 5815
= 31120 1
+ 70 64
+ 163 5815
= 31123 15762
spec 66 1 3169
spec 65 5 31125
refl 31122
law 31127
subst 31124 64 59 31126 31128
= 31120 29909
spec 65 17 31125
refl 31119
law 31132
subst 31130 5668 70 31131 31133
subst 31121 31122 77 31129 31134
* 5 128
+ 5670 59
= 31136 31137
spec 73 17 24883
spec 31138 5 31139
subst 31118 31119 77 31135 31140
* 1746 1
* 1 1746
= 31142 31143
spec 66 18 3169
spec 31144 1 31145
subst 31115 31116 77 31141 31146
gen 31147
gen 31148
gen 31149
mp 81 31113 31150
intro 31151
* 17 30033
+ 69 235
= 31153 31154
imp 72 31155
all 31156
* 5 27295
+ 59 16573
= 31158 31159
ind 72
* 17 18748
= 31162 1
+ 59 0
+ 69 0
= 31165 1852
refl 31164
law 31167
subst 31166 0 16573 31062 31168
= 1 31165
add0 59
law 31171
subst 31170 31164 59 31172 31168
subst 20671 31164 31159 31169 31173
= 31162 70
refl 31158
law 31176
subst 31175 27295 1 27299 31177
subst 31163 59 31159 31174 31178
mp 31160 31161 31179
* 127 30048
= 31181 1
* 17 9
* 127 30046
= 31184 1
+ 68 17
* 127 18
+ 31187 127
= 31188 1
+ 71 17
+ 469 163
+ 31191 127
= 31192 1
+ 70 17
+ 69 31194
+ 163 127
+ 469 31196
= 31197 1986
mulS 17 1
law 31199
subst 29753 235 31194 31200 29755
refl 31195
law 31202
subst 31198 31194 235 31201 31203
+ 31191 1
+ 469 15762
= 31205 31206
+ 16067 1
+ 881 8
= 31208 31209
all 31210
spec 23 69 3169
spec 31211 70 31212
spec 31207 17 31213
subst 31193 31195 31154 31204 31214
= 31188 17285
refl 31186
law 31217
subst 31216 68 71 3169 31218
subst 31189 31190 31154 31215 31219
mulS 17 8
law 31221
subst 31185 31186 31154 31220 31222
= 31181 360
refl 31153
law 31225
subst 31224 30033 9 30051 31226
subst 31182 31183 31154 31223 31227
intro 31228
gen 31229
mp 31157 31180 31230
gen 31231
gen 31232
mp 75 31152 31233
intro 31234
= 236 28814
imp 65 31236
all 31237
= 31018 48
ind 65
= 16573 1
= 1 16014
spec 49 1 3169
refl 48
law 31244
subst 31242 48 0 31243 31245
subst 31241 0 48 31246 31022
mp 31239 31240 31247
= 29832 1
= 31079 1
+ 64 5
* 6 17
= 1 31252
spec 62 1 3169
spec 61 5 31254
refl 28814
law 31256
subst 31253 28814 31251 31255 31257
= 31079 42
refl 31077
law 31260
subst 31259 59 64 3169 31261
subst 31250 31251 28814 31258 31262
subst 31249 31077 28814 31263 31084
intro 31264
gen 31265
mp 31238 31248 31266
gen 31267
mp 67 31235 31268
intro 31269
* 6 208
+ 236 208
= 31271 31272
imp 61 31273
all 31274
+ 31018 0
= 28932 31276
ind 61
= 28936 1
+ 16573 0
= 1 31280
add0 31018
law 31282
refl 31276
law 31284
subst 31281 31276 31018 31283 31285
subst 14172 31018 31276 31286 31055
subst 31279 0 31276 31287 28940
mp 31277 31278 31288
* 183 6
= 31290 1
+ 16329 183
= 31292 1
+ 60 6
+ 69 5
+ 31295 183
= 31296 1
+ 60 5
s 31298
+ 31295 17
s 31300
= 31301 1
+ 31077 1
s 31303
+ 31079 5
s 31305
= 31306 1
+ 31077 208
+ 31079 6
= 31309 30269
refl 31308
law 31311
subst 31310 31077 236 31087 31312
= 1 31309
addS 31077 1
law 31315
subst 31314 31308 31304 31316 31312
subst 31307 31308 31272 31313 31317
= 31301 208
+ 31295 1
+ 1852 5
= 31320 31321
+ 562 1
+ 1986 5
= 31323 31324
all 31325
spec 29 59 3169
spec 31326 1 31327
spec 31322 5 31328
refl 31299
law 31330
subst 31319 31298 31303 31329 31331
subst 31302 31304 31272 31318 31332
addS 60 5
law 31334
subst 31297 31299 31272 31333 31335
= 31292 30273
subst 31337 58 60 3169 29062
subst 31293 31294 31272 31336 31338
mulS 6 1
law 31340
subst 31291 29060 31272 31339 31341
intro 31342
gen 31343
mp 31275 31289 31344
gen 31345
mp 63 31270 31346
intro 31347
* 51 208
= 31349 208
imp 56 31350
all 31351
* 51 0
= 31353 0
ind 56
mul0 51
law 31356
mp 31354 31355 31357
* 51 6
= 31359 1
+ 55 51
+ 248 51
= 31362 1
+ 55 0
s 31364
+ 248 0
s 31366
= 31367 1
s 55
= 249 208
refl 31369
law 31371
subst 31370 55 1 3169 31372
= 31367 208
add0 55
law 31375
refl 31365
law 31377
subst 31374 31364 55 31376 31378
subst 31368 31369 208 31373 31379
addS 55 0
law 31381
subst 31363 31365 208 31380 31382
mulS 51 1
law 31384
subst 31360 31361 208 31383 31385
intro 31386
gen 31387
mp 31352 31358 31388
mp 57 31348 31389
intro 31390
= 24833 1
+ 31018 1
+ 16573 5
= 31394 1
= 31394 13
refl 31393
law 31397
subst 31396 31018 0 31022 31398
subst 31395 2 1 16011 31399
mulS 1 0
law 31401
subst 31392 31393 1 31400 31402
gen 31403
mp 54 31391 31404
intro 31405
* 0 208
= 31407 0
imp 49 31408
all 31409
* 0 0
= 31411 0
ind 49
mul0 0
law 31414
mp 31412 31413 31415
* 0 6
= 31417 1
+ 48 0
+ 16014 0
= 31420 1
add0 48
law 31422
subst 31421 48 0 3169 31423
mulS 0 1
law 31425
subst 31418 31419 0 31424 31426
intro 31427
gen 31428
mp 31410 31416 31429
mp 50 31406 31430
intro 31431
= 128 25
imp 31433 11680
= 143 8
imp 31435 16082
all 31436
spec 40 17 3169
spec 31437 5 31438
spec 31434 1 31439
= 1773 1
spec 14 5 27291
subst 31441 13 8 31442 3169
subst 18622 42 8 31443 17288
mp 36 31440 31444
intro 31445
gen 31446
gen 31447
gen 31448
mp 47 31432 31449
intro 31450
+ 17 208
= 31452 30033
imp 31453 37
imp 38 31454
all 31455
= 18748 27295
imp 31457 119
ind 38
subst 30986 27295 1 27299 3169
subst 2028 18748 1 31460 18754
intro 31461
mp 31458 31459 31462
= 30313 9
inj 25 8
law 31465
+ 127 6
= 31467 1
subst 31468 30033 9 30051 3169
= 1 31467
addS 17 1
law 31471
refl 31452
law 31473
subst 31470 31452 30313 31472 31474
subst 30316 31452 9 31469 31475
mp 31464 31466 31476
mp 36 3169 31477
intro 31478
intro 31479
gen 31480
mp 31456 31463 31481
gen 31482
gen 31483
mp 41 31451 31484
intro 31485
+ 127 18
= 31487 1
+ 1746 5
= 31489 1
+ 18433 1
= 1763 25488
spec 24742 17 24743
spec 31492 1 31493
= 31489 13
refl 19
law 31496
subst 31495 18 18433 18438 31497
subst 31490 31491 31 31494 31498
= 1 31489
+ 1746 1
= 31501 25487
spec 18934 5 18935
spec 31502 1 31503
subst 31500 19 20 31504 31497
subst 31488 19 31 31499 31505
gen 31506
gen 31507
gen 31508
mp 35 31486 31509
intro 31510
+ 17 13
+ 150 17
= 1 31513
spec 18934 1 18935
spec 24741 5 31515
refl 26
law 31517
subst 31514 26 31512 31516 31518
= 31487 128
refl 20
law 31521
subst 31520 8 13 19206 31522
subst 31488 31512 26 31519 31523
subst 31490 20 26 31524 31504
gen 31525
gen 31526
gen 31527
mp 30 31511 31528
intro 31529
+ 18 208
+ 17 30033
= 31531 31532
imp 21 31533
all 31534
+ 8 0
+ 5 27295
= 31536 31537
ind 21
+ 18 0
= 31540 1
= 18 25
= 1 18748
refl 27295
law 31544
subst 31543 27295 1 27299 31545
subst 31542 1 27295 31546 18756
add0 8
law 31548
subst 31541 8 31537 31547 31549
mp 31538 31539 31550
+ 1746 6
= 31552 1
s 19
s 31489
= 31555 1
s 20
s 31487
= 31558 1
+ 17 9
+ 127 30046
= 31561 128
refl 31560
law 31563
subst 31562 9 30033 30054 31564
= 1 31561
addS 17 8
law 31567
subst 31566 31560 31557 31568 31564
subst 31559 31560 31532 31565 31569
= 31555 208
refl 31554
law 31572
subst 31571 19 20 3169 31573
subst 31556 31557 31532 31570 31574
addS 18 1
law 31576
subst 31553 31554 31532 31575 31577
intro 31578
gen 31579
mp 31535 31551 31580
gen 31581
gen 31582
mp 24 31530 31583
intro 31584
= 30033 27237
imp 14 31586
all 31587
= 27295 2
ind 14
= 1 19237
refl 2
law 31592
subst 31591 2 1 16011 31593
subst 30984 1 2 31594 27299
mp 31589 31590 31595
s 13
= 1 27240
spec 11 1 3169
spec 10 5 31599
subst 31598 27237 31597 31600 27311
= 30046 208
refl 9
law 31603
subst 31602 8 13 3169 31604
subst 30047 31597 27237 31601 31605
subst 30281 9 27237 31606 30051
intro 31607
gen 31608
mp 31588 31596 31609
gen 31610
mp 16 31585 31611
intro 31612
+ 6 208
s 30033
= 31614 31615
imp 10 31616
all 31617
+ 208 0
= 31619 27296
ind 10
+ 6 0
= 31622 1
subst 30222 1 27295 31546 30244
add0 208
law 31625
subst 31623 208 27296 31624 31626
mp 31620 31621 31627
+ 183 6
= 31629 1
s 7
s 27243
= 31632 1
s 9
s 30046
= 31635 208
refl 31634
law 31637
subst 31636 9 30033 30054 31638
= 31632 208
refl 31631
law 31641
subst 31640 7 9 3169 31642
subst 31633 31634 31615 31639 31643
addS 6 1
law 31645
subst 31630 31631 31615 31644 31646
intro 31647
gen 31648
mp 31618 31628 31649
gen 31650
mp 12 31613 31651
intro 31652
+ 0 208
= 31654 208
imp 3 31655
all 31656
+ 0 0
= 31658 0
ind 3
add0 0
law 31661
mp 31659 31660 31662
+ 0 6
= 31664 1
s 2
s 19237
= 31667 208
refl 31666
law 31669
subst 31668 2 1 3169 31670
addS 0 1
law 31672
subst 31665 31666 208 31671 31673
intro 31674
gen 31675
mp 31657 31663 31676
mp 4 31653 31677"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → ((((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n6 * n6) + (n1 * n7)) = (n0 + (n1 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n6 : Nat, (((∀ n7 : Nat, (((n0 + (n1 * n6)) = (0 + (n1 * n7))) → False)) → False) → False)) → False) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 * n3) + (n1 * n6)) = (n0 + (n1 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = n8)) → (((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = n8)) → (((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n1 * n6)) = ((n4 * n0) + (n1 * n7))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) ∧ (((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n6 * n6) + (n1 * n7)) = (n0 + (n1 * n8)))))) → False) ∧ (((∃ n6 : Nat, (∃ n7 : Nat, ((n0 + (n1 * n6)) = (0 + (n1 * n7))))) → False) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = n1))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, (((Nat.succ n3) + n6) = n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n2 * n3) + (n1 * n6)) = (n0 + (n1 * n7)))))))))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n1)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n2))))) → (n10 = n8)) ∧ (((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n2))))) → False) → (n10 = (Nat.succ 0)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n2))) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ n2)))))) → (n10 = n8)) ∧ (((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n2))) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ n2)))))) → False) → (n10 = (Nat.succ 0)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n1 * n6)) = ((n4 * n0) + (n1 * n7))))))))))))))))) :=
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
