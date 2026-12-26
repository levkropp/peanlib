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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 5 3
= 26 12
imp 27 7
all 28
imp 29 7
* 1 5
s 31
= 4 32
imp 33 7
all 34
imp 35 7
* 3 32
+ 37 1
= 12 38
imp 39 7
all 40
imp 41 7
imp 42 7
imp 36 43
imp 44 7
v n4
s 46
+ 47 3
v n6
s 49
* 50 5
s 51
= 48 52
imp 53 7
all 54
imp 55 7
* 3 52
+ 57 46
= 12 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 56 63
imp 64 7
s 5
+ 66 3
v n7
= 67 68
imp 69 7
all 70
imp 71 7
s 12
+ 73 3
v n3
s 75
* 76 46
s 77
= 74 78
imp 79 7
all 80
imp 81 7
v n5
* 3 78
+ 84 12
= 83 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 82 90
imp 91 7
v n10
= 4 93
imp 94 7
all 95
imp 96 7
v n11
= 11 98
imp 99 7
all 100
imp 101 7
= 3 93
imp 18 103
imp 102 104
all 105
imp 106 7
imp 97 107
imp 108 7
* 12 12
v n12
* 111 5
+ 110 112
v n13
* 111 3
+ 114 115
= 113 116
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
* 98 5
+ 111 128
* 98 3
+ 0 130
= 129 131
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
imp 138 7
+ 1 3
= 140 46
imp 141 7
all 142
imp 143 7
= 48 93
imp 145 7
all 146
imp 147 7
imp 148 7
imp 144 149
imp 150 7
= 140 5
imp 152 7
all 153
imp 154 7
= 67 93
imp 156 7
all 157
imp 158 7
imp 159 7
imp 155 160
imp 161 7
* 83 12
+ 163 128
+ 111 130
= 164 165
imp 166 7
all 167
imp 168 7
imp 169 7
all 170
imp 171 7
imp 172 7
imp 162 173
imp 174 7
imp 175 7
imp 151 176
imp 177 7
imp 178 7
imp 139 179
imp 180 7
imp 181 7
imp 127 182
imp 183 7
imp 184 7
imp 109 185
imp 186 7
v n9
= 48 188
imp 189 7
all 190
imp 191 7
= 67 188
imp 193 7
all 194
imp 195 7
imp 196 7
imp 192 197
imp 198 7
imp 199 7
imp 187 200
imp 201 7
imp 202 7
all 203
imp 204 7
= 3 12
imp 205 206
imp 205 7
imp 208 17
imp 209 7
imp 207 210
imp 211 7
* 12 5
s 213
+ 214 3
s 76
* 216 46
s 217
= 215 218
imp 219 7
all 220
imp 221 7
* 3 218
+ 223 213
= 83 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 222 229
imp 230 7
imp 231 7
imp 212 232
imp 233 7
imp 234 7
imp 92 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 72 243
all 244
imp 245 7
imp 65 246
imp 247 7
imp 248 7
imp 45 249
imp 250 7
imp 251 7
all 252
imp 253 7
imp 254 7
all 255
imp 256 7
= 140 32
imp 258 7
all 259
imp 260 7
+ 37 0
= 12 262
imp 263 7
all 264
imp 265 7
imp 266 7
imp 261 267
imp 268 7
+ 76 3
= 270 52
imp 271 7
all 272
imp 273 7
+ 57 75
= 12 275
imp 276 7
all 277
imp 278 7
imp 279 7
imp 274 280
imp 281 7
imp 205 17
= 3 0
imp 208 284
imp 285 7
imp 283 286
imp 287 7
+ 12 5
s 289
+ 290 3
= 291 218
imp 292 7
all 293
imp 294 7
+ 223 289
= 83 296
imp 297 7
all 298
imp 299 7
imp 300 7
imp 295 301
imp 302 7
imp 303 7
imp 288 304
imp 305 7
imp 306 7
imp 92 307
imp 308 7
imp 309 7
all 310
imp 311 7
imp 312 7
all 313
imp 314 7
imp 72 315
all 316
imp 317 7
imp 282 318
imp 319 7
imp 320 7
imp 269 321
imp 322 7
imp 323 7
all 324
imp 325 7
imp 326 7
all 327
imp 328 7
* 2 5
= 12 330
= 74 49
imp 332 7
all 333
imp 334 7
* 73 75
s 336
= 67 337
imp 338 7
all 339
imp 340 7
* 3 337
+ 342 5
= 46 343
imp 344 7
all 345
imp 346 7
imp 347 7
imp 341 348
imp 349 7
* 5 98
s 351
+ 352 3
s 73
* 354 75
s 355
= 353 356
imp 357 7
all 358
imp 359 7
* 3 356
+ 361 351
= 46 362
imp 363 7
all 364
imp 365 7
imp 366 7
imp 360 367
imp 368 7
imp 350 369
imp 335 370
all 371
all 372
* 47 5
s 374
= 270 375
imp 376 7
all 377
imp 378 7
* 3 375
+ 380 75
= 12 381
imp 382 7
all 383
imp 384 7
imp 385 7
imp 379 386
imp 387 7
imp 388 7
imp 373 389
imp 390 7
imp 391 7
imp 45 392
imp 393 7
imp 394 7
all 395
imp 396 7
imp 397 7
all 398
imp 399 7
* 68 5
+ 83 401
* 68 3
+ 12 403
= 402 404
imp 405 7
all 406
imp 407 7
imp 408 7
all 409
imp 410 7
imp 411 7
imp 400 412
imp 413 7
imp 414 7
imp 331 415
imp 416 7
imp 417 7
all 418
imp 419 7
imp 420 7
all 421
imp 422 7
imp 329 423
imp 257 424
all 425
all 426
imp 30 427
all 428
imp 25 429
all 430
all 431
* 73 68
s 433
= 67 434
imp 435 7
all 436
imp 437 7
v n8
* 3 434
+ 440 5
= 439 441
imp 442 7
all 443
imp 444 7
imp 445 7
imp 438 446
imp 447 7
imp 448 350
imp 335 449
all 450
all 451
imp 452 7
imp 388 453
imp 454 7
imp 455 7
all 456
imp 457 7
imp 458 7
all 459
imp 460 7
all 461
all 462
all 463
all 464
= 4 75
imp 466 7
all 467
imp 468 7
= 11 46
imp 470 7
all 471
imp 472 7
= 3 75
imp 18 474
imp 473 475
all 476
imp 477 7
imp 469 478
imp 479 7
= 140 75
imp 481 7
all 482
imp 483 7
+ 1 5
= 485 12
imp 484 486
+ 75 3
= 488 1
imp 489 7
all 490
imp 491 7
= 5 0
imp 492 493
imp 494 7
imp 487 495
imp 496 7
* 73 5
s 498
+ 499 3
= 500 356
imp 501 7
all 502
imp 503 7
+ 361 498
= 46 505
imp 506 7
all 507
imp 508 7
imp 509 7
imp 504 510
imp 511 7
imp 350 512
imp 335 513
all 514
all 515
imp 516 389
imp 517 7
imp 518 7
imp 45 519
imp 520 7
imp 521 7
all 522
imp 523 7
imp 524 7
all 525
imp 526 7
* 46 5
+ 12 528
* 46 3
+ 75 530
= 529 531
imp 532 7
all 533
imp 534 7
imp 535 7
all 536
imp 537 7
imp 527 538
imp 497 539
imp 480 540
all 541
all 542
all 543
= 12 1
imp 545 7
* 75 3
= 547 66
imp 548 7
all 549
imp 550 7
imp 551 480
imp 527 552
imp 497 553
imp 546 554
all 555
all 556
all 557
imp 558 7
imp 544 559
imp 560 7
imp 561 7
imp 465 562
imp 563 7
= 4 46
imp 565 7
all 566
imp 567 7
= 11 83
imp 569 7
all 570
imp 571 7
= 3 46
imp 18 573
imp 572 574
all 575
imp 576 7
imp 568 577
imp 578 7
* 49 5
+ 110 580
* 49 3
+ 68 582
= 581 583
imp 584 7
all 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 590 7
all 591
imp 592 7
imp 593 7
* 83 5
+ 49 595
* 83 3
+ 0 597
= 596 598
imp 599 7
all 600
imp 601 7
imp 602 7
all 603
imp 604 7
imp 605 7
+ 1 12
= 607 75
imp 144 608
+ 46 3
= 610 1
imp 611 7
all 612
imp 613 7
= 12 0
imp 614 615
imp 616 7
imp 609 617
imp 618 7
= 2 0
imp 620 493
= 140 2
imp 622 7
all 623
imp 624 7
= 67 2
imp 626 7
all 627
imp 628 7
* 2 12
+ 630 3
= 631 46
imp 632 7
imp 629 633
imp 634 7
imp 635 7
all 636
imp 637 7
imp 625 638
imp 639 7
imp 621 640
imp 641 7
* 5 188
s 643
+ 644 3
= 645 356
imp 646 7
all 647
imp 648 7
+ 361 643
= 46 650
imp 651 7
all 652
imp 653 7
imp 654 7
imp 649 655
imp 656 7
imp 350 657
imp 335 658
all 659
all 660
imp 661 389
imp 662 7
imp 663 7
imp 45 664
imp 665 7
imp 666 7
all 667
imp 668 7
imp 669 7
all 670
imp 671 7
+ 12 595
+ 46 597
= 673 674
imp 675 7
all 676
imp 677 7
imp 678 7
all 679
imp 680 7
= 75 2
imp 682 7
imp 683 7
imp 681 684
imp 685 7
imp 672 686
imp 642 687
imp 619 688
imp 606 689
imp 594 690
imp 579 691
imp 564 692
imp 432 693
all 694
all 695
all 696
all 697
all 698"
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
s 51
+ 231 1
= 232 5
imp 233 89
all 234
imp 235 89
= 59 17
imp 237 89
all 238
imp 239 89
= 1 51
imp 241 89
= 1 5
imp 242 243
imp 240 244
all 245
imp 246 89
imp 236 247
imp 248 89
imp 249 236
all 250
* 51 5
s 252
= 232 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 51
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 0
imp 267 89
all 268
imp 269 89
s 127
* 271 142
s 272
= 184 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 17
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n8
= 232 288
imp 289 89
all 290
imp 291 89
v n9
= 59 293
imp 294 89
all 295
imp 296 89
= 1 288
imp 242 298
imp 297 299
all 300
imp 301 89
imp 292 302
imp 303 89
* 17 17
v n10
* 306 5
+ 305 307
v n11
* 306 1
+ 309 310
= 308 311
imp 312 89
all 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
* 293 5
+ 306 323
* 293 1
+ 0 325
= 324 326
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
+ 51 1
= 335 142
imp 336 89
all 337
imp 338 89
s 142
+ 340 1
= 341 288
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
= 335 5
imp 349 89
all 350
imp 351 89
= 7 288
imp 353 89
all 354
imp 355 89
imp 356 89
imp 352 357
imp 358 89
* 278 17
+ 360 323
+ 306 325
= 361 362
imp 363 89
all 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
imp 359 370
imp 371 89
imp 372 89
imp 348 373
imp 374 89
imp 375 89
imp 334 376
imp 377 89
imp 378 89
imp 322 379
imp 380 89
imp 381 89
imp 304 382
imp 383 89
v n7
= 341 385
imp 386 89
all 387
imp 388 89
= 7 385
imp 390 89
all 391
imp 392 89
imp 393 89
imp 389 394
imp 395 89
imp 396 89
imp 384 397
imp 398 89
imp 399 89
all 400
imp 401 89
= 1 17
imp 402 403
imp 402 89
imp 405 241
imp 406 89
imp 404 407
imp 408 89
s 69
+ 410 1
s 271
* 412 142
s 413
= 411 414
imp 415 89
all 416
imp 417 89
* 1 414
+ 419 69
= 278 420
imp 421 89
all 422
imp 423 89
imp 424 89
imp 418 425
imp 426 89
imp 427 89
imp 409 428
imp 429 89
imp 430 89
imp 287 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
imp 270 439
all 440
imp 441 89
imp 266 442
imp 443 89
imp 444 89
imp 266 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
all 453
all 454
all 455
= 335 6
imp 457 89
all 458
imp 459 89
all 460
= 335 17
imp 462 89
all 463
imp 464 89
= 335 69
imp 466 89
all 467
imp 468 89
imp 352 469
imp 465 470
all 471
all 472
* 127 1
= 474 17
imp 475 89
all 476
imp 477 89
= 474 69
imp 479 89
all 480
imp 481 89
imp 478 482
all 483
all 484
all 485
imp 188 123
all 487
all 488
= 25 69
imp 490 89
all 491
imp 492 89
imp 352 493
all 494
all 495
= 8 127
imp 497 89
all 498
imp 499 89
imp 500 240
imp 352 501
all 502
imp 136 89
imp 503 504
imp 505 89
imp 506 89
imp 352 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
= 7 271
imp 515 89
all 516
imp 517 89
* 271 1
+ 519 5
= 520 17
imp 521 89
all 522
imp 523 89
imp 524 89
imp 518 525
imp 526 89
imp 527 89
all 528
imp 529 89
all 530
all 531
* 183 127
s 533
= 7 534
imp 535 89
all 536
imp 537 89
* 534 1
+ 539 5
= 540 142
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 1 534
+ 548 5
= 142 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 538 554
imp 555 89
imp 547 556
all 557
all 558
all 559
all 560
imp 556 89
all 562
imp 563 89
all 564
all 565
all 566
imp 352 212
all 568
* 5 5
* 5 570
s 571
= 58 572
imp 573 89
all 574
imp 575 89
imp 352 576
all 577
* 127 17
* 579 59
* 163 70
= 580 581
all 582
all 583
all 584
all 585
= 8 142
imp 587 89
all 588
imp 589 89
= 59 278
imp 591 89
all 592
imp 593 89
imp 590 594
imp 352 595
all 596
= 25 127
imp 598 89
all 599
imp 600 89
= 7 17
imp 602 89
all 603
imp 604 89
* 183 278
s 606
* 607 5
* 271 278
s 609
* 610 1
s 611
= 608 612
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 605 619
imp 601 620
imp 597 621
imp 339 622
all 623
all 624
all 625
all 626
s 70
* 5 628
+ 629 1
* 17 630
s 631
* 410 628
= 632 633
all 634
all 635
all 636
= 59 127
imp 638 89
all 639
imp 640 89
imp 219 641
imp 352 642
all 643
= 7 127
imp 645 89
all 646
imp 647 89
* 6 142
s 649
* 650 1
* 273 17
s 652
= 651 653
imp 654 89
all 655
imp 656 89
imp 648 657
all 658
imp 659 89
all 660
imp 661 89
imp 644 662
imp 465 663
all 664
all 665
s 519
+ 579 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 271
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
* 273 1
= 680 5
imp 681 89
all 682
imp 683 89
+ 278 5
= 685 280
imp 686 89
all 687
imp 688 89
imp 689 89
imp 277 690
imp 691 89
imp 684 692
imp 287 693
all 694
all 695
all 696
all 697
all 698
= 335 127
imp 700 89
all 701
imp 702 89
= 59 142
imp 704 89
all 705
imp 706 89
imp 500 707
imp 352 708
all 709
= 5 280
imp 711 89
all 712
imp 713 89
imp 714 89
imp 277 715
imp 716 89
= 184 278
imp 718 89
all 719
imp 720 89
v n6
* 183 722
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 385 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
= 127 730
imp 738 89
all 739
imp 740 89
imp 741 89
imp 728 742
imp 743 89
imp 737 744
imp 721 745
all 746
all 747
imp 748 89
imp 717 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 500 754
imp 710 755
imp 703 756
all 757
all 758
all 759
all 760
imp 556 590
all 762
all 763
all 764
all 765
imp 215 605
all 767
all 768
s 278
= 341 770
imp 771 89
all 772
imp 773 89
* 340 5
+ 775 127
= 776 278
* 340 1
+ 778 17
= 779 278
imp 780 219
imp 777 781
imp 774 782
all 783
all 784
all 785
all 786
all 787
all 788
= 184 271
imp 790 89
all 791
imp 792 89
+ 519 17
= 794 142
imp 795 89
all 796
imp 797 89
imp 798 89
imp 793 799
imp 800 89
= 520 142
imp 802 89
all 803
imp 804 89
imp 805 89
imp 518 806
imp 807 89
imp 808 119
imp 801 809
all 810
all 811
all 812
all 813
imp 556 547
all 815
all 816
all 817
all 818
= 7 273
imp 820 89
all 821
imp 822 89
+ 279 5
= 278 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 823 829
imp 830 89
imp 831 119
imp 287 832
all 833
all 834
all 835
all 836
all 837
= 143 5
imp 839 89
all 840
imp 841 89
* 183 142
s 843
= 7 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 5
= 127 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 737 857
imp 721 858
all 859
all 860
imp 861 89
all 862
imp 863 89
imp 842 864
imp 503 865
imp 352 866
all 867
all 868
all 869
all 870
+ 271 1
s 775
= 872 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 127
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
= 184 722
imp 887 89
all 888
imp 889 89
* 183 385
s 891
= 7 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 5
= 288 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 905 556
imp 890 906
all 907
all 908
imp 909 89
imp 886 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
all 918
all 919
all 920
all 921
* 770 5
s 923
= 341 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 142
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
= 7 722
imp 938 89
all 939
imp 940 89
= 232 309
imp 942 89
all 943
imp 944 89
v n12
= 59 946
imp 947 89
all 948
imp 949 89
= 1 309
imp 242 951
imp 950 952
all 953
imp 954 89
imp 945 955
imp 956 89
v n13
* 958 5
+ 305 959
v n14
* 958 1
+ 961 962
= 960 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
* 946 5
+ 958 975
* 946 1
+ 0 977
= 976 978
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
= 341 309
imp 987 89
all 988
imp 989 89
imp 990 89
imp 339 991
imp 992 89
= 7 309
imp 994 89
all 995
imp 996 89
imp 997 89
imp 352 998
imp 999 89
+ 360 975
+ 958 977
= 1001 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1000 1010
imp 1011 89
imp 1012 89
imp 993 1013
imp 1014 89
imp 1015 89
imp 986 1016
imp 1017 89
imp 1018 89
imp 974 1019
imp 1020 89
imp 1021 89
imp 957 1022
imp 1023 89
= 341 306
imp 1025 89
all 1026
imp 1027 89
= 7 306
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1028 1033
imp 1034 89
imp 1035 89
imp 1024 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 403
imp 1041 89
imp 1043 241
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 428
imp 1048 89
imp 1049 89
imp 287 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 941 1058
all 1059
imp 1060 89
imp 937 1061
imp 1062 89
imp 1063 89
imp 266 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 232 722
imp 1073 89
all 1074
imp 1075 89
= 59 385
imp 1077 89
all 1078
imp 1079 89
= 1 722
imp 242 1081
imp 1080 1082
all 1083
imp 1084 89
imp 1076 1085
imp 1086 89
* 288 5
+ 305 1088
* 288 1
+ 293 1090
= 1089 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
* 385 5
+ 288 1103
* 385 1
+ 0 1105
= 1104 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
= 341 722
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 339 1119
imp 1120 89
imp 941 89
imp 352 1122
imp 1123 89
+ 360 1103
+ 288 1105
= 1125 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1124 1134
imp 1135 89
imp 1136 89
imp 1121 1137
imp 1138 89
imp 1139 89
imp 1114 1140
imp 1141 89
imp 1142 89
imp 1102 1143
imp 1144 89
imp 1145 89
imp 1087 1146
imp 1147 89
= 341 278
imp 1149 89
all 1150
imp 1151 89
= 7 278
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1152 1157
imp 1158 89
imp 1159 89
imp 1148 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 403
imp 1165 89
imp 1167 241
imp 1168 89
imp 1166 1169
imp 1170 89
* 142 127
s 1172
+ 1173 1
s 770
* 1175 5
s 1176
= 1174 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 1172
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
s 722
= 7 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 1058
all 1196
imp 1197 89
imp 1190 1198
imp 1199 89
imp 1200 89
imp 266 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1171 1209
imp 1072 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 232 306
imp 1218 89
all 1219
imp 1220 89
= 59 309
imp 1222 89
all 1223
imp 1224 89
= 1 306
imp 242 1226
imp 1225 1227
all 1228
imp 1229 89
imp 1221 1230
imp 1231 89
+ 305 975
= 1233 1002
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
* 309 5
+ 946 1245
* 309 1
+ 0 1247
= 1246 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1028 89
imp 339 1257
imp 1258 89
imp 352 1033
imp 1260 89
+ 360 1245
+ 946 1247
= 1262 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1261 1271
imp 1272 89
imp 1273 89
imp 1259 1274
imp 1275 89
imp 1276 89
imp 1256 1277
imp 1278 89
imp 1279 89
imp 1244 1280
imp 1281 89
imp 1282 89
imp 1232 1283
imp 1284 89
= 341 293
imp 1286 89
all 1287
imp 1288 89
= 7 293
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1289 1294
imp 1295 89
imp 1296 89
imp 1285 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 403
imp 1302 89
imp 1304 241
imp 1305 89
imp 1303 1306
imp 1307 89
imp 1308 428
imp 1309 89
imp 1310 89
imp 287 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1156 1319
all 1320
imp 1321 89
imp 886 1322
imp 1323 89
imp 1324 89
imp 266 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
all 1336
all 1337
all 1338
all 1339
= 335 253
imp 1341 89
all 1342
imp 1343 89
+ 258 0
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 402 241
imp 405 206
imp 1354 89
imp 1353 1355
imp 1356 89
s 18
+ 1358 1
= 1359 414
imp 1360 89
all 1361
imp 1362 89
+ 419 18
= 278 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1357 1372
imp 1373 89
imp 1374 89
imp 287 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 270 1383
all 1384
imp 1385 89
imp 1352 1386
imp 1387 89
imp 1388 89
imp 1352 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
all 1397
all 1398
all 1399
imp 1041 241
imp 1043 206
imp 1402 89
imp 1401 1403
imp 1404 89
imp 1405 1372
imp 1406 89
imp 1407 89
imp 287 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 941 1416
all 1417
imp 1418 89
imp 937 1419
imp 1420 89
imp 1421 89
imp 1352 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1165 241
imp 1167 206
imp 1432 89
imp 1431 1433
imp 1434 89
+ 142 127
s 1436
+ 1437 1
= 1438 1177
imp 1439 89
all 1440
imp 1441 89
+ 1182 1436
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1195 1416
all 1451
imp 1452 89
imp 1450 1453
imp 1454 89
imp 1455 89
imp 1352 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1435 1464
imp 1430 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
imp 1302 241
imp 1304 206
imp 1474 89
imp 1473 1475
imp 1476 89
imp 1477 1372
imp 1478 89
imp 1479 89
imp 287 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1156 1488
all 1489
imp 1490 89
imp 886 1491
imp 1492 89
imp 1493 89
imp 1352 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
all 1505
all 1506
all 1507
all 1508
* 1191 5
s 1510
= 341 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 142
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 393 1319
all 1525
imp 1526 89
imp 1524 1527
imp 1528 89
imp 1529 89
imp 266 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 872 1511
imp 1539 89
all 1540
imp 1541 89
+ 1516 127
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 393 1488
all 1551
imp 1552 89
imp 1550 1553
imp 1554 89
imp 1555 89
imp 1352 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
* 231 5
= 17 1565
* 5 309
s 1567
+ 1568 1
s 183
* 1570 127
s 1571
= 1569 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 1567
= 142 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 556 1585
imp 890 1586
all 1587
all 1588
imp 886 89
imp 1589 1590
imp 1591 89
imp 1592 89
imp 266 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
+ 278 1103
+ 17 1105
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1601 1611
imp 1612 89
imp 1613 89
imp 1566 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1564 1622
imp 1538 1623
all 1624
all 1625
imp 219 1626
all 1627
imp 249 1628
all 1629
all 1630
= 232 127
imp 1632 89
all 1633
imp 1634 89
= 1 127
imp 242 1636
imp 707 1637
all 1638
imp 1639 89
imp 1635 1640
imp 1641 89
+ 51 5
= 1643 17
imp 703 1644
= 128 51
imp 1646 89
all 1647
imp 1648 89
= 5 0
imp 1649 1650
imp 1651 89
imp 1645 1652
imp 1653 89
* 183 5
s 1655
+ 1656 1
= 1657 1572
imp 1658 89
all 1659
imp 1660 89
+ 1577 1655
= 142 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 556 1669
imp 890 1670
all 1671
all 1672
imp 1673 1590
imp 1674 89
imp 1675 89
imp 266 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
* 142 5
+ 17 1685
* 142 1
+ 127 1687
= 1686 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1684 1695
imp 1654 1696
imp 1642 1697
all 1698
all 1699
all 1700
= 17 51
imp 1702 89
= 474 6
imp 1704 89
all 1705
imp 1706 89
imp 1707 1642
imp 1684 1708
imp 1654 1709
imp 1703 1710
all 1711
all 1712
all 1713
imp 1714 89
imp 1701 1715
imp 1716 89
imp 1717 89
imp 922 1718
imp 1719 89
imp 1720 1629
imp 1631 1721
all 1722
all 1723
= 184 0
imp 1725 89
all 1726
imp 1727 89
imp 1728 1670
all 1729
all 1730
imp 266 89
imp 1731 1732
imp 1733 89
imp 1734 89
imp 266 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
* 183 288
s 1744
= 7 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 5
= 293 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 737
imp 721 1759
all 1760
all 1761
= 184 127
imp 1763 89
all 1764
imp 1765 89
= 278 850
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 848 1771
imp 1772 89
imp 1773 737
imp 1766 1774
imp 1762 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
all 1782
= 184 1191
imp 1784 89
all 1785
imp 1786 89
imp 1787 1670
all 1788
all 1789
* 340 127
s 1791
+ 1792 1
s 340
* 1794 5
s 1795
= 1793 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 1791
= 17 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 89
imp 1790 1810
imp 1811 89
imp 1812 89
imp 266 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1684 1821
all 1822
all 1823
imp 1684 89
all 1825
imp 1826 89
all 1827
* 5 722
s 1829
+ 1830 1
= 1831 1572
imp 1832 89
all 1833
imp 1834 89
+ 1577 1829
= 142 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 556 1843
imp 1728 1844
all 1845
all 1846
= 872 253
imp 1848 89
all 1849
imp 1850 89
+ 258 127
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 1859 89
imp 1847 1860
imp 1861 89
imp 1862 89
imp 266 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 241
all 1872
all 1873
* 5 385
s 1875
+ 1876 1
= 1877 1572
imp 1878 89
all 1879
imp 1880 89
+ 1577 1875
= 142 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1881 1887
imp 1888 89
imp 556 1889
imp 1787 1890
all 1891
all 1892
= 872 1796
imp 1894 89
all 1895
imp 1896 89
+ 1801 127
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1893 1906
imp 1907 89
imp 1908 89
imp 266 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 184 385
imp 1918 89
all 1919
imp 1920 89
* 5 288
s 1922
+ 1923 1
= 1924 1572
imp 1925 89
all 1926
imp 1927 89
+ 1577 1922
= 142 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 556 1936
imp 1921 1937
all 1938
all 1939
= 872 924
imp 1941 89
all 1942
imp 1943 89
+ 929 127
= 17 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
imp 1952 89
imp 1940 1953
imp 1954 89
imp 1955 89
imp 266 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
* 1 127
= 5 1965
imp 1966 89
imp 1964 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1917 1972
all 1973
all 1974
all 1975
imp 937 89
imp 1940 1977
imp 1978 89
imp 1979 89
imp 266 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1964 119
imp 1988 1989
all 1990
all 1991
all 1992
all 1993
= 872 278
imp 1995 89
all 1996
imp 1997 89
+ 1172 17
= 1999 278
imp 2000 89
imp 1998 2001
imp 2002 89
+ 1685 1
= 2004 278
imp 2005 89
imp 1156 2006
imp 2007 89
= 127 5
= 17 1
imp 2010 89
imp 2009 2011
imp 2012 89
imp 2008 2013
imp 2003 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
= 17 0
imp 2022 1650
= 7 142
imp 2024 89
all 2025
imp 2026 89
+ 579 1
= 2028 142
imp 2029 89
imp 2027 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 703 2035
imp 2036 89
imp 2023 2037
imp 2038 89
imp 2022 206
+ 163 1
= 2041 142
imp 2042 89
imp 2027 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 703 2048
imp 2049 89
imp 2040 2050
imp 2051 89
imp 2052 119
imp 2039 2053
all 2054
all 2055
all 2056
all 2057
+ 69 1
= 2059 127
imp 2060 89
imp 648 2061
imp 2062 89
imp 2063 2039
all 2064
all 2065
all 2066
all 2067
= 7 770
imp 2069 89
all 2070
imp 2071 89
imp 2072 1488
all 2073
imp 2074 89
imp 1905 2075
imp 2076 89
imp 2077 89
imp 1352 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
= 232 946
imp 2087 89
all 2088
imp 2089 89
= 59 958
imp 2091 89
all 2092
imp 2093 89
= 1 946
imp 242 2095
imp 2094 2096
all 2097
imp 2098 89
imp 2090 2099
imp 2100 89
* 961 5
+ 305 2102
v n15
* 961 1
+ 2104 2105
= 2103 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
+ 961 959
+ 0 962
= 2118 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
= 341 946
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 339 2132
imp 2133 89
= 7 946
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 352 2139
imp 2140 89
+ 360 959
= 2142 963
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2141 2150
imp 2151 89
imp 2152 89
imp 2134 2153
imp 2154 89
imp 2155 89
imp 2127 2156
imp 2157 89
imp 2158 89
imp 2117 2159
imp 2160 89
imp 2161 89
imp 2101 2162
imp 2163 89
imp 990 998
imp 2165 89
imp 2166 89
imp 2164 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 241
imp 2172 89
imp 2174 206
imp 2175 89
imp 2173 2176
imp 2177 89
imp 2178 1372
imp 2179 89
imp 2180 89
imp 287 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 393 2189
all 2190
imp 2191 89
imp 1524 2192
imp 2193 89
imp 2194 89
imp 1352 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
= 232 385
imp 2204 89
all 2205
imp 2206 89
= 59 288
imp 2208 89
all 2209
imp 2210 89
= 1 385
imp 242 2212
imp 2211 2213
all 2214
imp 2215 89
imp 2207 2216
imp 2217 89
+ 305 323
= 2219 362
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
+ 293 1088
+ 0 1090
= 2231 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
= 335 278
imp 2241 89
all 2242
imp 2243 89
+ 770 1
= 2245 385
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 352 394
imp 2253 89
* 722 17
+ 2255 1088
= 2256 1091
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2254 2264
imp 2265 89
imp 2266 89
imp 2252 2267
imp 2268 89
imp 2269 89
imp 2240 2270
imp 2271 89
imp 2272 89
imp 2230 2273
imp 2274 89
imp 2275 89
imp 2218 2276
imp 2277 89
= 2245 722
imp 2279 89
all 2280
imp 2281 89
imp 2282 1122
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 241
imp 2290 89
imp 2292 206
imp 2293 89
imp 2291 2294
imp 2295 89
= 17 8
imp 2297 89
imp 2296 2298
imp 2299 89
imp 2300 89
imp 2203 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2086 2309
all 2310
all 2311
all 2312
all 2313
all 2314
= 232 293
imp 2316 89
all 2317
imp 2318 89
= 59 306
imp 2320 89
all 2321
imp 2322 89
= 1 293
imp 242 2324
imp 2323 2325
all 2326
imp 2327 89
imp 2319 2328
imp 2329 89
+ 305 1245
= 2331 1263
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
+ 309 307
+ 0 310
= 2343 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 1289 89
imp 339 2353
imp 2354 89
imp 352 1294
imp 2356 89
+ 360 307
= 2358 311
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2357 2366
imp 2367 89
imp 2368 89
imp 2355 2369
imp 2370 89
imp 2371 89
imp 2352 2372
imp 2373 89
imp 2374 89
imp 2342 2375
imp 2376 89
imp 2377 89
imp 2330 2378
imp 2379 89
imp 345 357
imp 2381 89
imp 2382 89
imp 2380 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 241
imp 2388 89
imp 2390 206
imp 2391 89
imp 2389 2392
imp 2393 89
imp 2394 1372
imp 2395 89
imp 2396 89
imp 287 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 270 2405
all 2406
imp 2407 89
imp 1859 2408
imp 2409 89
imp 2410 89
imp 1352 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 206
all 2420
all 2421
all 2422
all 2423
* 278 5
+ 305 2425
* 278 1
+ 722 2427
= 2426 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
+ 278 1685
+ 0 1687
= 2440 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
= 335 0
imp 2450 89
all 2451
imp 2452 89
imp 703 89
imp 2453 2454
imp 2455 89
imp 648 89
imp 352 2457
imp 2458 89
* 0 17
+ 2460 1685
+ 278 1687
= 2461 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2459 2470
imp 2471 89
imp 2472 89
imp 2456 2473
imp 2474 89
imp 2475 89
imp 2449 2476
imp 2477 89
imp 2478 89
imp 2439 2479
imp 2480 89
imp 2481 89
imp 1642 2482
imp 2483 89
imp 703 2457
imp 2485 89
imp 2486 89
imp 2484 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 241
imp 2492 89
imp 2494 206
imp 2495 89
imp 2493 2496
imp 2497 89
imp 2498 206
all 2499
all 2500
all 2501
= 70 5
imp 2503 89
all 2504
imp 2505 89
imp 207 123
imp 2506 2507
all 2508
all 2509
= 48 5
imp 2511 89
all 2512
imp 2513 89
imp 2514 206
all 2515
imp 240 119
imp 2506 2517
all 2518
all 2519
= 70 142
imp 2521 89
all 2522
imp 2523 89
= 70 127
imp 2525 89
all 2526
imp 2527 89
imp 707 641
imp 594 2529
all 2530
imp 2531 89
imp 2528 2532
imp 2533 89
imp 2534 89
imp 2524 2535
imp 2536 89
imp 707 240
imp 594 2538
all 2539
imp 2540 89
imp 641 2541
imp 2542 89
imp 2543 89
imp 707 2544
imp 2545 89
imp 2546 119
imp 2537 2547
all 2548
all 2549
all 2550
all 2551
= 8 0
imp 2553 89
all 2554
imp 2555 89
imp 2556 206
all 2557
imp 240 240
imp 102 2559
all 2560
imp 2561 89
imp 92 2562
imp 2563 89
imp 2564 89
imp 102 2565
imp 2566 89
all 2567
imp 2063 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 352 2574
all 2575
all 2576
imp 2022 1636
+ 474 5
= 2579 142
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 648 2584
imp 2585 89
imp 703 2586
imp 2587 89
imp 2578 2588
imp 2589 89
imp 2063 2590
all 2591
all 2592
all 2593
all 2594
imp 1650 403
+ 70 5
= 2597 127
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 605 2602
imp 2603 89
imp 465 2604
imp 2605 89
imp 2596 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
all 2611
all 2612
= 474 18
imp 2614 89
all 2615
imp 2616 89
= 474 5
imp 2618 89
all 2619
imp 2620 89
imp 2617 2621
imp 478 2622
all 2623
all 2624
all 2625
imp 2617 478
imp 2621 2627
all 2628
all 2629
all 2630
+ 17 163
+ 0 474
= 2632 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 2506
all 2641
all 2642
+ 142 2425
+ 127 2427
= 2644 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
+ 127 2425
+ 17 2427
= 2653 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
= 2644 2654
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2661 2668
imp 2652 2669
all 2670
all 2671
all 2672
all 2673
+ 127 1685
+ 17 1687
= 2675 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 1695
all 2684
all 2685
all 2686
= 1687 127
imp 2688 89
all 2689
imp 2690 89
imp 2683 2661
imp 2691 2692
all 2693
all 2694
all 2695
all 2696
imp 2506 2640
all 2698
all 2699
imp 594 240
imp 707 2701
all 2702
imp 2703 89
imp 707 2704
imp 2705 89
imp 2706 89
imp 641 2707
imp 2708 89
imp 641 2701
all 2710
imp 2711 89
imp 707 2712
imp 2713 89
imp 2714 89
imp 240 2715
imp 2716 89
imp 2709 2717
imp 2652 2718
all 2719
all 2720
all 2721
all 2722
imp 1650 206
imp 465 2571
imp 2725 89
imp 2724 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
all 2731
all 2732
imp 2590 2063
imp 2039 2734
imp 703 2735
all 2736
all 2737
all 2738
all 2739
imp 2590 2060
imp 2039 2741
all 2742
all 2743
all 2744
all 2745
+ 142 474
= 2632 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2608 2754
all 2755
all 2756
all 2757
imp 641 240
imp 707 2759
all 2760
imp 2761 89
imp 240 2762
imp 2763 89
imp 2764 89
imp 641 2765
imp 2766 89
imp 641 2538
all 2768
imp 2769 89
imp 641 2770
imp 2771 89
imp 2772 89
imp 240 2773
imp 2774 89
imp 2767 2775
all 2776
all 2777
all 2778
* 288 278
+ 2780 142
= 2781 385
* 288 17
+ 1172 2783
+ 1685 1090
+ 2785 722
= 2784 2786
+ 17 2425
* 288 2788
* 385 127
+ 2789 2790
* 278 127
+ 1 2792
* 288 2793
+ 2794 1103
+ 2795 722
= 2791 2796
imp 2787 2797
imp 2782 2798
all 2799
all 2800
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
= 128 142
imp 2809 89
all 2810
imp 2811 89
* 722 127
+ 2813 360
* 722 5
+ 2815 2427
+ 2816 142
= 2814 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2767 2830
imp 2812 2831
all 2832
all 2833
all 2834
all 2835
all 2831
all 2837
all 2838
+ 360 1685
= 2840 1688
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 465 2850
imp 2767 2851
all 2852
all 2853
all 2854
* 17 142
+ 2856 2425
* 17 127
+ 2858 2427
= 2857 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2652 2866
all 2867
all 2868
all 2869
all 2870
+ 161 2425
+ 579 2427
= 2872 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2652 2880
all 2881
all 2882
all 2883
all 2884
+ 2255 2425
= 2886 2645
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2027 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 703 2899
imp 2506 2900
imp 2537 2901
all 2902
all 2903
all 2904
all 2905
imp 119 2506
all 2907
all 2908
imp 240 241
imp 641 2910
all 2911
= 55 17
imp 2913 89
all 2914
imp 2915 89
= 59 51
imp 2917 89
all 2918
imp 2919 89
imp 240 2920
imp 641 2921
all 2922
imp 2923 89
imp 97 2924
imp 2925 89
imp 2926 89
imp 2916 2927
imp 2928 89
imp 2912 2929
all 2930
all 2931
imp 641 241
imp 240 2933
all 2934
imp 2912 2935
all 2936
all 2937
imp 1650 89
imp 249 2935
imp 201 2940
imp 2939 2941
all 2942
all 2943
= 232 17
imp 2945 89
all 2946
imp 2947 89
imp 242 403
imp 641 2949
all 2950
imp 2951 89
imp 2948 2952
imp 2953 89
+ 305 1685
= 2955 2462
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
+ 142 163
= 2967 2633
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 605 89
imp 352 2976
imp 2977 89
imp 1766 89
imp 465 2979
imp 2980 89
+ 579 1685
= 2982 2462
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2459 2990
imp 2991 89
imp 2992 89
imp 2981 2993
imp 2994 89
imp 2995 89
imp 2449 2996
imp 2997 89
imp 2998 89
imp 2439 2999
imp 3000 89
imp 3001 89
imp 1642 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2978 3007
imp 2975 3008
imp 2966 3009
imp 2954 3010
all 3011
all 3012
all 3013
imp 1766 2457
imp 3015 89
imp 3016 89
imp 3004 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2978 3022
imp 2975 3023
imp 2966 3024
imp 2954 3025
all 3026
all 3027
all 3028
= 232 142
imp 3030 89
all 3031
imp 3032 89
= 1 142
imp 242 3034
imp 594 3035
all 3036
imp 3037 89
imp 3033 3038
imp 3039 89
+ 305 2815
* 722 1
+ 385 3042
= 3041 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
+ 722 2425
+ 0 2427
= 3055 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
= 872 142
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 703 3069
imp 3070 89
imp 2027 89
imp 352 3072
imp 3073 89
= 2872 2428
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3074 3082
imp 3083 89
imp 3084 89
imp 3071 3085
imp 3086 89
imp 3087 89
imp 3064 3088
imp 3089 89
imp 3090 89
imp 3054 3091
imp 3092 89
imp 3093 89
imp 3040 3094
imp 3095 89
imp 3068 3072
imp 3097 89
imp 3098 89
imp 3096 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 241
imp 3104 89
imp 3106 206
imp 3107 89
imp 3105 3108
imp 3109 89
imp 3110 241
imp 2981 3111
imp 2449 3112
imp 2439 3113
imp 1642 3114
all 3115
all 3116
all 3117
all 3118
+ 305 163
= 3120 2747
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
+ 127 69
+ 0 70
= 3132 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 2380 1297
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 241
imp 3146 89
imp 3148 206
imp 3149 89
imp 3147 3150
imp 3151 89
imp 3152 1372
imp 3153 89
imp 3154 89
imp 287 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 2072 3163
all 3164
imp 3165 89
imp 1905 3166
imp 3167 89
imp 3168 89
imp 1352 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 243
all 3178
imp 605 3179
all 3180
imp 3141 3181
imp 3131 3182
imp 249 3183
all 3184
all 3185
imp 2072 1319
all 3187
imp 3188 89
imp 1905 3189
imp 3190 89
imp 3191 89
imp 266 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2172 403
imp 2174 241
imp 3202 89
imp 3201 3203
imp 3204 89
imp 3205 428
imp 3206 89
imp 3207 89
imp 287 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 393 3216
all 3217
imp 3218 89
imp 1524 3219
imp 3220 89
imp 3221 89
imp 266 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2290 1636
imp 2292 241
imp 3232 89
imp 3231 3233
imp 3234 89
= 17 59
imp 3236 89
imp 3235 3237
imp 3238 89
imp 3239 89
imp 3230 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3200 3248
all 3249
all 3250
all 3251
all 3252
all 3253
imp 2388 403
imp 2390 241
imp 3256 89
imp 3255 3257
imp 3258 89
imp 3259 428
imp 3260 89
imp 3261 89
imp 287 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 270 3270
all 3271
imp 3272 89
imp 1859 3273
imp 3274 89
imp 3275 89
imp 266 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 241
all 3285
all 3286
all 3287
all 3288
imp 2492 206
imp 2494 241
imp 3291 89
imp 3290 3292
imp 3293 89
imp 3294 241
all 3295
all 3296
all 3297
imp 1731 1860
imp 3299 89
imp 3300 89
imp 266 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 241
all 3310
imp 1790 1906
imp 3312 89
imp 3313 89
imp 266 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 1921 1670
all 3323
all 3324
imp 3325 1953
imp 3326 89
imp 3327 89
imp 266 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 183 1
= 5 3337
imp 3338 89
imp 3336 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3322 3344
all 3345
all 3346
imp 3104 243
imp 3106 241
imp 3349 89
imp 3348 3350
imp 3351 89
imp 3352 243
imp 2981 3353
imp 2449 3354
imp 2439 3355
imp 1642 3356
all 3357
all 3358
all 3359
all 3360
= 341 1177
imp 3362 89
all 3363
imp 3364 89
+ 1182 142
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 1285 1036
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 403
imp 3378 89
imp 3380 241
imp 3381 89
imp 3379 3382
imp 3383 89
imp 3384 428
imp 3385 89
imp 3386 89
imp 287 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 1195 3395
all 3396
imp 3397 89
imp 3373 3398
imp 3399 89
imp 3400 89
imp 266 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3336 119
imp 3409 3410
all 3411
all 3412
imp 605 3413
all 3414
imp 3141 3415
imp 3131 3416
imp 249 3417
all 3418
all 3419
imp 1720 1698
imp 1631 3421
all 3422
all 3423
all 3424
imp 2920 241
all 3426
= 183 127
s 385
* 3429 5
s 3430
= 872 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 127
= 17 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
imp 1024 2167
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 403
imp 3449 89
imp 3451 241
imp 3452 89
imp 3450 3453
imp 3454 89
imp 3455 428
imp 3456 89
imp 3457 89
imp 287 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 356 3466
all 3467
imp 3468 89
imp 3444 3469
imp 3470 89
imp 3471 89
imp 266 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 2131 2139
imp 3483 89
imp 3484 89
imp 2164 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 403
imp 3490 89
imp 3492 241
imp 3493 89
imp 3491 3494
imp 3495 89
imp 3496 428
imp 3497 89
imp 3498 89
imp 287 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 1156 3507
all 3508
imp 3509 89
imp 886 3510
imp 3511 89
imp 3512 89
imp 266 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
= 232 958
imp 3525 89
all 3526
imp 3527 89
= 59 961
imp 3529 89
all 3530
imp 3531 89
= 1 958
imp 242 3533
imp 3532 3534
all 3535
imp 3536 89
imp 3528 3537
imp 3538 89
* 2104 5
+ 305 3540
v n16
* 2104 1
+ 3542 3543
= 3541 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
+ 2104 2102
+ 0 2105
= 3556 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
= 341 958
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 339 3570
imp 3571 89
= 7 958
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 352 3577
imp 3578 89
+ 360 2102
= 3580 2106
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3579 3588
imp 3589 89
imp 3590 89
imp 3572 3591
imp 3592 89
imp 3593 89
imp 3565 3594
imp 3595 89
imp 3596 89
imp 3555 3597
imp 3598 89
imp 3599 89
imp 3539 3600
imp 3601 89
imp 3602 1297
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 403
imp 3607 89
imp 3609 241
imp 3610 89
imp 3608 3611
imp 3612 89
imp 3613 428
imp 3614 89
imp 3615 89
imp 287 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 1156 3624
all 3625
imp 3626 89
imp 886 3627
imp 3628 89
imp 3629 89
imp 266 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
all 3641
v n17
+ 3643 977
= 1233 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
+ 3542 1245
= 3656 1248
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
+ 3542 1247
= 1262 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 1261 3673
imp 3674 89
imp 3675 89
imp 1259 3676
imp 3677 89
imp 3678 89
imp 3664 3679
imp 3680 89
imp 3681 89
imp 3655 3682
imp 3683 89
imp 3684 89
imp 1232 3685
imp 3686 89
imp 3687 1297
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 403
imp 3692 89
imp 3694 241
imp 3695 89
imp 3693 3696
imp 3697 89
imp 3698 428
imp 3699 89
imp 3700 89
imp 287 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 1156 3709
all 3710
imp 3711 89
imp 886 3712
imp 3713 89
imp 3714 89
imp 266 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
all 3726
all 3727
hyp
spec 1339 142 3729
spec 3728 127 3730
spec 3642 127 3731
spec 3524 127 3732
+ 127 2815
+ 278 3042
= 3734 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 142 231
imp 3743 89
imp 3744 89
imp 3742 3745
imp 3746 89
s 288
* 3748 5
s 3749
= 872 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 127
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3490 241
imp 3492 206
imp 3765 89
imp 3764 3766
imp 3767 89
imp 3768 1372
imp 3769 89
imp 3770 89
imp 287 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 1293 3779
all 3780
imp 3781 89
imp 3763 3782
imp 3783 89
imp 3784 89
imp 1352 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3569 3577
imp 3796 89
imp 3797 89
imp 3602 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 241
imp 3803 89
imp 3805 206
imp 3806 89
imp 3804 3807
imp 3808 89
imp 3809 1372
imp 3810 89
imp 3811 89
imp 287 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 1156 3820
all 3821
imp 3822 89
imp 886 3823
imp 3824 89
imp 3825 89
imp 1352 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
= 232 961
imp 3838 89
all 3839
imp 3840 89
= 59 2104
imp 3842 89
all 3843
imp 3844 89
= 1 961
imp 242 3846
imp 3845 3847
all 3848
imp 3849 89
imp 3841 3850
imp 3851 89
* 3542 5
+ 305 3853
* 3542 1
+ 3643 3855
= 3854 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
+ 3542 3540
+ 0 3543
= 3868 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
= 341 961
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 339 3882
imp 3883 89
= 7 961
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 352 3889
imp 3890 89
+ 360 3540
= 3892 3544
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3891 3900
imp 3901 89
imp 3902 89
imp 3884 3903
imp 3904 89
imp 3905 89
imp 3877 3906
imp 3907 89
imp 3908 89
imp 3867 3909
imp 3910 89
imp 3911 89
imp 3852 3912
imp 3913 89
imp 3914 1297
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 241
imp 3919 89
imp 3921 206
imp 3922 89
imp 3920 3923
imp 3924 89
imp 3925 1372
imp 3926 89
imp 3927 89
imp 287 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 1156 3936
all 3937
imp 3938 89
imp 886 3939
imp 3940 89
imp 3941 89
imp 1352 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
all 3953
v n18
+ 3955 977
= 1233 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
+ 3643 1245
= 3968 1248
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
+ 3643 1247
= 1262 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 1261 3985
imp 3986 89
imp 3987 89
imp 1259 3988
imp 3989 89
imp 3990 89
imp 3976 3991
imp 3992 89
imp 3993 89
imp 3967 3994
imp 3995 89
imp 3996 89
imp 1232 3997
imp 3998 89
imp 3999 1297
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 241
imp 4004 89
imp 4006 206
imp 4007 89
imp 4005 4008
imp 4009 89
imp 4010 1372
imp 4011 89
imp 4012 89
imp 287 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 1156 4021
all 4022
imp 4023 89
imp 886 4024
imp 4025 89
imp 4026 89
imp 1352 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
all 4038
all 4039
spec 1508 278 3729
spec 4040 142 4041
spec 3954 142 4042
spec 3837 142 4043
+ 142 1103
+ 722 1105
= 4045 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
= 278 231
imp 4054 89
imp 4055 89
imp 4053 4056
imp 4057 89
* 5 958
s 4059
+ 4060 1
= 4061 1572
imp 4062 89
all 4063
imp 4064 89
+ 1577 4059
= 142 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 556 4073
imp 890 4074
all 4075
all 4076
imp 4077 1590
imp 4078 89
imp 4079 89
imp 266 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
+ 278 323
+ 17 325
= 4089 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4088 4098
imp 4099 89
imp 4100 89
imp 1566 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
= 341 3750
imp 4109 89
all 4110
imp 4111 89
+ 3755 142
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4112 4118
imp 4119 89
imp 1293 3507
all 4121
imp 4122 89
imp 4120 4123
imp 4124 89
imp 4125 89
imp 266 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
s 293
* 4135 5
s 4136
= 2245 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 278
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 3803 403
imp 3805 241
imp 4152 89
imp 4151 4153
imp 4154 89
imp 4155 428
imp 4156 89
imp 4157 89
imp 287 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 1032 4166
all 4167
imp 4168 89
imp 4150 4169
imp 4170 89
imp 4171 89
imp 266 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 872 4137
imp 4181 89
all 4182
imp 4183 89
+ 4142 127
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 1032 3820
all 4193
imp 4194 89
imp 4192 4195
imp 4196 89
imp 4197 89
imp 1352 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
* 5 961
s 4207
+ 4208 1
= 4209 1572
imp 4210 89
all 4211
imp 4212 89
+ 1577 4207
= 142 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 556 4221
imp 890 4222
all 4223
all 4224
imp 4225 1590
imp 4226 89
imp 4227 89
imp 266 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
+ 722 307
+ 17 310
= 4237 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4236 4246
imp 4247 89
imp 4248 89
imp 1566 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4206 4257
imp 4180 4258
s 306
* 4260 5
s 4261
= 341 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 142
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 3881 3889
imp 4276 89
imp 4277 89
imp 3914 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 403
imp 4283 89
imp 4285 241
imp 4286 89
imp 4284 4287
imp 4288 89
imp 4289 428
imp 4290 89
imp 4291 89
imp 287 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 997 4300
all 4301
imp 4302 89
imp 4275 4303
imp 4304 89
imp 4305 89
imp 266 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
= 872 4262
imp 4315 89
all 4316
imp 4317 89
+ 4267 127
= 17 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4318 4324
imp 4325 89
imp 4283 241
imp 4285 206
imp 4328 89
imp 4327 4329
imp 4330 89
imp 4331 1372
imp 4332 89
imp 4333 89
imp 287 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 997 4342
all 4343
imp 4344 89
imp 4326 4345
imp 4346 89
imp 4347 89
imp 1352 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
* 5 2104
s 4357
+ 4358 1
= 4359 1572
imp 4360 89
all 4361
imp 4362 89
+ 1577 4357
= 142 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 556 4371
imp 890 4372
all 4373
all 4374
imp 4375 1590
imp 4376 89
imp 4377 89
imp 266 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
+ 278 1245
+ 17 1247
= 4387 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4386 4396
imp 4397 89
imp 4398 89
imp 1566 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4356 4407
imp 4314 4408
all 4409
+ 722 1
= 4411 722
imp 4412 89
all 4413
imp 4414 89
= 8 385
imp 4416 89
all 4417
imp 4418 89
s 309
* 4420 5
s 4421
= 341 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 142
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
= 232 2104
imp 4436 89
all 4437
imp 4438 89
= 59 3542
imp 4440 89
all 4441
imp 4442 89
= 1 2104
imp 242 4444
imp 4443 4445
all 4446
imp 4447 89
imp 4439 4448
imp 4449 89
* 3643 5
+ 305 4451
* 3643 1
+ 3955 4453
= 4452 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
+ 3643 3853
+ 0 3855
= 4466 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
= 341 2104
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 339 4480
imp 4481 89
= 7 2104
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 352 4487
imp 4488 89
+ 360 3853
= 4490 3856
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4489 4498
imp 4499 89
imp 4500 89
imp 4482 4501
imp 4502 89
imp 4503 89
imp 4475 4504
imp 4505 89
imp 4506 89
imp 4465 4507
imp 4508 89
imp 4509 89
imp 4450 4510
imp 4511 89
imp 4512 1297
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 403
imp 4517 89
imp 4519 241
imp 4520 89
imp 4518 4521
imp 4522 89
imp 4523 428
imp 4524 89
imp 4525 89
imp 287 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 2138 4534
all 4535
imp 4536 89
imp 4435 4537
imp 4538 89
imp 4539 89
imp 266 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
= 872 4422
imp 4549 89
all 4550
imp 4551 89
+ 4427 127
= 17 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4552 4558
imp 4559 89
imp 4517 241
imp 4519 206
imp 4562 89
imp 4561 4563
imp 4564 89
imp 4565 1372
imp 4566 89
imp 4567 89
imp 287 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 2138 4576
all 4577
imp 4578 89
imp 4560 4579
imp 4580 89
imp 4581 89
imp 1352 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
* 5 3542
s 4591
+ 4592 1
= 4593 1572
imp 4594 89
all 4595
imp 4596 89
+ 1577 4591
= 142 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 556 4605
imp 890 4606
all 4607
all 4608
imp 4609 1590
imp 4610 89
imp 4611 89
imp 266 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
+ 278 975
+ 17 977
= 4621 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4620 4630
imp 4631 89
imp 4632 89
imp 1566 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4590 4641
imp 4548 4642
all 4643
all 4644
imp 4419 4645
v n19
+ 4647 977
= 1233 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
+ 3955 1245
= 4660 1248
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
+ 3955 1247
= 1262 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 1261 4677
imp 4678 89
imp 4679 89
imp 1259 4680
imp 4681 89
imp 4682 89
imp 4668 4683
imp 4684 89
imp 4685 89
imp 4659 4686
imp 4687 89
imp 4688 89
imp 1232 4689
imp 4690 89
imp 4691 1297
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 403
imp 4696 89
imp 4698 241
imp 4699 89
imp 4697 4700
imp 4701 89
imp 4702 428
imp 4703 89
imp 4704 89
imp 287 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 393 4713
all 4714
imp 4715 89
imp 1524 4716
imp 4717 89
imp 4718 89
imp 266 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4696 241
imp 4698 206
imp 4729 89
imp 4728 4730
imp 4731 89
imp 4732 1372
imp 4733 89
imp 4734 89
imp 287 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 393 4743
all 4744
imp 4745 89
imp 1550 4746
imp 4747 89
imp 4748 89
imp 1352 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
* 5 3643
s 4758
+ 4759 1
= 4760 1572
imp 4761 89
all 4762
imp 4763 89
+ 1577 4758
= 142 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 556 4772
imp 890 4773
all 4774
all 4775
imp 4776 1590
imp 4777 89
imp 4778 89
imp 266 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 1611
imp 4788 89
imp 4789 89
imp 1566 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4757 4798
imp 4727 4799
all 4800
all 4801
imp 219 4802
all 4803
imp 249 4804
imp 1720 4805
imp 1631 4806
spec 1723 722 3729
spec 4807 278 4808
mp 1631 4809 3729
mp 1720 4810 3729
mp 1087 4811 3729
spec 4646 278 4812
spec 107 278 3729
mp 4415 4813 4814
spec 4410 5 4815
spec 4259 1 4816
mp 4134 4817 3729
mp 3793 4818 3729
+ 278 1088
+ 385 1090
= 4820 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
= 722 231
imp 4829 89
imp 4830 89
imp 4828 4831
imp 4832 89
+ 722 323
+ 288 325
= 4834 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
= 385 231
imp 4843 89
imp 4844 89
imp 4842 4845
imp 4846 89
= 184 946
imp 4848 89
all 4849
imp 4850 89
imp 4851 1670
all 4852
all 4853
imp 4326 89
imp 4854 4855
imp 4856 89
imp 4857 89
imp 266 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
spec 1827 722 3729
+ 385 307
+ 293 310
= 4870 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
= 288 231
imp 4879 89
imp 4880 89
imp 4878 4881
imp 4882 89
+ 17 1245
+ 306 1247
= 4884 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 1921 4222
all 4893
all 4894
imp 4895 1977
imp 4896 89
imp 4897 89
imp 266 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
+ 3748 1
= 4907 924
imp 4908 89
all 4909
imp 4910 89
+ 929 288
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 4895 4920
imp 4921 89
imp 4922 89
imp 266 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
= 184 288
imp 4932 89
all 4933
imp 4934 89
imp 4935 4372
all 4936
all 4937
+ 4135 1
= 4939 1511
imp 4940 89
all 4941
imp 4942 89
+ 1516 293
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 89
imp 4938 4952
imp 4953 89
imp 4954 89
imp 266 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 1550 89
imp 4938 4964
imp 4965 89
imp 4966 89
imp 266 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
= 722 1
imp 4975 4976
imp 4963 4977
= 184 293
imp 4979 89
all 4980
imp 4981 89
imp 4982 4606
all 4983
all 4984
= 341 3431
imp 4986 89
all 4987
imp 4988 89
+ 3436 142
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 4985 4998
imp 4999 89
imp 5000 89
imp 266 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 3444 89
imp 4985 5010
imp 5011 89
imp 5012 89
imp 266 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 119
imp 5009 5022
all 5023
imp 1921 4773
all 5025
all 5026
imp 5027 1977
imp 5028 89
imp 5029 89
imp 266 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5027 1953
imp 5039 89
imp 5040 89
imp 266 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 119
imp 5038 5050
all 5051
all 5052
spec 1993 293 3729
spec 5053 17 5054
spec 5024 278 5055
spec 4978 5 5056
imp 721 4372
all 5058
all 5059
* 271 5
s 5061
= 4939 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 293
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 89
imp 5060 5076
imp 5077 89
imp 5078 89
imp 266 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 231 0
imp 5088 2022
= 335 231
imp 5090 89
all 5091
imp 5092 89
= 7 231
imp 5094 89
all 5095
imp 5096 89
* 231 127
+ 5098 1
= 5099 293
imp 5100 89
imp 5097 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5093 5106
imp 5107 89
imp 5089 5108
imp 5109 89
= 722 0
imp 5088 5111
* 231 385
+ 5113 1
= 5114 293
imp 5115 89
imp 5097 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5093 5121
imp 5122 89
imp 5112 5123
imp 5124 89
= 385 0
imp 5088 5126
* 231 288
+ 5128 1
= 5129 306
imp 5130 89
imp 5097 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5093 5136
imp 5137 89
imp 5127 5138
imp 5139 89
imp 5088 206
+ 1565 1
= 5142 306
imp 5143 89
imp 5097 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5093 5149
imp 5150 89
imp 5141 5151
imp 5152 89
= 385 1
imp 5153 5154
imp 5140 5155
imp 5088 1650
* 231 17
+ 5158 1
= 5159 309
imp 5160 89
imp 5097 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5093 5166
imp 5167 89
imp 5157 5168
imp 5169 89
= 5142 309
imp 5171 89
imp 5097 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5093 5177
imp 5178 89
imp 5141 5179
imp 5180 89
imp 5181 119
imp 5170 5182
all 5183
= 2028 946
imp 5185 89
imp 2027 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 703 5191
imp 5192 89
imp 2023 5193
imp 5194 89
= 2041 946
imp 5196 89
imp 2027 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 703 5202
imp 5203 89
imp 2040 5204
imp 5205 89
imp 5206 119
imp 5195 5207
all 5208
all 5209
spec 2057 288 3729
spec 5210 231 5211
spec 5184 722 5212
spec 5156 17 5213
mp 5125 5214 3729
= 232 231
imp 5216 89
all 5217
imp 5218 89
+ 5158 51
= 5220 288
imp 5221 89
imp 5219 5222
imp 5223 89
= 127 0
imp 5088 5225
* 231 142
+ 5227 1
= 5228 306
imp 5229 89
imp 5097 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5093 5235
imp 5236 89
imp 5226 5237
imp 5238 89
imp 5103 5239
imp 5146 5170
all 5241
= 2059 309
imp 5243 89
imp 648 5244
imp 5245 89
imp 5246 5195
all 5247
all 5248
spec 2067 288 3729
spec 5249 231 5250
spec 5242 17 5251
spec 5240 51 5252
spec 107 231 3729
mp 5219 3729 5254
+ 5098 51
= 5256 1
s 5158
s 5098
= 5259 1
= 5259 208
= 288 1
+ 1191 1
s 4260
* 5264 5
s 5265
= 5263 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 722
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
= 7 4420
imp 5280 89
all 5281
imp 5282 89
imp 4479 4487
imp 5284 89
imp 5285 89
imp 4512 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 241
imp 5291 89
imp 5293 206
imp 5294 89
imp 5292 5295
imp 5296 89
imp 5297 1372
imp 5298 89
imp 5299 89
imp 287 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5283 5308
all 5309
imp 5310 89
imp 5279 5311
imp 5312 89
imp 5313 89
imp 1352 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
s 4420
* 5323 5
s 5324
= 872 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 127
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
s 946
= 7 5339
imp 5340 89
all 5341
imp 5342 89
= 232 3542
imp 5344 89
all 5345
imp 5346 89
= 59 3643
imp 5348 89
all 5349
imp 5350 89
= 1 3542
imp 242 5352
imp 5351 5353
all 5354
imp 5355 89
imp 5347 5356
imp 5357 89
* 3955 5
+ 305 5359
* 3955 1
+ 4647 5361
= 5360 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
+ 3955 4451
+ 0 4453
= 5374 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
= 341 3542
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 339 5388
imp 5389 89
= 7 3542
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 352 5395
imp 5396 89
+ 360 4451
= 5398 4454
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5397 5406
imp 5407 89
imp 5408 89
imp 5390 5409
imp 5410 89
imp 5411 89
imp 5383 5412
imp 5413 89
imp 5414 89
imp 5373 5415
imp 5416 89
imp 5417 89
imp 5358 5418
imp 5419 89
imp 5387 5395
imp 5421 89
imp 5422 89
imp 5420 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 241
imp 5428 89
imp 5430 206
imp 5431 89
imp 5429 5432
imp 5433 89
imp 5434 1372
imp 5435 89
imp 5436 89
imp 287 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5343 5445
all 5446
imp 5447 89
imp 5338 5448
imp 5449 89
imp 5450 89
imp 1352 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 298
= 4907 293
imp 5461 89
all 5462
imp 5463 89
= 232 3643
imp 5465 89
all 5466
imp 5467 89
= 59 3955
imp 5469 89
all 5470
imp 5471 89
= 1 3643
imp 242 5473
imp 5472 5474
all 5475
imp 5476 89
imp 5468 5477
imp 5478 89
* 4647 5
+ 305 5480
v n20
* 4647 1
+ 5482 5483
= 5481 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
+ 4647 5359
+ 0 5361
= 5496 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
= 341 3643
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 339 5510
imp 5511 89
= 7 3643
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 352 5517
imp 5518 89
+ 360 5359
= 5520 5362
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5519 5528
imp 5529 89
imp 5530 89
imp 5512 5531
imp 5532 89
imp 5533 89
imp 5505 5534
imp 5535 89
imp 5536 89
imp 5495 5537
imp 5538 89
imp 5539 89
imp 5479 5540
imp 5541 89
imp 5509 5517
imp 5543 89
imp 5544 89
imp 5542 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 241
imp 5550 89
imp 5552 206
imp 5553 89
imp 5551 5554
imp 5555 89
imp 5556 1372
imp 5557 89
imp 5558 89
imp 287 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 2072 5567
all 5568
imp 5569 89
imp 1905 5570
imp 5571 89
imp 5572 89
imp 1352 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 243
all 5582
imp 1032 5583
+ 958 474
= 3120 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
+ 946 69
= 5597 3133
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
v n21
+ 5606 1247
= 2331 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
+ 5482 307
= 5619 2344
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
+ 5482 310
= 2358 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 2357 5636
imp 5637 89
imp 5638 89
imp 2355 5639
imp 5640 89
imp 5641 89
imp 5627 5642
imp 5643 89
imp 5644 89
imp 5618 5645
imp 5646 89
imp 5647 89
imp 2330 5648
imp 5649 89
imp 5650 1297
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 241
imp 5655 89
imp 5657 206
imp 5658 89
imp 5656 5659
imp 5660 89
imp 5661 1372
imp 5662 89
imp 5663 89
imp 287 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 2072 5672
all 5673
imp 5674 89
imp 1905 5675
imp 5676 89
imp 5677 89
imp 1352 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 243
all 5687
imp 605 5688
all 5689
imp 5605 5690
imp 5596 5691
imp 249 5692
spec 3185 293 3729
spec 5693 288 5694
mp 2330 5695 3729
mp 2342 5696 3729
mp 2352 5697 3729
spec 5584 385 5698
= 4939 5
imp 5700 89
all 5701
imp 5702 89
spec 107 3429 3729
subst 5703 3429 288 3729 5704
mp 5464 5699 5705
spec 5460 127 5706
+ 3429 1
= 5708 5062
imp 5709 89
all 5710
imp 5711 89
+ 5067 385
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 2027 5445
all 5721
imp 5722 89
imp 5720 5723
imp 5724 89
imp 5725 89
imp 1352 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
= 1 3748
refl 3429
law 5736
subst 5735 3429 288 3729 5737
subst 5734 288 3429 5738 3729
mp 5322 5707 5739
refl 127
law 5741
subst 3034 127 385 5740 5742
subst 5262 127 5158 3729 5743
refl 385
law 5745
subst 298 385 5158 5744 5746
refl 5258
law 5748
subst 5261 5158 385 5747 5749
subst 5260 3429 288 3729 5750
+ 17 17
+ 51 5752
= 1 5259
+ 5752 51
+ 127 127
+ 5756 51
= 5757 1
+ 51 17
+ 17 5759
+ 127 335
+ 51 128
= 5761 5762
+ 142 8
+ 5 143
= 5764 5765
all 5766
spec 34 17 3729
spec 5767 51 5768
spec 5763 17 5769
+ 17 51
+ 17 5771
+ 127 51
+ 127 5773
= 5774 128
+ 1 127
= 128 5776
spec 15 17 3729
spec 5777 51 5778
refl 5772
law 5780
subst 5775 5771 5759 5779 5781
+ 5756 1
+ 127 128
= 5783 5784
+ 142 5
+ 5786 1
= 5787 5764
all 5788
spec 23 17 3729
spec 5789 17 5790
spec 5785 51 5791
subst 5758 5772 5760 5782 5792
subst 5758 5760 5753 5770 5793
s 5752
= 1 5757
+ 5752 0
s 5797
+ 5756 0
s 5799
= 5800 208
add0 5752
law 5802
refl 5798
law 5804
subst 5801 5797 5752 5803 5805
addS 5752 0
law 5807
subst 5758 5798 5795 5806 5808
refl 5755
law 5810
subst 5796 5755 5795 5809 5811
= 5098 1
+ 51 51
* 5814 17
* 5814 127
= 5816 1
* 51 17
+ 5818 5818
* 51 127
+ 5820 5820
= 5821 1
+ 17 5818
+ 127 5820
= 5824 128
spec 56 17 3729
refl 5823
law 5827
subst 5825 5818 17 5826 5828
+ 1 5820
= 5821 5830
refl 5819
law 5832
subst 5831 5818 17 5826 5833
subst 5822 5823 5752 5829 5834
* 5814 1
+ 55 55
= 5836 5837
* 1643 1
+ 55 59
= 5839 5840
all 5841
spec 80 51 3729
spec 5842 51 5843
spec 5838 17 5844
subst 5817 5819 5752 5835 5845
= 5098 1965
= 1 5814
= 5814 1
+ 51 0
s 5850
= 5851 208
add0 51
law 5853
refl 5851
law 5855
subst 5852 5850 51 5854 5856
addS 51 0
law 5858
subst 5849 5851 231 5857 5859
refl 5814
law 5861
subst 5848 5814 231 5860 5862
refl 5158
law 5864
subst 5847 231 5814 5863 5865
subst 5813 5815 5752 5846 5866
subst 5261 5158 5752 5867 5749
subst 5260 5795 5755 5812 5868
subst 5260 5755 5753 5794 5869
subst 5754 5258 5753 5870 5749
+ 1 51
= 5256 5872
refl 5220
law 5874
subst 5873 5158 5752 5867 5875
subst 5257 5755 5753 5794 5876
subst 5257 5753 5258 5871 5877
subst 5257 5258 288 5751 5878
mp 5221 5255 5879
intro 5880
mp 5224 5253 5881
mp 5110 5215 5882
subst 5087 722 17 5883 3729
mp 4931 5057 5884
mp 4906 5885 3729
refl 278
law 5887
subst 1081 278 5 5886 5888
= 4237 4871
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
+ 127 307
+ 722 310
= 5897 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
+ 142 1245
+ 385 1247
= 5906 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
+ 385 1245
= 5915 4388
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
= 5906 4388
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5922 5929
imp 5914 5930
+ 127 977
= 4621 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
+ 127 975
= 5940 4622
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 4629
imp 5939 5948
all 5949
+ 142 959
+ 127 962
= 5951 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
+ 127 959
+ 17 962
= 5960 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
= 5951 5961
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5968 5975
imp 5959 5976
all 5977
all 5978
spec 2673 288 3729
spec 5979 5 5980
spec 5950 142 5981
spec 5931 385 5982
+ 127 310
= 4237 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
= 4884 5907
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5922 5998
+ 17 975
= 6000 5932
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 5947 6007
all 6008
spec 2686 288 3729
spec 6009 142 6010
spec 5999 5 6011
mp 5991 6012 3729
mp 5905 5983 6013
= 1 278
= 5708 5266
imp 6016 89
all 6017
imp 6018 89
+ 5271 385
= 17 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6019 6025
imp 6026 89
imp 5291 403
imp 5293 241
imp 6029 89
imp 6028 6030
imp 6031 89
imp 6032 428
imp 6033 89
imp 6034 89
imp 287 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 5283 6043
all 6044
imp 6045 89
imp 6027 6046
imp 6047 89
imp 6048 89
imp 266 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
= 4907 5325
imp 6058 89
all 6059
imp 6060 89
+ 5330 288
= 17 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 5428 403
imp 5430 241
imp 6071 89
imp 6070 6072
imp 6073 89
imp 6074 428
imp 6075 89
imp 6076 89
imp 287 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 5343 6085
all 6086
imp 6087 89
imp 6069 6088
imp 6089 89
imp 6090 89
imp 266 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 184 958
imp 6100 89
all 6101
imp 6102 89
imp 6103 1670
all 6104
all 6105
imp 4560 89
imp 6106 6107
imp 6108 89
imp 6109 89
imp 266 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
= 278 1
imp 6118 6119
imp 6099 6120
s 5339
* 6122 5
s 6123
= 341 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 142
= 17 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
s 958
= 7 6138
imp 6139 89
all 6140
imp 6141 89
imp 5550 403
imp 5552 241
imp 6144 89
imp 6143 6145
imp 6146 89
imp 6147 428
imp 6148 89
imp 6149 89
imp 287 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6142 6158
all 6159
imp 6160 89
imp 6137 6161
imp 6162 89
imp 6163 89
imp 266 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
= 184 961
imp 6173 89
all 6174
imp 6175 89
imp 6176 1670
all 6177
all 6178
* 5339 5
s 6180
= 872 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 127
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6194 89
imp 6179 6195
imp 6196 89
imp 6197 89
imp 266 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 119
imp 6172 6207
all 6208
= 232 3955
imp 6210 89
all 6211
imp 6212 89
= 59 4647
imp 6214 89
all 6215
imp 6216 89
= 1 3955
imp 242 6218
imp 6217 6219
all 6220
imp 6221 89
imp 6213 6222
imp 6223 89
* 5482 5
+ 305 6225
* 5482 1
+ 5606 6227
= 6226 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
+ 5482 5480
+ 0 5483
= 6240 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
= 341 3955
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 339 6254
imp 6255 89
= 7 3955
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 352 6261
imp 6262 89
+ 360 5480
= 6264 5484
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6263 6272
imp 6273 89
imp 6274 89
imp 6256 6275
imp 6276 89
imp 6277 89
imp 6249 6278
imp 6279 89
imp 6280 89
imp 6239 6281
imp 6282 89
imp 6283 89
imp 6224 6284
imp 6285 89
imp 6253 6261
imp 6287 89
imp 6288 89
imp 6286 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 403
imp 6294 89
imp 6296 241
imp 6297 89
imp 6295 6298
imp 6299 89
imp 6300 428
imp 6301 89
imp 6302 89
imp 287 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 1195 6311
all 6312
imp 6313 89
imp 3373 6314
imp 6315 89
imp 6316 89
imp 266 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 3410
all 6326
all 6327
imp 1032 6328
v n22
+ 6330 977
= 1233 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
+ 5606 1245
= 6343 1248
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
= 1262 5607
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 1261 6359
imp 6360 89
imp 6361 89
imp 1259 6362
imp 6363 89
imp 6364 89
imp 6351 6365
imp 6366 89
imp 6367 89
imp 6342 6368
imp 6369 89
imp 6370 89
imp 1232 6371
imp 6372 89
imp 6373 1036
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 403
imp 6378 89
imp 6380 241
imp 6381 89
imp 6379 6382
imp 6383 89
imp 6384 428
imp 6385 89
imp 6386 89
imp 287 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 1195 6395
all 6396
imp 6397 89
imp 3373 6398
imp 6399 89
imp 6400 89
imp 266 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 3410
all 6410
all 6411
imp 605 6412
all 6413
imp 5605 6414
imp 5596 6415
imp 249 6416
spec 3419 293 3729
spec 6417 288 6418
mp 2330 6419 3729
mp 2342 6420 3729
mp 2352 6421 3729
spec 6329 385 6422
mp 5464 6423 5705
spec 6209 142 6424
spec 6121 1 6425
= 4907 5062
imp 6427 89
all 6428
imp 6429 89
+ 5067 288
= 17 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 2027 6085
all 6439
imp 6440 89
imp 6438 6441
imp 6442 89
imp 6443 89
imp 266 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
subst 6452 288 3429 5738 3729
mp 6057 6426 6453
mp 4866 6454 3729
refl 142
law 6456
subst 6015 142 1 6455 6457
= 335 293
imp 6459 89
all 6460
imp 6461 89
+ 51 385
= 6463 288
imp 6462 6464
+ 293 1
= 6466 51
imp 6467 89
all 6468
imp 6469 89
imp 6470 5126
imp 6471 89
imp 6465 6472
imp 6473 89
= 335 306
imp 6475 89
all 6476
imp 6477 89
+ 51 288
= 6479 293
imp 6478 6480
+ 306 1
= 6482 51
imp 6483 89
all 6484
imp 6485 89
= 288 0
imp 6486 6487
imp 6488 89
imp 6481 6489
imp 6490 89
imp 6118 4892
imp 6491 6492
imp 1232 6493
imp 1720 6494
imp 1631 6495
= 335 309
imp 6497 89
all 6498
imp 6499 89
= 1643 306
imp 6500 6501
+ 309 1
= 6503 51
imp 6504 89
all 6505
imp 6506 89
imp 6507 1650
imp 6508 89
imp 6502 6509
imp 6510 89
imp 1684 6007
imp 6511 6512
imp 957 6513
imp 1720 6514
imp 1631 6515
all 6516
spec 3424 288 3729
spec 6517 385 6518
spec 6496 1 6519
mp 1631 6520 3729
mp 1720 6521 3729
mp 2330 6522 3729
mp 6474 6523 3729
mp 4866 6524 3729
subst 4892 1 142 6458 6525
mp 5896 6014 6526
subst 4892 5 278 5889 6527
mp 4878 3729 6528
= 231 51
= 51 231
= 51 1
imp 6532 89
imp 236 6533
spec 204 51 3729
spec 6534 231 6535
mp 5219 6536 5254
= 1 231
refl 231
law 6539
subst 6538 231 51 3729 6540
mp 6531 6537 6541
intro 6542
* 231 1
= 6544 51
imp 6545 89
all 6546
imp 6547 89
spec 3426 231 3729
= 5158 51
spec 6546 17 3729
= 3429 231
inj 385 51
law 6553
= 3748 1
subst 6555 288 231 3729 3729
mp 6552 6554 6556
subst 5813 385 51 6557 5747
mp 6550 6551 6558
intro 6559
mp 6548 6549 6560
mp 6530 6543 6561
intro 6562
mp 4880 6529 6563
intro 6564
mp 4883 3729 6565
intro 6566
gen 6567
mp 4868 4869 6568
intro 6569
dne 6570
intro 6571
mp 4097 3729 3729
intro 6573
intro 6574
mp 4099 3729 6575
intro 6576
dne 6577
mp 4097 6572 6578
intro 6579
mp 4088 3729 3729
intro 6581
intro 6582
mp 4099 3729 6583
intro 6584
dne 6585
mp 4088 6580 6586
intro 6587
mp 4100 3729 3729
intro 6589
intro 6590
mp 4102 3729 6591
intro 6592
dne 6593
mp 4100 6588 6594
intro 6595
mp 1566 3729 3729
intro 6597
intro 6598
mp 4102 3729 6599
intro 6600
dne 6601
mp 1566 6596 6602
intro 6603
mp 4103 6604 3729
mp 4847 3729 6605
intro 6606
gen 6607
mp 4105 3729 6608
intro 6609
dne 6610
mp 4833 3729 6611
intro 6612
gen 6613
mp 4108 4819 6614
intro 6615
dne 6616
mp 4058 3729 6617
intro 6618
gen 6619
mp 3795 4044 6620
intro 6621
dne 6622
mp 3747 3729 6623
intro 6624
gen 6625
mp 3482 3733 6626
intro 6627
dne 6628
intro 6629
= 142 1
= 1 271
= 271 1
= 1 5773
= 5773 1
+ 17 0
s 6636
+ 127 0
s 6638
= 6639 208
add0 17
law 6641
refl 6637
law 6643
subst 6640 6636 17 6642 6644
addS 17 0
law 6646
subst 6635 6637 183 6645 6647
refl 5771
law 6649
subst 6634 5771 183 6648 6650
subst 6633 5771 5759 5779 6651
refl 183
law 6653
subst 6632 183 5759 6652 6654
+ 51 127
= 1 6656
= 5759 127
imp 339 6658
= 143 51
imp 6660 89
all 6661
imp 6662 89
imp 6663 2022
imp 6664 89
imp 6659 6665
mp 6659 3729 3729
intro 6667
intro 6668
mp 6666 3729 6669
intro 6670
dne 6671
imp 236 352
imp 5093 6673
imp 123 352
imp 465 6675
all 6676
spec 140 51 3729
spec 6677 231 6678
spec 6674 127 6679
spec 117 51 3729
mp 5093 6680 6681
spec 250 127 3729
mp 3040 6683 3729
mp 3033 6682 6684
mp 339 6672 6685
refl 5759
law 6687
subst 6657 5759 127 6686 6688
subst 6631 5759 183 6655 6689
subst 3034 127 183 6690 5742
mp 3428 6630 6691
intro 6692
intro 6693
intro 6694
intro 6695
intro 6696
intro 6697
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
intro 6705
spec 2519 1 3729
spec 2518 51 6707
mp 2920 6708 3729
spec 97 1 3729
mp 97 6709 6710
intro 6711
gen 6712
mp 3427 6706 6713
intro 6714
imp 6666 89
+ 142 2427
= 2788 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 3336 6724
imp 6716 6725
imp 3040 6726
= 232 278
imp 6728 89
all 6729
imp 6730 89
= 59 722
imp 6732 89
all 6733
imp 6734 89
imp 242 6015
imp 6735 6736
all 6737
imp 6738 89
imp 6731 6739
imp 6740 89
= 1643 142
imp 2244 6742
+ 278 1
= 6744 51
imp 6745 89
all 6746
imp 6747 89
imp 6748 1650
imp 6749 89
imp 6743 6750
imp 6751 89
+ 17 2815
+ 127 3042
= 6753 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 1684 6761
imp 6752 6762
imp 6741 6763
all 6764
mp 1717 3729 3729
intro 6766
intro 6767
mp 1719 3729 6768
intro 6769
dne 6770
mp 1701 3729 3729
intro 6772
intro 6773
mp 1716 6771 6774
intro 6775
dne 6776
spec 1700 17 6777
spec 6765 5 6778
spec 6727 1 6779
intro 6780
intro 6781
gen 6782
gen 6783
gen 6784
mp 3425 6715 6785
intro 6786
s 6
+ 6788 1
= 6789 17
imp 6790 89
all 6791
imp 6792 89
s 1175
* 6794 5
s 6795
= 341 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 142
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
s 1191
= 7 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 3395
all 6815
imp 6816 89
imp 6809 6817
imp 6818 89
imp 6819 89
imp 266 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
= 184 3429
imp 6829 89
all 6830
imp 6831 89
imp 6832 1670
all 6833
all 6834
= 872 1177
imp 6836 89
all 6837
imp 6838 89
+ 1182 127
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
imp 6835 6848
imp 6849 89
imp 6850 89
imp 266 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 119
imp 6828 6860
all 6861
all 6862
imp 6793 6863
imp 3414 6864
all 6865
s 1565
= 341 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 142
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
= 7 51
imp 6881 89
all 6882
imp 6883 89
imp 3146 403
imp 3148 241
imp 6886 89
imp 6885 6887
imp 6888 89
imp 6889 428
imp 6890 89
imp 6891 89
imp 287 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6884 6900
all 6901
imp 6902 89
imp 6880 6903
imp 6904 89
imp 6905 89
imp 266 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 3309 119
imp 6914 6915
all 6916
all 6917
imp 352 6918
ind 3414
= 341 253
imp 6921 89
all 6922
imp 6923 89
+ 258 142
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 270 3466
all 6933
imp 6934 89
imp 6932 6935
imp 6936 89
imp 6937 89
imp 266 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
= 335 722
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 2453 6951
imp 6952 89
+ 2460 1103
= 6954 1126
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 1124 6962
imp 6963 89
imp 6964 89
imp 6953 6965
imp 6966 89
imp 6967 89
imp 1114 6968
imp 6969 89
imp 6970 89
imp 1102 6971
imp 6972 89
imp 6973 89
imp 1087 6974
imp 6975 89
imp 6950 1122
imp 6977 89
imp 6978 89
imp 6976 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 206
imp 6984 89
imp 6986 241
imp 6987 89
imp 6985 6988
imp 6989 89
= 127 59
imp 6991 89
imp 6990 6992
imp 6993 89
imp 6994 89
imp 6946 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
= 872 6867
imp 7003 89
all 7004
imp 7005 89
+ 6872 127
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 6884 3395
all 7015
imp 7016 89
imp 7014 7017
imp 7018 89
imp 7019 89
imp 266 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 270 3507
all 7029
imp 7030 89
imp 6932 7031
imp 7032 89
imp 7033 89
imp 266 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
= 335 385
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 2453 7047
imp 7048 89
+ 2460 1088
= 7050 1091
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 2254 7058
imp 7059 89
imp 7060 89
imp 7049 7061
imp 7062 89
imp 7063 89
imp 2240 7064
imp 7065 89
imp 7066 89
imp 2230 7067
imp 7068 89
imp 7069 89
imp 2218 7070
imp 7071 89
imp 7046 394
imp 7073 89
imp 7074 89
imp 7072 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 206
imp 7080 89
imp 7082 241
imp 7083 89
imp 7081 7084
imp 7085 89
imp 7086 3237
imp 7087 89
imp 7088 89
imp 7042 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7028 7097
imp 2072 3466
all 7099
imp 7100 89
imp 1905 7101
imp 7102 89
imp 7103 89
imp 266 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 393 4166
all 7113
imp 7114 89
imp 1524 7115
imp 7116 89
imp 7117 89
imp 266 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
= 2245 288
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 2244 7131
imp 7132 89
+ 2255 323
= 7134 362
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 359 7142
imp 7143 89
imp 7144 89
imp 7133 7145
imp 7146 89
imp 7147 89
imp 334 7148
imp 7149 89
imp 7150 89
imp 322 7151
imp 7152 89
imp 7153 89
imp 304 7154
imp 7155 89
imp 7130 357
imp 7157 89
imp 7158 89
imp 7156 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 1636
imp 7164 89
imp 7166 241
imp 7167 89
imp 7165 7168
imp 7169 89
imp 7170 3237
imp 7171 89
imp 7172 89
imp 7126 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7112 7181
all 7182
imp 2164 1297
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 403
imp 7188 89
imp 7190 241
imp 7191 89
imp 7189 7192
imp 7193 89
imp 7194 428
imp 7195 89
imp 7196 89
imp 287 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 2072 7205
all 7206
imp 7207 89
imp 1905 7208
imp 7209 89
imp 7210 89
imp 266 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 3914 2167
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 403
imp 7224 89
imp 7226 241
imp 7227 89
imp 7225 7228
imp 7229 89
imp 7230 428
imp 7231 89
imp 7232 89
imp 287 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 393 7241
all 7242
imp 7243 89
imp 1524 7244
imp 7245 89
imp 7246 89
imp 266 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
= 2245 293
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 2244 7260
imp 7261 89
+ 2255 307
= 7263 311
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 2357 7271
imp 7272 89
imp 7273 89
imp 7262 7274
imp 7275 89
imp 7276 89
imp 2352 7277
imp 7278 89
imp 7279 89
imp 2342 7280
imp 7281 89
imp 7282 89
imp 2330 7283
imp 7284 89
imp 7285 2285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 1636
imp 7290 89
imp 7292 241
imp 7293 89
imp 7291 7294
imp 7295 89
imp 7296 3237
imp 7297 89
imp 7298 89
imp 7255 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7219 7307
all 7308
all 7309
+ 3542 977
= 1233 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
+ 2104 1245
= 7323 1248
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
+ 2104 1247
= 1262 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 1261 7340
imp 7341 89
imp 7342 89
imp 1259 7343
imp 7344 89
imp 7345 89
imp 7331 7346
imp 7347 89
imp 7348 89
imp 7322 7349
imp 7350 89
imp 7351 89
imp 1232 7352
imp 7353 89
imp 7354 1297
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 403
imp 7359 89
imp 7361 241
imp 7362 89
imp 7360 7363
imp 7364 89
imp 7365 428
imp 7366 89
imp 7367 89
imp 287 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 2072 7376
all 7377
imp 7378 89
imp 1905 7379
imp 7380 89
imp 7381 89
imp 266 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
+ 3955 2105
= 2103 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
+ 3643 959
= 7403 2119
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
+ 3643 962
= 2142 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 2141 7420
imp 7421 89
imp 7422 89
imp 2134 7423
imp 7424 89
imp 7425 89
imp 7411 7426
imp 7427 89
imp 7428 89
imp 7402 7429
imp 7430 89
imp 7431 89
imp 2101 7432
imp 7433 89
imp 7434 2167
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 403
imp 7439 89
imp 7441 241
imp 7442 89
imp 7440 7443
imp 7444 89
imp 7445 428
imp 7446 89
imp 7447 89
imp 287 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 393 7456
all 7457
imp 7458 89
imp 1524 7459
imp 7460 89
imp 7461 89
imp 266 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
+ 958 325
= 2219 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
+ 946 1088
= 7483 2232
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
+ 946 1090
= 2256 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 2254 7500
imp 7501 89
imp 7502 89
imp 2252 7503
imp 7504 89
imp 7505 89
imp 7491 7506
imp 7507 89
imp 7508 89
imp 7482 7509
imp 7510 89
imp 7511 89
imp 2218 7512
imp 7513 89
imp 7514 2285
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 1636
imp 7519 89
imp 7521 241
imp 7522 89
imp 7520 7523
imp 7524 89
imp 7525 3237
imp 7526 89
imp 7527 89
imp 7470 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7390 7536
all 7537
all 7538
all 7539
spec 3253 127 3729
spec 7540 17 7541
spec 7310 17 7542
spec 7183 0 7543
spec 7098 5 7544
mp 6914 7545 3729
= 127 17
= 69 1
* 51 51
= 7549 1
= 2245 253
imp 7551 89
all 7552
imp 7553 89
+ 258 278
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 89
imp 1731 7563
imp 7564 89
imp 7565 89
imp 266 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
spec 3310 17 3729
mp 7574 7575 3729
refl 17
law 7577
subst 1636 17 51 7576 7578
spec 56 51 3729
subst 7550 51 17 7579 7580
= 64 7549
imp 1859 7031
imp 7583 89
imp 7584 89
imp 266 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 241
imp 3602 2383
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 403
imp 7599 89
imp 7601 241
imp 7602 89
imp 7600 7603
imp 7604 89
imp 7605 428
imp 7606 89
imp 7607 89
imp 287 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 270 7616
all 7617
imp 7618 89
imp 1859 7619
imp 7620 89
imp 7621 89
imp 266 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 241
all 7631
= 2331 3977
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
+ 3542 307
= 7644 2344
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
+ 3542 310
= 2358 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 2357 7661
imp 7662 89
imp 7663 89
imp 2355 7664
imp 7665 89
imp 7666 89
imp 7652 7667
imp 7668 89
imp 7669 89
imp 7643 7670
imp 7671 89
imp 7672 89
imp 2330 7673
imp 7674 89
imp 7675 2383
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 403
imp 7680 89
imp 7682 241
imp 7683 89
imp 7681 7684
imp 7685 89
imp 7686 428
imp 7687 89
imp 7688 89
imp 287 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 270 7697
all 7698
imp 7699 89
imp 1859 7700
imp 7701 89
imp 7702 89
imp 266 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 241
all 7712
all 7713
spec 3288 278 3729
spec 7714 142 7715
spec 7632 142 7716
spec 7594 5 7717
mp 6946 7718 3729
refl 5
law 7720
subst 403 5 51 7719 7721
= 55 7549
imp 7086 241
+ 309 2427
= 2426 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
+ 306 1685
= 7737 2441
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
+ 306 1687
= 2461 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 2459 7754
imp 7755 89
imp 7756 89
imp 2456 7757
imp 7758 89
imp 7759 89
imp 7745 7760
imp 7761 89
imp 7762 89
imp 7736 7763
imp 7764 89
imp 7765 89
imp 1642 7766
imp 7767 89
imp 7768 2487
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 206
imp 7773 89
imp 7775 241
imp 7776 89
imp 7774 7777
imp 7778 89
imp 7779 241
all 7780
spec 3297 278 3729
spec 7781 142 7782
spec 7724 1 7783
mp 6990 7784 3729
refl 1
law 7786
subst 243 1 51 7785 7787
refl 7549
law 7789
subst 7723 51 1 7788 7790
subst 7582 51 5 7722 7791
subst 7548 7549 17 7581 7792
subst 6631 59 17 7793 3729
intro 7794
mp 6991 3729 3729
intro 7796
intro 7797
mp 6993 3729 7798
intro 7799
dne 7800
mp 6991 7795 7801
intro 7802
mp 6990 3729 3729
intro 7804
intro 7805
mp 6993 3729 7806
intro 7807
dne 7808
mp 6990 7803 7809
intro 7810
mp 6994 3729 3729
intro 7812
intro 7813
mp 6996 3729 7814
intro 7815
dne 7816
mp 6994 7811 7817
intro 7818
mp 6946 3729 3729
intro 7820
intro 7821
mp 6996 3729 7822
intro 7823
dne 7824
mp 6946 7819 7825
intro 7826
mp 6997 7827 3729
mp 7547 3729 7828
intro 7829
gen 7830
mp 6999 3729 7831
intro 7832
dne 7833
mp 37 3729 7834
intro 7835
gen 7836
mp 7002 7546 7837
intro 7838
dne 7839
intro 7840
intro 7841
gen 7842
gen 7843
intro 7844
mp 6919 6920 7845
s 3429
* 7847 5
s 7848
= 341 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 142
= 17 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
= 7 3748
imp 7863 89
all 7864
imp 7865 89
imp 7866 3507
all 7867
imp 7868 89
imp 7862 7869
imp 7870 89
imp 7871 89
imp 266 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
= 335 1191
imp 7881 89
all 7882
imp 7883 89
+ 6810 1
= 7885 385
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
* 3429 17
+ 7893 1088
= 7894 1091
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 2254 7902
imp 7903 89
imp 7904 89
imp 7892 7905
imp 7906 89
imp 7907 89
imp 2240 7908
imp 7909 89
imp 7910 89
imp 2230 7911
imp 7912 89
imp 7913 89
imp 2218 7914
imp 7915 89
imp 7889 394
imp 7917 89
imp 7918 89
imp 7916 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
= 1 340
imp 7924 7925
imp 7924 89
imp 7927 241
imp 7928 89
imp 7926 7929
imp 7930 89
imp 7931 6992
imp 7932 89
imp 7933 89
imp 7880 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
s 6810
* 7942 5
s 7943
= 872 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 127
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
= 7 7847
imp 7958 89
all 7959
imp 7960 89
imp 7961 3466
all 7962
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 89
imp 266 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
s 3748
* 7976 5
s 7977
= 341 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 142
= 17 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
= 7 4135
imp 7992 89
all 7993
imp 7994 89
imp 7995 4166
all 7996
imp 7997 89
imp 7991 7998
imp 7999 89
imp 8000 89
imp 266 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
= 335 3429
imp 8010 89
all 8011
imp 8012 89
+ 7847 1
= 8014 288
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
* 3748 17
+ 8022 323
= 8023 362
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 359 8031
imp 8032 89
imp 8033 89
imp 8021 8034
imp 8035 89
imp 8036 89
imp 334 8037
imp 8038 89
imp 8039 89
imp 322 8040
imp 8041 89
imp 8042 89
imp 304 8043
imp 8044 89
imp 8018 357
imp 8046 89
imp 8047 89
imp 8045 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
= 1 770
imp 8053 8054
imp 8053 89
imp 8056 241
imp 8057 89
imp 8055 8058
imp 8059 89
imp 8060 3237
imp 8061 89
imp 8062 89
imp 8009 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 7975 8071
imp 2072 3507
all 8073
imp 8074 89
imp 1905 8075
imp 8076 89
imp 8077 89
imp 266 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 393 4300
all 8087
imp 8088 89
imp 1524 8089
imp 8090 89
imp 8091 89
imp 266 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 7259 1294
imp 8101 89
imp 8102 89
imp 7285 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 1636
imp 8108 89
imp 8110 241
imp 8111 89
imp 8109 8112
imp 8113 89
imp 8114 3237
imp 8115 89
imp 8116 89
imp 8100 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8086 8125
all 8126
imp 2072 3624
all 8128
imp 8129 89
imp 1905 8130
imp 8131 89
imp 8132 89
imp 266 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 4512 2167
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 403
imp 8146 89
imp 8148 241
imp 8149 89
imp 8147 8150
imp 8151 89
imp 8152 428
imp 8153 89
imp 8154 89
imp 287 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 393 8163
all 8164
imp 8165 89
imp 1524 8166
imp 8167 89
imp 8168 89
imp 266 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
= 2245 306
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 2244 8182
imp 8183 89
+ 2255 1245
= 8185 1263
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 1261 8193
imp 8194 89
imp 8195 89
imp 8184 8196
imp 8197 89
imp 8198 89
imp 1256 8199
imp 8200 89
imp 8201 89
imp 1244 8202
imp 8203 89
imp 8204 89
imp 1232 8205
imp 8206 89
imp 8207 2285
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 1636
imp 8212 89
imp 8214 241
imp 8215 89
imp 8213 8216
imp 8217 89
imp 8218 3237
imp 8219 89
imp 8220 89
imp 8177 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8141 8229
all 8230
all 8231
imp 2072 3709
all 8233
imp 8234 89
imp 1905 8235
imp 8236 89
imp 8237 89
imp 266 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
+ 4647 2105
= 2103 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
+ 3955 959
= 8259 2119
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
+ 3955 962
= 2142 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 2141 8276
imp 8277 89
imp 8278 89
imp 2134 8279
imp 8280 89
imp 8281 89
imp 8267 8282
imp 8283 89
imp 8284 89
imp 8258 8285
imp 8286 89
imp 8287 89
imp 2101 8288
imp 8289 89
imp 8290 2167
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 403
imp 8295 89
imp 8297 241
imp 8298 89
imp 8296 8299
imp 8300 89
imp 8301 428
imp 8302 89
imp 8303 89
imp 287 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 393 8312
all 8313
imp 8314 89
imp 1524 8315
imp 8316 89
imp 8317 89
imp 266 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
+ 961 325
= 2219 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
+ 958 1088
= 8339 2232
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
+ 958 1090
= 2256 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 2254 8356
imp 8357 89
imp 8358 89
imp 2252 8359
imp 8360 89
imp 8361 89
imp 8347 8362
imp 8363 89
imp 8364 89
imp 8338 8365
imp 8366 89
imp 8367 89
imp 2218 8368
imp 8369 89
imp 8370 2285
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 1636
imp 8375 89
imp 8377 241
imp 8378 89
imp 8376 8379
imp 8380 89
imp 8381 3237
imp 8382 89
imp 8383 89
imp 8326 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8246 8392
all 8393
all 8394
all 8395
spec 3253 142 3729
spec 8396 127 8397
spec 8232 127 8398
spec 8127 183 8399
spec 8072 5 8400
mp 6828 8401 3729
= 184 306
imp 8403 89
all 8404
imp 8405 89
imp 8406 1670
all 8407
all 8408
imp 3763 89
imp 8409 8410
imp 8411 89
imp 8412 89
imp 266 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
* 770 1
= 127 8422
imp 8423 89
imp 8421 8424
imp 8425 89
imp 8426 89
all 8427
= 184 4135
imp 8429 89
all 8430
imp 8431 89
imp 8432 1670
all 8433
all 8434
= 2245 7849
imp 8436 89
all 8437
imp 8438 89
+ 7854 278
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8439 8445
imp 8446 89
imp 8447 89
imp 8435 8448
imp 8449 89
imp 8450 89
imp 266 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
= 184 4260
imp 8460 89
all 8461
imp 8462 89
imp 8463 1670
all 8464
all 8465
= 872 7978
imp 8467 89
all 8468
imp 8469 89
+ 7983 127
= 17 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8470 8476
imp 8477 89
imp 8478 89
imp 8466 8479
imp 8480 89
imp 8481 89
imp 266 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
= 184 309
imp 8491 89
all 8492
imp 8493 89
imp 8494 1670
all 8495
all 8496
imp 4192 89
imp 8497 8498
imp 8499 89
imp 8500 89
imp 266 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
* 1191 1
= 5 8510
imp 8511 89
imp 8509 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8490 8517
spec 3346 142 3729
spec 8518 17 8519
mp 8459 8520 3729
= 142 127
subst 6015 142 69 3729 6457
= 579 1
subst 3034 127 8422 3729 5742
* 1 17
= 8526 1510
= 2245 7978
imp 8528 89
all 8529
imp 8530 89
+ 7983 278
= 17 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8531 8537
imp 8538 89
imp 8539 7998
imp 8540 89
imp 8541 89
imp 266 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
s 4135
* 8551 5
s 8552
= 5263 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 722
= 17 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
= 7 4260
imp 8567 89
all 8568
imp 8569 89
imp 8570 4300
all 8571
imp 8572 89
imp 8566 8573
imp 8574 89
imp 8575 89
imp 266 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
= 127 1
imp 8509 8585
imp 8584 8586
= 341 5266
imp 8588 89
all 8589
imp 8590 89
+ 5271 142
= 17 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8591 8597
imp 8598 89
imp 8599 6046
imp 8600 89
imp 8601 89
imp 266 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 4866 119
imp 8610 8611
all 8612
= 5263 385
imp 8614 89
all 8615
imp 8616 89
= 5263 1191
imp 8618 89
all 8619
imp 8620 89
= 5708 3429
imp 8622 89
all 8623
imp 8624 89
= 5708 5
imp 8626 89
all 8627
imp 8628 89
imp 8629 8629
imp 8625 8630
= 4907 17
imp 8632 89
all 8633
imp 8634 89
= 4907 5
imp 8636 89
all 8637
imp 8638 89
imp 123 8639
imp 8635 8640
all 8641
spec 140 770 3729
spec 8642 770 8643
spec 8631 722 8644
spec 107 770 3729
mp 8621 8645 8646
= 5263 6810
imp 8648 89
all 8649
imp 8650 89
= 5708 7847
imp 8652 89
all 8653
imp 8654 89
= 8014 5
imp 8656 89
all 8657
imp 8658 89
imp 8659 8629
imp 8655 8660
spec 8642 1175 8643
spec 8661 722 8662
spec 117 770 3729
mp 8651 8663 8664
mp 7889 8665 3729
mp 8617 8647 8666
mp 8617 3729 8667
spec 8613 17 8668
spec 8587 1 8669
mp 8550 8670 3729
mp 8421 8671 3729
subst 1636 17 1 8672 7578
= 59 1510
= 5 770
imp 8053 8675
= 5 51
imp 8056 8677
imp 8678 89
imp 8676 8679
imp 8680 89
= 335 3748
imp 8682 89
all 8683
imp 8684 89
+ 7976 1
= 8686 293
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8685 8691
imp 8692 89
* 4135 17
+ 8694 307
= 8695 311
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 2357 8703
imp 8704 89
imp 8705 89
imp 8693 8706
imp 8707 89
imp 8708 89
imp 2352 8709
imp 8710 89
imp 8711 89
imp 2342 8712
imp 8713 89
imp 8714 89
imp 2330 8715
imp 8716 89
imp 8690 1294
imp 8718 89
imp 8719 89
imp 8717 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
= 1 1191
imp 8725 8726
imp 8725 89
imp 8728 241
imp 8729 89
imp 8727 8730
imp 8731 89
imp 8732 8726
imp 8021 8733
imp 334 8734
imp 322 8735
imp 304 8736
imp 4982 89
imp 465 8738
imp 8739 89
= 872 306
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 703 8745
imp 8746 89
+ 161 1245
= 8748 1263
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 1261 8756
imp 8757 89
imp 8758 89
imp 8747 8759
imp 8760 89
imp 8761 89
imp 1256 8762
imp 8763 89
imp 8764 89
imp 1244 8765
imp 8766 89
imp 8767 89
imp 1232 8768
imp 8769 89
imp 8744 1033
imp 8771 89
imp 8772 89
imp 8770 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 243
imp 8778 89
imp 8780 241
imp 8781 89
imp 8779 8782
imp 8783 89
imp 8784 243
imp 8740 8785
imp 2352 8786
imp 2342 8787
imp 2330 8788
all 8789
+ 958 2427
= 2426 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
+ 946 1685
= 8803 2441
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
+ 961 3042
= 3041 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
+ 958 2425
= 8824 3056
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
= 2872 8791
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 3074 8840
imp 8841 89
imp 8842 89
imp 3071 8843
imp 8844 89
imp 8845 89
imp 8832 8846
imp 8847 89
imp 8848 89
imp 8823 8849
imp 8850 89
imp 8851 89
imp 3040 8852
imp 8853 89
imp 8854 3099
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 243
imp 8859 89
imp 8861 241
imp 8862 89
imp 8860 8863
imp 8864 89
imp 8865 243
imp 2981 8866
imp 8811 8867
imp 8802 8868
imp 1642 8869
all 8870
all 8871
spec 3360 385 3729
spec 8872 722 8873
spec 8790 770 8874
spec 8737 5 8875
mp 2218 8876 3729
mp 2230 8877 3729
mp 2240 8878 3729
= 0 770
imp 8880 89
= 2 1191
imp 8882 89
all 8883
imp 8884 89
= 0 1
imp 8886 89
imp 8887 352
imp 112 8888
spec 225 0 3729
spec 8889 770 8890
spec 112 770 3729
mp 8885 8891 8892
= 770 0
nz 278
law 8895
refl 0
law 8897
subst 206 0 770 3729 8898
mp 8894 8896 8899
intro 8900
mp 8881 8893 8901
mp 7884 3729 8902
mp 7889 8903 3729
intro 8904
mp 7892 8879 8905
mp 8681 8906 3729
subst 403 5 770 8907 7721
* 5 1191
= 8909 1
* 1 278
+ 1 8911
= 1 1510
= 1510 1
+ 51 278
* 8915 1
+ 51 722
* 8917 5
= 8918 1
+ 55 2427
+ 252 2815
= 8921 1
+ 1 2427
+ 5 2815
= 8924 8
* 1 722
= 3042 8926
spec 66 278 3729
spec 8927 1 8928
refl 8923
law 8930
subst 8925 2427 8911 8929 8931
+ 1 2815
= 8921 8933
spec 56 1 3729
refl 8920
law 8936
subst 8934 55 1 8935 8937
subst 8922 8923 8912 8932 8938
* 8917 1
+ 55 3042
= 8940 8941
spec 5842 278 5843
spec 8942 1 8943
subst 8919 8920 8912 8939 8944
= 1510 64
= 1191 1
+ 278 51
+ 1 722
= 4411 8949
spec 15 278 3729
spec 8950 51 8951
+ 722 51
= 1 8953
= 8953 1
+ 278 0
s 8956
+ 722 0
s 8958
= 8959 208
add0 278
law 8961
refl 8957
law 8963
subst 8960 8956 278 8962 8964
addS 278 0
law 8966
subst 8955 8957 770 8965 8967
refl 8948
law 8969
subst 8954 8948 770 8968 8970
subst 8947 8948 8915 8952 8971
refl 8422
law 8973
subst 8946 770 8915 8972 8974
subst 8914 8916 8912 8945 8975
subst 8913 8422 8912 8976 8974
* 1 8915
* 5 8917
= 8979 1
+ 52 8911
* 5 51
+ 8982 1829
+ 1 1829
= 8983 8984
spec 53 1 3729
refl 8981
law 8987
subst 8985 52 1 8986 8988
* 5 335
+ 8982 59
= 8990 8991
spec 74 1 3729
spec 73 51 8993
spec 8992 278 8994
subst 8980 8981 8912 8989 8995
= 8909 59
* 1 770
refl 8998
law 8999
subst 8997 770 8915 8972 9000
subst 8910 8978 8912 8996 9001
subst 8910 8912 8422 8977 9002
subst 8674 770 5 8908 9003
subst 8527 1 17 8673 9004
subst 8524 8422 127 8525 9005
subst 3034 69 142 8523 9006
intro 9007
mp 8423 3729 3729
intro 9009
intro 9010
mp 8425 3729 9011
intro 9012
dne 9013
mp 8423 9008 9014
intro 9015
mp 8421 3729 3729
intro 9017
intro 9018
mp 8425 3729 9019
intro 9020
dne 9021
mp 8421 9016 9022
intro 9023
mp 8426 9024 3729
mp 8522 3729 9025
intro 9026
gen 9027
mp 8428 8521 9028
intro 9029
dne 9030
intro 9031
mp 7932 3729 7798
intro 9033
dne 9034
mp 6991 9032 9035
intro 9036
mp 7931 3729 3729
intro 9038
intro 9039
mp 7932 3729 9040
intro 9041
dne 9042
mp 7931 9037 9043
intro 9044
mp 7933 3729 3729
intro 9046
intro 9047
mp 7935 3729 9048
intro 9049
dne 9050
mp 7933 9045 9051
intro 9052
mp 7880 3729 3729
intro 9054
intro 9055
mp 7935 3729 9056
intro 9057
dne 9058
mp 7880 9053 9059
intro 9060
mp 7936 9061 3729
mp 7547 3729 9062
intro 9063
gen 9064
mp 7938 3729 9065
intro 9066
dne 9067
mp 37 3729 9068
intro 9069
gen 9070
mp 7941 8402 9071
intro 9072
dne 9073
intro 9074
intro 9075
gen 9076
gen 9077
intro 9078
intro 9079
gen 9080
mp 6866 7846 9081
intro 9082
intro 9083
intro 9084
gen 9085
gen 9086
mp 3420 6787 9087
intro 9088
mp 3348 3729 3729
intro 9090
intro 9091
mp 3351 3729 9092
intro 9093
dne 9094
+ 305 1103
= 9096 1126
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
+ 385 2815
+ 0 3042
= 9108 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 721 89
imp 465 9118
imp 9119 89
imp 352 1157
imp 9121 89
+ 579 2815
= 9123 3043
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 9122 9131
imp 9132 89
imp 9133 89
imp 9120 9134
imp 9135 89
imp 9136 89
imp 9117 9137
imp 9138 89
imp 9139 89
imp 9107 9140
imp 9141 89
imp 9142 89
imp 6741 9143
imp 9144 89
imp 721 1157
imp 9146 89
imp 9147 89
imp 9145 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 3074 9153
imp 3064 9154
imp 3054 9155
imp 3040 9156
+ 288 1687
= 2955 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
+ 385 163
= 9170 2633
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
+ 293 2427
= 2426 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
+ 288 1685
= 9191 2441
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
= 2982 9158
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 2459 9207
imp 9208 89
imp 9209 89
imp 2981 9210
imp 9211 89
imp 9212 89
imp 9199 9213
imp 9214 89
imp 9215 89
imp 9190 9216
imp 9217 89
imp 9218 89
imp 1642 9219
imp 9220 89
imp 9221 3017
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 2978 9226
imp 9178 9227
imp 9169 9228
imp 2954 9229
all 9230
spec 3028 127 3729
spec 9231 17 9232
spec 9157 5 9233
mp 1642 9234 3729
mp 2439 9235 3729
mp 2449 9236 3729
mp 2981 9237 3729
mp 3104 9095 9238
intro 9239
intro 9240
intro 9241
intro 9242
intro 9243
gen 9244
gen 9245
gen 9246
gen 9247
mp 3361 9089 9248
intro 9249
imp 4935 1670
all 9251
all 9252
imp 9253 4964
imp 9254 89
imp 9255 89
imp 266 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
= 17 519
imp 9265 89
imp 9264 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 4982 1670
all 9272
all 9273
imp 9274 5010
imp 9275 89
imp 9276 89
imp 266 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
= 127 778
imp 9286 89
imp 9285 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
* 770 17
s 9293
= 7 9294
imp 9295 89
all 9296
imp 9297 89
* 1 9294
+ 9299 5
= 127 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
imp 9307 89
all 9308
= 278 549
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 538 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
all 9319
spec 566 5 3729
spec 9320 1 9321
spec 564 127 9322
= 142 8422
imp 9324 89
imp 8421 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
spec 9328 1 3729
= 142 259
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 257 9336
imp 9337 89
= 722 549
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 538 9343
imp 9344 89
= 722 1662
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 1661 9350
imp 9351 89
imp 9345 9352
imp 4935 9353
all 9354
all 9355
= 184 1511
imp 9357 89
all 9358
imp 9359 89
+ 1516 17
= 142 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 89
imp 9356 9369
imp 9370 89
imp 9371 89
imp 9338 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
spec 9283 17 3729
s 5818
= 232 9379
imp 9380 89
all 9381
imp 9382 89
* 1 9379
+ 9384 51
= 127 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9383 9390
imp 9391 89
* 1570 142
s 9393
= 1657 9394
imp 9395 89
all 9396
imp 9397 89
* 1 9394
+ 9399 1655
= 278 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
imp 1773 9407
imp 1921 9408
all 9409
all 9410
imp 9411 9308
imp 9412 89
imp 9413 89
imp 9392 9414
imp 9415 89
spec 9375 5 3729
mp 9392 3729 3729
= 872 3748
imp 9419 89
all 9420
imp 9421 89
= 7 610
imp 9423 89
all 9424
imp 9425 89
* 1 610
+ 9427 5
= 722 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9426 9433
imp 9434 89
+ 5062 1
* 412 278
s 9437
= 9436 9438
imp 9439 89
all 9440
imp 9441 89
* 1 9438
+ 9443 5061
= 722 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9442 9449
imp 9450 89
imp 9435 9451
imp 9422 9452
* 1570 722
s 9454
= 1657 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 1655
= 385 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
imp 737 9468
imp 8432 9469
all 9470
spec 9471 5 3729
spec 9453 1 9472
+ 385 1
= 9474 3429
imp 9475 89
all 9476
imp 9477 89
= 872 288
imp 9479 89
all 9480
imp 9481 89
+ 288 1
= 9483 5
imp 9484 89
all 9485
imp 9486 89
= 872 5
imp 9488 89
all 9489
imp 9490 89
imp 9487 9491
imp 9482 9492
= 341 17
imp 9494 89
all 9495
imp 9496 89
= 341 5
imp 9498 89
all 9499
imp 9500 89
imp 123 9501
imp 9497 9502
all 9503
spec 140 6 3729
spec 9504 722 9505
spec 9493 1191 9506
mp 1921 9507 3729
spec 117 722 3729
mp 9478 9508 9509
mp 6832 9473 9510
mp 1773 9511 3729
intro 9512
intro 9513
gen 9514
gen 9515
mp 9411 3729 9516
mp 9307 9517 3729
intro 9518
mp 9413 9418 9519
intro 9520
mp 9416 9417 9521
intro 9522
mp 9377 9378 9523
intro 9524
mp 9285 3729 9525
+ 924 1
* 1175 17
s 9528
= 9527 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 923
= 127 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
= 341 9529
imp 9543 89
all 9544
imp 9545 89
+ 9534 142
= 127 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 9546 9552
imp 9553 89
* 6810 127
s 9555
= 2245 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 278
= 142 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
= 7 9556
imp 9570 89
all 9571
imp 9572 89
+ 9561 5
= 142 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
imp 9581 6631
imp 9569 9582
* 7847 142
s 9584
= 184 9585
imp 9586 89
all 9587
imp 9588 89
* 1 9585
+ 9590 17
= 278 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9589 9596
imp 9597 89
= 7 9585
imp 9599 89
all 9600
imp 9601 89
+ 9590 5
= 278 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 119
imp 9598 9611
all 9612
= 184 610
imp 9614 89
all 9615
imp 9616 89
+ 9427 17
= 722 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 9435 119
imp 9625 9626
all 9627
all 9628
= 385 280
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 277 9634
imp 9635 89
= 385 824
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 823 9641
imp 9642 89
imp 9643 119
imp 9636 9644
all 9645
all 9646
all 9647
spec 837 17 3729
spec 9648 5 9649
spec 9629 340 9650
spec 9613 127 9651
spec 9583 778 9652
mp 9554 9653 3729
= 2245 770
imp 9655 89
all 9656
imp 9657 89
* 1191 127
s 9659
= 7 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 5
= 142 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
+ 1511 1
= 9674 9556
imp 9675 89
all 9676
imp 9677 89
+ 9561 1510
= 142 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9678 9684
imp 9685 89
imp 9673 9686
imp 8621 9687
imp 6832 9408
all 9689
spec 9690 142 3729
spec 9688 1 9691
spec 107 340 3729
mp 9658 9692 9693
mp 9307 9694 3729
mp 9542 9654 9695
mp 9286 9526 9696
intro 9697
mp 9289 9331 9698
intro 9699
mp 9330 3729 9700
intro 9701
gen 9702
mp 9309 9323 9703
intro 9704
dne 9705
intro 9706
mp 1905 3729 3729
intro 9708
intro 9709
mp 3312 3729 9710
intro 9711
dne 9712
mp 1905 9707 9713
intro 9714
mp 1790 3729 3729
intro 9716
intro 9717
mp 3312 3729 9718
intro 9719
dne 9720
mp 1790 9715 9721
intro 9722
mp 3313 3729 3729
intro 9724
intro 9725
mp 3315 3729 9726
intro 9727
dne 9728
mp 3313 9723 9729
intro 9730
mp 266 3729 3729
intro 9732
intro 9733
mp 3315 3729 9734
intro 9735
dne 9736
mp 266 9731 9737
intro 9738
mp 3316 9739 3729
mp 9292 3729 9740
intro 9741
gen 9742
mp 3318 3729 9743
intro 9744
dne 9745
mp 9271 3729 9746
intro 9747
gen 9748
mp 3321 3729 9749
intro 9750
dne 9751
intro 9752
gen 9753
gen 9754
mp 3347 9250 9755
intro 9756
= 341 9379
imp 9758 89
all 9759
imp 9760 89
+ 9384 142
= 127 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
= 7 9379
imp 9770 89
all 9771
imp 9772 89
+ 9384 5
= 127 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9773 9779
imp 9780 89
imp 9781 8585
imp 9769 9782
s 5820
= 184 9784
imp 9785 89
all 9786
imp 9787 89
* 1 9784
+ 9789 17
= 142 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9788 9795
imp 9796 89
= 7 9784
imp 9798 89
all 9799
imp 9800 89
+ 9789 5
= 142 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9801 9807
imp 9808 89
imp 9809 119
imp 9797 9810
all 9811
= 722 280
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 277 9817
imp 9818 89
= 722 824
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 823 9824
imp 9825 89
imp 9826 119
imp 9819 9827
all 9828
all 9829
all 9830
spec 837 5 3729
spec 9831 1 9832
spec 835 0 9833
spec 9812 17 9834
spec 9783 51 9835
mp 1859 9836 3729
mp 266 9837 3729
intro 9838
mp 1859 3729 3729
intro 9840
intro 9841
mp 3299 3729 9842
intro 9843
dne 9844
mp 1859 9839 9845
intro 9846
mp 1731 3729 3729
intro 9848
intro 9849
mp 3299 3729 9850
intro 9851
dne 9852
mp 1731 9847 9853
intro 9854
mp 3300 3729 3729
intro 9856
intro 9857
mp 3302 3729 9858
intro 9859
dne 9860
mp 3300 9855 9861
intro 9862
mp 3302 3729 9734
intro 9864
dne 9865
mp 266 9863 9866
intro 9867
mp 3303 9868 3729
mp 1702 3729 9869
intro 9870
gen 9871
mp 3305 3729 9872
intro 9873
dne 9874
mp 8677 3729 9875
intro 9876
gen 9877
mp 3308 3729 9878
intro 9879
dne 9880
intro 9881
gen 9882
mp 3311 9757 9883
intro 9884
mp 3291 3729 3729
intro 9886
intro 9887
mp 3293 3729 9888
intro 9889
dne 9890
spec 196 0 3729
mp 2453 3729 3729
intro 9893
intro 9894
mp 2455 3729 9895
intro 9896
dne 9897
mp 2453 9892 9898
intro 9899
mp 2469 3729 3729
intro 9901
intro 9902
mp 2471 3729 9903
intro 9904
dne 9905
mp 2469 9900 9906
intro 9907
mp 2459 3729 3729
intro 9909
intro 9910
mp 2471 3729 9911
intro 9912
dne 9913
mp 2459 9908 9914
intro 9915
mp 2472 3729 3729
intro 9917
intro 9918
mp 2474 3729 9919
intro 9920
dne 9921
mp 2472 9916 9922
intro 9923
mp 2456 3729 3729
intro 9925
intro 9926
mp 2474 3729 9927
intro 9928
dne 9929
mp 2456 9924 9930
intro 9931
mp 2475 3729 3729
intro 9933
intro 9934
mp 2477 3729 9935
intro 9936
dne 9937
mp 2475 9932 9938
intro 9939
mp 2449 3729 3729
intro 9941
intro 9942
mp 2477 3729 9943
intro 9944
dne 9945
mp 2449 9940 9946
intro 9947
mp 2478 3729 3729
intro 9949
intro 9950
mp 2480 3729 9951
intro 9952
dne 9953
mp 2478 9948 9954
intro 9955
mp 2439 3729 3729
intro 9957
intro 9958
mp 2480 3729 9959
intro 9960
dne 9961
mp 2439 9956 9962
intro 9963
mp 2481 3729 3729
intro 9965
intro 9966
mp 2483 3729 9967
intro 9968
dne 9969
mp 2481 9964 9970
intro 9971
mp 1642 3729 3729
intro 9973
intro 9974
mp 2483 3729 9975
intro 9976
dne 9977
mp 1642 9972 9978
intro 9979
mp 2484 9980 3729
intro 9981
mp 648 3729 3729
intro 9983
intro 9984
mp 2485 3729 9985
intro 9986
dne 9987
mp 648 9982 9988
intro 9989
mp 703 3729 3729
intro 9991
intro 9992
mp 2485 3729 9993
intro 9994
dne 9995
mp 703 9990 9996
intro 9997
mp 2486 3729 3729
intro 9999
intro 10000
mp 2488 3729 10001
intro 10002
dne 10003
mp 2486 9998 10004
intro 10005
mp 2484 3729 3729
intro 10007
intro 10008
mp 2488 3729 10009
intro 10010
dne 10011
mp 2484 10006 10012
intro 10013
mp 2489 10014 3729
mp 89 3729 10015
intro 10016
gen 10017
mp 2491 3729 10018
intro 10019
dne 10020
intro 10021
mp 2494 9891 10022
intro 10023
gen 10024
gen 10025
gen 10026
mp 3298 9885 10027
intro 10028
mp 3272 3729 3729
intro 10030
intro 10031
mp 3274 3729 10032
intro 10033
dne 10034
mp 3272 9839 10035
intro 10036
mp 3274 3729 9842
intro 10038
dne 10039
mp 1859 10037 10040
intro 10041
mp 3275 3729 3729
intro 10043
intro 10044
mp 3277 3729 10045
intro 10046
dne 10047
mp 3275 10042 10048
intro 10049
mp 3277 3729 9734
intro 10051
dne 10052
mp 266 10050 10053
intro 10054
mp 3278 10055 3729
mp 1702 3729 10056
intro 10057
gen 10058
mp 3280 3729 10059
intro 10060
dne 10061
mp 8677 3729 10062
intro 10063
gen 10064
mp 3283 3729 10065
intro 10066
dne 10067
intro 10068
gen 10069
gen 10070
gen 10071
gen 10072
mp 3289 10029 10073
intro 10074
imp 3602 3485
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 403
imp 10080 89
imp 10082 241
imp 10083 89
imp 10081 10084
imp 10085 89
imp 10086 428
imp 10087 89
imp 10088 89
imp 287 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 356 10097
all 10098
imp 10099 89
imp 4997 10100
imp 10101 89
imp 10102 89
imp 266 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
= 5263 288
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 6950 10116
imp 10117 89
* 385 17
+ 10119 323
= 10120 362
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 359 10128
imp 10129 89
imp 10130 89
imp 10118 10131
imp 10132 89
imp 10133 89
imp 334 10134
imp 10135 89
imp 10136 89
imp 322 10137
imp 10138 89
imp 10139 89
imp 304 10140
imp 10141 89
imp 8617 394
imp 10143 89
imp 10144 89
imp 10142 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 3034
imp 10150 89
imp 10152 241
imp 10153 89
imp 10151 10154
imp 10155 89
imp 10156 6992
imp 10157 89
imp 10158 89
imp 10111 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 3914 3798
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 403
imp 10172 89
imp 10174 241
imp 10175 89
imp 10173 10176
imp 10177 89
imp 10178 428
imp 10179 89
imp 10180 89
imp 287 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 1293 10189
all 10190
imp 10191 89
imp 4120 10192
imp 10193 89
imp 10194 89
imp 266 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
= 5708 293
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 7046 10208
imp 10209 89
+ 2783 307
= 10211 311
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 2357 10219
imp 10220 89
imp 10221 89
imp 10210 10222
imp 10223 89
imp 10224 89
imp 2352 10225
imp 10226 89
imp 10227 89
imp 2342 10228
imp 10229 89
imp 10230 89
imp 2330 10231
imp 10232 89
= 5708 288
imp 10234 89
all 10235
imp 10236 89
imp 10237 357
imp 10238 89
imp 10239 89
imp 10233 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 6015
imp 10245 89
imp 10247 241
imp 10248 89
imp 10246 10249
imp 10250 89
= 142 59
imp 10252 89
imp 10251 10253
imp 10254 89
imp 10255 89
imp 10203 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 184 9660
imp 10265 89
all 10266
imp 10267 89
+ 9665 17
= 142 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10268 10274
imp 10275 89
= 411 9556
imp 10277 89
all 10278
imp 10279 89
+ 9561 69
= 142 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
imp 10288 89
imp 10251 10289
imp 10290 89
imp 10291 89
imp 10276 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
= 341 340
imp 10300 89
all 10301
imp 10302 89
spec 3187 127 3729
spec 107 271 3729
mp 10303 10304 10305
= 341 4137
imp 10307 89
all 10308
imp 10309 89
+ 4142 142
= 17 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10310 10316
imp 10317 89
imp 4512 4278
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 403
imp 10323 89
imp 10325 241
imp 10326 89
imp 10324 10327
imp 10328 89
imp 10329 428
imp 10330 89
imp 10331 89
imp 287 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 1032 10340
all 10341
imp 10342 89
imp 10318 10343
imp 10344 89
imp 10345 89
imp 266 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
= 335 288
imp 10355 89
all 10356
imp 10357 89
= 4907 306
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10358 10363
imp 10364 89
* 293 17
+ 10366 1245
= 10367 1263
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 1261 10375
imp 10376 89
imp 10377 89
imp 10365 10378
imp 10379 89
imp 10380 89
imp 1256 10381
imp 10382 89
imp 10383 89
imp 1244 10384
imp 10385 89
imp 10386 89
imp 1232 10387
imp 10388 89
imp 5464 1294
imp 10390 89
imp 10391 89
imp 10389 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 1081
imp 10397 89
imp 10399 241
imp 10400 89
imp 10398 10401
imp 10402 89
= 278 59
imp 10404 89
imp 10403 10405
imp 10406 89
imp 10407 89
imp 10354 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 5420 5286
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 403
imp 10421 89
imp 10423 241
imp 10424 89
imp 10422 10425
imp 10426 89
imp 10427 428
imp 10428 89
imp 10429 89
imp 287 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 997 10438
all 10439
imp 10440 89
imp 4275 10441
imp 10442 89
imp 10443 89
imp 266 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
= 4939 309
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 6462 10457
imp 10458 89
* 306 17
+ 10460 975
= 10461 1002
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 1000 10469
imp 10470 89
imp 10471 89
imp 10459 10472
imp 10473 89
imp 10474 89
imp 986 10475
imp 10476 89
imp 10477 89
imp 974 10478
imp 10479 89
imp 10480 89
imp 957 10481
imp 10482 89
= 4939 306
imp 10484 89
all 10485
imp 10486 89
imp 10487 1033
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 2212
imp 10495 89
imp 10497 241
imp 10498 89
imp 10496 10499
imp 10500 89
= 722 59
imp 10502 89
imp 10501 10503
imp 10504 89
imp 10505 89
imp 10452 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 4150 10343
imp 10515 89
imp 10516 89
imp 266 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
= 278 70
imp 10526 89
imp 10403 10527
imp 10528 89
imp 10529 89
imp 10525 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
spec 10512 5 3729
spec 10533 1 3729
= 278 259
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 257 10542
imp 10543 89
= 278 3437
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 3435 10549
imp 10550 89
= 288 280
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 277 10556
imp 10557 89
= 288 420
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 418 10563
imp 10564 89
imp 10565 89
imp 10086 10566
imp 10567 89
imp 10568 89
imp 10558 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 356 10577
all 10578
imp 10579 89
imp 10551 10580
imp 10581 89
imp 10582 89
imp 10544 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
spec 10201 127 3729
= 232 9784
imp 10590 89
all 10591
imp 10592 89
+ 9789 51
= 142 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10593 10599
imp 10600 89
* 271 722
s 10602
= 184 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 17
= 385 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
* 412 722
s 10617
= 411 10618
imp 10619 89
all 10620
imp 10621 89
* 1 10618
+ 10623 69
= 385 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10622 10629
imp 10630 89
imp 10631 89
imp 3205 10632
imp 10633 89
imp 10634 89
imp 10616 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 393 10643
all 10644
imp 10645 89
imp 10276 10646
imp 10647 89
imp 10648 89
imp 10601 10649
imp 10650 89
spec 10586 17 3729
mp 10601 3729 3729
mp 10276 3729 3729
= 7 3429
imp 10655 89
all 10656
imp 10657 89
* 271 385
s 10659
= 184 10660
imp 10661 89
all 10662
imp 10663 89
* 1 10660
+ 10665 17
= 288 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10664 10671
imp 10672 89
* 412 385
s 10674
= 411 10675
imp 10676 89
all 10677
imp 10678 89
* 1 10675
+ 10680 69
= 288 10681
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10679 10686
imp 10687 89
imp 10688 89
imp 10086 10689
imp 10690 89
imp 10691 89
imp 10673 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 7866 10700
spec 10701 1 3729
imp 9487 201
imp 4935 10703
= 872 17
imp 10705 89
all 10706
imp 10707 89
imp 123 9491
imp 10708 10709
all 10710
spec 140 208 3729
spec 10711 722 10712
spec 10704 1191 10713
mp 393 10714 3729
mp 9478 10715 9509
mp 10658 10702 10716
intro 10717
gen 10718
mp 10645 10654 10719
intro 10720
mp 10648 10653 10721
intro 10722
mp 10651 10652 10723
intro 10724
mp 10588 10589 10725
intro 10726
mp 10203 3729 10727
mp 10251 3729 3729
= 5263 9585
imp 10730 89
all 10731
imp 10732 89
+ 9590 722
= 278 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 9610 6119
imp 10741 10742
* 7976 278
s 10744
= 184 10745
imp 10746 89
all 10747
imp 10748 89
* 1 10745
+ 10750 17
= 722 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10749 10756
imp 10757 89
= 7 10745
imp 10759 89
all 10760
imp 10761 89
+ 10750 5
= 722 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 119
imp 10758 10771
all 10772
= 7 10603
imp 10774 89
all 10775
imp 10776 89
+ 10608 5
= 385 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10777 10783
imp 10784 89
imp 10785 119
imp 10616 10786
all 10787
all 10788
= 288 824
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 823 10794
imp 10795 89
imp 10796 119
imp 10558 10797
all 10798
all 10799
all 10800
spec 837 127 3729
spec 10801 17 10802
spec 10789 770 10803
spec 10773 142 10804
spec 10743 59 10805
mp 9569 10806 3729
mp 10288 10807 3729
mp 10252 10729 10808
intro 10809
mp 10255 10728 10810
intro 10811
mp 10258 10537 10812
intro 10813
mp 10535 10536 10814
intro 10815
intro 10816
mp 10288 3729 3729
intro 10818
intro 10819
mp 10290 3729 10820
intro 10821
dne 10822
mp 10288 10817 10823
intro 10824
intro 10729
intro 10826
mp 10290 3729 10827
intro 10828
dne 10829
mp 10251 10825 10830
intro 10831
mp 10291 3729 3729
intro 10833
intro 10834
mp 10293 3729 10835
intro 10836
dne 10837
mp 10291 10832 10838
intro 10839
intro 10654
intro 10841
mp 10293 3729 10842
intro 10843
dne 10844
mp 10276 10840 10845
intro 10846
mp 10294 10847 3729
mp 10514 3729 10848
intro 10849
gen 10850
mp 10296 3729 10851
intro 10852
dne 10853
mp 10416 3729 10854
intro 10855
gen 10856
mp 10299 10306 10857
intro 10858
dne 10859
intro 10860
mp 3188 3729 3729
intro 10862
intro 10863
mp 3190 3729 10864
intro 10865
dne 10866
mp 3188 10861 10867
intro 10868
mp 3190 3729 9710
intro 10870
dne 10871
mp 1905 10869 10872
intro 10873
mp 3191 3729 3729
intro 10875
intro 10876
mp 3193 3729 10877
intro 10878
dne 10879
mp 3191 10874 10880
intro 10881
mp 3193 3729 9734
intro 10883
dne 10884
mp 266 10882 10885
intro 10886
mp 3194 10887 3729
mp 10264 3729 10888
intro 10889
gen 10890
mp 3196 3729 10891
intro 10892
dne 10893
mp 10167 3729 10894
intro 10895
gen 10896
mp 3199 3729 10897
intro 10898
dne 10899
intro 10900
gen 10901
gen 10902
gen 10903
gen 10904
gen 10905
mp 3254 10075 10906
intro 10907
s 1794
* 10909 5
s 10910
= 872 10911
imp 10912 89
all 10913
imp 10914 89
* 1 10911
+ 10916 127
= 17 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10915 10922
imp 10923 89
= 7 1175
imp 10925 89
all 10926
imp 10927 89
imp 10928 3163
all 10929
imp 10930 89
imp 10924 10931
imp 10932 89
imp 10933 89
imp 1352 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
= 1 6
imp 10942 10943
all 10944
imp 6793 10945
imp 3180 10946
all 10947
imp 384 2383
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 241
imp 10953 89
imp 10955 206
imp 10956 89
imp 10954 10957
imp 10958 89
imp 10959 1372
imp 10960 89
imp 10961 89
imp 287 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 6884 10970
all 10971
imp 10972 89
imp 7014 10973
imp 10974 89
imp 10975 89
imp 1352 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 206
all 10985
imp 352 10986
ind 3180
imp 3378 241
imp 3380 206
imp 10990 89
imp 10989 10991
imp 10992 89
imp 10993 1372
imp 10994 89
imp 10995 89
imp 287 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 270 11004
all 11005
imp 11006 89
imp 6932 11007
imp 11008 89
imp 11009 89
imp 1352 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 2244 89
imp 2453 11019
imp 11020 89
+ 2460 2815
= 11022 3043
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 9122 11030
imp 11031 89
imp 11032 89
imp 11021 11033
imp 11034 89
imp 11035 89
imp 9117 11036
imp 11037 89
imp 11038 89
imp 9107 11039
imp 11040 89
imp 11041 89
imp 6741 11042
imp 11043 89
imp 2244 1157
imp 11045 89
imp 11046 89
imp 11044 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 241
imp 11052 89
imp 11054 206
imp 11055 89
imp 11053 11056
imp 11057 89
imp 11058 2298
imp 11059 89
imp 11060 89
imp 11018 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 6884 3163
all 11069
imp 11070 89
imp 7014 11071
imp 11072 89
imp 11073 89
imp 1352 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 3449 241
imp 3451 206
imp 11084 89
imp 11083 11085
imp 11086 89
imp 11087 1372
imp 11088 89
imp 11089 89
imp 287 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 270 11098
all 11099
imp 11100 89
imp 6932 11101
imp 11102 89
imp 11103 89
imp 1352 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 6984 241
imp 6986 206
imp 11114 89
imp 11113 11115
imp 11116 89
imp 11117 2298
imp 11118 89
imp 11119 89
imp 11112 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11082 11128
imp 2072 11004
all 11130
imp 11131 89
imp 1905 11132
imp 11133 89
imp 11134 89
imp 1352 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 393 3779
all 11144
imp 11145 89
imp 1524 11146
imp 11147 89
imp 11148 89
imp 1352 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 2249 394
imp 11158 89
imp 11159 89
imp 2278 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 241
imp 11165 89
imp 11167 206
imp 11168 89
imp 11166 11169
imp 11170 89
imp 11171 2298
imp 11172 89
imp 11173 89
imp 11157 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11143 11182
all 11183
imp 1024 1297
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 241
imp 11189 89
imp 11191 206
imp 11192 89
imp 11190 11193
imp 11194 89
imp 11195 1372
imp 11196 89
imp 11197 89
imp 287 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 2072 11206
all 11207
imp 11208 89
imp 1905 11209
imp 11210 89
imp 11211 89
imp 1352 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 3602 2167
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 241
imp 11225 89
imp 11227 206
imp 11228 89
imp 11226 11229
imp 11230 89
imp 11231 1372
imp 11232 89
imp 11233 89
imp 287 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 393 11242
all 11243
imp 11244 89
imp 1524 11245
imp 11246 89
imp 11247 89
imp 1352 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 7156 2285
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 241
imp 11261 89
imp 11263 206
imp 11264 89
imp 11262 11265
imp 11266 89
imp 11267 2298
imp 11268 89
imp 11269 89
imp 11256 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11220 11278
all 11279
all 11280
+ 2104 977
= 1233 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
+ 961 1245
= 11294 1248
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
+ 961 1247
= 1262 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 1261 11311
imp 11312 89
imp 11313 89
imp 1259 11314
imp 11315 89
imp 11316 89
imp 11302 11317
imp 11318 89
imp 11319 89
imp 11293 11320
imp 11321 89
imp 11322 89
imp 1232 11323
imp 11324 89
imp 11325 1297
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 241
imp 11330 89
imp 11332 206
imp 11333 89
imp 11331 11334
imp 11335 89
imp 11336 1372
imp 11337 89
imp 11338 89
imp 287 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 2072 11347
all 11348
imp 11349 89
imp 1905 11350
imp 11351 89
imp 11352 89
imp 1352 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
+ 3643 2105
= 2103 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
+ 3542 959
= 11374 2119
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
+ 3542 962
= 2142 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 2141 11391
imp 11392 89
imp 11393 89
imp 2134 11394
imp 11395 89
imp 11396 89
imp 11382 11397
imp 11398 89
imp 11399 89
imp 11373 11400
imp 11401 89
imp 11402 89
imp 2101 11403
imp 11404 89
imp 11405 2167
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 241
imp 11410 89
imp 11412 206
imp 11413 89
imp 11411 11414
imp 11415 89
imp 11416 1372
imp 11417 89
imp 11418 89
imp 287 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 393 11427
all 11428
imp 11429 89
imp 1524 11430
imp 11431 89
imp 11432 89
imp 1352 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
+ 946 325
= 2219 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
+ 309 1088
= 11454 2232
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
+ 309 1090
= 2256 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 2254 11471
imp 11472 89
imp 11473 89
imp 2252 11474
imp 11475 89
imp 11476 89
imp 11462 11477
imp 11478 89
imp 11479 89
imp 11453 11480
imp 11481 89
imp 11482 89
imp 2218 11483
imp 11484 89
imp 11485 2285
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 241
imp 11490 89
imp 11492 206
imp 11493 89
imp 11491 11494
imp 11495 89
imp 11496 2298
imp 11497 89
imp 11498 89
imp 11441 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11361 11507
all 11508
all 11509
all 11510
spec 2314 17 3729
spec 11511 5 11512
spec 11281 5 11513
spec 11184 0 11514
spec 11129 1 11515
mp 10984 11516 3729
= 18 1
+ 0 0
add0 0
law 11520
= 13 11519
imp 1859 11101
imp 11523 89
imp 11524 89
imp 1352 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 206
imp 2164 2383
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 241
imp 11539 89
imp 11541 206
imp 11542 89
imp 11540 11543
imp 11544 89
imp 11545 1372
imp 11546 89
imp 11547 89
imp 287 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 270 11556
all 11557
imp 11558 89
imp 1859 11559
imp 11560 89
imp 11561 89
imp 1352 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 206
all 11571
= 2331 3665
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
+ 2104 307
= 11584 2344
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
+ 2104 310
= 2358 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 2357 11601
imp 11602 89
imp 11603 89
imp 2355 11604
imp 11605 89
imp 11606 89
imp 11592 11607
imp 11608 89
imp 11609 89
imp 11583 11610
imp 11611 89
imp 11612 89
imp 2330 11613
imp 11614 89
imp 11615 2383
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 241
imp 11620 89
imp 11622 206
imp 11623 89
imp 11621 11624
imp 11625 89
imp 11626 1372
imp 11627 89
imp 11628 89
imp 287 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 270 11637
all 11638
imp 11639 89
imp 1859 11640
imp 11641 89
imp 11642 89
imp 1352 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 206
all 11652
all 11653
spec 2423 142 3729
spec 11654 127 11655
spec 11572 127 11656
spec 11534 5 11657
mp 11018 11658 3729
subst 403 5 0 11659 7721
= 2 11519
imp 11117 206
+ 306 2427
= 2426 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
+ 293 1685
= 11675 2441
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
+ 293 1687
= 2461 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 2459 11692
imp 11693 89
imp 11694 89
imp 2456 11695
imp 11696 89
imp 11697 89
imp 11683 11698
imp 11699 89
imp 11700 89
imp 11674 11701
imp 11702 89
imp 11703 89
imp 1642 11704
imp 11705 89
imp 11706 2487
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 241
imp 11711 89
imp 11713 206
imp 11714 89
imp 11712 11715
imp 11716 89
imp 11717 206
all 11718
spec 2501 142 3729
spec 11719 127 11720
spec 11662 1 11721
mp 11058 11722 3729
subst 243 1 0 11723 7787
refl 11519
law 11725
subst 11661 0 1 11724 11726
subst 11522 0 5 11660 11727
subst 11518 11519 0 11521 11728
subst 8585 8 0 11729 3729
intro 11730
mp 2297 3729 3729
intro 11732
intro 11733
mp 11059 3729 11734
intro 11735
dne 11736
mp 2297 11731 11737
intro 11738
mp 11058 3729 3729
intro 11740
intro 11741
mp 11059 3729 11742
intro 11743
dne 11744
mp 11058 11739 11745
intro 11746
mp 11060 3729 3729
intro 11748
intro 11749
mp 11062 3729 11750
intro 11751
dne 11752
mp 11060 11747 11753
intro 11754
mp 11018 3729 3729
intro 11756
intro 11757
mp 11062 3729 11758
intro 11759
dne 11760
mp 11018 11755 11761
intro 11762
mp 11063 11763 3729
mp 2022 3729 11764
intro 11765
gen 11766
mp 11065 3729 11767
intro 11768
dne 11769
mp 1650 3729 11770
intro 11771
gen 11772
mp 11068 11517 11773
intro 11774
dne 11775
intro 11776
gen 11777
intro 11778
mp 10987 10988 11779
* 6810 5
s 11781
= 341 11782
imp 11783 89
all 11784
imp 11785 89
* 1 11782
+ 11787 142
= 17 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11786 11793
imp 11794 89
imp 10658 11098
all 11796
imp 11797 89
imp 11795 11798
imp 11799 89
imp 11800 89
imp 1352 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 335 770
imp 11810 89
all 11811
imp 11812 89
+ 1175 1
= 11814 722
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
* 1191 17
+ 11822 1103
= 11823 1126
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 1124 11831
imp 11832 89
imp 11833 89
imp 11821 11834
imp 11835 89
imp 11836 89
imp 1114 11837
imp 11838 89
imp 11839 89
imp 1102 11840
imp 11841 89
imp 11842 89
imp 1087 11843
imp 11844 89
imp 11818 1122
imp 11846 89
imp 11847 89
imp 11845 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 241
imp 11853 89
imp 11855 206
imp 11856 89
imp 11854 11857
imp 11858 89
imp 11859 2298
imp 11860 89
imp 11861 89
imp 11809 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
= 872 6796
imp 11870 89
all 11871
imp 11872 89
+ 6801 127
= 17 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
imp 6814 11004
all 11882
imp 11883 89
imp 11881 11884
imp 11885 89
imp 11886 89
imp 1352 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 7866 3779
all 11896
imp 11897 89
imp 7862 11898
imp 11899 89
imp 11900 89
imp 1352 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 7924 241
imp 7927 206
imp 11911 89
imp 11910 11912
imp 11913 89
imp 11914 2298
imp 11915 89
imp 11916 89
imp 11909 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11895 11925
imp 2072 11098
all 11927
imp 11928 89
imp 1905 11929
imp 11930 89
imp 11931 89
imp 1352 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 393 3820
all 11941
imp 11942 89
imp 1524 11943
imp 11944 89
imp 11945 89
imp 1352 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 7164 241
imp 7166 206
imp 11956 89
imp 11955 11957
imp 11958 89
imp 11959 2298
imp 11960 89
imp 11961 89
imp 11954 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11940 11970
all 11971
imp 7188 241
imp 7190 206
imp 11974 89
imp 11973 11975
imp 11976 89
imp 11977 1372
imp 11978 89
imp 11979 89
imp 287 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 2072 11988
all 11989
imp 11990 89
imp 1905 11991
imp 11992 89
imp 11993 89
imp 1352 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 7224 241
imp 7226 206
imp 12004 89
imp 12003 12005
imp 12006 89
imp 12007 1372
imp 12008 89
imp 12009 89
imp 287 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 393 12018
all 12019
imp 12020 89
imp 1524 12021
imp 12022 89
imp 12023 89
imp 1352 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 7290 241
imp 7292 206
imp 12034 89
imp 12033 12035
imp 12036 89
imp 12037 2298
imp 12038 89
imp 12039 89
imp 12032 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12002 12048
all 12049
all 12050
imp 7359 241
imp 7361 206
imp 12053 89
imp 12052 12054
imp 12055 89
imp 12056 1372
imp 12057 89
imp 12058 89
imp 287 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 2072 12067
all 12068
imp 12069 89
imp 1905 12070
imp 12071 89
imp 12072 89
imp 1352 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 7439 241
imp 7441 206
imp 12083 89
imp 12082 12084
imp 12085 89
imp 12086 1372
imp 12087 89
imp 12088 89
imp 287 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 393 12097
all 12098
imp 12099 89
imp 1524 12100
imp 12101 89
imp 12102 89
imp 1352 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 7519 241
imp 7521 206
imp 12113 89
imp 12112 12114
imp 12115 89
imp 12116 2298
imp 12117 89
imp 12118 89
imp 12111 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12081 12127
all 12128
all 12129
all 12130
spec 2314 127 3729
spec 12131 17 12132
spec 12051 17 12133
spec 11972 6 12134
spec 11926 1 12135
mp 10942 12136 3729
= 5 183
= 17 271
+ 142 51
= 12140 1
= 340 1
+ 1 142
= 143 12143
spec 15 127 3729
spec 12144 51 12145
= 1 12140
+ 142 0
s 12148
= 12149 208
add0 127
law 12151
refl 6639
law 12153
subst 12150 6638 127 12152 12154
addS 127 0
law 12156
subst 12141 6639 271 12155 12157
refl 5773
law 12159
subst 12147 5773 271 12158 12160
subst 12142 5773 6656 12146 12161
refl 271
law 12163
subst 7925 271 6656 12162 12164
subst 12141 6656 271 12165 12146
= 13 12140
= 872 7849
imp 12168 89
all 12169
imp 12170 89
+ 7854 127
= 17 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 12179 11898
imp 12180 89
imp 12181 89
imp 1352 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 3034
= 2245 5
imp 12192 89
all 12193
imp 12194 89
imp 12195 12195
imp 9658 12196
= 5263 17
imp 12198 89
all 12199
imp 12200 89
= 5263 5
imp 12202 89
all 12203
imp 12204 89
imp 123 12205
imp 12201 12206
all 12207
spec 140 271 3729
spec 12208 271 12209
spec 12197 142 12210
mp 10303 12211 10305
+ 1794 1
= 12213 278
imp 12214 89
all 12215
imp 12216 89
= 341 1794
imp 12218 89
all 12219
imp 12220 89
= 2245 1175
imp 12222 89
all 12223
imp 12224 89
= 11814 5
imp 12226 89
all 12227
imp 12228 89
imp 12229 12195
imp 12225 12230
spec 12208 412 12209
spec 12231 142 12232
spec 117 271 3729
mp 12221 12233 12234
mp 12217 12235 3729
mp 1152 12212 12236
mp 1152 3729 12237
spec 12191 5 12238
mp 11809 12239 3729
subst 403 5 127 12240 7721
= 143 12140
= 335 340
imp 12243 89
all 12244
imp 12245 89
imp 12217 89
imp 12246 12247
imp 12248 89
imp 11914 241
imp 11821 12250
imp 1114 12251
imp 1102 12252
imp 1087 12253
imp 1921 89
imp 465 12255
imp 12256 89
imp 9482 89
imp 703 12258
imp 12259 89
+ 161 323
= 12261 362
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 359 12269
imp 12270 89
imp 12271 89
imp 12260 12272
imp 12273 89
imp 12274 89
imp 334 12275
imp 12276 89
imp 12277 89
imp 322 12278
imp 12279 89
imp 12280 89
imp 304 12281
imp 12282 89
imp 9482 357
imp 12284 89
imp 12285 89
imp 12283 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 241
imp 12291 89
imp 12293 206
imp 12294 89
imp 12292 12295
imp 12296 89
imp 12297 241
imp 12257 12298
imp 2240 12299
imp 2230 12300
imp 2218 12301
all 12302
+ 946 3042
= 3041 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
+ 309 2425
= 12316 3056
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
= 2872 7725
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 3074 12332
imp 12333 89
imp 12334 89
imp 3071 12335
imp 12336 89
imp 12337 89
imp 12324 12338
imp 12339 89
imp 12340 89
imp 12315 12341
imp 12342 89
imp 12343 89
imp 3040 12344
imp 12345 89
imp 12346 3099
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 241
imp 12351 89
imp 12353 206
imp 12354 89
imp 12352 12355
imp 12356 89
imp 12357 241
imp 2981 12358
imp 7745 12359
imp 7736 12360
imp 1642 12361
all 12362
all 12363
spec 3118 278 3729
spec 12364 142 12365
spec 12303 271 12366
spec 12254 1 12367
mp 6741 12368 3729
mp 9107 12369 3729
mp 9117 12370 3729
= 0 271
imp 12372 89
= 2 340
imp 12374 89
all 12375
imp 12376 89
spec 8889 271 8890
spec 112 271 3729
mp 12377 12378 12379
= 271 0
nz 127
law 12382
subst 206 0 271 3729 8898
mp 12381 12383 12384
intro 12385
mp 12373 12380 12386
mp 12246 3729 12387
mp 12217 12388 3729
intro 12389
mp 12249 12371 12390
mp 11859 12391 3729
subst 243 1 51 12392 7787
subst 12242 51 1 12393 12160
subst 12167 127 5 12241 12394
subst 11518 5773 271 12166 12395
subst 8585 8 271 12396 3729
intro 12397
mp 11860 3729 11734
intro 12399
dne 12400
mp 2297 12398 12401
intro 12402
mp 11859 3729 3729
intro 12404
intro 12405
mp 11860 3729 12406
intro 12407
dne 12408
mp 11859 12403 12409
intro 12410
mp 11861 3729 3729
intro 12412
intro 12413
mp 11863 3729 12414
intro 12415
dne 12416
mp 11861 12411 12417
intro 12418
mp 11809 3729 3729
intro 12420
intro 12421
mp 11863 3729 12422
intro 12423
dne 12424
mp 11809 12419 12425
intro 12426
mp 11864 12427 3729
mp 12139 3729 12428
intro 12429
gen 12430
mp 11866 3729 12431
intro 12432
dne 12433
mp 12138 3729 12434
intro 12435
gen 12436
mp 11869 12137 12437
intro 12438
dne 12439
intro 12440
gen 12441
intro 12442
intro 12443
gen 12444
mp 10948 11780 12445
intro 12446
intro 12447
intro 12448
gen 12449
gen 12450
mp 3186 10908 12451
intro 12452
mp 3105 3729 3729
intro 12454
intro 12455
mp 3109 3729 12456
intro 12457
dne 12458
mp 3104 12459 9238
intro 12460
intro 12461
intro 12462
intro 12463
intro 12464
gen 12465
gen 12466
gen 12467
gen 12468
mp 3119 12453 12469
intro 12470
= 184 142
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 465 12476
imp 12477 89
+ 579 2425
= 12479 2428
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 3074 12487
imp 12488 89
imp 12489 89
imp 12478 12490
imp 12491 89
imp 12492 89
imp 3064 12493
imp 12494 89
imp 12495 89
imp 3054 12496
imp 12497 89
imp 12498 89
imp 3040 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 2459 12504
imp 2449 12505
imp 2439 12506
imp 1642 12507
+ 385 1687
= 2955 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
+ 722 163
= 12521 2633
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
+ 288 2427
= 2426 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
+ 385 1685
= 12542 2441
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
= 2982 12509
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 2459 12558
imp 12559 89
imp 12560 89
imp 2981 12561
imp 12562 89
imp 12563 89
imp 12550 12564
imp 12565 89
imp 12566 89
imp 12541 12567
imp 12568 89
imp 12569 89
imp 1642 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 2978 12575
imp 12529 12576
imp 12520 12577
imp 2954 12578
all 12579
spec 3013 17 3729
spec 12580 5 12581
spec 12508 1 12582
mp 2954 12583 3729
mp 2966 12584 3729
mp 2975 12585 3729
mp 2978 12586 3729
spec 3102 1 3729
mp 3004 3729 3729
mp 1766 3729 3729
intro 12590
intro 12591
mp 2980 3729 12592
intro 12593
dne 12594
mp 1766 3729 12595
mp 2458 3729 9985
intro 12597
dne 12598
intro 12599
mp 2989 3729 3729
intro 12601
intro 12602
mp 2991 3729 12603
intro 12604
dne 12605
mp 2989 12600 12606
intro 12607
mp 2991 3729 9911
intro 12609
dne 12610
mp 2459 12608 12611
intro 12612
mp 2992 3729 3729
intro 12614
intro 12615
mp 2994 3729 12616
intro 12617
dne 12618
mp 2992 12613 12619
intro 12620
mp 2981 3729 3729
intro 12622
intro 12623
mp 2994 3729 12624
intro 12625
dne 12626
mp 2981 12621 12627
intro 12628
mp 2995 3729 3729
intro 12630
intro 12631
mp 2997 3729 12632
intro 12633
dne 12634
mp 2995 12629 12635
intro 12636
mp 2997 3729 9943
intro 12638
dne 12639
mp 2449 12637 12640
intro 12641
mp 2998 3729 3729
intro 12643
intro 12644
mp 3000 3729 12645
intro 12646
dne 12647
mp 2998 12642 12648
intro 12649
mp 3000 3729 9959
intro 12651
dne 12652
mp 2439 12650 12653
intro 12654
mp 3001 3729 3729
intro 12656
intro 12657
mp 3003 3729 12658
intro 12659
dne 12660
mp 3001 12655 12661
intro 12662
mp 3003 3729 9975
intro 12664
dne 12665
mp 1642 12663 12666
intro 12667
mp 3004 12668 3729
mp 648 12596 12669
intro 12670
mp 3016 12589 12671
intro 12672
mp 3019 12588 12673
intro 12674
mp 3104 3729 12675
intro 12676
gen 12677
mp 3006 12587 12678
intro 12679
dne 12680
intro 12681
intro 12682
intro 12683
intro 12684
gen 12685
gen 12686
gen 12687
mp 3029 12471 12688
intro 12689
imp 648 2990
imp 12691 89
imp 12692 89
all 12693
= 55 127
imp 12695 89
all 12696
imp 12697 89
imp 641 2920
imp 240 12699
all 12700
imp 12701 89
imp 2916 12702
imp 12703 89
imp 12704 89
imp 97 12705
imp 12706 89
imp 707 2920
imp 641 12708
all 12709
imp 12710 89
imp 12698 12711
imp 12712 89
imp 12713 89
imp 2916 12714
imp 12715 89
= 2872 2645
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 2027 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 703 12729
imp 97 12730
imp 12716 12731
imp 594 641
imp 707 12733
all 12734
imp 12735 89
imp 2524 12736
imp 12737 89
imp 12738 89
imp 2528 12739
imp 12740 89
+ 360 2815
= 12742 6754
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 1156 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 339 12755
imp 2506 12756
imp 12741 12757
all 12758
spec 2905 1 3729
spec 2904 5 12760
spec 12759 51 12761
spec 12732 17 12762
spec 2931 1 3729
spec 2930 5 12764
imp 707 2910
all 12766
imp 707 241
imp 240 12768
all 12769
imp 12767 12770
spec 2937 5 3729
spec 12771 1 12772
spec 2943 1 3729
spec 2942 5 12774
imp 352 8887
spec 204 0 3729
spec 12776 1 12777
mp 352 3729 3729
intro 12779
intro 12780
mp 2977 3729 12781
intro 12782
dne 12783
mp 352 12778 12784
subst 243 1 0 3729 7787
mp 8886 12785 12786
intro 12787
mp 207 12775 12788
mp 605 3729 3729
intro 12790
intro 12791
mp 2977 3729 12792
intro 12793
dne 12794
mp 605 12789 12795
mp 2954 12796 3729
mp 2912 12773 12797
mp 2935 12765 12798
mp 12707 12763 12799
spec 97 17 3729
mp 12698 12800 12801
spec 6677 1 6678
spec 6676 5 12803
mp 352 12804 12784
= 25 183
imp 12806 89
all 12807
imp 12808 89
imp 201 123
imp 12809 12810
spec 140 1 3729
spec 139 208 12812
spec 12811 5 12813
spec 117 1 3729
mp 117 12814 12815
mp 605 12816 12795
mp 219 12805 12817
mp 465 12802 12818
imp 3096 89
all 12820
imp 12821 89
spec 12820 1 3729
spec 8889 1 8890
spec 112 1 3729
mp 112 12824 12825
+ 0 1685
= 12827 2462
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
+ 0 2425
= 12835 2654
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
= 2788 3056
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12842 12849
+ 17 3042
= 3734 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 6761
all 12859
spec 2686 17 3729
spec 12860 0 12861
spec 12850 127 12862
= 2788 2428
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
= 70 0
mul0 5
law 12872
subst 12871 0 1 12786 12873
subst 12870 59 0 12874 3729
subst 12842 127 127 5742 12875
mp 12834 12863 12876
mp 2448 3729 12877
intro 12878
subst 206 0 1 3729 8898
mp 206 12879 12880
intro 12881
mp 8887 12826 12882
mp 352 3729 12883
mp 648 12884 3729
intro 12885
mp 2459 3729 12886
mp 2989 12887 3729
intro 12888
mp 2992 12622 12889
intro 12890
mp 2995 9941 12891
intro 12892
mp 2998 9957 12893
intro 12894
mp 3001 9973 12895
intro 12896
mp 3004 12823 12897
intro 12898
intro 12899
mp 12691 3729 12603
intro 12901
dne 12902
mp 2989 12900 12903
intro 12904
mp 12691 3729 9985
intro 12906
dne 12907
mp 648 12905 12908
intro 12909
mp 12692 12910 3729
mp 12822 3729 12911
intro 12912
gen 12913
mp 12694 12819 12914
intro 12915
dne 12916
intro 12917
intro 12918
intro 12919
intro 12920
gen 12921
gen 12922
gen 12923
mp 3014 12690 12924
intro 12925
= 872 127
imp 12927 89
all 12928
imp 12929 89
spec 196 17 3729
= 341 127
imp 12932 89
all 12933
imp 12934 89
imp 136 9501
imp 12935 12936
= 2245 17
imp 12938 89
all 12939
imp 12940 89
imp 123 12195
imp 12941 12942
all 12943
spec 140 183 3729
spec 12944 5 12945
spec 12937 17 12946
mp 10708 12947 3729
imp 2022 89
imp 207 136
imp 2621 12950
spec 2509 5 3729
spec 12951 17 12952
mp 2528 12953 3729
mp 12949 12954 3729
mp 601 12948 12955
mp 12930 12931 12956
intro 12957
mp 2951 3729 3729
intro 12959
intro 12960
mp 2953 3729 12961
intro 12962
dne 12963
spec 2950 1 12964
mp 240 12965 3729
mp 242 12966 3729
subst 707 1 5 12967 3729
mp 2528 12958 12968
intro 12969
dne 12970
intro 12971
intro 12972
gen 12973
intro 12974
intro 12975
intro 12976
gen 12977
gen 12978
mp 2944 12926 12979
intro 12980
imp 707 2933
spec 12982 1 3729
mp 641 12983 3729
mp 240 12984 3729
intro 12985
intro 12986
gen 12987
intro 12988
gen 12989
gen 12990
mp 2938 12981 12991
intro 12992
spec 97 5 3729
mp 2916 3729 12994
mp 97 3729 6710
spec 2908 1 3729
spec 2907 51 12997
mp 241 12998 12985
intro 12999
intro 13000
gen 13001
mp 2923 12996 13002
intro 13003
mp 2926 12995 13004
intro 13005
intro 13006
gen 13007
gen 13008
mp 2932 12993 13009
intro 13010
spec 92 5 3729
subst 2621 5 1 3729 13012
intro 13013
gen 13014
gen 13015
mp 2909 13011 13016
intro 13017
+ 10119 2815
+ 142 3042
= 13019 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 1156 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
= 13019 3735
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
= 474 278
imp 13043 89
all 13044
imp 13045 89
= 474 142
imp 13047 89
all 13048
imp 13049 89
imp 594 707
imp 6735 13051
all 13052
imp 13053 89
imp 13050 13054
imp 13055 89
imp 13056 89
imp 13046 13057
imp 13058 89
imp 6735 240
imp 1080 13060
all 13061
imp 13062 89
imp 594 13063
imp 13064 89
imp 13065 89
imp 6735 13066
imp 13067 89
+ 2783 1103
+ 127 1105
= 13069 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 2244 13080
imp 13068 13081
imp 2211 2759
all 13083
imp 13084 89
imp 240 13085
imp 13086 89
imp 13087 89
imp 1080 13088
imp 13089 89
+ 10366 1685
= 13091 1688
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 465 13101
imp 13090 13102
all 13103
spec 2854 142 3729
spec 13104 127 13105
spec 13082 17 13106
mp 13059 13107 3729
mp 339 13108 3729
+ 278 1105
= 13069 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 941 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
= 278 0
* 5 17
= 1 13125
imp 13124 13126
+ 3042 5
= 13128 2858
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 941 13133
imp 13134 89
imp 6950 13135
imp 13136 89
imp 13127 13137
imp 13138 89
imp 13139 89
all 13140
= 1 2858
imp 1650 13142
* 127 142
= 2597 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 605 13149
imp 13150 89
imp 465 13151
imp 13152 89
imp 13143 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
spec 2612 64 3729
spec 13158 142 13159
+ 10366 1088
+ 722 1090
= 13161 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 393 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
spec 13173 1 3729
mp 13136 3729 3729
intro 13177
intro 13178
mp 13138 3729 13179
intro 13180
dne 13181
mp 6950 13182 3729
mp 941 3729 3729
intro 13184
intro 13185
mp 13134 13183 13186
intro 13187
dne 13188
mp 941 3729 13189
* 288 13144
+ 13191 1103
= 13192 13110
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
+ 13191 1105
= 13069 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
* 293 127
+ 13208 1088
* 142 278
* 293 13210
+ 13211 1090
= 13209 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
+ 13211 1088
+ 17 1090
= 13220 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
= 13209 13221
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13228 13235
imp 13219 13236
* 306 142
+ 13238 323
+ 127 325
= 13239 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
+ 127 323
= 13248 4090
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
= 13239 4090
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13255 13262
imp 13247 13263
all 13264
* 722 13125
+ 142 307
= 13267 5984
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
= 5897 4238
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
= 13267 4238
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13281 13288
imp 13274 13289
all 13290
all 13291
spec 2673 278 3729
spec 13292 3042 13293
spec 13265 13266 13294
spec 13237 127 13295
+ 17 1103
+ 13144 1105
= 13297 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
+ 127 1088
+ 13210 1090
= 13306 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
+ 2858 1088
* 17 13210
+ 13316 1090
= 13315 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13314 13324
+ 142 323
= 13326 13240
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
+ 2856 323
+ 2858 325
= 13334 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13333 13342
all 13343
+ 2856 307
+ 2858 310
= 13345 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13274 13353
all 13354
all 13355
spec 2870 278 3729
spec 13356 1 13357
spec 13344 13125 13358
spec 13325 722 13359
imp 5111 13142
+ 1105 5
= 13362 13144
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 393 13367
imp 13368 89
imp 7046 13369
imp 13370 89
imp 13361 13371
imp 13372 89
+ 17 1088
= 13374 13307
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13373 13381
= 1 13144
imp 1650 13383
= 2597 13210
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 605 13389
imp 13390 89
imp 465 13391
imp 13392 89
imp 13384 13393
imp 13394 89
* 278 722
+ 13396 474
= 2632 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13395 13404
all 13405
spec 2757 13125 3729
spec 13406 278 13407
spec 13382 1 13408
mp 13139 13409 3729
mp 13305 13360 13410
mp 13207 13296 13411
* 385 278
+ 13413 1090
= 13374 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
* 2815 17
* 10119 127
= 13423 1
* 17 722
* 5 13425
* 385 2858
= 1 13427
= 13427 1
* 5 2255
* 17 2790
= 13431 70
* 1 385
= 1105 13433
spec 66 722 3729
spec 13434 17 13435
refl 13430
law 13437
subst 13432 2255 13425 13436 13438
* 1829 17
* 17 385
* 13441 1
* 17 1105
= 13442 13443
* 163 1
* 127 59
= 13445 13446
all 13447
spec 86 5 3729
spec 13448 722 13449
spec 13444 17 13450
= 13423 1965
spec 13434 5 13435
refl 13422
law 13454
subst 13452 2815 1829 13453 13455
= 1 13423
* 10119 1
* 385 70
= 13458 13459
* 1088 1
* 288 59
= 13461 13462
all 13463
spec 86 722 3729
spec 13464 5 13465
spec 13460 17 13466
subst 13457 13422 13266 13467 13455
subst 13429 13422 13440 13456 13468
subst 13429 13440 13430 13451 13469
subst 13429 13430 13426 13439 13470
refl 13266
law 13472
subst 13428 13266 13426 13471 13473
* 13441 127
= 13475 1
subst 13476 13430 13426 13439 13451
subst 13424 13440 13426 13477 13456
subst 13424 13426 13266 13474 13478
* 288 127
+ 13480 1103
= 13481 4046
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
* 293 142
+ 13489 1088
= 13490 4821
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
* 13489 17
+ 13498 1088
+ 10119 1090
= 13499 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13497 13507
* 306 278
+ 13509 323
= 13510 13240
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
* 13509 17
+ 13518 323
+ 579 325
= 13519 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13517 13527
all 13528
+ 161 307
+ 579 310
= 13530 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13274 13538
all 13539
all 13540
spec 2884 278 3729
spec 13541 2815 13542
spec 13529 142 13543
spec 13508 17 13544
mp 13488 13545 3729
subst 13421 13422 13266 13479 13546
subst 13228 161 127 3729 13547
mp 13199 13412 13548
mp 13117 13190 13549
intro 13550
mp 13120 13176 13551
intro 13552
mp 13175 3729 13553
intro 13554
gen 13555
mp 13141 13160 13556
intro 13557
dne 13558
mp 13123 3729 13559
intro 13560
gen 13561
mp 13042 13109 13562
intro 13563
dne 13564
mp 13033 3729 13565
intro 13566
gen 13567
mp 2505 3729 13568
intro 13569
dne 13570
intro 13571
intro 13572
intro 13573
gen 13574
gen 13575
gen 13576
gen 13577
mp 2906 13018 13578
intro 13579
+ 2792 2815
+ 1172 3042
= 13581 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
* 722 142
+ 13590 1103
* 278 142
+ 13592 1105
= 13591 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
* 722 579
+ 2792 13601
= 13602 13582
imp 13603 89
all 13604
imp 13605 89
spec 13598 69 3729
* 278 69
+ 161 13608
* 278 70
+ 579 13610
= 13609 13611
spec 13604 70 3729
= 13602 1
* 2644 17
+ 278 2255
* 13616 127
= 13617 1
* 2645 17
+ 142 2815
* 13620 127
= 13621 1
* 17 278
* 1 13623
+ 13624 2858
* 722 163
+ 1172 13626
= 1 13627
= 13627 1
+ 2858 13624
+ 13144 1
+ 1 13144
= 13631 13632
spec 15 2858 3729
spec 13633 13624 13634
+ 2858 13610
+ 13144 13626
= 13637 13631
= 13626 1
* 278 8526
* 5 127
* 722 13641
= 13642 1
* 1 360
* 5 2813
= 13645 59
spec 8927 17 8928
refl 13644
law 13648
subst 13646 360 13623 13647 13649
* 8911 17
* 1829 1
* 5 3042
= 13652 13653
spec 86 1 3729
spec 85 278 13655
spec 13654 17 13656
* 2427 17
* 2815 127
= 13659 1965
refl 13658
law 13661
subst 13660 2427 8911 8929 13662
= 1 13659
* 2815 1
* 722 59
= 13665 13666
* 1103 1
* 385 59
= 13668 13669
all 13670
spec 86 278 3729
spec 13671 1 13672
spec 13667 17 13673
subst 13664 13658 13640 13674 13662
subst 13643 13658 13651 13663 13675
subst 13643 13651 13644 13657 13676
subst 13643 13644 13624 13650 13677
= 13626 3042
= 474 1965
spec 66 17 3729
spec 13680 1 13681
refl 13610
law 13683
subst 13679 70 8526 13682 13684
subst 13639 13640 13624 13678 13685
refl 13636
law 13687
subst 13638 13610 13624 13686 13688
+ 1 13626
= 13627 13690
* 1 142
= 1687 13692
spec 66 127 3729
spec 13693 17 13694
refl 13611
law 13696
subst 13691 579 2858 13695 13697
subst 13629 13636 13630 13689 13698
subst 13629 13630 13625 13635 13699
subst 13628 13611 13625 13700 13697
+ 8911 127
* 13702 17
+ 1829 142
* 13704 127
= 13705 1
+ 13651 579
* 1829 127
+ 13708 1172
= 13709 1
+ 13624 579
* 127 722
* 5 13712
+ 13713 1172
+ 13713 1
= 13714 13715
refl 13711
law 13717
subst 13716 579 2858 13695 13718
+ 1 1172
= 13709 13720
= 13708 1
subst 13722 13644 13624 13650 13657
refl 13707
law 13724
subst 13721 13651 13624 13723 13725
subst 13710 13711 13625 13719 13726
* 13704 1
+ 13652 1687
= 13728 13729
+ 13441 5
* 13731 1
+ 13442 59
= 13732 13733
all 13734
spec 80 8911 3729
spec 13735 127 13736
spec 13730 17 13737
subst 13706 13707 13625 13727 13738
= 13621 1965
= 13620 1
+ 127 8911
spec 12144 8911 12145
= 13620 143
refl 2645
law 13745
subst 13744 2427 8911 8929 13746
subst 13741 13742 13702 13743 13747
refl 13619
law 13749
subst 13740 2645 13702 13748 13750
subst 13622 13703 13625 13739 13751
subst 13622 13625 13611 13701 13752
= 13617 1965
refl 13615
law 13755
subst 13754 2644 2645 3729 13756
subst 13618 13619 13611 13753 13757
* 5 13623
+ 13759 2856
= 1 13617
* 5 278
+ 13762 142
* 13763 17
+ 13425 278
* 13765 127
= 13766 1
* 13762 17
+ 13768 161
* 13425 127
+ 13770 2792
= 13771 1
+ 13759 161
* 17 13712
+ 13774 2792
+ 13774 1
= 13775 13776
= 2427 8911
spec 66 142 3729
spec 13778 17 13779
refl 13773
law 13781
subst 13777 161 2856 13780 13782
= 13771 2793
= 13770 1
* 5 360
* 17 2813
= 13787 70
refl 13786
law 13789
subst 13788 360 13623 13647 13790
* 13425 1
* 17 3042
= 13792 13793
spec 13448 278 13449
spec 13794 17 13795
subst 13785 13786 13759 13791 13796
refl 13769
law 13798
subst 13784 13768 13759 13797 13799
subst 13772 13773 13760 13783 13800
* 13765 1
+ 13792 2427
= 13802 13803
* 127 385
+ 13805 5
* 13806 1
* 13805 1
+ 13808 59
= 13807 13809
all 13810
spec 80 13762 3729
spec 13811 142 13812
spec 13804 17 13813
subst 13767 13769 13760 13801 13814
= 13616 1
+ 142 13762
+ 1 278
= 6744 13818
spec 15 142 3729
spec 13819 13762 13820
= 13616 6744
spec 8927 5 8928
refl 2644
law 13824
subst 13822 2425 13762 13823 13825
subst 13816 13817 13763 13821 13826
subst 13754 2644 13763 13827 13756
subst 13618 13764 13760 13815 13828
subst 13761 13615 13760 13829 13756
+ 2856 13759
* 127 278
+ 13832 1
+ 1 13832
= 13833 13834
spec 15 2856 3729
spec 13835 13759 13836
+ 2856 13608
+ 13832 13601
= 13839 13833
= 13601 1
* 278 13125
* 722 2858
= 13843 1
* 2425 17
* 2255 127
= 13846 1965
refl 13845
law 13848
subst 13847 2425 13762 13823 13849
= 1 13846
* 2255 1
* 722 70
= 13852 13853
spec 13671 5 13672
spec 13854 17 13855
subst 13851 13845 13842 13856 13849
subst 13844 13845 13768 13850 13857
subst 13844 13768 13786 13796 13858
subst 13844 13786 13759 13791 13859
= 13601 3042
spec 13680 5 13681
refl 13608
law 13863
subst 13861 69 13125 13862 13864
subst 13841 13842 13759 13860 13865
refl 13838
law 13867
subst 13840 13608 13759 13866 13868
+ 1 13601
= 13602 13870
refl 13609
law 13872
subst 13871 161 2856 13780 13873
subst 13614 13838 13831 13869 13874
subst 13614 13831 13760 13837 13875
subst 13614 13760 13615 13830 13876
subst 13614 13615 13611 13758 13877
mp 13612 13613 13878
intro 13879
mp 13606 13607 13880
intro 13881
mp 13600 3729 13882
intro 13883
gen 13884
mp 2648 3729 13885
intro 13886
dne 13887
mp 13589 3729 13888
intro 13889
gen 13890
mp 2651 3729 13891
intro 13892
dne 13893
intro 13894
gen 13895
gen 13896
gen 13897
gen 13898
mp 2885 13580 13899
intro 13900
+ 13832 2815
+ 13144 3042
= 13902 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
* 142 722
+ 13911 1103
+ 13210 1105
= 13912 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
= 13839 13903
imp 13921 89
all 13922
imp 13923 89
spec 13918 69 3729
= 13838 13636
spec 13922 70 3729
= 13839 1
* 17 2644
* 127 13616
= 13930 1
* 17 2645
* 127 13620
= 13933 1
= 1 13637
= 13637 1
subst 13936 13630 13625 13635 13689
subst 13935 13636 13625 13937 13688
* 17 13702
* 127 13704
= 13940 1
* 17 8911
+ 13942 2858
* 127 1829
+ 13944 13144
= 13945 13632
= 13944 1
* 8526 278
* 13641 1
* 5 474
= 13949 13950
spec 85 17 13655
spec 13951 278 13952
* 70 278
* 163 722
= 13955 8926
refl 13954
law 13957
subst 13956 70 8526 13682 13958
= 1 13955
* 1685 1
* 142 59
= 13961 13962
all 13963
spec 86 17 3729
spec 13964 1 13965
spec 13447 278 13966
subst 13960 13954 13942 13967 13958
subst 13947 13954 13948 13959 13968
subst 13947 13948 13624 13953 13969
refl 13943
law 13971
subst 13946 13942 13624 13970 13972
+ 1829 1
* 127 13974
+ 13944 474
= 13975 13976
* 142 8
+ 1685 1687
= 13978 13979
all 13980
spec 74 17 3729
spec 13981 8911 13982
spec 13977 127 13983
subst 13941 13943 13625 13973 13984
= 13933 474
refl 13932
law 13987
subst 13986 2645 13702 13748 13988
subst 13934 13939 13625 13985 13989
subst 13934 13625 13636 13938 13990
= 13930 474
refl 13929
law 13993
subst 13992 2644 2645 3729 13994
subst 13931 13932 13636 13991 13995
= 1 13930
* 17 13763
* 127 13765
= 13999 1
* 17 13762
+ 14001 2856
* 127 13425
+ 14003 13832
= 14004 13834
= 14003 1
* 13125 278
* 2858 1
* 17 474
= 14008 14009
spec 13448 17 13449
spec 14010 278 14011
* 69 278
* 579 722
= 14014 8926
refl 14013
law 14016
subst 14015 69 13125 13862 14017
= 1 14014
* 579 1
* 127 70
= 14020 14021
spec 13964 5 13965
spec 14022 278 14023
subst 14019 14013 14001 14024 14017
subst 14006 14013 14007 14018 14025
subst 14006 14007 13759 14012 14026
refl 14002
law 14028
subst 14005 14001 13759 14027 14029
+ 13425 1
* 127 14031
+ 14003 474
= 14032 14033
spec 13981 13762 13982
spec 14034 142 14035
subst 14000 14002 13760 14030 14036
subst 13992 2644 13763 13827 13994
subst 13931 13998 13760 14037 14038
subst 13997 13929 13760 14039 13994
subst 13928 13831 13760 13837 13869
subst 13928 13760 13929 14040 14041
subst 13928 13929 13636 13996 14042
mp 13926 13927 14043
intro 14044
mp 13924 13925 14045
intro 14046
mp 13920 3729 14047
intro 14048
gen 14049
mp 2648 3729 14050
intro 14051
dne 14052
mp 13910 3729 14053
intro 14054
gen 14055
mp 2651 3729 14056
intro 14057
dne 14058
intro 14059
gen 14060
gen 14061
gen 14062
gen 14063
mp 2871 13901 14064
intro 14065
+ 2790 2255
+ 1103 3042
+ 14068 142
= 14067 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 2546 14082
imp 6735 2759
all 14084
imp 14085 89
imp 240 14086
imp 14087 89
imp 14088 89
imp 594 14089
imp 14090 89
+ 13480 360
+ 1088 2427
+ 14093 142
= 14092 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14091 14107
all 14108
spec 2838 17 3729
spec 14109 5 14110
spec 14083 1 14111
mp 2767 14112 3729
= 2886 6717
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 13042 89
= 13069 4046
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
= 13161 4821
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
= 722 208
imp 14145 89
all 14146
spec 568 278 3729
mp 6950 14148 3729
+ 10460 323
= 14150 4835
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
+ 722 2856
* 293 14161
+ 14162 1088
= 14163 4821
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
+ 142 8526
spec 14158 14171 3729
+ 278 13641
* 288 14173
* 385 142
+ 14174 14175
= 14176 4046
imp 14177 89
all 14178
imp 14179 89
spec 14168 127 3729
* 385 14171
+ 14182 2813
+ 10119 5
* 722 14184
+ 278 14185
= 14183 14186
spec 14178 14184 3729
= 14176 1
+ 14175 2813
* 1105 17
+ 14190 14191
+ 2780 14175
* 1088 127
+ 14193 14194
= 14195 1
+ 13019 278
+ 14197 14191
+ 13480 8526
+ 14199 722
+ 14200 14194
+ 13480 17
* 1 14202
+ 722 14203
= 14201 14204
refl 722
law 14206
subst 2212 722 208 3729 14207
* 6 17
+ 13480 14209
+ 14210 722
+ 14211 14194
= 14212 1
* 1 13441
+ 13441 278
+ 5 14215
+ 14214 14216
+ 64 14217
* 208 14184
+ 278 14219
* 6 14202
+ 722 14221
= 1 14222
= 14222 1
+ 5 13441
+ 14214 14225
+ 64 14226
+ 278 14227
* 127 288
* 5 14229
+ 17 14229
+ 14230 14231
+ 13125 14232
+ 722 14233
= 14234 1
+ 278 14226
+ 64 14236
+ 722 14232
+ 13125 14238
+ 13125 1
= 14239 14240
= 14238 1
+ 278 14225
+ 14214 14243
+ 722 14231
+ 14230 14245
+ 14230 1
= 14246 14247
= 14245 1
+ 278 13441
+ 5 14250
+ 722 14229
+ 17 14252
= 14253 25
spec 8950 13441 8951
refl 14251
law 14256
subst 14254 14250 14215 14255 14257
+ 722 25
+ 17 4411
= 14259 14260
+ 385 8
+ 5 9474
= 14262 14263
all 14264
spec 34 278 3729
spec 14265 5 14266
spec 14261 13441 14267
subst 14249 14251 14216 14258 14268
refl 14244
law 14270
subst 14248 14243 14216 14269 14271
+ 722 14247
+ 14230 4411
= 14273 14274
spec 14265 14214 14266
spec 14275 14225 14276
subst 14242 14244 14217 14272 14277
refl 14237
law 14279
subst 14241 14236 14217 14278 14280
+ 722 14240
+ 13125 4411
= 14282 14283
spec 14265 64 14266
spec 14284 14226 14285
subst 14235 14237 14218 14281 14286
= 14222 4411
= 14221 1
* 335 14225
* 1643 14231
= 14291 1
+ 64 14214
+ 14225 14293
+ 13125 14230
+ 14231 14295
= 14296 1
+ 14214 13441
+ 64 14298
+ 5 14299
+ 14230 14229
+ 13125 14301
+ 17 14302
= 14303 1
+ 5 14298
+ 64 14305
+ 17 14301
+ 13125 14307
= 14308 14240
+ 17 14247
+ 14230 25
= 14310 14311
+ 127 8
+ 5 128
= 14313 14314
all 14315
spec 34 5 3729
spec 14316 14214 14317
spec 14312 13441 14318
refl 14306
law 14320
subst 14309 14305 14226 14319 14321
+ 17 14240
+ 13125 25
= 14323 14324
spec 14316 64 14317
spec 14325 14298 14326
subst 14304 14306 14227 14322 14327
+ 13441 14293
+ 5 14329
+ 14229 14295
+ 17 14331
= 14332 25
= 14331 1
+ 13441 14214
+ 64 14335
+ 14229 14230
+ 13125 14337
= 14338 14240
+ 14229 1
+ 1 14229
= 14340 14341
spec 15 13441 3729
spec 14342 14214 14343
refl 14336
law 14345
subst 14339 14335 14298 14344 14346
+ 14229 14240
+ 13125 14340
= 14348 14349
* 142 293
+ 14351 8
+ 14351 1
+ 5 14353
= 14352 14354
all 14355
spec 34 13441 3729
spec 14356 64 14357
spec 14350 14214 14358
subst 14334 14336 14299 14347 14359
refl 14330
law 14361
subst 14333 14329 14299 14360 14362
+ 14231 1
+ 17 14340
= 14364 14365
= 174 14313
all 14367
spec 23 5 3729
spec 14368 13441 14369
spec 14366 14293 14370
subst 14297 14330 14300 14363 14371
subst 14297 14300 14227 14328 14372
* 51 14225
* 1 14225
+ 14374 14375
* 51 14231
* 5 14231
+ 14377 14378
= 14379 1
+ 14225 14375
+ 14231 14378
= 14382 14364
* 5 25
+ 13125 59
= 14384 14385
spec 73 5 8993
spec 14386 13441 14387
refl 14381
law 14389
subst 14383 14375 14293 14388 14390
+ 1 14378
= 14379 14392
= 14377 1
* 51 13441
+ 252 14395
* 51 14229
+ 5818 14397
= 14398 1
+ 5 14395
+ 17 14397
= 14401 25
spec 56 13441 3729
refl 14400
law 14404
subst 14402 14395 13441 14403 14405
+ 1 14397
= 14398 14407
spec 56 5 3729
refl 14396
law 14410
subst 14408 252 5 14409 14411
subst 14399 14400 14225 14406 14412
* 51 25
+ 5818 55
= 14414 14415
* 51 8
+ 252 55
= 14417 14418
all 14419
spec 74 51 3729
spec 14420 5 14421
spec 14416 13441 14422
subst 14394 14396 14225 14413 14423
refl 14376
law 14425
subst 14393 14374 14225 14424 14426
subst 14380 14381 14294 14391 14427
spec 5842 1 5843
spec 5841 14225 14429
subst 14292 14376 14294 14428 14430
subst 14292 14294 14227 14373 14431
* 335 14184
* 1643 14202
= 14434 5839
= 14202 1
spec 14342 5 14343
= 14202 42
* 1 288
= 1090 14439
spec 66 385 3729
spec 14440 17 14441
refl 14184
law 14443
subst 14438 10119 13441 14442 14444
subst 14436 13731 14225 14437 14445
refl 14433
law 14447
subst 14435 14184 14225 14446 14448
= 14221 14203
= 6 1
spec 15 1 3729
spec 14 51 14452
+ 5 51
= 1 14454
= 14454 1
+ 1 0
s 14457
+ 5 0
s 14459
= 14460 208
add0 1
law 14462
refl 14458
law 14464
subst 14461 14457 1 14463 14465
addS 1 0
law 14467
subst 14456 14458 208 14466 14468
refl 5872
law 14470
subst 14455 5872 208 14469 14471
subst 14451 5872 335 14453 14472
refl 14219
law 14474
subst 14450 208 335 14473 14475
subst 14289 14433 14290 14449 14476
subst 14289 14290 14227 14432 14477
refl 14220
law 14479
subst 14288 14219 14227 14478 14480
subst 14224 14228 14218 14287 14481
subst 14223 14220 14218 14482 14480
+ 64 14216
+ 14484 14214
+ 14229 722
+ 17 14486
+ 13125 14487
+ 14488 14230
= 14489 1
+ 14216 14214
+ 64 14491
+ 14487 14230
+ 13125 14493
= 14494 14240
= 14493 1
+ 14214 14215
+ 5 14497
spec 14312 14215 14318
+ 14215 14214
+ 5 14500
+ 14486 14230
+ 17 14502
= 14503 25
= 14502 1
+ 14214 278
+ 13441 14506
+ 14229 14247
+ 14230 14340
= 14508 14509
spec 14356 14214 14357
spec 14510 278 14511
+ 278 14214
+ 13441 14513
+ 722 14230
+ 14229 14515
= 14516 14340
spec 8950 14214 8951
refl 14514
law 14519
subst 14517 14513 14506 14518 14520
+ 14486 1
+ 14229 4411
= 14522 14523
+ 14351 5
+ 14525 1
= 14526 14352
all 14527
spec 23 13441 3729
spec 14528 278 14529
spec 14524 14214 14530
subst 14505 14514 14507 14521 14531
subst 14505 14507 14497 14512 14532
refl 14501
law 14534
subst 14504 14500 14497 14533 14535
+ 14487 1
+ 17 14522
= 14537 14538
spec 14368 14215 14369
spec 14539 14214 14540
subst 14496 14501 14498 14536 14541
subst 14496 14498 14217 14499 14542
refl 14492
law 14544
subst 14495 14491 14217 14543 14545
+ 14488 1
+ 13125 14537
= 14547 14548
+ 2858 5
+ 14550 1
+ 2858 8
= 14551 14552
all 14553
spec 23 64 3729
spec 14554 14216 14555
spec 14549 14214 14556
subst 14490 14492 14218 14546 14557
+ 14484 14191
+ 14488 14194
= 14560 14547
= 14194 1
* 13433 17
* 1922 127
= 14564 1
* 1 10119
* 5 13480
= 14567 59
refl 14566
law 14569
subst 14568 10119 13441 14442 14570
* 1922 1
* 5 1090
= 14572 14573
spec 85 385 13655
spec 14574 17 14575
subst 14565 14566 14214 14571 14576
= 14194 1965
spec 14440 1 14441
refl 14191
law 14580
subst 14578 1105 13433 14579 14581
subst 14562 14563 14214 14577 14582
refl 14559
law 14584
subst 14561 14191 14214 14583 14585
+ 1 14194
= 14212 14587
* 208 5
+ 10119 14589
+ 14590 278
= 14211 1
+ 64 14225
+ 14593 278
+ 13125 14231
+ 14595 722
= 14596 1
+ 14225 278
+ 64 14598
+ 14231 722
+ 13125 14600
= 14601 14240
spec 14366 278 14370
refl 14599
law 14604
subst 14602 14598 14216 14603 14605
+ 14595 1
+ 13125 14364
= 14607 14608
spec 14554 14225 14555
spec 14609 278 14610
subst 14597 14599 14484 14606 14611
= 14211 8949
= 14210 1
+ 64 5
+ 13441 14615
+ 13125 17
+ 14229 14617
= 14618 1
+ 64 13731
+ 14229 17
+ 13125 14621
= 14622 14240
refl 14620
law 14624
subst 14623 13731 14225 14437 14625
spec 14350 5 14358
subst 14619 14620 14593 14626 14627
+ 13441 14589
+ 14229 14209
= 14630 14340
= 14209 1
* 335 5
* 1643 17
= 14634 1
+ 5 64
= 25 42
spec 15 5 3729
spec 14637 64 14638
+ 252 64
+ 5818 13125
+ 1 13125
= 14641 14642
refl 14640
law 14644
subst 14643 252 5 14409 14645
spec 5841 5 14429
subst 14635 14640 14636 14646 14647
subst 14635 14636 14615 14639 14648
= 14209 8526
refl 14589
law 14651
subst 14650 208 335 14473 14652
subst 14632 14633 14615 14649 14653
refl 14629
law 14655
subst 14631 14589 14615 14654 14656
+ 1 14209
= 14210 14658
refl 14590
law 14660
subst 14659 10119 13441 14442 14661
subst 14614 14629 14616 14657 14662
subst 14614 14616 14593 14628 14663
refl 14591
law 14665
subst 14613 14590 14593 14664 14666
subst 14592 14594 14484 14612 14667
+ 14591 14191
refl 14669
law 14670
subst 14588 14591 14484 14668 14671
subst 14213 14559 14485 14586 14672
subst 14213 14485 14218 14558 14673
subst 14213 14218 14220 14483 14674
subst 14205 208 722 14208 14675
= 14195 14587
refl 14192
law 14678
subst 14677 14190 14197 3729 14679
subst 14196 14198 14186 14676 14680
* 142 385
+ 13712 14682
+ 14214 14683
= 1 14195
+ 14683 14214
* 278 288
+ 14682 14687
+ 14688 14230
= 14689 1
+ 14214 14682
+ 13712 14691
+ 14682 14247
+ 14682 1
+ 14230 14694
= 14693 14695
+ 14687 8
+ 14687 1
+ 5 14698
= 14697 14699
all 14700
spec 34 13712 3729
spec 14701 14214 14702
spec 14696 14682 14703
+ 14682 14214
+ 13712 14705
+ 14687 14230
+ 14682 14707
= 14708 14694
+ 1 14687
= 14698 14710
spec 15 14682 3729
spec 14711 14214 14712
refl 14706
law 14714
subst 14709 14705 14691 14713 14715
+ 14688 1
+ 14682 14698
= 14717 14718
+ 14687 5
+ 14720 1
= 14721 14697
all 14722
spec 23 13712 3729
spec 14723 14682 14724
spec 14719 14214 14725
subst 14690 14706 14692 14716 14726
subst 14690 14692 14684 14704 14727
+ 14683 14191
+ 14688 14194
= 14730 14717
refl 14729
law 14732
subst 14731 14191 14214 14583 14733
= 14193 1
+ 14682 13712
spec 14711 13712 14712
+ 14682 2813
+ 14687 14175
= 14739 14698
spec 13434 127 13435
refl 14738
law 14742
subst 14740 2813 13712 14741 14743
+ 1 14175
= 14193 14745
spec 14440 142 14441
refl 14190
law 14748
subst 14746 14175 14682 14747 14749
subst 14735 14738 14736 14744 14750
subst 14735 14736 14683 14737 14751
subst 14677 14190 14683 14752 14679
subst 14196 14729 14686 14734 14753
subst 14196 14686 14684 14728 14754
subst 14685 14192 14684 14755 14679
+ 14691 13712
+ 14230 14687
+ 14758 14682
= 14759 1
+ 14214 14736
+ 14687 14682
+ 14230 14762
= 14763 14247
refl 14761
law 14765
subst 14764 14736 14683 14737 14766
+ 14758 1
+ 14230 14698
= 14768 14769
* 17 14351
+ 14771 5
+ 14772 1
+ 14771 8
= 14773 14774
all 14775
spec 23 14214 3729
spec 14776 14682 14777
spec 14770 13712 14778
subst 14760 14761 14684 14767 14779
+ 14691 2813
+ 14758 14175
= 14782 14768
refl 14781
law 14784
subst 14783 2813 13712 14741 14785
= 14176 14745
= 14174 1
+ 8526 142
* 385 14789
+ 13641 278
* 288 14791
= 14792 1
* 385 8526
+ 14794 14175
* 288 13641
+ 14796 2780
= 14797 1
+ 14214 14175
+ 14230 2780
= 14800 14247
refl 14799
law 14802
subst 14801 14175 14682 14747 14803
+ 1 2780
= 14797 14805
= 14796 1
= 1 14194
* 323 1
* 293 59
= 14809 14810
all 14811
spec 86 385 3729
spec 14812 1 14813
spec 13463 17 14814
subst 14808 14191 14794 14815 14581
subst 14807 14191 14563 14582 14816
subst 14807 14563 14566 14576 14817
subst 14807 14566 14214 14571 14818
refl 14795
law 14820
subst 14806 14794 14214 14819 14821
subst 14798 14799 14691 14804 14822
+ 13641 1
* 288 14824
+ 14796 1090
= 14825 14826
* 293 8
+ 323 325
= 14828 14829
all 14830
spec 74 385 3729
spec 14831 8526 14832
spec 14827 142 14833
subst 14793 14795 14691 14823 14834
= 14174 1090
spec 13819 8526 13820
refl 14182
law 14838
subst 14836 14171 14789 14837 14839
subst 14788 14790 14691 14835 14840
refl 14183
law 14842
subst 14787 14182 14691 14841 14843
subst 14189 14781 14757 14786 14844
subst 14189 14757 14684 14780 14845
subst 14189 14684 14192 14756 14846
subst 14189 14192 14186 14681 14847
mp 14187 14188 14848
intro 14849
mp 14180 14181 14850
intro 14851
mp 14170 14172 14852
intro 14853
mp 14160 3729 14854
intro 14855
gen 14856
mp 14147 14149 14857
intro 14858
dne 14859
mp 14144 3729 14860
intro 14861
gen 14862
mp 2820 3729 14863
intro 14864
dne 14865
mp 14134 3729 14866
intro 14867
gen 14868
mp 2823 3729 14869
intro 14870
dne 14871
mp 14124 3729 14872
intro 14873
gen 14874
mp 2826 3729 14875
intro 14876
dne 14877
mp 14123 3729 14878
intro 14879
gen 14880
mp 2829 14113 14881
intro 14882
dne 14883
intro 14884
intro 14885
gen 14886
gen 14887
gen 14888
mp 2855 14066 14889
intro 14890
= 128 127
imp 14892 89
all 14893
imp 14894 89
= 143 142
imp 14896 89
all 14897
imp 14898 89
imp 14899 14083
= 6744 278
imp 14901 89
all 14902
imp 14903 89
imp 14904 14108
all 14905
= 128 722
imp 14907 89
all 14908
imp 14909 89
imp 14910 2831
all 14911
all 14912
spec 2835 17 3729
spec 14913 17 14914
spec 14906 5 14915
spec 14900 1 14916
spec 107 17 3729
mp 14895 14917 14918
mp 2767 14919 3729
intro 14920
gen 14921
gen 14922
gen 14923
mp 2839 14891 14924
intro 14925
= 128 340
imp 14927 89
all 14928
imp 14929 89
imp 14930 2831
all 14931
all 14932
all 14933
imp 2835 14934
all 14935
= 128 0
imp 14937 89
all 14938
imp 14939 89
imp 14940 2831
all 14941
all 14942
all 14943
ind 2835
* 278 0
+ 14946 161
+ 2425 1687
+ 14948 127
= 14947 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
spec 2828 0 3729
* 142 0
* 127 51
+ 14961 14962
+ 1685 474
+ 14964 17
= 14963 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
spec 14957 51 3729
* 127 0
* 17 51
+ 14974 14975
+ 14974 70
+ 14977 5
= 14976 14978
imp 14979 89
all 14980
imp 14981 89
spec 14970 0 3729
* 17 0
+ 14984 8982
* 5 0
+ 14984 14986
+ 14987 1
= 14985 14988
spec 14980 0 3729
+ 14974 14984
+ 14991 1
= 14976 14992
= 70 17
imp 14994 89
all 14995
imp 14996 89
imp 641 641
imp 707 14998
all 14999
imp 15000 89
imp 14997 15001
imp 15002 89
imp 15003 89
imp 2528 15004
imp 15005 89
= 70 278
imp 15007 89
all 15008
imp 15009 89
imp 6735 12733
all 15011
imp 15012 89
imp 2524 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
imp 6735 2701
all 15019
imp 15020 89
imp 707 15021
imp 15022 89
imp 15023 89
imp 594 15024
imp 15025 89
imp 15026 119
imp 15018 15027
all 15028
= 70 722
imp 15030 89
all 15031
imp 15032 89
imp 1080 2529
all 15034
imp 15035 89
imp 2528 15036
imp 15037 89
imp 15038 89
imp 15033 15039
imp 15040 89
imp 1080 2538
all 15042
imp 15043 89
imp 641 15044
imp 15045 89
imp 15046 89
imp 6735 15047
imp 15048 89
imp 15049 119
imp 15041 15050
all 15051
all 15052
spec 2551 17 3729
spec 15053 5 15054
spec 15029 1 15055
spec 2548 5 15056
mp 2767 15057 3729
= 474 127
imp 15059 89
all 15060
imp 15061 89
imp 707 707
imp 240 15063
all 15064
imp 15065 89
imp 15062 15066
imp 15067 89
imp 15068 89
imp 2621 15069
imp 15070 89
spec 2557 17 3729
mp 14940 15072 3729
subst 1636 17 0 15073 7578
spec 2567 5 3729
subst 15071 0 17 15074 15075
mp 15006 15058 15076
subst 243 1 5 15077 7787
= 14976 1
+ 14987 5
+ 14991 17
= 1 15081
= 15081 1
+ 0 5
spec 3 5 3729
= 15081 42
= 14991 1
+ 0 14986
+ 0 14984
= 15089 2
refl 15088
law 15091
subst 15090 14986 0 12873 15092
+ 1 14984
= 14991 15094
mul0 17
law 15096
refl 14987
law 15098
subst 15095 14984 0 15097 15099
subst 15087 15088 11519 15093 15100
subst 15087 11519 0 11521 15101
refl 15080
law 15103
subst 15086 14987 0 15102 15104
subst 15083 15084 5 15085 15105
subst 15082 15080 5 15106 15104
+ 0 8982
+ 0 14975
= 15109 2
spec 53 5 3729
refl 15108
law 15112
subst 15110 8982 5 15111 15113
+ 1 14975
= 14976 15115
refl 14985
law 15117
subst 15116 14984 0 15097 15118
subst 15079 15108 15084 15114 15119
subst 15079 15084 5 15085 15120
subst 15079 5 15080 15107 15121
subst 14993 5 1 15078 15122
mp 14989 14990 15123
intro 15124
mp 14982 14983 15125
intro 15126
mp 14972 14973 15127
intro 15128
mp 14959 14960 15129
intro 15130
intro 15131
intro 15132
gen 15133
gen 15134
gen 15135
mp 14944 14945 15136
imp 5225 403
+ 1687 5
= 15139 127
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 2027 15144
imp 15145 89
imp 339 15146
imp 15147 89
imp 15138 15148
imp 15149 89
imp 15150 89
all 15151
imp 1650 1636
= 2597 142
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 605 15158
imp 15159 89
imp 465 15160
imp 15161 89
imp 15153 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
spec 2612 5 3729
spec 15167 17 15168
+ 14068 278
= 14067 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
+ 13480 10119
+ 1088 1105
+ 15185 722
= 15184 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 721 15141
imp 15200 89
+ 2792 2783
+ 2425 1090
+ 15203 722
= 15202 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 6735 707
imp 641 15217
all 15218
imp 15219 89
imp 13046 15220
imp 15221 89
imp 15222 89
imp 478 15223
imp 15224 89
= 25 722
imp 15226 89
all 15227
imp 15228 89
= 128 385
imp 15230 89
all 15231
imp 15232 89
imp 1080 240
imp 707 15234
all 15235
imp 15236 89
imp 6735 15237
imp 15238 89
imp 15239 89
imp 641 15240
imp 15241 89
+ 2813 10366
+ 2815 325
+ 15244 142
= 15243 15245
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15242 15258
imp 15233 15259
= 143 288
imp 15261 89
all 15262
imp 15263 89
imp 594 2759
all 15265
imp 15266 89
imp 240 15267
imp 15268 89
imp 15269 89
imp 707 15270
imp 15271 89
+ 2790 360
+ 1103 2427
+ 15274 142
= 15273 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15272 15288
imp 15264 15289
all 15290
= 128 293
imp 15292 89
all 15293
imp 15294 89
imp 15295 2831
all 15296
all 15297
spec 15298 5 3729
spec 15291 142 15299
spec 15260 17 15300
= 872 6
imp 15302 89
all 15303
imp 15304 89
imp 15305 136
spec 488 5 3729
spec 15306 278 15307
= 6744 1191
imp 15309 89
all 15310
imp 15311 89
= 872 722
imp 15313 89
all 15314
imp 15315 89
= 4411 5
imp 15317 89
all 15318
imp 15319 89
imp 15320 9491
imp 15316 15321
spec 9504 142 9505
spec 15322 770 15323
mp 721 15324 3729
mp 15312 15325 3729
mp 1787 15308 15326
mp 15229 15301 15327
imp 594 15217
all 15329
imp 15330 89
imp 13046 15331
imp 15332 89
imp 15333 89
imp 13050 15334
imp 15335 89
+ 278 2815
= 15337 6754
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
+ 722 1103
+ 142 1105
= 15345 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 6735 15234
all 15354
imp 15355 89
imp 6735 15356
imp 15357 89
imp 15358 89
imp 594 15359
imp 15360 89
imp 15361 15242
imp 15353 15362
+ 385 1088
+ 127 1090
= 15364 15365
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 2211 240
imp 1080 15373
all 15374
imp 15375 89
imp 1080 15376
imp 15377 89
imp 15378 89
imp 6735 15379
imp 15380 89
imp 641 15373
all 15382
imp 15383 89
imp 1080 15384
imp 15385 89
imp 15386 89
imp 240 15387
imp 15388 89
imp 15381 15389
imp 15372 15390
all 15391
imp 297 240
imp 707 15393
all 15394
imp 15395 89
imp 2211 15396
imp 15397 89
imp 15398 89
imp 641 15399
imp 15400 89
imp 641 15393
all 15402
imp 15403 89
imp 2211 15404
imp 15405 89
imp 15406 89
imp 240 15407
imp 15408 89
imp 15401 15409
imp 13333 15410
all 15411
all 15412
spec 2722 142 3729
spec 15413 127 15414
spec 15392 5 15415
spec 15363 17 15416
= 4045 1603
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
= 13297 15346
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15424 15431
= 13306 13221
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
= 13374 15365
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15439 15446
all 15447
spec 2686 142 3729
spec 15448 5 15449
spec 15432 127 15450
= 142 0
= 5 127
imp 15452 15453
+ 2427 17
= 15455 142
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 721 15460
imp 15461 89
imp 2244 15462
imp 15463 89
imp 15454 15464
imp 15465 89
imp 13124 3034
= 13128 278
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 941 15472
imp 15473 89
imp 6950 15474
imp 15475 89
imp 15467 15476
imp 15477 89
= 13297 4046
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15478 15485
imp 1650 6015
= 2597 722
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 605 15492
imp 15493 89
imp 465 15494
imp 15495 89
imp 15487 15496
imp 15497 89
+ 385 474
= 2632 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15498 15506
all 15507
spec 2757 127 3729
spec 15508 142 15509
spec 15486 5 15510
mp 15466 15511 3729
mp 3742 15451 15512
mp 15344 15417 15513
imp 13068 15361
imp 13090 15389
all 15516
spec 2778 142 3729
spec 15517 127 15518
spec 15515 17 15519
mp 13059 15520 3729
mp 15336 15514 15521
mp 15225 15328 15522
+ 13208 2783
+ 323 1090
+ 15525 385
= 15524 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
* 306 127
+ 15540 10366
+ 307 325
+ 15542 288
= 15541 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
* 309 127
+ 15557 10460
+ 1245 310
+ 15559 293
= 15558 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
* 946 127
* 309 17
+ 15574 15575
+ 975 1247
+ 15577 306
= 15576 15578
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
+ 278 14175
* 309 15592
+ 15593 10460
= 15594 15560
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
spec 15589 1686 3729
+ 142 2813
* 306 15606
* 293 278
+ 15607 15608
= 15609 15543
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
spec 15602 127 3729
+ 127 360
* 293 15618
* 288 142
+ 15619 15620
+ 5 13592
* 293 15622
+ 15623 1090
+ 15624 385
= 15621 15625
imp 15626 89
all 15627
imp 15628 89
spec 15614 13720 3729
* 288 1686
+ 15631 2790
* 288 13720
+ 15633 1103
+ 15634 722
= 15632 15635
spec 15627 5 3729
+ 15620 278
= 15638 385
+ 15608 722
= 15640 288
+ 13590 13208
+ 2255 325
+ 15643 385
= 15642 15644
+ 1 13592
* 293 15646
+ 15647 2783
+ 15648 385
= 15621 15649
imp 15645 15650
imp 15641 15651
* 306 722
+ 15653 385
= 15654 293
+ 13413 13238
+ 1103 310
+ 15657 288
= 15656 15658
* 306 13620
+ 15660 15608
* 722 278
+ 1 15662
* 306 15663
+ 15664 323
+ 15665 288
= 15661 15666
imp 15659 15667
imp 15655 15668
all 15669
* 309 385
+ 15671 288
= 15672 306
* 288 722
+ 15674 15575
+ 1088 1247
+ 15676 293
= 15675 15677
* 309 13297
+ 15679 15653
* 385 722
+ 1 15681
* 309 15682
+ 15683 307
+ 15684 293
= 15680 15685
imp 15678 15686
imp 15673 15687
all 15688
all 15689
* 946 288
+ 15691 293
= 15692 309
* 946 17
+ 13208 15694
+ 323 977
+ 15696 306
= 15695 15697
* 946 13374
+ 15699 15557
+ 1 13480
* 946 15701
+ 15702 1245
+ 15703 306
= 15700 15704
imp 15698 15705
imp 15693 15706
all 15707
all 15708
all 15709
* 958 293
+ 15711 142
= 15712 946
* 958 17
+ 1172 15714
+ 1685 962
+ 15716 309
= 15715 15717
+ 17 323
* 958 15719
+ 15720 15574
+ 1 13208
* 958 15722
+ 15723 975
+ 15724 309
= 15721 15725
imp 15718 15726
imp 15713 15727
all 15728
all 15729
all 15730
all 15731
* 961 278
+ 15733 142
= 15734 958
* 961 17
+ 1172 15736
+ 1685 2105
+ 15738 946
= 15737 15739
* 961 2788
* 958 127
+ 15741 15742
* 961 2793
+ 15744 959
+ 15745 946
= 15743 15746
imp 15740 15747
imp 15735 15748
all 15749
all 15750
all 15751
all 15752
all 15753
* 2104 278
+ 15755 142
= 15756 961
* 2104 17
+ 1172 15758
+ 1685 3543
+ 15760 722
= 15759 15761
* 2104 2788
* 961 127
+ 15763 15764
* 2104 2793
+ 15766 2102
+ 15767 722
= 15765 15768
imp 15762 15769
imp 15757 15770
all 15771
all 15772
all 15773
all 15774
all 15775
all 15776
* 3542 278
+ 15778 142
= 15779 385
* 3542 17
+ 1172 15781
+ 1685 3855
+ 15783 722
= 15782 15784
* 3542 2788
+ 15786 2790
* 3542 2793
+ 15788 1103
+ 15789 722
= 15787 15790
imp 15785 15791
imp 15780 15792
all 15793
all 15794
all 15795
all 15796
all 15797
all 15798
all 15799
spec 2807 288 3729
spec 15800 385 15801
spec 15777 722 15802
spec 15754 142 15803
spec 15732 278 15804
spec 15710 127 15805
spec 15690 17 15806
spec 15670 5 15807
spec 15652 1 15808
mp 15639 15809 3729
mp 15205 15810 3729
mp 15636 15637 15811
intro 15812
mp 15629 15630 15813
intro 15814
mp 15616 15617 15815
intro 15816
mp 15604 15605 15817
intro 15818
mp 15591 3729 15819
intro 15820
gen 15821
mp 15207 3729 15822
intro 15823
dne 15824
mp 15573 3729 15825
intro 15826
gen 15827
mp 15210 3729 15828
intro 15829
dne 15830
mp 15556 3729 15831
intro 15832
gen 15833
mp 15213 3729 15834
intro 15835
dne 15836
mp 15539 3729 15837
intro 15838
gen 15839
mp 15216 15523 15840
intro 15841
dne 15842
intro 15843
mp 721 3729 3729
mp 15140 15845 3729
intro 15846
mp 15201 15844 15847
mp 15199 3729 15848
intro 15849
gen 15850
mp 15142 3729 15851
intro 15852
dne 15853
intro 15854
mp 15143 3729 3729
intro 15856
intro 15857
mp 15145 3729 15858
intro 15859
dne 15860
mp 15143 15855 15861
intro 15862
mp 2027 3729 3729
intro 15864
intro 15865
mp 15145 3729 15866
intro 15867
dne 15868
mp 2027 15863 15869
intro 15870
mp 15147 3729 3729
intro 15872
intro 15873
mp 15149 3729 15874
intro 15875
dne 15876
= 0 127
imp 15878 89
= 2 142
imp 15880 89
all 15881
imp 15882 89
spec 8889 127 8890
spec 112 127 3729
mp 15883 15884 15885
subst 206 0 127 3729 8898
mp 5225 3729 15887
intro 15888
mp 15879 15886 15889
mp 339 15877 15890
mp 15146 15871 15891
mp 15183 3729 15892
intro 15893
gen 15894
mp 15152 15169 15895
intro 15896
dne 15897
mp 2830 3729 15898
intro 15899
subst 1636 17 0 3729 7578
subst 15071 0 17 15901 15075
mp 15006 15058 15902
subst 243 1 5 15903 7787
subst 14993 5 1 15904 15122
mp 14989 14990 15905
intro 15906
mp 14982 14983 15907
intro 15908
mp 14972 14973 15909
intro 15910
mp 14959 14960 15911
intro 15912
mp 2830 3729 15913
intro 15914
mp 12949 15900 15915
intro 15916
dne 15917
intro 15918
intro 15919
gen 15920
gen 15921
gen 15922
intro 15923
gen 15924
mp 14936 15137 15925
mp 2836 14926 15926
intro 15927
+ 127 2255
* 293 15929
+ 15930 13692
+ 5 13590
* 293 15932
+ 15933 8526
+ 15934 385
= 15931 15935
* 293 722
+ 15937 278
= 1 15938
refl 2781
law 15940
subst 15939 2781 385 3729 15941
subst 298 385 2781 15942 5746
* 15938 142
+ 15930 15944
= 15945 1
* 2780 150
+ 2784 15947
* 2781 5
+ 2794 15949
+ 15950 722
+ 13592 13208
* 15937 148
+ 15952 15953
= 15954 1
+ 2786 15947
+ 361 385
+ 15957 15953
= 15958 1
* 5 142
* 5 14687
* 127 14687
+ 15962 722
+ 15961 15963
+ 15960 15964
+ 14439 15965
* 15938 17
+ 15933 15967
+ 15968 385
= 1 15969
= 15969 1
+ 15961 15962
+ 15960 15972
+ 14439 15973
+ 15974 722
* 5 293
* 722 293
* 17 15977
* 142 15977
+ 15978 15979
+ 13623 15980
+ 15976 15981
+ 15982 385
= 15983 1
+ 15973 722
+ 14439 15985
+ 15981 385
+ 15976 15987
+ 15976 1
= 15988 15989
= 15987 1
+ 15972 722
+ 15960 15992
+ 15980 385
+ 13623 15994
+ 13623 1
= 15995 15996
+ 15980 1
+ 15979 1
+ 15978 15999
= 15998 16000
* 385 306
* 127 16002
+ 16003 5
+ 16004 1
+ 16003 8
= 16005 16006
all 16007
spec 23 15961 3729
spec 16008 15962 16009
spec 16001 722 16010
refl 15993
law 16012
subst 15997 15992 15964 16011 16013
+ 15981 1
+ 13623 15998
= 16015 16016
+ 13712 5
+ 16018 1
+ 13712 8
= 16019 16020
all 16021
spec 23 15960 3729
spec 16022 15972 16023
spec 16017 722 16024
subst 15991 15993 15965 16014 16025
refl 15986
law 16027
subst 15990 15985 15965 16026 16028
+ 15982 1
+ 15976 16015
= 16030 16031
* 17 306
+ 16033 5
+ 16034 1
+ 16033 8
= 16035 16036
all 16037
spec 23 14439 3729
spec 16038 15973 16039
spec 16032 722 16040
subst 15984 15986 15966 16029 16041
+ 1 385
= 15969 16043
= 15968 1
+ 14439 15962
+ 15960 15961
+ 16046 16047
+ 15976 15979
+ 13623 15978
+ 16049 16050
= 16051 1
+ 15962 16047
+ 14439 16053
+ 15979 16050
+ 15976 16055
= 16056 15989
= 16055 1
+ 15962 15961
+ 15960 16059
+ 15979 15978
+ 13623 16061
= 16062 15996
+ 1 15979
= 15999 16064
spec 15 15962 3729
spec 16065 15961 16066
refl 16060
law 16068
subst 16063 16059 15972 16067 16069
+ 15979 15996
+ 13623 15999
= 16071 16072
* 278 16002
+ 16074 8
+ 16074 1
+ 5 16076
= 16075 16077
all 16078
spec 34 15962 3729
spec 16079 15960 16080
spec 16073 15961 16081
subst 16058 16060 15973 16070 16082
refl 16054
law 16084
subst 16057 16053 15973 16083 16085
+ 16049 1
+ 15976 15999
= 16087 16088
spec 16038 15962 16039
spec 16089 16047 16090
subst 16052 16054 15974 16086 16091
+ 16046 15949
+ 16049 15967
= 16094 16087
= 15967 1
+ 142 14687
* 16097 5
+ 278 15977
* 16099 17
= 16100 1
* 14687 5
+ 1685 16102
* 15977 17
+ 360 16104
= 16105 1
+ 15960 16102
+ 13623 16104
= 16108 15996
= 16104 1
* 278 1922
* 17 293
* 722 16112
= 16113 1
* 13762 288
spec 13794 288 13795
* 2425 288
* 2255 293
* 1 293
= 16118 16119
refl 16117
law 16121
subst 16120 2425 13762 13823 16122
= 1 16118
spec 13854 288 13855
subst 16124 16117 16111 16125 16122
subst 16114 16117 16115 16123 16126
subst 16114 16115 15961 16116 16127
* 278 1088
* 722 10366
= 16130 3042
= 325 16119
spec 66 288 3729
spec 16132 5 16133
refl 16129
law 16135
subst 16131 1088 1922 16134 16136
* 15977 1
* 722 325
= 16138 16139
spec 13671 288 13672
spec 16140 5 16141
subst 16110 16129 16111 16137 16142
subst 16110 16111 15961 16128 16143
refl 16107
law 16145
subst 16109 16102 15961 16144 16146
+ 1 16104
= 16105 16148
spec 13778 5 13779
refl 16103
law 16151
subst 16149 1685 15960 16150 16152
subst 16106 16107 16047 16147 16153
* 16099 1
+ 2427 16138
= 16155 16156
+ 722 5
* 16158 1
+ 3042 59
= 16159 16160
all 16161
spec 80 142 3729
spec 16162 14687 16163
spec 16157 5 16164
subst 16101 16103 16047 16154 16165
= 15967 8526
= 15938 1
+ 14687 142
+ 15977 1
+ 1 15977
= 16170 16171
spec 15 14687 3729
spec 16172 142 16173
= 15938 13818
spec 16132 278 16133
subst 16175 2780 14687 16176 15941
subst 16168 16169 16097 16174 16177
refl 15949
law 16179
subst 16167 2781 16097 16178 16180
subst 16096 16098 16047 16166 16181
refl 16093
law 16183
subst 16095 15949 16047 16182 16184
+ 1 15967
= 15968 16186
= 15933 1
* 288 13834
+ 5 13911
* 293 16190
= 16191 1
* 288 13832
+ 1090 16193
* 293 13911
+ 323 16195
= 16196 1
+ 14439 16193
+ 15976 16195
= 16199 15989
= 16195 1
* 127 2780
* 142 15937
= 16203 1687
refl 16202
law 16205
subst 16204 2780 14687 16176 16206
* 14229 278
* 14351 1
* 142 325
= 16209 16210
* 2425 1
* 278 59
= 16212 16213
all 16214
spec 86 127 3729
spec 16215 288 16216
spec 16211 278 16217
* 13480 278
* 13489 722
= 16220 8926
spec 16132 127 16133
refl 16219
law 16223
subst 16221 13480 14229 16222 16224
= 1 16220
* 13489 1
* 293 1687
= 16227 16228
* 307 1
* 306 59
= 16230 16231
all 16232
spec 86 288 3729
spec 16233 127 16234
spec 16229 278 16235
subst 16226 16219 16193 16236 16224
subst 16201 16219 16208 16225 16237
subst 16201 16208 16202 16218 16238
subst 16201 16202 15962 16207 16239
refl 16198
law 16241
subst 16200 16193 15962 16240 16242
+ 1 16195
= 16196 16244
spec 16132 1 16133
refl 16194
law 16247
subst 16245 1090 14439 16246 16248
subst 16197 16198 16046 16243 16249
* 306 8
+ 307 310
= 16251 16252
all 16253
spec 74 288 3729
spec 16254 1 16255
spec 14830 13832 16256
subst 16192 16194 16046 16250 16257
= 15933 325
= 15932 8
spec 8927 127 8928
refl 2793
law 16262
subst 16260 2792 13832 16261 16263
refl 2794
law 16265
subst 16259 2793 13834 16264 16266
subst 16188 16189 16046 16258 16267
refl 15950
law 16269
subst 16187 2794 16046 16268 16270
subst 16045 16093 16048 16185 16271
subst 16045 16048 15974 16092 16272
refl 15951
law 16274
subst 16044 15950 15974 16273 16275
subst 15971 15975 15966 16042 16276
subst 15970 15951 15966 16277 16275
+ 15960 722
+ 14439 16279
+ 16280 15972
+ 13623 385
+ 15976 16282
+ 16283 15980
= 16284 1
+ 16279 15972
+ 14439 16286
+ 16282 15980
+ 15976 16288
= 16289 15989
= 16288 1
+ 722 15972
+ 15960 16292
+ 385 15980
+ 13623 16294
= 16295 15996
= 16294 1
+ 722 15962
+ 15961 16298
+ 385 15979
+ 15978 16300
+ 15978 1
= 16301 16302
= 9474 16043
spec 15 722 3729
spec 16304 15962 16305
refl 16299
law 16307
subst 16303 16298 15963 16306 16308
+ 385 16302
+ 15978 9474
= 16310 16311
+ 288 8
+ 5 9483
= 16313 16314
all 16315
spec 34 722 3729
spec 16316 15961 16317
spec 16312 15962 16318
subst 16297 16299 15964 16309 16319
refl 16293
law 16321
subst 16296 16292 15964 16320 16322
+ 16282 1
+ 13623 9474
= 16324 16325
spec 16022 722 16023
spec 16326 15972 16327
subst 16291 16293 15965 16323 16328
refl 16287
law 16330
subst 16290 16286 15965 16329 16331
+ 16283 1
+ 15976 16324
= 16333 16334
spec 16038 16279 16039
spec 16335 15972 16336
subst 16285 16287 15966 16332 16337
+ 16280 15947
+ 16283 15953
= 16340 16333
= 15953 1
+ 5 127
* 14687 16343
+ 17 142
* 15977 16345
= 16346 1
* 14687 127
+ 16102 16348
* 15977 142
+ 16104 16350
= 16351 1
+ 15961 16348
+ 15978 16350
= 16354 16302
= 16350 1
* 278 14229
* 722 14351
= 16358 1
* 13832 288
* 13911 1
* 142 3042
= 16361 16362
spec 16215 278 16216
spec 16363 288 16364
* 2792 288
* 13590 293
= 16367 16119
refl 16366
law 16369
subst 16368 2792 13832 16261 16370
= 1 16367
* 13590 1
* 722 1687
= 16373 16374
spec 13671 127 13672
spec 16375 288 16376
subst 16372 16366 16357 16377 16370
subst 16359 16366 16360 16371 16378
subst 16359 16360 15962 16365 16379
* 278 13480
* 722 13489
= 16382 3042
refl 16381
law 16384
subst 16383 13480 14229 16222 16385
spec 16140 127 16141
subst 16356 16381 16357 16386 16387
subst 16356 16357 15962 16380 16388
refl 16353
law 16390
subst 16355 16348 15962 16389 16391
+ 1 16350
= 16351 16393
refl 16349
law 16395
subst 16394 16102 15961 16144 16396
subst 16352 16353 15972 16392 16397
* 15977 25
+ 16104 16138
= 16399 16400
* 16002 8
* 16002 5
* 16002 1
+ 16403 16404
= 16402 16405
all 16406
spec 74 14687 3729
spec 16407 5 16408
spec 16401 127 16409
subst 16347 16349 15972 16398 16410
* 14687 150
* 15977 148
= 16413 16138
spec 12144 5 12145
refl 16412
law 16416
subst 16414 150 16343 16415 16417
* 1 148
= 15953 16419
refl 15947
law 16421
subst 16420 2780 14687 16176 16422
subst 16342 16412 16344 16418 16423
subst 16342 16344 15972 16411 16424
refl 16339
law 16426
subst 16341 15947 15972 16425 16427
+ 1 15953
= 15958 16429
= 15957 1
+ 14439 15960
+ 16432 722
+ 15976 13623
+ 16434 1
+ 15976 15996
= 16435 16436
spec 16038 15960 16039
spec 16437 722 16438
= 15957 16043
= 361 1
+ 15960 14439
+ 1 13623
= 15996 16443
spec 15 15960 3729
spec 16444 14439 16445
+ 15960 1090
+ 13623 323
= 16448 15996
refl 16447
law 16450
subst 16449 1090 14439 16246 16451
+ 1 323
= 361 16453
refl 2785
law 16455
subst 16454 1685 15960 16150 16456
subst 16441 16447 16442 16452 16457
subst 16441 16442 16432 16446 16458
refl 2786
law 16460
subst 16440 2785 16432 16459 16461
subst 16431 16433 16280 16439 16462
refl 15956
law 16464
subst 16430 2786 16280 16463 16465
subst 15959 16339 16281 16428 16466
subst 15959 16281 15966 16338 16467
subst 15959 15966 15951 16278 16468
= 15954 16429
refl 15948
law 16471
subst 16470 2784 2786 3729 16472
subst 15955 15956 15951 16469 16473
* 17 288
+ 13144 15962
+ 16475 16476
+ 15961 16477
= 1 15954
+ 16475 13144
+ 16480 15972
* 127 293
+ 16482 13210
+ 16483 15980
= 16484 1
+ 15961 16476
+ 16475 16486
+ 16482 16302
+ 16482 1
+ 15978 16489
= 16488 16490
* 142 306
+ 16492 8
+ 16492 1
+ 5 16494
= 16493 16495
all 16496
spec 34 16475 3729
spec 16497 15961 16498
spec 16491 16476 16499
+ 13144 15972
+ 16475 16501
+ 13210 15980
+ 16482 16503
= 16504 16489
+ 13210 16302
+ 13210 1
+ 15978 16507
= 16506 16508
+ 13396 8
+ 13396 1
+ 5 16511
= 16510 16512
all 16513
spec 34 13144 3729
spec 16514 15961 16515
spec 16509 15962 16516
refl 16502
law 16518
subst 16505 16501 16486 16517 16519
+ 16483 1
+ 16482 16507
= 16521 16522
+ 16492 5
+ 16524 1
= 16525 16493
all 16526
spec 23 16475 3729
spec 16527 13144 16528
spec 16523 15972 16529
subst 16485 16502 16487 16520 16530
subst 16485 16487 16478 16500 16531
+ 16480 15947
+ 16483 15953
= 16534 16521
refl 16533
law 16536
subst 16535 15947 15972 16425 16537
= 15952 1
+ 13144 16475
+ 1 13210
= 16507 16541
spec 15 13144 3729
spec 16542 16475 16543
+ 13144 2783
+ 13210 13208
= 16546 16507
spec 16132 17 16133
refl 16545
law 16549
subst 16547 2783 16475 16548 16550
= 15952 15722
spec 13778 127 13779
refl 2784
law 16554
subst 16552 1172 13144 16553 16555
subst 16539 16545 16540 16551 16556
subst 16539 16540 16480 16544 16557
subst 16470 2784 16480 16558 16472
subst 15955 16533 16481 16538 16559
subst 15955 16481 16478 16532 16560
subst 16479 15948 16478 16561 16472
+ 15961 16475
+ 16563 16476
+ 15978 16482
+ 16565 1
= 16566 16490
spec 16008 16475 16009
spec 16567 16476 16568
* 2781 127
+ 16563 16570
+ 16565 15944
= 16572 16566
= 15944 1
* 16097 127
* 16099 142
= 16576 1
+ 1172 16348
+ 13592 16350
= 16579 1
+ 13144 16348
+ 13210 16350
= 16582 16507
refl 16581
law 16584
subst 16583 16348 15962 16389 16585
= 16579 16393
refl 16578
law 16588
subst 16587 1172 13144 16553 16589
subst 16580 16581 16476 16586 16590
spec 16157 127 16164
subst 16577 16578 16476 16591 16592
= 15944 13692
refl 16570
law 16595
subst 16594 2781 16097 16178 16596
subst 16574 16575 16476 16593 16597
refl 16571
law 16599
subst 16573 16570 16476 16598 16600
+ 1 15944
= 15945 16602
= 15930 1
+ 13762 17
* 288 16605
+ 13425 127
* 293 16607
= 16608 1
* 288 13762
+ 16610 2783
* 293 13425
+ 16612 13208
= 16613 1
+ 15961 2783
+ 15978 13208
= 16616 16302
refl 16615
law 16618
subst 16617 2783 16475 16548 16619
= 16613 15722
= 16612 1
* 5 2780
* 17 15937
= 16624 70
refl 16623
law 16626
subst 16625 2780 14687 16176 16627
* 1922 278
* 16112 1
* 17 325
= 16630 16631
spec 13448 288 13449
spec 16632 278 16633
* 1088 278
* 10366 722
= 16636 8926
refl 16635
law 16638
subst 16637 1088 1922 16134 16639
= 1 16636
* 10366 1
* 293 70
= 16642 16643
spec 16233 5 16234
spec 16644 278 16645
subst 16641 16635 16610 16646 16639
subst 16622 16635 16629 16640 16647
subst 16622 16629 16623 16634 16648
subst 16622 16623 15961 16628 16649
refl 16611
law 16651
subst 16621 16610 15961 16650 16652
subst 16614 16615 16563 16620 16653
* 293 14031
+ 16612 325
= 16655 16656
spec 16254 13762 16255
spec 16657 17 16658
subst 16609 16611 16563 16654 16659
= 15930 325
= 15929 1
+ 17 13762
spec 5777 13762 5778
= 15929 128
refl 2788
law 16666
subst 16665 2425 13762 13823 16667
subst 16662 16663 16605 16664 16668
refl 2789
law 16670
subst 16661 2788 16605 16669 16671
subst 16604 16606 16563 16660 16672
+ 2789 16570
refl 16674
law 16675
subst 16603 2789 16563 16673 16676
subst 15946 16571 16564 16601 16677
subst 15946 16564 16478 16569 16678
subst 15946 16478 15948 16562 16679
subst 15946 15948 15951 16474 16680
subst 15936 2781 385 15943 16681
intro 16682
intro 16683
gen 16684
gen 16685
gen 16686
gen 16687
gen 16688
gen 16689
gen 16690
gen 16691
gen 16692
mp 2808 15928 16693
intro 16694
mp 2764 3729 3729
intro 16696
intro 16697
mp 2766 3729 16698
intro 16699
dne 16700
mp 240 3729 3729
intro 16702
intro 16703
mp 2763 16701 16704
intro 16705
dne 16706
mp 240 3729 16707
mp 641 3729 3729
intro 16709
intro 16710
mp 2766 3729 16711
intro 16712
dne 16713
mp 641 3729 16714
mp 2534 3729 3729
intro 16716
intro 16717
mp 2536 3729 16718
intro 16719
dne 16720
mp 2531 3729 3729
intro 16722
intro 16723
mp 2533 16721 16724
intro 16725
dne 16726
spec 2530 1 16727
mp 707 16728 3729
mp 641 16729 3729
intro 16730
intro 16731
gen 16732
mp 2769 16715 16733
intro 16734
mp 2772 16708 16735
intro 16736
intro 16737
gen 16738
gen 16739
gen 16740
mp 2779 16695 16741
intro 16742
imp 2052 89
all 16744
= 2059 278
imp 16746 89
imp 648 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 465 16752
imp 16753 89
imp 2724 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
spec 2732 17 3729
spec 16759 5 16760
= 2675 2462
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
spec 16766 1 3729
+ 5 70
+ 127 14984
= 16770 16771
spec 2749 0 3729
= 2632 1
+ 163 17
= 16775 1
+ 142 14974
= 1 16777
= 16777 1
= 16777 143
refl 16771
law 16781
subst 16780 14984 0 15097 16782
subst 16779 6638 127 12152 16783
subst 16778 16771 127 16784 16782
imp 2022 15453
+ 474 17
= 16787 142
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 1766 16792
imp 16793 89
imp 703 16794
imp 16795 89
imp 16786 16796
imp 16797 89
imp 5225 1650
= 162 278
imp 16800 89
imp 1156 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 339 16806
imp 16807 89
imp 16799 16808
imp 16809 89
imp 5225 3034
= 15139 278
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 2027 16816
imp 16817 89
imp 339 16818
imp 16819 89
imp 16811 16820
imp 16821 89
imp 16822 2042
imp 16810 16823
imp 15452 1650
+ 360 1
= 16826 722
imp 16827 89
imp 941 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 2244 16833
imp 16834 89
imp 16825 16835
imp 16836 89
imp 15452 6015
+ 2427 5
= 16839 722
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 1156 16844
imp 16845 89
imp 2244 16846
imp 16847 89
imp 16838 16848
imp 16849 89
imp 16850 2005
imp 16837 16851
all 16852
= 2028 385
imp 16854 89
imp 2027 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 703 16860
imp 16861 89
imp 2023 16862
imp 16863 89
imp 2022 1081
= 2579 385
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 648 16870
imp 16871 89
imp 703 16872
imp 16873 89
imp 16865 16874
imp 16875 89
= 2059 722
imp 16876 16877
imp 16864 16878
all 16879
all 16880
spec 2745 127 3729
spec 16881 17 16882
spec 16853 1 16883
spec 16824 5 16884
mp 2052 16885 3729
mp 16798 16886 3729
subst 16776 127 16771 16785 16887
+ 8526 5
= 1 16775
= 16775 42
refl 2597
law 16892
subst 16891 70 8526 13682 16893
subst 16890 2597 16889 16894 16893
+ 5 8526
spec 14637 8526 14638
= 2632 25
refl 16770
law 16899
subst 16898 70 8526 13682 16900
subst 16774 16896 16889 16897 16901
subst 16774 16889 2597 16895 16902
subst 16774 2597 16771 16888 16903
mp 16772 16773 16904
intro 16905
mp 2751 16769 16906
intro 16907
mp 16768 3729 16908
intro 16909
gen 16910
mp 16745 16761 16911
intro 16912
dne 16913
intro 16914
gen 16915
gen 16916
gen 16917
mp 2758 16743 16918
intro 16919
imp 5225 2022
+ 1172 1
= 16922 278
imp 16923 89
imp 1156 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 339 16929
imp 16930 89
imp 16921 16931
imp 16932 89
imp 16822 2032
imp 16933 16934
imp 339 16935
imp 16850 2008
imp 16837 16937
imp 2244 16938
all 16939
imp 16877 89
imp 648 16941
imp 16942 89
imp 16876 16943
imp 16864 16944
imp 703 16945
all 16946
all 16947
spec 2739 127 3729
spec 16948 17 16949
spec 16940 5 16950
spec 16936 1 16951
= 0 17
imp 16953 89
= 2 127
imp 16955 89
all 16956
imp 16957 89
spec 8889 17 8890
spec 112 17 3729
mp 16958 16959 16960
subst 206 0 17 3729 8898
mp 2022 3729 16962
intro 16963
mp 16954 16961 16964
mp 703 16952 16965
mp 2039 16966 3729
mp 2590 16967 3729
mp 2060 3729 3729
intro 16969
intro 16970
mp 2062 16968 16971
intro 16972
dne 16973
mp 2060 3729 16974
intro 16975
= 668 1
mp 2578 3729 3729
intro 16978
intro 16979
mp 2589 3729 16980
intro 16981
dne 16982
mp 2022 16983 3729
spec 3 1 3729
= 668 13
* 0 5
spec 49 5 3729
= 579 8526
refl 69
law 16990
subst 16989 17 0 3729 16991
subst 8524 16987 0 16988 16992
refl 2059
law 16994
subst 16986 69 0 16993 16995
subst 16977 2 1 16985 16996
subst 16977 1 127 16984 16997
mp 2060 3729 16998
intro 16999
mp 12949 16976 17000
intro 17001
dne 17002
intro 17003
intro 17004
gen 17005
gen 17006
gen 17007
gen 17008
mp 2746 16920 17009
intro 17010
mp 2036 3729 3729
intro 17012
intro 17013
mp 2038 3729 17014
intro 17015
dne 17016
mp 703 17017 3729
= 668 142
imp 17019 89
imp 12475 17020
imp 17021 89
+ 1687 17
= 17023 278
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
imp 12475 17028
imp 17029 89
imp 1998 17025
imp 17031 89
+ 13592 1
= 17033 722
imp 17034 89
imp 941 17035
imp 17036 89
= 5 17
imp 17038 89
imp 8585 17039
+ 1172 5
= 17041 278
imp 17042 89
imp 721 17043
imp 17044 89
+ 13592 17
= 17046 722
imp 17047 89
imp 15316 17048
imp 17049 89
+ 2425 1
= 17051 722
imp 17052 89
imp 941 17053
imp 17054 89
= 142 5
imp 17056 2011
imp 17057 89
imp 17055 17058
imp 17050 17059
+ 15662 127
= 17061 385
imp 17062 89
imp 389 17063
imp 17064 89
+ 2815 1
= 17066 385
imp 17067 89
imp 393 17068
imp 17069 89
= 278 5
imp 8585 89
imp 17071 17072
imp 17073 89
imp 17070 17074
imp 17065 17075
all 17076
+ 15681 17
= 17078 288
imp 17079 89
imp 9482 17080
imp 17081 89
+ 1103 1
= 17083 288
imp 17084 89
imp 356 17085
imp 17086 89
= 722 5
imp 17088 2011
imp 17089 89
imp 17087 17090
imp 17082 17091
all 17092
all 17093
= 872 293
imp 17095 89
all 17096
imp 17097 89
= 14202 293
imp 17099 89
imp 17098 17100
imp 17101 89
+ 1088 1
= 17103 293
imp 17104 89
imp 1293 17105
imp 17106 89
imp 17107 2013
imp 17102 17108
all 17109
all 17110
all 17111
= 1999 306
imp 17113 89
imp 1998 17114
imp 17115 89
= 2004 306
imp 17117 89
imp 1156 17118
imp 17119 89
imp 17120 2013
imp 17116 17121
all 17122
all 17123
all 17124
all 17125
spec 2020 278 3729
spec 17126 142 17127
spec 17112 127 17128
spec 17094 5 17129
spec 17077 1 17130
spec 17060 17 17131
mp 17045 17132 3729
mp 17032 17133 3729
mp 17038 3729 3729
intro 17135
intro 17136
mp 17040 17134 17137
intro 17138
dne 17139
subst 17037 5 17 17140 3729
intro 17141
mp 1998 3729 3729
mp 17024 17143 3729
intro 17144
mp 17032 17142 17145
mp 2003 3729 17146
intro 17147
gen 17148
mp 17026 3729 17149
intro 17150
dne 17151
intro 17152
mp 17027 3729 3729
intro 17154
intro 17155
mp 17029 3729 17156
intro 17157
dne 17158
mp 17027 17153 17159
intro 17160
mp 12475 3729 3729
intro 17162
intro 17163
mp 17029 3729 17164
intro 17165
dne 17166
mp 12475 17161 17167
intro 17168
= 5 142
imp 5225 17170
imp 339 17030
imp 17172 89
imp 17171 17173
mp 17172 3729 3729
intro 17175
intro 17176
mp 17174 3729 17177
intro 17178
dne 17179
mp 339 17180 3729
mp 17030 17169 17181
intro 17182
mp 2029 3729 3729
intro 17184
intro 17185
mp 2031 3729 17186
intro 17187
dne 17188
mp 2029 17183 17189
intro 17190
mp 2031 3729 15866
intro 17192
dne 17193
mp 2027 17191 17194
intro 17195
mp 2032 17196 3729
mp 17022 3729 17197
intro 17198
gen 17199
mp 2034 17018 17200
intro 17201
dne 17202
intro 17203
intro 17204
intro 17205
gen 17206
gen 17207
gen 17208
gen 17209
mp 2740 17011 17210
intro 17211
= 2059 142
imp 17213 89
imp 648 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 352 17222
spec 2576 5 3729
spec 17223 1 17224
mp 206 3729 12880
intro 17226
mp 8887 12826 17227
mp 352 17225 17228
imp 16745 89
imp 5225 206
imp 2008 89
all 17232
imp 17233 89
imp 339 17234
imp 17235 89
imp 17231 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
spec 17239 5 3729
imp 2032 16933
imp 2008 16837
all 17244
imp 16943 16864
all 17246
all 17247
spec 2067 127 3729
spec 17248 17 17249
spec 17245 5 17250
spec 17243 1 17251
mp 2063 17252 3729
mp 2039 17242 17253
intro 17254
mp 17241 3729 17255
intro 17256
gen 17257
mp 2570 3729 17258
intro 17259
dne 17260
mp 17230 3729 17261
intro 17262
gen 17263
mp 2573 17229 17264
intro 17265
dne 17266
mp 2731 3729 17267
intro 17268
= 0 0
imp 206 17270
+ 14986 1
= 17272 17
imp 17273 89
imp 605 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 352 17279
imp 17280 89
imp 17271 17281
imp 17282 89
spec 2729 0 3729
intro 8898
mp 17271 3729 17285
mp 352 12778 3729
mp 8886 17287 12786
intro 17288
dne 17289
intro 17290
mp 17280 17286 17291
intro 17292
mp 17283 17284 17293
intro 17294
mp 2731 3729 17295
intro 17296
mp 207 17269 17297
intro 17298
dne 17299
gen 17300
gen 17301
mp 2733 17212 17302
intro 17303
spec 2642 1 3729
spec 2641 5 17305
+ 142 69
= 17307 3133
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
+ 142 70
= 3132 17315
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
+ 278 474
= 2967 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
+ 278 163
+ 17 474
= 17331 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
= 2967 17332
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17339 17346
imp 17330 17347
= 2440 1688
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
= 2440 2676
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 2683 17362
imp 17355 17363
all 17364
spec 2673 1 3729
spec 2672 5 17366
spec 17365 17 17367
spec 17348 0 17368
+ 127 70
= 17307 17370
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
= 2632 17323
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17339 17384
spec 2686 1 3729
spec 2685 17 17386
spec 17385 5 17387
= 15337 12851
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 17339
imp 15010 17396
= 474 722
imp 17398 89
all 17399
imp 17400 89
+ 127 1103
= 17402 1603
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 2683
imp 17401 17410
all 17411
spec 2696 1 3729
spec 2695 127 17413
spec 17412 17 17414
spec 17397 5 17415
mp 2706 3729 3729
intro 17417
intro 17418
mp 2708 3729 17419
intro 17420
dne 17421
mp 707 3729 3729
intro 17423
intro 17424
mp 2705 17422 17425
intro 17426
dne 17427
mp 707 17416 17428
mp 2652 17429 3729
mp 17377 17388 17430
mp 17322 17369 17431
spec 2699 1 3729
spec 2698 17 17433
mp 2708 3729 16711
intro 17435
dne 17436
mp 641 17434 17437
mp 17314 17432 17438
mp 3140 17306 17439
mp 240 3729 17440
mp 707 3729 17428
imp 6735 641
imp 594 17443
all 17444
imp 17445 89
imp 15010 17446
imp 17447 89
imp 17448 89
imp 2524 17449
mp 17448 3729 3729
intro 17451
intro 17452
mp 17450 3729 17453
intro 17454
dne 17455
mp 17445 3729 3729
intro 17457
intro 17458
mp 17447 17456 17459
intro 17460
dne 17461
spec 17444 1 17462
+ 278 69
= 17464 3133
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
spec 2641 127 17305
= 17464 17315
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
= 12521 17323
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
= 12521 17332
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17339 17493
imp 17486 17494
= 12542 1688
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
= 12542 2676
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 2683 17509
imp 17502 17510
all 17511
spec 2672 127 17366
spec 17512 17 17513
spec 17495 0 17514
+ 278 70
= 17307 17516
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
spec 17385 127 17387
= 13620 3735
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 1610 17339
imp 15033 17532
= 474 385
imp 17534 89
all 17535
imp 17536 89
imp 15439 2683
imp 17537 17538
all 17539
spec 2695 142 17413
spec 17540 17 17541
spec 17533 127 17542
mp 594 17543 3729
= 15337 13020
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
= 15345 1603
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 15485
spec 15448 127 15449
spec 17559 17 17560
mp 17551 17561 3729
mp 17531 17544 17562
mp 17523 17524 17563
mp 17479 17515 17564
mp 641 17434 3729
mp 17314 17565 17566
mp 17471 17472 17567
mp 707 17463 17568
mp 594 17569 3729
intro 17570
intro 17571
gen 17572
mp 2711 17442 17573
intro 17574
mp 2714 17441 17575
intro 17576
intro 17577
intro 17578
gen 17579
gen 17580
gen 17581
gen 17582
mp 2723 17304 17583
intro 17584
= 2675 2441
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
+ 17 14974
= 17593 2633
imp 17594 89
all 17595
imp 17596 89
spec 17590 0 3729
+ 5 14984
= 17599 3133
spec 17595 1 3729
= 17593 1
= 163 1
+ 0 163
= 1 17604
= 17604 1
+ 0 8526
spec 3 8526 3729
= 17604 2
refl 3133
law 17610
subst 17609 70 8526 13682 17611
subst 17606 17607 8526 17608 17612
subst 17605 3133 8526 17613 17611
subst 17603 8526 3133 17614 13682
= 1 163
refl 70
law 17617
subst 17616 70 5 3729 17618
subst 2010 70 3133 17615 17619
add0 5
law 17621
= 17593 25
refl 17599
law 17624
subst 17623 14984 0 15097 17625
subst 17602 14459 5 17622 17626
subst 17602 5 3133 17620 17627
mp 17600 17601 17628
intro 17629
mp 17597 17598 17630
intro 17631
mp 17592 3729 17632
intro 17633
gen 17634
mp 2505 3729 17635
intro 17636
dne 17637
intro 17638
gen 17639
gen 17640
mp 2700 17585 17641
intro 17642
= 13620 6754
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
= 1602 15346
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
+ 722 1088
+ 278 1090
= 17658 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
* 385 579
+ 278 17667
= 17668 15346
imp 17669 89
all 17670
imp 17671 89
spec 17664 69 3729
* 722 69
+ 142 17674
+ 127 13853
= 17675 17676
spec 17670 70 3729
= 17668 1
* 2255 5
+ 142 17680
* 2790 17
+ 278 17682
= 17683 1
+ 127 13852
* 2790 5
+ 142 17686
= 17687 1
* 1 13425
+ 17689 127
* 385 163
+ 142 17691
= 1 17692
= 17692 1
+ 127 17689
spec 12144 17689 12145
= 17692 143
= 17691 1
* 722 8526
* 385 13641
= 17700 1
* 1 2255
* 5 2790
= 17703 59
refl 17702
law 17705
subst 17704 2255 13425 13436 17706
* 8926 17
* 1875 1
* 5 1105
= 17709 17710
spec 85 722 13655
spec 17711 17 17712
* 3042 17
* 1103 127
= 17715 1965
spec 13434 1 13435
refl 17714
law 17718
subst 17716 3042 8926 17717 17719
= 1 17715
spec 13464 1 13465
spec 13670 17 17722
subst 17721 17714 17699 17723 17719
subst 17701 17714 17708 17720 17724
subst 17701 17708 17702 17713 17725
subst 17701 17702 17689 17707 17726
= 17691 1105
refl 13853
law 17729
subst 17728 70 8526 13682 17730
subst 17698 17699 17689 17727 17731
refl 17676
law 17733
subst 17697 13853 17689 17732 17734
subst 17694 17695 17690 17696 17735
subst 17693 17676 17690 17736 17734
= 17687 143
= 17686 1
* 13805 5
= 17740 1
* 17 8926
* 127 1875
= 17743 1
* 8526 722
spec 13951 722 13952
* 70 722
* 163 385
= 17748 13433
refl 17747
law 17750
subst 17749 70 8526 13682 17751
= 1 17748
spec 13447 722 13966
subst 17753 17747 17742 17754 17751
subst 17744 17747 17745 17752 17755
subst 17744 17745 17689 17746 17756
* 127 1103
= 17758 474
refl 13793
law 17760
subst 17759 3042 8926 17717 17761
* 127 1105
= 13808 17763
spec 13964 722 13965
spec 17764 1 17765
subst 17741 13793 17742 17762 17766
subst 17741 17742 17689 17757 17767
= 17686 64
refl 13852
law 17770
subst 17769 2255 13425 13436 17771
subst 17739 13792 17689 17768 17772
refl 17685
law 17774
subst 17738 13852 17689 17773 17775
subst 17688 17695 17690 17696 17776
subst 17688 17690 17676 17737 17777
+ 142 64
= 13620 17779
= 1 2790
refl 2255
law 17782
subst 17781 2255 278 3729 17783
subst 17780 278 2255 17784 13746
subst 13741 17685 17676 17778 17785
subst 13816 2645 17676 17786 3729
+ 278 8526
= 17683 17788
refl 17681
law 17790
subst 17789 2255 278 3729 17791
subst 17684 2644 17676 17787 17792
+ 13426 142
= 1 17683
+ 142 13426
spec 13819 13426 13820
= 17683 6744
= 17682 1
* 13425 5
* 13805 17
= 17801 1
* 17 1829
* 127 13441
= 17804 1
* 13125 722
spec 14010 722 14011
* 69 722
* 579 385
= 17809 13433
refl 17808
law 17811
subst 17810 69 13125 13862 17812
= 1 17809
spec 14022 722 14023
subst 17814 17808 17803 17815 17812
subst 17805 17808 17806 17813 17816
subst 17805 17806 13426 17807 17817
* 17 2815
* 127 10119
= 17820 474
refl 17819
law 17822
subst 17821 2815 1829 13453 17823
spec 17764 5 17765
subst 17802 17819 17803 17824 17825
subst 17802 17803 13426 17818 17826
= 17682 8526
refl 17680
law 17829
subst 17828 2255 13425 13436 17830
subst 17799 17800 13426 17827 17831
subst 17798 17680 13426 17832 17791
subst 17684 17796 17794 17797 17833
subst 17795 17681 17794 17834 17791
= 17668 6744
= 17667 1
= 17667 1105
refl 17674
law 17839
subst 17838 69 13125 13862 17840
subst 17837 13266 13426 13471 17841
refl 17675
law 17843
subst 17836 17674 13426 17842 17844
subst 17679 17796 17794 17797 17845
subst 17679 17794 17681 17835 17846
subst 17679 17681 17676 17793 17847
mp 17677 17678 17848
intro 17849
mp 17672 17673 17850
intro 17851
mp 17666 3729 17852
intro 17853
gen 17854
mp 2648 3729 17855
intro 17856
dne 17857
mp 17657 3729 17858
intro 17859
gen 17860
mp 2651 3729 17861
intro 17862
dne 17863
mp 17650 3729 17864
intro 17865
gen 17866
mp 2690 3729 17867
intro 17868
dne 17869
intro 17870
intro 17871
gen 17872
gen 17873
gen 17874
gen 17875
mp 2697 17643 17876
intro 17877
= 2653 6717
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
spec 17529 1 3729
= 2676 2675
spec 17880 5 3729
+ 142 360
= 1 17889
refl 2675
law 17891
subst 17890 2675 2676 3729 17892
mp 17887 17888 17893
intro 17894
mp 17882 17886 17895
intro 17896
mp 17531 3729 17897
intro 17898
gen 17899
mp 2679 3729 17900
intro 17901
dne 17902
mp 17885 3729 17903
intro 17904
gen 17905
mp 2682 3729 17906
intro 17907
dne 17908
intro 17909
gen 17910
gen 17911
gen 17912
mp 2687 17878 17913
intro 17914
= 15364 17659
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
+ 288 323
+ 722 325
= 17923 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
* 288 148
+ 385 17932
= 17933 17659
imp 17934 89
all 17935
imp 17936 89
spec 17929 150 3729
* 385 150
+ 722 17939
* 385 25
+ 142 17941
= 17940 17942
spec 17935 25 3729
= 17933 1
+ 722 2790
+ 17946 1103
+ 385 15620
+ 17948 2783
= 17949 1
+ 278 10119
+ 17951 1103
+ 722 13480
+ 17953 2783
= 17954 1
+ 1602 10119
+ 722 2783
+ 17957 13480
= 17958 1
+ 15346 10119
+ 4820 13480
= 17961 1
+ 13441 142
+ 13433 17963
* 288 150
+ 278 17965
= 1 17966
= 17966 1
+ 13433 13441
+ 142 17969
+ 1922 14229
+ 278 17971
= 17972 1
+ 142 13441
+ 13433 17974
+ 278 14229
+ 1922 17976
+ 1922 1
= 17977 17978
spec 13819 13441 13820
refl 17975
law 17981
subst 17979 17974 17963 17980 17982
+ 278 17978
+ 1922 6744
= 17984 17985
+ 722 8
+ 5 4411
= 17987 17988
all 17989
spec 34 142 3729
spec 17990 13433 17991
spec 17986 13441 17992
subst 17973 17975 17964 17983 17993
= 17966 6744
= 17965 1
* 385 42
* 288 16343
= 17998 1
+ 1105 10119
+ 1088 13480
= 18001 1
+ 13433 10119
+ 1922 13480
= 18004 17978
refl 18003
law 18006
subst 18005 10119 13441 14442 18007
= 18001 15701
refl 18000
law 18010
subst 18009 1105 13433 14579 18011
subst 18002 18003 17969 18008 18012
* 288 8
+ 1088 1090
= 18014 18015
spec 14831 1 14832
spec 18016 17 18017
subst 17999 18000 17969 18013 18018
= 17965 1090
spec 5777 1 5778
refl 17941
law 18022
subst 18020 25 42 18021 18023
subst 17996 17997 17969 18019 18024
refl 17942
law 18026
subst 17995 17941 17969 18025 18027
subst 17968 17970 17964 17994 18028
subst 17967 17942 17964 18029 18027
+ 13433 142
+ 18031 13441
+ 1922 278
+ 18033 14229
= 18034 1
+ 18033 1
= 18036 17985
+ 16112 5
+ 18038 1
+ 16112 8
= 18039 18040
all 18041
spec 23 13433 3729
spec 18042 142 18043
spec 18037 13441 18044
subst 18035 17975 17964 17983 18045
+ 18031 10119
+ 18033 13480
= 18048 18036
refl 18047
law 18050
subst 18049 10119 13441 14442 18051
= 17961 15701
= 4820 1
+ 142 13433
spec 13819 13433 13820
= 4820 6744
refl 15346
law 18058
subst 18057 1105 13433 14579 18059
subst 18054 18055 18031 18056 18060
refl 17960
law 18062
subst 18053 15346 18031 18061 18063
subst 17962 18047 18032 18052 18064
subst 17962 18032 17964 18046 18065
subst 17962 17964 17942 18030 18066
= 17958 15701
refl 17956
law 18069
subst 18068 1602 15346 3729 18070
subst 17959 17960 17942 18067 18071
+ 1875 14215
= 1 17958
+ 1875 278
+ 18075 13441
+ 16475 722
+ 18077 14229
= 18078 1
+ 1875 14250
+ 16475 14252
+ 16475 1
= 18081 18082
refl 18080
law 18084
subst 18083 14250 14215 14255 18085
+ 18077 1
+ 16475 4411
= 18087 18088
+ 16482 5
+ 18090 1
+ 16482 8
= 18091 18092
all 18093
spec 23 1875 3729
spec 18094 278 18095
spec 18089 13441 18096
subst 18079 18080 18073 18086 18097
+ 18075 10119
+ 18077 13480
= 18100 18087
refl 18099
law 18102
subst 18101 10119 13441 14442 18103
= 17957 1
+ 278 1875
spec 8950 1875 8951
= 17957 4411
spec 14440 5 14441
refl 1602
law 18110
subst 18108 1103 1875 18109 18111
subst 18105 18106 18075 18107 18112
subst 18068 1602 18075 18113 18070
subst 17959 18099 18076 18104 18114
subst 17959 18076 18073 18098 18115
subst 18074 17956 18073 18116 18070
+ 14215 1875
+ 14486 16475
= 18119 1
+ 13441 18075
+ 14229 18082
+ 16475 14340
= 18122 18123
spec 14356 1875 14357
spec 18124 278 18125
+ 13441 18106
+ 722 16475
+ 14229 18128
= 18129 14340
refl 18127
law 18131
subst 18130 18106 18075 18107 18132
spec 14524 1875 14530
subst 18120 18127 18121 18133 18134
subst 18120 18121 18073 18126 18135
+ 14215 1103
+ 14486 2783
= 18138 14522
refl 18137
law 18140
subst 18139 1103 1875 18109 18141
+ 1 2783
= 17954 18143
= 17953 1
= 17953 4411
refl 17951
law 18147
subst 18146 10119 13441 14442 18148
subst 18145 14250 14215 14255 18149
refl 17952
law 18151
subst 18144 17951 14215 18150 18152
subst 17955 18137 18118 18142 18153
subst 17955 18118 18073 18136 18154
subst 17955 18073 17956 18117 18155
subst 17955 17956 17942 18072 18156
= 17949 18143
refl 17947
law 18159
subst 18158 17946 17951 3729 18160
subst 17950 17952 17942 18157 18161
+ 13805 722
+ 1875 18163
= 1 17949
+ 18163 1875
* 142 288
+ 18167 385
+ 18168 16475
= 18169 1
+ 1875 722
+ 13805 18171
+ 18167 18082
+ 18167 1
+ 16475 18174
= 18173 18175
* 278 293
+ 18177 8
+ 18177 1
+ 5 18179
= 18178 18180
all 18181
spec 34 13805 3729
spec 18182 1875 18183
spec 18176 722 18184
+ 722 1875
+ 13805 18186
+ 385 16475
+ 18167 18188
= 18189 18174
spec 16304 1875 16305
refl 18187
law 18192
subst 18190 18186 18171 18191 18193
+ 18168 1
+ 18167 9474
= 18195 18196
+ 18177 5
+ 18198 1
= 18199 18178
all 18200
spec 23 13805 3729
spec 18201 722 18202
spec 18197 1875 18203
subst 18170 18187 18172 18194 18204
subst 18170 18172 18164 18185 18205
+ 18163 1103
+ 18168 2783
= 18208 18195
refl 18207
law 18210
subst 18209 1103 1875 18109 18211
= 17948 1
+ 722 13805
spec 16304 13805 16305
= 17948 9474
spec 14440 127 14441
refl 17946
law 18218
subst 18216 2790 13805 18217 18219
subst 18213 18214 18163 18215 18220
subst 18158 17946 18163 18221 18160
subst 17950 18207 18166 18212 18222
subst 17950 18166 18164 18206 18223
subst 18165 17947 18164 18224 18160
+ 1875 13805
+ 722 18226
+ 16475 18167
+ 385 18228
= 18229 1
+ 1875 18214
+ 385 18167
+ 16475 18232
= 18233 18082
refl 18231
law 18235
subst 18234 18214 18163 18215 18236
+ 385 18082
+ 16475 9474
= 18238 18239
spec 16316 1875 16317
spec 18240 13805 18241
subst 18230 18231 18164 18237 18242
= 17933 9474
= 17932 1
* 385 16343
* 288 16345
= 18247 1
+ 1103 2790
+ 2783 15620
= 18250 1
+ 1875 2790
+ 16475 15620
= 18253 18082
refl 18252
law 18255
subst 18254 2790 13805 18217 18256
+ 1 15620
= 18250 18258
refl 18249
law 18260
subst 18259 1103 1875 18109 18261
subst 18251 18252 18226 18257 18262
* 288 25
+ 2783 1090
= 18264 18265
spec 14831 5 14832
spec 18266 127 18267
subst 18248 18249 18226 18263 18268
= 17932 1090
refl 17939
law 18271
subst 18270 150 16343 16415 18272
subst 18245 18246 18226 18269 18273
refl 17940
law 18275
subst 18244 17939 18226 18274 18276
subst 17945 18227 18164 18243 18277
subst 17945 18164 17947 18225 18278
subst 17945 17947 17942 18162 18279
mp 17943 17944 18280
intro 18281
mp 17937 17938 18282
intro 18283
mp 17931 3729 18284
intro 18285
gen 18286
mp 17653 3729 18287
intro 18288
dne 18289
mp 17922 3729 18290
intro 18291
gen 18292
mp 17656 3729 18293
intro 18294
dne 18295
mp 15353 3729 18296
intro 18297
gen 18298
mp 2648 3729 18299
intro 18300
dne 18301
mp 15344 3729 18302
intro 18303
gen 18304
mp 2651 3729 18305
intro 18306
dne 18307
intro 18308
intro 18309
gen 18310
gen 18311
gen 18312
gen 18313
mp 2674 17915 18314
intro 18315
+ 127 161
= 1687 18317
imp 18318 89
all 18319
imp 18320 89
= 1687 161
imp 18322 89
all 18323
imp 18324 89
= 2427 5
imp 18326 89
all 18327
imp 18328 89
= 2427 5786
imp 18330 89
all 18331
imp 18332 89
= 2427 142
imp 18334 89
all 18335
imp 18336 89
imp 18333 18337
imp 18329 18338
= 3042 5
imp 18340 89
all 18341
imp 18342 89
= 3042 18
imp 18344 89
all 18345
imp 18346 89
= 3042 17
imp 18348 89
all 18349
imp 18350 89
imp 18347 18351
imp 18343 18352
all 18353
spec 2630 127 3729
spec 18354 17 18355
spec 18339 163 18356
= 163 163
spec 18323 5 3729
refl 163
law 18360
mp 18358 18359 18361
intro 18362
mp 18325 18357 18363
= 474 2632
spec 18319 1 3729
= 1685 1
= 1 18317
refl 2632
law 18369
subst 18368 2632 2633 3729 18370
= 1 12827
= 12827 1
+ 0 1965
spec 3 1965 3729
= 12827 2
spec 13693 1 13694
refl 2633
law 18378
subst 18376 474 1965 18377 18379
subst 18373 18374 1965 18375 18380
subst 18372 2633 1965 18381 18379
subst 18367 1965 2633 18382 18377
subst 18367 2633 2632 18371 18383
mp 18365 18366 18384
intro 18385
mp 18321 18364 18386
mp 2691 3729 18387
intro 18388
gen 18389
mp 2636 3729 18390
intro 18391
dne 18392
mp 478 3729 18393
intro 18394
gen 18395
mp 2639 3729 18396
intro 18397
dne 18398
intro 18399
gen 18400
gen 18401
mp 2643 18316 18402
intro 18403
+ 5 17
= 474 18405
imp 18406 89
all 18407
imp 18408 89
= 1687 17
imp 18410 89
all 18411
imp 18412 89
= 1687 18
imp 18414 89
all 18415
imp 18416 89
= 1687 5
imp 18418 89
all 18419
imp 18420 89
imp 18417 18421
imp 18413 18422
= 2427 17
imp 18424 89
all 18425
imp 18426 89
= 2427 18
imp 18428 89
all 18429
imp 18430 89
imp 18431 18329
imp 18427 18432
all 18433
spec 2625 17 3729
spec 18434 1 18435
spec 18423 5 18436
mp 2621 18437 3729
spec 14637 1 14638
subst 18421 8 13 18439 3729
mp 18409 18438 18440
intro 18441
intro 18442
gen 18443
gen 18444
gen 18445
mp 2631 18404 18446
intro 18447
+ 127 17
= 1687 18449
imp 18450 89
all 18451
= 2427 127
imp 18453 89
all 18454
imp 18455 89
+ 1436 1
= 18457 142
imp 18458 89
all 18459
imp 18460 89
spec 102 142 3729
subst 18343 0 17 15901 18462
intro 18463
+ 127 142
+ 18465 1
+ 0 142
= 18466 18467
imp 18468 89
all 18469
imp 18470 89
= 5787 15084
imp 18472 89
all 18473
imp 18474 89
= 143 0
imp 18476 89
all 18477
imp 18478 89
imp 18475 18479
+ 685 1
= 18481 18
imp 18482 89
all 18483
imp 18484 89
= 6744 17
imp 18486 89
all 18487
imp 18488 89
imp 18485 18489
all 18490
spec 181 17 3729
spec 18491 0 18492
spec 18480 127 18493
= 18457 18467
imp 18495 89
all 18496
imp 18497 89
= 18466 1436
imp 18499 89
all 18500
imp 18501 89
+ 142 278
+ 18503 1
+ 278 142
= 18504 18505
imp 18506 89
all 18507
imp 18508 89
+ 18505 1
= 18510 5
imp 18511 89
all 18512
imp 18513 89
= 18504 5
imp 18515 89
all 18516
imp 18517 89
imp 18514 18518
imp 18509 18519
+ 0 127
+ 278 722
+ 18522 1
= 18523 17
imp 18524 89
all 18525
imp 18526 89
= 18523 5
imp 18528 89
all 18529
imp 18530 89
imp 123 18531
imp 18527 18532
all 18533
+ 17 127
spec 140 18535 3729
spec 18534 18449 18536
spec 18520 18521 18537
= 18535 18449
= 18465 1
imp 18540 18518
spec 125 18535 3729
spec 18541 18449 18542
= 1 1436
spec 12144 17 12145
refl 18449
law 18546
subst 18544 18449 18535 18545 18547
mp 18539 18543 18548
mp 18502 18538 18549
= 143 18467
imp 18551 89
all 18552
imp 18553 89
= 18510 278
imp 18555 89
all 18556
imp 18557 89
= 6744 5
imp 18559 89
all 18560
imp 18561 89
imp 18562 18514
imp 18558 18563
+ 722 278
+ 18565 1
= 18566 17
imp 18567 89
all 18568
imp 18569 89
= 18566 5
imp 18571 89
all 18572
imp 18573 89
imp 123 18574
imp 18570 18575
all 18576
spec 140 18449 3729
spec 18577 127 18578
spec 18564 18521 18579
mp 18461 18580 3729
= 127 18521
imp 6631 18562
spec 125 127 3729
spec 18583 18521 18584
= 1 18467
spec 3 127 3729
refl 18521
law 18588
subst 18586 18521 127 18587 18589
mp 18582 18585 18590
mp 18554 18581 18591
mp 18498 18550 18592
mp 18471 18494 18593
mp 14940 15072 18594
mp 2022 18464 18595
intro 18596
= 17051 142
imp 18598 89
all 18599
imp 18600 89
= 18457 2425
imp 18602 89
all 18603
imp 18604 89
= 18510 2255
imp 18606 89
all 18607
imp 18608 89
+ 2255 1
= 18610 5
imp 18611 89
all 18612
imp 18613 89
imp 18614 18514
imp 18609 18615
spec 18577 1687 18578
spec 18616 127 18617
= 18449 1687
= 1436 1
imp 18620 18514
spec 125 18449 3729
spec 18621 1687 18622
= 1 2425
refl 1687
law 18625
subst 18624 1687 18449 3729 18626
mp 18619 18623 18627
mp 18605 18618 18628
= 16826 142
imp 18630 89
all 18631
imp 18632 89
= 17051 360
imp 18634 89
all 18635
imp 18636 89
= 18610 2813
imp 18638 89
all 18639
imp 18640 89
+ 2813 1
= 18642 5
imp 18643 89
all 18644
imp 18645 89
imp 18646 18614
imp 18641 18647
+ 2790 1
= 18649 17
imp 18650 89
all 18651
imp 18652 89
= 18649 5
imp 18654 89
all 18655
imp 18656 89
imp 123 18657
imp 18653 18658
all 18659
spec 140 1687 3729
spec 18660 1685 18661
spec 18648 127 18662
= 18610 2815
imp 18664 89
all 18665
imp 18666 89
imp 123 18667
imp 4415 18668
= 9474 385
imp 18670 89
all 18671
imp 18672 89
+ 10119 1
= 18674 1103
imp 18675 89
all 18676
imp 18677 89
imp 123 18678
imp 18673 18679
all 18680
= 9483 127
imp 18682 89
all 18683
imp 18684 89
+ 2783 1
= 18686 163
imp 18687 89
all 18688
imp 18689 89
imp 123 18690
imp 18685 18691
all 18692
all 18693
spec 172 142 3729
spec 18694 142 18695
spec 18681 1 18696
spec 18669 5 18697
spec 107 142 3729
mp 14904 18698 18699
imp 504 500
spec 221 5 3729
spec 18701 1 18702
mp 215 18703 3729
mp 219 18700 18704
mp 18637 18663 18705
= 1685 127
= 360 1
imp 18708 18646
spec 125 1685 3729
spec 18709 127 18710
mp 18707 18711 3729
mp 18633 18706 18712
mp 18601 18629 18713
mp 18461 18597 18714
mp 18456 3729 18715
intro 18716
= 3042 142
imp 18718 89
all 18719
imp 18720 89
spec 18719 1 3729
= 6717 1436
= 8933 12143
= 2815 142
imp 18724 18725
+ 1 10119
= 18727 13
= 10119 5
imp 18728 18729
all 18730
spec 46 2427 3729
spec 18731 127 18732
spec 18726 142 18733
= 15337 1
+ 360 2427
+ 2813 2815
= 18737 1
* 278 25
* 722 150
= 18740 1
= 18740 3042
refl 18739
law 18743
subst 18742 25 5 3729 18744
subst 18741 2425 1436 3729 18745
= 1 18740
* 722 128
+ 2813 3042
= 18748 18749
* 385 8
+ 1103 1105
= 18751 18752
all 18753
spec 74 278 3729
spec 18754 17 18755
spec 18750 1 18756
subst 18747 18739 18736 18757 18744
subst 18738 18739 1436 18746 18758
= 15337 8933
= 1 2813
refl 360
law 18762
subst 18761 360 142 3729 18763
refl 6717
law 18765
subst 18760 142 360 18764 18766
subst 18735 18736 1436 18759 18767
mp 18723 18734 18768
mp 18453 18722 18769
intro 18770
mp 18721 3729 18771
intro 18772
gen 18773
mp 122 3729 18774
intro 18775
dne 18776
mp 18456 3729 18777
intro 18778
mp 215 18717 18779
intro 18780
dne 18781
mp 18456 3729 18782
intro 18783
gen 18784
mp 18452 3729 18785
intro 18786
dne 18787
mp 18413 3729 18788
intro 18789
gen 18790
mp 477 3729 18791
intro 18792
dne 18793
intro 18794
intro 18795
gen 18796
gen 18797
gen 18798
mp 2626 18448 18799
intro 18800
imp 2590 89
all 18802
imp 18803 89
imp 16822 89
all 18805
imp 18806 89
spec 18805 1 3729
imp 2032 16822
imp 2008 16850
all 18810
imp 16943 16876
all 18812
all 18813
spec 2594 127 3729
spec 18814 17 18815
spec 18811 5 18816
spec 18809 1 18817
mp 2063 18818 3729
mp 2590 18808 18819
intro 18820
mp 18807 3729 18821
intro 18822
gen 18823
mp 2570 3729 18824
intro 18825
dne 18826
mp 18804 3729 18827
intro 18828
gen 18829
mp 2573 17229 18830
intro 18831
dne 18832
mp 2611 3729 18833
intro 18834
= 5 5
imp 206 18836
+ 59 17
= 18838 17
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 201 18843
imp 18844 89
imp 352 18845
imp 18846 89
imp 18837 18847
imp 18848 89
spec 2609 5 3729
intro 7721
mp 18837 3729 18851
mp 18846 18852 17291
intro 18853
mp 18849 18850 18854
intro 18855
mp 2611 3729 18856
intro 18857
mp 207 18835 18858
intro 18859
dne 18860
gen 18861
gen 18862
mp 2613 18801 18863
intro 18864
spec 12776 17 12777
= 335 183
imp 18867 89
all 18868
imp 18869 89
imp 201 352
imp 18870 18871
spec 6677 208 6678
spec 18872 17 18873
imp 112 460
spec 190 0 3729
spec 18875 1 18876
mp 112 18877 12825
mp 460 18874 18878
mp 2062 3729 9985
intro 18880
dne 18881
mp 648 18879 18882
mp 703 18866 18883
mp 16953 18884 15901
intro 18885
dne 18886
intro 18887
mp 2578 3729 18888
mp 648 3729 18882
spec 2581 5 3729
mp 2062 3729 16971
intro 18892
dne 18893
mp 2060 18891 18894
intro 18895
mp 2583 18890 18896
intro 18897
intro 18898
mp 2587 18889 18899
intro 18900
intro 18901
gen 18902
gen 18903
gen 18904
gen 18905
mp 2595 18865 18906
intro 18907
spec 568 1 3729
mp 352 18909 3729
imp 2048 89
all 18911
imp 18912 89
imp 16752 89
all 18914
imp 18915 89
subst 403 5 208 3729 7721
= 7 183
imp 18918 89
all 18919
imp 18920 89
+ 3337 5
= 18922 142
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18921 18927
imp 18928 89
imp 18929 89
all 18930
spec 531 1 3729
spec 530 17 18932
= 7 340
imp 18934 89
all 18935
imp 18936 89
+ 5061 1
= 18938 278
imp 18939 89
imp 18937 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
+ 775 1
= 18949 722
imp 18950 89
imp 2072 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
spec 18957 1 3729
imp 793 18924
imp 18961 89
spec 18943 5 3729
mp 793 3729 3729
mp 18923 18964 3729
intro 18965
mp 18962 18963 18966
intro 18967
mp 18945 18960 18968
intro 18969
mp 18959 3729 18970
intro 18971
gen 18972
mp 18925 3729 18973
intro 18974
dne 18975
intro 18976
mp 18926 3729 3729
intro 18978
intro 18979
mp 18928 3729 18980
intro 18981
dne 18982
mp 18926 18977 18983
intro 18984
mp 18921 3729 3729
intro 18986
intro 18987
mp 18928 3729 18988
intro 18989
dne 18990
mp 18921 18985 18991
intro 18992
mp 18929 18993 3729
mp 18948 3729 18994
intro 18995
gen 18996
mp 18931 18933 18997
intro 18998
dne 18999
subst 18916 208 5 18917 19000
mp 18913 3729 19001
intro 19002
gen 19003
mp 211 18910 19004
intro 19005
dne 19006
intro 19007
gen 19008
gen 19009
mp 2577 18908 19010
intro 19011
spec 102 1 3729
mp 102 3729 19013
spec 92 1 3729
mp 92 3729 19015
intro 3729
intro 19017
gen 19018
mp 2561 19016 19019
intro 19020
mp 2564 19014 19021
intro 19022
gen 19023
mp 2568 19012 19024
intro 19025
spec 229 1 3729
spec 228 0 19027
mp 2556 19028 3729
mp 112 19029 12825
intro 19030
gen 19031
mp 2558 19026 19032
intro 19033
imp 641 2010
imp 2621 19035
spec 2519 5 3729
spec 19036 1 19037
mp 2543 3729 3729
intro 19039
intro 19040
mp 2545 3729 19041
intro 19042
dne 19043
mp 2540 3729 3729
intro 19045
intro 19046
mp 2542 19044 19047
intro 19048
dne 19049
spec 2539 5 19050
mp 2524 3729 3729
intro 19052
intro 19053
mp 2536 3729 19054
intro 19055
dne 19056
mp 2524 19051 19057
mp 2528 3729 3729
intro 19059
intro 19060
mp 2533 16721 19061
intro 19062
dne 19063
mp 2528 19058 19064
mp 2506 19038 19065
mp 2545 3729 17425
intro 19067
dne 19068
mp 707 16728 19069
mp 2542 19044 16711
intro 19071
dne 19072
mp 641 19070 19073
mp 240 19066 19074
intro 19075
intro 19076
gen 19077
gen 19078
gen 19079
gen 19080
mp 2552 19034 19081
intro 19082
imp 500 2010
imp 136 19084
spec 229 5 3729
spec 19085 1 19086
spec 12951 1 12952
mp 2506 19088 3729
mp 207 19089 3729
mp 123 19087 19090
spec 2509 1 3729
spec 2508 5 19092
mp 240 19093 3729
mp 2939 19094 3729
mp 219 19091 19095
mp 119 3729 19096
intro 19097
subst 403 5 0 3729 7721
subst 119 0 5 19099 3729
intro 19100
= 48 17
imp 19102 89
all 19103
imp 19104 89
spec 2515 5 3729
subst 641 1 0 3729 3729
mp 19105 19106 19107
mp 1650 19101 19108
subst 243 1 5 19109 7787
mp 119 3729 19110
intro 19111
mp 207 19098 19112
intro 19113
dne 19114
mp 119 3729 19115
intro 19116
subst 2010 0 1 12786 3729
intro 19118
spec 2515 1 3729
subst 240 5 0 3729 3729
mp 2514 19120 19121
mp 206 19119 19122
mp 119 3729 19123
intro 19124
mp 2939 19117 19125
intro 19126
dne 19127
intro 19128
intro 19129
gen 19130
gen 19131
mp 2520 19083 19132
intro 19133
spec 49 1 3729
= 1 16987
refl 48
law 19137
subst 19136 48 5 3729 19138
subst 2010 48 0 19135 19139
mp 1650 3729 19140
intro 19141
gen 19142
mp 2513 3729 19143
intro 19144
dne 19145
intro 19146
gen 19147
mp 2516 19134 19148
intro 19149
= 2041 17
imp 19151 89
all 19152
imp 19153 89
= 128 163
imp 19155 89
all 19156
imp 19157 89
= 143 161
imp 19159 89
all 19160
imp 19161 89
= 162 5
imp 19163 89
all 19164
imp 19165 89
imp 19166 842
imp 19162 19167
imp 123 18562
imp 18489 19169
all 19170
spec 140 17 3729
spec 19171 70 19172
spec 19168 5 19173
= 143 1685
imp 19175 89
all 19176
imp 19177 89
imp 352 19178
spec 495 17 3729
spec 19179 1 19180
mp 352 19181 17228
mp 19158 19174 19182
imp 17603 19166
spec 125 70 3729
spec 19184 5 19185
mp 2503 19186 3729
mp 19154 19183 19187
intro 19188
= 163 474
subst 19190 1 0 3729 17618
subst 17603 14984 0 15097 19191
subst 2010 70 0 19192 17619
mp 1650 3729 19193
intro 19194
mp 207 19189 19195
mp 132 3729 19196
intro 19197
gen 19198
mp 2505 3729 19199
intro 19200
dne 19201
intro 19202
intro 19203
gen 19204
gen 19205
mp 2510 19150 19206
intro 19207
mp 2495 3729 3729
intro 19209
intro 19210
mp 2497 3729 19211
intro 19212
dne 19213
mp 2494 19214 10022
intro 19215
gen 19216
gen 19217
gen 19218
mp 2502 19208 19219
intro 19220
spec 9783 0 9835
mp 1859 19222 3729
mp 1352 19223 3729
intro 19224
mp 2407 3729 3729
intro 19226
intro 19227
mp 2409 3729 19228
intro 19229
dne 19230
mp 2407 19225 19231
intro 19232
mp 2409 3729 9842
intro 19234
dne 19235
mp 1859 19233 19236
intro 19237
mp 2410 3729 3729
intro 19239
intro 19240
mp 2412 3729 19241
intro 19242
dne 19243
mp 2410 19238 19244
intro 19245
mp 1352 3729 3729
intro 19247
intro 19248
mp 2412 3729 19249
intro 19250
dne 19251
mp 1352 19246 19252
intro 19253
mp 2413 19254 3729
mp 2022 3729 19255
intro 19256
gen 19257
mp 2415 3729 19258
intro 19259
dne 19260
mp 1650 3729 19261
intro 19262
gen 19263
mp 2418 3729 19264
intro 19265
dne 19266
intro 19267
gen 19268
gen 19269
gen 19270
gen 19271
mp 2424 19221 19272
intro 19273
imp 10080 241
imp 10082 206
imp 19276 89
imp 19275 19277
imp 19278 89
imp 19279 1372
imp 19280 89
imp 19281 89
imp 287 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 356 19290
all 19291
imp 19292 89
imp 4997 19293
imp 19294 89
imp 19295 89
imp 1352 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 10150 241
imp 10152 206
imp 19306 89
imp 19305 19307
imp 19308 89
= 127 8
imp 19310 89
imp 19309 19311
imp 19312 89
imp 19313 89
imp 19304 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 10172 241
imp 10174 206
imp 19324 89
imp 19323 19325
imp 19326 89
imp 19327 1372
imp 19328 89
imp 19329 89
imp 287 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 1293 19338
all 19339
imp 19340 89
imp 4120 19341
imp 19342 89
imp 19343 89
imp 1352 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
imp 10245 241
imp 10247 206
imp 19354 89
imp 19353 19355
imp 19356 89
= 142 8
imp 19358 89
imp 19357 19359
imp 19360 89
imp 19361 89
imp 19352 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
= 1359 9556
imp 19371 89
all 19372
imp 19373 89
+ 9561 18
= 142 19375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 19374 19380
imp 19381 89
imp 19382 89
imp 19357 19383
imp 19384 89
imp 19385 89
imp 10276 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
spec 2073 127 3729
mp 10303 19394 10305
imp 10323 241
imp 10325 206
imp 19397 89
imp 19396 19398
imp 19399 89
imp 19400 1372
imp 19401 89
imp 19402 89
imp 287 19403
imp 19404 89
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 1032 19411
all 19412
imp 19413 89
imp 10318 19414
imp 19415 89
imp 19416 89
imp 1352 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 10397 241
imp 10399 206
imp 19427 89
imp 19426 19428
imp 19429 89
= 278 8
imp 19431 89
imp 19430 19432
imp 19433 89
imp 19434 89
imp 19425 19435
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 10421 241
imp 10423 206
imp 19445 89
imp 19444 19446
imp 19447 89
imp 19448 1372
imp 19449 89
imp 19450 89
imp 287 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 997 19459
all 19460
imp 19461 89
imp 4275 19462
imp 19463 89
imp 19464 89
imp 1352 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 10495 241
imp 10497 206
imp 19475 89
imp 19474 19476
imp 19477 89
= 722 8
imp 19479 89
imp 19478 19480
imp 19481 89
imp 19482 89
imp 19473 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
all 19489
imp 19490 89
imp 4150 19414
imp 19492 89
imp 19493 89
imp 1352 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
= 278 25
imp 19503 89
imp 19430 19504
imp 19505 89
imp 19506 89
imp 19502 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
spec 19489 5 3729
spec 19510 1 3729
= 278 1345
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 1344 19519
imp 19520 89
= 288 1364
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 1363 19526
imp 19527 89
imp 19528 89
imp 19279 19529
imp 19530 89
imp 19531 89
imp 10558 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 356 19540
all 19541
imp 19542 89
imp 10551 19543
imp 19544 89
imp 19545 89
imp 19521 19546
imp 19547 89
imp 19548 89
all 19549
imp 19550 89
spec 19350 127 3729
= 335 9784
imp 19553 89
all 19554
imp 19555 89
+ 9789 0
= 142 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19556 19562
imp 19563 89
= 1359 10618
imp 19565 89
all 19566
imp 19567 89
+ 10623 18
= 385 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 19568 19574
imp 19575 89
imp 19576 89
imp 2178 19577
imp 19578 89
imp 19579 89
imp 10616 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 393 19588
all 19589
imp 19590 89
imp 10276 19591
imp 19592 89
imp 19593 89
imp 19564 19594
imp 19595 89
spec 19549 17 3729
mp 19564 3729 3729
= 1359 10675
imp 19599 89
all 19600
imp 19601 89
+ 10680 18
= 288 19603
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
imp 19602 19608
imp 19609 89
imp 19610 89
imp 19279 19611
imp 19612 89
imp 19613 89
imp 10673 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 7866 19622
spec 19623 1 3729
mp 10658 19624 10716
intro 19625
gen 19626
mp 19590 10654 19627
intro 19628
mp 19593 19598 19629
intro 19630
mp 19596 19597 19631
intro 19632
mp 19551 19552 19633
intro 19634
mp 19352 3729 19635
mp 19357 3729 3729
spec 10743 8 10805
mp 9569 19638 3729
mp 19382 19639 3729
mp 19358 19637 19640
intro 19641
mp 19361 19636 19642
intro 19643
mp 19364 19514 19644
intro 19645
mp 19512 19513 19646
intro 19647
intro 19648
mp 19382 3729 3729
intro 19650
intro 19651
mp 19384 3729 19652
intro 19653
dne 19654
mp 19382 19649 19655
intro 19656
intro 19637
intro 19658
mp 19384 3729 19659
intro 19660
dne 19661
mp 19357 19657 19662
intro 19663
mp 19385 3729 3729
intro 19665
intro 19666
mp 19387 3729 19667
intro 19668
dne 19669
mp 19385 19664 19670
intro 19671
mp 19387 3729 10842
intro 19673
dne 19674
mp 10276 19672 19675
intro 19676
mp 19388 19677 3729
mp 19491 3729 19678
intro 19679
gen 19680
mp 19390 3729 19681
intro 19682
dne 19683
mp 19443 3729 19684
intro 19685
gen 19686
mp 19393 19395 19687
intro 19688
dne 19689
intro 19690
mp 2074 3729 3729
intro 19692
intro 19693
mp 2076 3729 19694
intro 19695
dne 19696
mp 2074 19691 19697
intro 19698
mp 2076 3729 9710
intro 19700
dne 19701
mp 1905 19699 19702
intro 19703
mp 2077 3729 3729
intro 19705
intro 19706
mp 2079 3729 19707
intro 19708
dne 19709
mp 2077 19704 19710
intro 19711
mp 2079 3729 19249
intro 19713
dne 19714
mp 1352 19712 19715
intro 19716
mp 2080 19717 3729
mp 19370 3729 19718
intro 19719
gen 19720
mp 2082 3729 19721
intro 19722
dne 19723
mp 19322 3729 19724
intro 19725
gen 19726
mp 2085 3729 19727
intro 19728
dne 19729
intro 19730
gen 19731
gen 19732
gen 19733
gen 19734
gen 19735
mp 2315 19274 19736
intro 19737
mp 2023 3729 18888
spec 2033 1 3729
mp 2063 19740 3729
intro 19741
intro 19742
mp 2036 19739 19743
intro 19744
intro 19745
gen 19746
gen 19747
gen 19748
gen 19749
mp 2068 19738 19750
intro 19751
mp 703 17017 16965
mp 16807 3729 3729
intro 19754
intro 19755
mp 16809 3729 19756
intro 19757
dne 19758
mp 339 19759 15890
imp 7547 202
+ 2792 1
= 19762 722
imp 19763 89
imp 941 19764
imp 19765 89
imp 8522 2011
imp 19767 89
imp 19766 19768
imp 17050 19769
spec 17077 17 17130
spec 19770 1 19771
mp 17045 19772 3729
mp 16803 19773 3729
mp 7547 3729 3729
intro 19775
intro 19776
mp 19761 19774 19777
intro 19778
dne 19779
intro 19780
mp 16800 3729 3729
intro 19782
intro 19783
mp 16802 3729 19784
intro 19785
dne 19786
mp 16800 19781 19787
intro 19788
mp 1156 3729 3729
intro 19790
intro 19791
mp 16802 3729 19792
intro 19793
dne 19794
mp 1156 19789 19795
intro 19796
mp 16803 19797 3729
mp 7547 3729 19798
intro 19799
gen 19800
mp 16805 19760 19801
intro 19802
dne 19803
intro 19804
mp 2029 19805 17189
intro 19806
mp 2027 19807 17194
intro 19808
mp 2032 19809 3729
mp 37 3729 19810
intro 19811
gen 19812
mp 2034 19753 19813
intro 19814
dne 19815
mp 119 3729 19816
intro 19817
mp 2040 3729 3729
intro 19819
intro 19820
mp 2051 3729 19821
intro 19822
dne 19823
mp 2022 19824 3729
subst 243 1 0 19825 7787
mp 2023 3729 3729
intro 19827
intro 19828
mp 2038 3729 19829
intro 19830
dne 19831
mp 2022 19832 3729
subst 2010 0 1 19826 19833
mp 119 3729 19834
intro 19835
mp 12949 19818 19836
intro 19837
dne 19838
intro 19839
intro 19840
gen 19841
gen 19842
gen 19843
gen 19844
mp 2058 19752 19845
intro 19846
= 278 208
imp 19848 89
all 19849
spec 568 142 3729
= 335 271
imp 19852 89
all 19853
imp 19854 89
imp 9501 352
imp 12246 19856
spec 6677 183 6678
spec 19857 142 19858
spec 18875 17 18876
mp 16958 19860 16960
mp 19855 19859 19861
intro 17143
intro 19863
mp 2002 3729 19864
intro 19865
dne 19866
mp 1998 19862 19867
mp 2244 19851 19868
= 142 17
imp 2009 89
imp 19870 19871
imp 19872 89
= 341 6
imp 19874 89
all 19875
imp 19876 89
* 208 142
+ 19878 127
= 19879 722
imp 19880 89
imp 19877 19881
imp 19882 89
* 208 17
+ 19884 5
= 19885 722
imp 19886 89
imp 188 19887
imp 19888 89
= 128 278
imp 19890 89
all 19891
imp 19892 89
= 6744 127
imp 19894 89
all 19895
imp 19896 89
= 8 722
imp 19898 89
all 19899
imp 19900 89
imp 19901 6119
imp 15320 19902
spec 229 142 3729
spec 19903 17 19904
= 872 183
imp 19906 89
all 19907
imp 19908 89
* 6 127
+ 19910 17
= 19911 385
+ 58 142
= 19913 385
imp 19914 590
imp 19912 19915
imp 19909 19916
= 341 271
imp 19918 89
all 19919
imp 19920 89
+ 1655 127
= 19922 288
+ 3337 278
= 19924 288
imp 19925 219
imp 19923 19926
imp 19921 19927
all 19928
= 2245 340
imp 19930 89
all 19931
imp 19932 89
+ 5061 142
= 19934 293
= 794 293
imp 19936 219
imp 19935 19937
imp 19933 19938
all 19939
all 19940
= 776 306
= 779 306
imp 19943 219
imp 19942 19944
imp 774 19945
all 19946
all 19947
all 19948
= 776 309
= 779 309
imp 19951 219
imp 19950 19952
imp 774 19953
all 19954
all 19955
all 19956
all 19957
spec 788 722 3729
spec 19958 1 19959
spec 19949 5 19960
spec 19941 127 19961
spec 19929 17 19962
spec 19917 142 19963
mp 188 19964 3729
mp 19886 19965 3729
mp 19880 19966 3729
mp 19897 19905 19967
= 2245 183
imp 19969 89
all 19970
imp 19971 89
* 6 278
+ 19973 142
= 19974 385
+ 58 17
= 19976 385
imp 19977 19901
imp 19975 19978
imp 19972 19979
= 5263 271
imp 19981 89
all 19982
imp 19983 89
+ 1655 278
= 19985 288
+ 3337 127
= 19987 288
imp 19988 219
imp 19986 19989
imp 19984 19990
all 19991
= 5708 340
imp 19993 89
all 19994
imp 19995 89
+ 5061 722
= 19997 293
imp 19998 19937
imp 19996 19999
all 20000
all 20001
spec 19949 127 19960
spec 20002 5 20003
spec 19992 142 20004
spec 19980 17 20005
mp 19877 20006 3729
mp 19880 20007 3729
mp 19886 20008 3729
mp 19893 19968 20009
mp 19870 3729 20010
+ 19878 5
= 19879 20012
= 12143 42
imp 20014 19870
= 13818 13
imp 20016 17071
all 20017
spec 46 127 3729
spec 20018 5 20019
spec 20015 19878 20020
= 19974 1
= 19911 19976
subst 6015 142 17 20010 6457
refl 19885
law 20025
subst 20023 17 142 20024 20026
= 1 19911
subst 20028 19885 722 3729 20026
subst 5154 19885 20012 20027 20029
subst 20022 722 20012 20030 3729
mp 20013 20021 20031
mp 2009 20011 20032
intro 20033
intro 20034
mp 19886 3729 3729
intro 20036
intro 20037
mp 19888 3729 20038
intro 20039
dne 20040
mp 19886 20035 20041
intro 20042
mp 188 3729 3729
intro 20044
intro 20045
mp 19888 3729 20046
intro 20047
dne 20048
mp 188 20043 20049
intro 20050
+ 1965 17
= 20052 385
imp 20053 89
imp 9491 20054
imp 20055 89
subst 20056 278 208 3729 3729
mp 19889 20051 20057
intro 20058
mp 19880 3729 3729
intro 20060
intro 20061
mp 19882 3729 20062
intro 20063
dne 20064
mp 19880 20059 20065
intro 20066
mp 19877 3729 3729
intro 20068
intro 20069
mp 19882 3729 20070
intro 20071
dne 20072
mp 19877 20067 20073
intro 20074
+ 8911 142
= 20076 385
imp 20077 89
imp 12195 20078
imp 20079 89
subst 20080 278 208 3729 3729
mp 19883 20075 20081
mp 19873 3729 20082
intro 20083
gen 20084
mp 19850 19869 20085
intro 20086
dne 20087
intro 20088
intro 20089
gen 20090
gen 20091
gen 20092
gen 20093
gen 20094
gen 20095
mp 2021 19847 20096
intro 20097
imp 6832 1937
all 20099
all 20100
imp 3373 89
imp 20101 20102
imp 20103 89
imp 20104 89
imp 266 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20101 6848
imp 20114 89
imp 20115 89
imp 266 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 119
imp 20113 20125
all 20126
all 20127
imp 1992 20128
all 20129
imp 1728 1890
all 20131
all 20132
imp 6932 89
imp 20133 20134
imp 20135 89
imp 20136 89
imp 266 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20133 1860
imp 20146 89
imp 20147 89
imp 266 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 20156 119
imp 20145 20157
all 20158
all 20159
ind 1992
imp 1728 1937
all 20162
all 20163
imp 20164 1860
imp 20165 89
imp 20166 89
imp 266 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 241
spec 1873 17 3729
spec 20176 1 20177
mp 20156 20178 3729
subst 243 1 51 20179 7787
spec 20176 5 20177
mp 20145 20181 3729
subst 2010 51 1 20180 20182
intro 20183
intro 20184
gen 20185
gen 20186
mp 20160 20161 20187
s 15976
+ 20189 1
= 20190 1572
imp 20191 89
all 20192
imp 20193 89
+ 1577 15976
= 142 20195
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20194 20200
imp 20201 89
imp 556 20202
imp 4935 20203
all 20204
all 20205
imp 20206 4964
imp 20207 89
imp 20208 89
imp 266 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
= 17 13692
imp 20218 89
imp 20217 20219
imp 20220 89
imp 20221 89
all 20222
= 184 3748
imp 20224 89
all 20225
imp 20226 89
imp 20227 20203
all 20228
all 20229
= 872 11782
imp 20231 89
all 20232
imp 20233 89
+ 11787 127
= 17 20235
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
imp 20234 20240
imp 20241 89
imp 20242 89
imp 20230 20243
imp 20244 89
imp 20245 89
imp 266 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
* 5 306
s 20255
+ 20256 1
= 20257 1572
imp 20258 89
all 20259
imp 20260 89
+ 1577 20255
= 142 20262
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 20261 20267
imp 20268 89
imp 556 20269
imp 4982 20270
all 20271
all 20272
imp 20273 5010
imp 20274 89
imp 20275 89
imp 266 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
= 5 8911
imp 20285 89
imp 20284 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 20254 20291
imp 1787 20270
all 20293
all 20294
imp 20295 1906
imp 20296 89
imp 20297 89
imp 266 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 1921 1586
all 20307
all 20308
imp 20309 1953
imp 20310 89
imp 20311 89
imp 266 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
= 5 8926
imp 20321 89
imp 20320 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 20306 20327
all 20328
spec 1975 127 3729
spec 20329 17 20330
spec 20292 5 20331
mp 20113 20332 3729
= 17 8911
imp 20334 89
imp 20284 20335
imp 20336 89
imp 20337 89
all 20338
imp 11795 89
imp 20230 20340
imp 20341 89
imp 20342 89
imp 266 20343
imp 20344 89
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
all 20349
imp 20350 89
imp 8432 20270
all 20352
all 20353
imp 12179 89
imp 20354 20355
imp 20356 89
imp 20357 89
imp 266 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 8406 1586
all 20367
all 20368
imp 20369 8410
imp 20370 89
imp 20371 89
imp 266 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
imp 20380 20322
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 20366 20385
imp 1787 1586
all 20387
all 20388
imp 20389 1906
imp 20390 89
imp 20391 89
imp 266 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
* 5 946
s 20401
+ 20402 1
= 20403 1572
imp 20404 89
all 20405
imp 20406 89
+ 1577 20401
= 142 20408
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 20407 20413
imp 20414 89
imp 556 20415
imp 1921 20416
all 20417
all 20418
imp 20419 1953
imp 20420 89
imp 20421 89
imp 266 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
= 5 13433
imp 20431 89
imp 20430 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 20400 20437
all 20438
spec 1975 142 3729
spec 20439 127 20440
spec 20386 5 20441
mp 20351 20442 3729
= 13425 1
mp 20334 3729 3729
intro 20445
intro 20446
mp 20336 3729 20447
intro 20448
dne 20449
subst 1636 17 8911 20450 7578
= 13425 8926
imp 20273 4998
imp 20453 89
imp 20454 89
imp 266 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
= 2245 3750
imp 20464 89
all 20465
imp 20466 89
+ 3755 278
= 17 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
imp 20467 20473
imp 20474 89
imp 20475 89
imp 20369 20476
imp 20477 89
imp 20478 89
imp 266 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20380 2010
imp 20487 20488
imp 8494 20416
all 20490
all 20491
imp 10318 89
imp 20492 20493
imp 20494 89
imp 20495 89
imp 266 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20492 8498
imp 20505 89
imp 20506 89
imp 266 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20515 119
imp 20504 20516
all 20517
spec 20518 5 3729
spec 20489 1 20519
= 127 13762
imp 20521 89
imp 20463 20522
mp 20463 3729 3729
intro 20524
intro 20525
mp 20523 3729 20526
intro 20527
dne 20528
mp 20463 20520 20529
mp 20284 3729 3729
intro 20531
intro 20532
mp 20336 3729 20533
intro 20534
dne 20535
mp 20284 20530 20536
refl 13762
law 20538
subst 20452 5 1 20537 20539
subst 20444 8911 17 20451 20540
mp 20521 3729 3729
intro 20542
intro 20543
mp 20523 3729 20544
intro 20545
dne 20546
subst 6631 13762 17 20541 20547
mp 7547 3729 20548
intro 20549
gen 20550
mp 20339 20443 20551
intro 20552
dne 20553
mp 37 3729 20554
intro 20555
gen 20556
mp 20223 20333 20557
intro 20558
dne 20559
intro 20560
intro 20561
gen 20562
gen 20563
intro 20564
gen 20565
mp 20130 20188 20566
gen 20567
mp 1994 20098 20568
intro 20569
imp 20223 89
= 127 8911
imp 20572 89
imp 20284 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
= 142 8926
imp 20579 89
imp 20380 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
spec 20583 1 3729
= 722 20195
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 20194 20591
imp 20592 89
imp 9345 20593
imp 4935 20594
all 20595
all 20596
imp 20597 9369
imp 20598 89
imp 20599 89
imp 9338 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
spec 20282 17 3729
= 1924 9394
imp 20607 89
all 20608
imp 20609 89
+ 9399 1922
= 278 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
imp 1773 20618
imp 1921 20619
all 20620
all 20621
imp 20622 9308
imp 20623 89
imp 20624 89
imp 9392 20625
imp 20626 89
spec 20603 5 3729
= 20190 9438
imp 20629 89
all 20630
imp 20631 89
+ 9443 15976
= 722 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20632 20638
imp 20639 89
imp 9435 20640
imp 9422 20641
= 20257 9455
imp 20643 89
all 20644
imp 20645 89
+ 9460 20255
= 385 20647
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 20646 20652
imp 20653 89
imp 737 20654
imp 8432 20655
all 20656
spec 20657 5 3729
spec 20642 1 20658
mp 6832 20659 9510
mp 1773 20660 3729
intro 20661
intro 20662
gen 20663
gen 20664
mp 20622 3729 20665
mp 9307 20666 3729
intro 20667
mp 20624 9418 20668
intro 20669
mp 20627 20628 20670
intro 20671
mp 20605 20606 20672
intro 20673
mp 20284 3729 20674
= 1831 9529
imp 20676 89
all 20677
imp 20678 89
+ 9534 1829
= 127 20680
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 20679 20685
imp 20686 89
spec 9583 8911 9652
mp 9554 20688 3729
= 1877 9556
imp 20690 89
all 20691
imp 20692 89
+ 9561 1875
= 142 20694
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 20693 20699
imp 20700 89
imp 9673 20701
imp 8621 20702
imp 6832 20619
all 20704
spec 20705 142 3729
spec 20703 1 20706
mp 9658 20707 9693
mp 9307 20708 3729
mp 20687 20689 20709
mp 20572 20675 20710
intro 20711
mp 20575 20586 20712
intro 20713
mp 20585 3729 20714
intro 20715
gen 20716
mp 9309 9323 20717
intro 20718
dne 20719
intro 20720
mp 1907 3729 9710
intro 20722
dne 20723
mp 1905 20721 20724
intro 20725
mp 1893 3729 3729
intro 20727
intro 20728
mp 1907 3729 20729
intro 20730
dne 20731
mp 1893 20726 20732
intro 20733
mp 1908 3729 3729
intro 20735
intro 20736
mp 1910 3729 20737
intro 20738
dne 20739
mp 1908 20734 20740
intro 20741
mp 1910 3729 9734
intro 20743
dne 20744
mp 266 20742 20745
intro 20746
mp 1911 20747 3729
mp 20578 3729 20748
intro 20749
gen 20750
mp 1913 3729 20751
intro 20752
dne 20753
mp 20571 3729 20754
intro 20755
gen 20756
mp 1916 3729 20757
intro 20758
dne 20759
intro 20760
gen 20761
gen 20762
gen 20763
mp 1976 20570 20764
intro 20765
mp 1861 3729 9842
intro 20767
dne 20768
mp 1859 9839 20769
intro 20770
mp 1847 3729 3729
intro 20772
intro 20773
mp 1861 3729 20774
intro 20775
dne 20776
mp 1847 20771 20777
intro 20778
mp 1862 3729 3729
intro 20780
intro 20781
mp 1864 3729 20782
intro 20783
dne 20784
mp 1862 20779 20785
intro 20786
mp 1864 3729 9734
intro 20788
dne 20789
mp 266 20787 20790
intro 20791
mp 1865 20792 3729
mp 1702 3729 20793
intro 20794
gen 20795
mp 1867 3729 20796
intro 20797
dne 20798
mp 8677 3729 20799
intro 20800
gen 20801
mp 1870 3729 20802
intro 20803
dne 20804
intro 20805
gen 20806
gen 20807
mp 1874 20766 20808
intro 20809
imp 3322 89
all 20811
imp 20812 89
imp 1827 20813
all 20814
imp 3309 89
all 20816
imp 20817 89
ind 1827
spec 20816 51 3729
mp 1743 20820 3729
intro 20821
mp 20818 20819 20822
imp 6859 89
all 20824
imp 20825 89
spec 20824 58 3729
* 770 127
s 20828
+ 20829 1
= 20830 1177
imp 20831 89
all 20832
imp 20833 89
+ 1182 20828
= 17 20835
imp 20836 89
all 20837
imp 20838 89
imp 20839 89
imp 20834 20840
imp 20841 89
imp 20842 89
imp 6835 20843
imp 20844 89
imp 20845 89
imp 266 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 3336 20854
spec 1823 5 3729
spec 20855 1 20856
mp 1684 20857 3729
mp 1821 20827 20858
intro 20859
mp 20826 3729 20860
intro 20861
gen 20862
mp 1826 3729 20863
intro 20864
dne 20865
intro 20866
gen 20867
mp 20815 20823 20868
mp 1828 20810 20869
intro 20870
* 770 142
s 20872
+ 20873 1
= 20874 1177
imp 20875 89
all 20876
imp 20877 89
+ 1182 20872
= 17 20879
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 20878 20884
imp 20885 89
imp 20886 89
imp 6835 20887
imp 20888 89
imp 20889 89
imp 266 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20227 1670
all 20899
all 20900
* 1191 278
s 20902
+ 20903 1
= 20904 11782
imp 20905 89
all 20906
imp 20907 89
+ 11787 20902
= 17 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20908 20914
imp 20915 89
imp 20916 89
imp 20901 20917
imp 20918 89
imp 20919 89
imp 266 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
= 7 607
imp 20929 89
all 20930
imp 20931 89
* 1 607
+ 20933 5
= 722 20934
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
imp 20932 20939
imp 20940 89
imp 20941 556
imp 20227 20942
all 20943
all 20944
imp 20945 89
imp 20916 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 737 556
imp 8432 20954
all 20955
all 20956
imp 20957 89
imp 12179 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
* 271 17
= 293 898
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 896 20972
imp 20973 89
imp 20974 556
imp 890 20975
all 20976
all 20977
imp 20978 89
imp 886 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
all 20987
all 20988
spec 921 5 3729
spec 20989 1 20990
spec 919 271 20991
spec 20966 20967 20992
* 3429 722
s 20994
+ 20995 1
= 20996 7849
imp 20997 89
all 20998
imp 20999 89
+ 7854 20994
= 17 21001
imp 21002 89
all 21003
imp 21004 89
imp 21005 89
imp 21000 21006
imp 21007 89
imp 21008 89
imp 8435 21009
imp 21010 89
imp 21011 89
imp 266 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
* 3748 385
s 21021
+ 21022 1
= 21023 7978
imp 21024 89
all 21025
imp 21026 89
+ 7983 21021
= 17 21028
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 21027 21033
imp 21034 89
imp 21035 89
imp 8466 21036
imp 21037 89
imp 21038 89
imp 266 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
= 127 259
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
imp 257 21052
imp 21053 89
= 278 1662
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
imp 1661 21059
imp 21060 89
imp 9316 21061
imp 8432 21062
all 21063
all 21064
= 127 21001
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 21000 21070
imp 21071 89
imp 21072 89
imp 21065 21073
imp 21074 89
imp 21075 89
imp 21054 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
spec 21045 5 3729
spec 21079 1 3729
* 51 142
s 21084
= 7 21085
imp 21086 89
all 21087
imp 21088 89
* 1 21085
+ 21090 5
= 278 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21089 21096
imp 21097 89
imp 21098 9781
imp 8013 21099
spec 20944 0 3729
spec 21100 51 21101
spec 460 278 3729
mp 7884 21102 21103
mp 10601 21104 3729
mp 266 3729 21105
= 5 385
imp 21107 89
* 1570 278
s 21109
= 1657 21110
imp 21111 89
all 21112
imp 21113 89
* 1 21110
+ 21115 1655
= 722 21116
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
imp 21114 21121
imp 21122 89
+ 1570 1
= 21124 3748
imp 21125 89
all 21126
imp 21127 89
+ 412 1
= 21129 4135
imp 21130 89
all 21131
imp 21132 89
= 7 10618
imp 21134 89
all 21135
imp 21136 89
+ 10623 5
= 385 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21137 21143
imp 21144 89
= 7 414
imp 21146 89
all 21147
imp 21148 89
+ 419 5
= 278 21150
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
imp 21149 21155
imp 21156 89
imp 21145 21157
imp 21133 21158
imp 905 20941
imp 8463 21160
all 21161
spec 21162 6 3729
spec 21159 58 21163
= 21129 6
imp 21165 89
all 21166
imp 21167 89
imp 9491 21168
spec 190 6 3729
spec 21169 385 21170
mp 4935 21171 3729
mp 21128 21164 21172
= 9436 10618
imp 21174 89
all 21175
imp 21176 89
+ 10623 5061
= 385 21178
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 21177 21183
imp 21184 89
imp 10785 21185
imp 17098 21186
* 1570 385
s 21188
= 1657 21189
imp 21190 89
all 21191
imp 21192 89
* 1 21189
+ 21194 1655
= 288 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21193 21200
imp 21201 89
imp 905 21202
imp 8406 21203
all 21204
spec 21205 5 3729
spec 21187 1 21206
mp 4935 21207 3729
all 21162
= 184 4420
imp 21210 89
all 21211
imp 21212 89
imp 21213 1759
all 21214
all 21215
= 872 4135
imp 21217 89
all 21218
imp 21219 89
imp 831 10785
imp 21220 21221
imp 21216 21222
= 184 5339
imp 21224 89
all 21225
imp 21226 89
* 183 293
s 21228
= 7 21229
imp 21230 89
all 21231
imp 21232 89
* 1 21229
+ 21234 5
= 306 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21233 21240
imp 21241 89
imp 21242 905
imp 21227 21243
all 21244
all 21245
imp 20941 905
imp 8463 21247
imp 21246 21248
all 21249
* 183 306
s 21251
= 7 21252
imp 21253 89
all 21254
imp 21255 89
* 1 21252
+ 21257 5
= 309 21258
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 21256 21263
imp 21264 89
imp 21265 1758
imp 721 21266
all 21267
all 21268
imp 737 1758
imp 1766 21270
imp 21269 21271
all 21272
all 21273
* 183 309
s 21275
= 7 21276
imp 21277 89
all 21278
imp 21279 89
* 1 21276
+ 21281 5
= 946 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 21280 21287
imp 21288 89
= 306 730
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 728 21294
imp 21295 89
imp 21289 21296
imp 721 21297
all 21298
all 21299
= 288 850
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 848 21305
imp 21306 89
imp 21307 21242
imp 1766 21308
imp 21300 21309
all 21310
all 21311
all 21312
* 183 946
s 21314
= 7 21315
imp 21316 89
all 21317
imp 21318 89
* 1 21315
+ 21320 5
= 958 21321
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
imp 21319 21326
imp 21327 89
imp 21328 737
imp 721 21329
all 21330
all 21331
imp 1773 21265
imp 1766 21333
imp 21332 21334
all 21335
all 21336
all 21337
all 21338
= 961 1751
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
imp 1749 21344
imp 21345 89
imp 21346 737
imp 721 21347
all 21348
all 21349
= 946 730
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 728 21355
imp 21356 89
imp 1773 21357
imp 1766 21358
imp 21350 21359
all 21360
all 21361
all 21362
all 21363
all 21364
spec 1782 278 3729
spec 21365 142 21366
spec 21339 127 21367
spec 21313 17 21368
spec 21274 3429 21369
spec 21250 5 21370
spec 21223 1 21371
mp 21209 21372 3729
mp 20227 21373 3729
mp 556 21374 3729
mp 20941 21208 21375
mp 21123 21173 21376
intro 21377
= 25 288
imp 21379 89
all 21380
imp 21381 89
imp 2011 9491
imp 136 21383
spec 225 5 3729
spec 21384 385 21385
spec 15306 385 15307
mp 20227 21387 3729
mp 21382 21386 21388
mp 21108 21389 3729
mp 4935 21378 21390
mp 1669 3729 21391
intro 21392
s 14209
+ 21394 1
* 6788 142
s 21396
= 21395 21397
imp 21398 89
all 21399
imp 21400 89
* 1 21397
+ 21402 14209
= 278 21403
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
imp 21401 21408
imp 21409 89
subst 403 5 385 3729 7721
+ 4137 1
* 8551 142
s 21413
= 21412 21414
imp 21415 89
all 21416
imp 21417 89
* 1 21414
+ 21419 4136
= 278 21420
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
imp 21418 21425
imp 21426 89
* 3748 127
s 21428
= 7 21429
imp 21430 89
all 21431
imp 21432 89
* 1 21429
+ 21434 5
= 142 21435
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 21433 21440
imp 21441 89
= 5708 21429
imp 21443 89
all 21444
imp 21445 89
+ 21434 385
= 142 21447
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
imp 21446 21452
imp 21453 89
* 4135 142
s 21455
= 4907 21456
imp 21457 89
all 21458
imp 21459 89
* 1 21456
+ 21461 288
= 278 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 21460 21467
imp 21468 89
= 7 21456
imp 21470 89
all 21471
imp 21472 89
+ 21461 5
= 278 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
imp 21481 5154
imp 21469 21482
* 4260 278
s 21484
= 184 21485
imp 21486 89
all 21487
imp 21488 89
* 1 21485
+ 21490 17
= 722 21491
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
imp 21489 21496
imp 21497 89
= 7 21485
imp 21499 89
all 21500
imp 21501 89
+ 21490 5
= 722 21503
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 21502 21508
imp 21509 89
imp 21510 119
imp 21498 21511
all 21512
spec 10789 385 10803
spec 21513 722 21514
spec 21483 1 21515
* 3748 278
s 21517
= 5708 21518
imp 21519 89
all 21520
imp 21521 89
* 1 21518
+ 21523 385
= 722 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 21522 21529
imp 21530 89
= 4907 3748
imp 21532 89
all 21533
imp 21534 89
= 4939 4135
imp 21536 89
all 21537
imp 21538 89
* 4135 722
s 21540
= 7 21541
imp 21542 89
all 21543
imp 21544 89
* 1 21541
+ 21546 5
= 385 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
imp 21545 21552
imp 21553 89
imp 21554 21481
imp 21539 21555
spec 21162 385 3729
spec 21556 722 21557
mp 21535 21558 5704
mp 21531 21559 3729
mp 21454 21516 21560
= 184 650
imp 21562 89
all 21563
imp 21564 89
* 1 650
+ 21566 17
= 278 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21565 21572
imp 21573 89
subst 21574 5 385 3729 3729
mp 21442 21561 21575
subst 21427 722 1 21576 3729
subst 21410 385 5 21411 21577
mp 1669 3729 21578
intro 21579
mp 21108 21393 21580
intro 21581
dne 21582
intro 21583
intro 21584
gen 21585
gen 21586
mp 20901 3729 21587
mp 20916 21588 3729
intro 21589
mp 20919 21106 21590
intro 21591
mp 20922 21083 21592
intro 21593
mp 21081 21082 21594
intro 21595
intro 21596
mp 20945 3729 3729
intro 21598
intro 21599
mp 20947 3729 21600
intro 21601
dne 21602
mp 20945 21597 21603
intro 21604
mp 20916 3729 3729
intro 21606
intro 21607
mp 20947 3729 21608
intro 21609
dne 21610
mp 20916 21605 21611
intro 21612
mp 20948 21613 3729
mp 21047 3729 21614
intro 21615
gen 21616
mp 20950 3729 21617
intro 21618
dne 21619
mp 21020 3729 21620
intro 21621
gen 21622
mp 20953 20993 21623
intro 21624
dne 21625
intro 21626
mp 886 3729 3729
intro 21628
intro 21629
mp 1674 3729 21630
intro 21631
dne 21632
mp 886 21627 21633
intro 21634
mp 1673 3729 3729
intro 21636
intro 21637
mp 1674 3729 21638
intro 21639
dne 21640
mp 1673 21635 21641
intro 21642
mp 1675 3729 3729
intro 21644
intro 21645
mp 1677 3729 21646
intro 21647
dne 21648
mp 1675 21643 21649
intro 21650
mp 1677 3729 9734
intro 21652
dne 21653
mp 266 21651 21654
intro 21655
mp 1678 21656 3729
mp 20928 3729 21657
intro 21658
gen 21659
mp 1680 3729 21660
intro 21661
dne 21662
mp 20898 3729 21663
intro 21664
gen 21665
mp 1683 3729 21666
intro 21667
dne 21668
intro 21669
gen 21670
gen 21671
mp 1824 20871 21672
intro 21673
= 7 10660
imp 21675 89
all 21676
imp 21677 89
+ 10665 5
= 288 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 21678 21684
imp 21685 89
imp 21686 89
all 21687
imp 1758 89
all 21689
imp 21690 89
= 306 549
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 538 21696
imp 21697 89
imp 21698 89
all 21699
imp 21700 89
all 21701
spec 566 722 3729
spec 21702 278 21703
spec 21691 5 21704
* 340 288
s 21706
= 7 21707
imp 21708 89
all 21709
imp 21710 89
* 1 21707
+ 21712 5
= 293 21713
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
imp 21711 21718
imp 21719 89
* 340 722
s 21721
= 184 21722
imp 21723 89
all 21724
imp 21725 89
* 1 21722
+ 21727 17
= 385 21728
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
imp 21726 21733
imp 21734 89
= 7 21722
imp 21736 89
all 21737
imp 21738 89
+ 21727 5
= 385 21740
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
imp 21739 21745
imp 21746 89
imp 21747 119
imp 21735 21748
* 770 385
s 21750
= 184 21751
imp 21752 89
all 21753
imp 21754 89
* 1 21751
+ 21756 17
= 288 21757
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
imp 21755 21762
imp 21763 89
= 7 21751
imp 21765 89
all 21766
imp 21767 89
+ 21756 5
= 288 21769
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 21768 21774
imp 21775 89
imp 21776 119
imp 21764 21777
all 21778
* 271 288
s 21780
= 184 21781
imp 21782 89
all 21783
imp 21784 89
* 1 21781
+ 21786 17
= 293 21787
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 21785 21792
imp 21793 89
= 7 21781
imp 21795 89
all 21796
imp 21797 89
+ 21786 5
= 293 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21798 21804
imp 21805 89
imp 21806 119
imp 21794 21807
all 21808
all 21809
= 306 280
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 277 21815
imp 21816 89
= 306 824
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 823 21822
imp 21823 89
imp 21824 119
imp 21817 21825
all 21826
all 21827
all 21828
spec 837 278 3729
spec 21829 142 21830
spec 21810 17 21831
spec 21779 1 21832
spec 21749 5 21833
imp 21720 21747
imp 1152 21835
imp 890 21243
all 21837
spec 21838 17 3729
spec 21836 1 21839
mp 3068 21840 3729
mp 21686 21841 3729
mp 9435 21834 21842
mp 9625 21843 3729
subst 21720 1 5 21844 3729
mp 10673 3729 21845
intro 21846
gen 21847
mp 21688 21705 21848
intro 21849
dne 21850
intro 21851
intro 21852
intro 21853
gen 21854
gen 21855
gen 21856
gen 21857
gen 21858
gen 21859
gen 21860
mp 1783 21674 21861
intro 21862
= 51 259
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 257 21868
imp 21869 89
= 51 549
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 538 21875
imp 21876 89
= 51 1662
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
imp 1661 21882
imp 21883 89
imp 21877 21884
imp 1728 21885
all 21886
all 21887
imp 21870 89
imp 21888 21889
imp 21890 89
imp 21891 89
imp 21870 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
spec 1741 51 3729
s 7549
= 232 21899
imp 21900 89
all 21901
imp 21902 89
* 1 21899
+ 21904 51
= 51 21905
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
imp 21903 21910
imp 21911 89
* 183 51
s 21913
= 7 21914
imp 21915 89
all 21916
imp 21917 89
* 1 21914
+ 21919 5
= 51 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21918 21925
imp 21926 89
* 1570 51
s 21928
= 1657 21929
imp 21930 89
all 21931
imp 21932 89
* 1 21929
+ 21934 1655
= 51 21935
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
imp 21933 21940
imp 21941 89
imp 21927 21942
imp 1728 21943
all 21944
all 21945
imp 21912 89
imp 21946 21947
imp 21948 89
imp 21949 89
imp 21912 21950
imp 21951 89
spec 21895 51 3729
+ 231 0
= 21954 21899
spec 21901 0 3729
= 21954 1
= 1 21899
= 21899 1
= 21899 208
refl 21899
law 21961
subst 21960 7549 51 7580 21962
subst 21959 231 5814 5863 21963
subst 21958 21899 5814 21964 21962
+ 5814 0
add0 5814
law 21967
= 21954 14457
refl 21954
law 21970
subst 21969 231 5814 5863 21971
subst 21957 21966 5814 21968 21972
subst 21957 5814 21899 21965 21973
mp 21955 21956 21974
intro 21975
mp 21903 3729 21976
* 0 21899
+ 21978 51
= 51 21979
spec 21907 0 3729
= 1 21979
= 21979 1
+ 0 51
spec 3 51 3729
= 21979 5872
= 21978 1
* 0 5814
spec 49 5814 3729
= 21978 48
refl 21978
law 21991
subst 21990 21899 5814 21964 21992
subst 21987 21988 0 21989 21993
refl 21979
law 21995
subst 21986 21978 0 21994 21996
subst 21983 21984 51 21985 21997
subst 21982 21979 51 21998 21996
mp 21980 21981 21999
intro 22000
mp 21909 21977 22001
intro 22002
mp 21912 3729 22003
= 184 17
imp 22005 89
all 22006
imp 22007 89
spec 196 5 3729
= 2 17
imp 22010 89
all 22011
imp 22012 89
= 872 0
imp 22014 89
all 22015
imp 22016 89
imp 112 9491
imp 22017 22018
spec 9504 0 9505
spec 22019 5 22020
mp 1728 22021 3729
spec 112 5 3729
mp 22013 22022 22023
mp 22008 22009 22024
intro 22025
dne 22026
intro 22027
intro 22028
gen 22029
gen 22030
mp 21946 3729 22031
mp 21912 22032 22003
intro 22033
mp 21949 22004 22034
intro 22035
mp 21952 21953 22036
intro 22037
mp 21897 21898 22038
intro 22039
mp 1743 21863 22040
intro 22041
+ 961 977
= 1233 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
+ 958 1245
= 22055 1248
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
+ 958 1247
= 1262 22064
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
imp 1261 22072
imp 22073 89
imp 22074 89
imp 1259 22075
imp 22076 89
imp 22077 89
imp 22063 22078
imp 22079 89
imp 22080 89
imp 22054 22081
imp 22082 89
imp 22083 89
imp 1232 22084
imp 22085 89
imp 22086 1297
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
imp 22091 403
imp 22091 89
imp 22093 241
imp 22094 89
imp 22092 22095
imp 22096 89
imp 22097 428
imp 22098 89
imp 22099 89
imp 287 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
imp 393 22108
all 22109
imp 22110 89
imp 1524 22111
imp 22112 89
imp 22113 89
imp 266 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22091 241
imp 22093 206
imp 22124 89
imp 22123 22125
imp 22126 89
imp 22127 1372
imp 22128 89
imp 22129 89
imp 287 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 393 22138
all 22139
imp 22140 89
imp 1550 22141
imp 22142 89
imp 22143 89
imp 1352 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 890 20416
all 22153
all 22154
imp 22155 1590
imp 22156 89
imp 22157 89
imp 266 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
imp 22166 1611
imp 22167 89
imp 22168 89
imp 1566 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 22152 22177
imp 22122 22178
all 22179
all 22180
imp 219 22181
all 22182
imp 249 22183
spec 1630 5 3729
spec 22184 1 22185
intro 22186
intro 22187
gen 22188
gen 22189
mp 1724 22042 22190
intro 22191
imp 2086 89
all 22193
imp 22194 89
imp 1505 22195
all 22196
imp 2419 89
all 22198
imp 22199 89
ind 1505
spec 22198 0 3729
imp 2380 397
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 22207 241
imp 22207 89
imp 22209 206
imp 22210 89
imp 22208 22211
imp 22212 89
imp 22213 1372
imp 22214 89
imp 22215 89
imp 287 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
imp 270 22224
all 22225
imp 22226 89
imp 1352 22227
imp 22228 89
imp 22229 89
imp 1352 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
+ 958 310
= 308 22239
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
+ 946 323
= 22251 326
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
= 361 11442
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
imp 22266 89
imp 359 22267
imp 22268 89
imp 22269 89
imp 348 22270
imp 22271 89
imp 22272 89
imp 22259 22273
imp 22274 89
imp 22275 89
imp 22250 22276
imp 22277 89
imp 22278 89
imp 304 22279
imp 22280 89
imp 22281 397
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 241
imp 22286 89
imp 22288 206
imp 22289 89
imp 22287 22290
imp 22291 89
imp 22292 1372
imp 22293 89
imp 22294 89
imp 287 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
imp 270 22303
all 22304
imp 22305 89
imp 1352 22306
imp 22307 89
imp 22308 89
imp 1352 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
all 22315
imp 22316 89
all 22317
spec 1399 17 3729
spec 22318 5 22319
spec 22238 1 22320
mp 1397 22202 22321
intro 22322
mp 22200 22201 22323
imp 6847 1453
imp 22325 89
imp 22326 89
imp 1352 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 1435 89
all 22339
imp 1998 89
imp 703 22341
imp 22342 89
+ 161 2815
= 22344 3043
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
imp 9122 22352
imp 22353 89
imp 22354 89
imp 22343 22355
imp 22356 89
imp 22357 89
imp 9117 22358
imp 22359 89
imp 22360 89
imp 9107 22361
imp 22362 89
imp 22363 89
imp 6741 22364
imp 22365 89
imp 22366 3099
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 22340 89
= 0 51
imp 22371 22374
imp 22372 17270
imp 22376 89
imp 22375 22377
imp 22378 89
spec 22339 0 3729
mp 22371 3729 3729
intro 22381
dne 22382
intro 22383
mp 22375 3729 22384
mp 22376 22385 17285
intro 22386
mp 22379 22380 22387
intro 22388
mp 22373 3729 22389
intro 22390
= 51 51
imp 22371 22392
= 51 0
imp 22372 22394
imp 22395 89
imp 22393 22396
imp 22397 89
spec 22339 51 3729
refl 51
law 22400
intro 22401
mp 22393 3729 22402
mp 22395 22403 22384
intro 22404
mp 22398 22399 22405
intro 22406
mp 22373 3729 22407
intro 22408
mp 22372 22391 22409
intro 22410
dne 22411
imp 10658 2189
all 22413
imp 22414 89
imp 20242 22415
imp 22416 89
imp 22417 89
imp 1352 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
spec 22427 8 3729
= 2245 1511
imp 22431 89
all 22432
imp 22433 89
+ 1516 278
= 17 22435
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
imp 22434 22440
imp 22441 89
imp 22442 2192
imp 22443 89
imp 22444 89
imp 1352 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
+ 278 127
s 22454
+ 22455 1
= 22456 11782
imp 22457 89
all 22458
imp 22459 89
+ 11787 22454
= 17 22461
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
imp 22460 22466
imp 22467 89
imp 22468 22415
imp 22469 89
imp 22470 89
imp 1352 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 2296 22479
imp 22453 22480
= 1438 7849
imp 22482 89
all 22483
imp 22484 89
+ 7854 1436
= 17 22486
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
imp 22485 22491
imp 22492 89
imp 7866 19290
all 22494
imp 22495 89
imp 22493 22496
imp 22497 89
imp 22498 89
imp 1352 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
imp 19309 22507
imp 19304 22508
all 22509
imp 941 19338
all 22511
imp 22512 89
imp 937 22513
imp 22514 89
imp 22515 89
imp 1352 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 1195 19338
all 22525
imp 22526 89
imp 1450 22527
imp 22528 89
imp 22529 89
imp 1352 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
imp 2394 22538
imp 22524 22539
all 22540
all 22541
imp 4512 1036
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 22547 241
imp 22547 89
imp 22549 206
imp 22550 89
imp 22548 22551
imp 22552 89
imp 22553 1372
imp 22554 89
imp 22555 89
imp 287 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 941 22564
all 22565
imp 22566 89
imp 937 22567
imp 22568 89
imp 22569 89
imp 1352 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
imp 1285 1160
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 241
imp 22583 89
imp 22585 206
imp 22586 89
imp 22584 22587
imp 22588 89
imp 1195 22564
all 22590
imp 22591 89
imp 1450 22592
imp 22593 89
imp 22594 89
imp 1352 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 22589 22603
imp 22578 22604
all 22605
all 22606
all 22607
+ 4647 962
= 960 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
+ 3955 975
= 22621 978
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
= 1001 3956
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
imp 1000 22637
imp 22638 89
imp 22639 89
imp 993 22640
imp 22641 89
imp 22642 89
imp 22629 22643
imp 22644 89
imp 22645 89
imp 22620 22646
imp 22647 89
imp 22648 89
imp 957 22649
imp 22650 89
imp 22651 1036
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 241
imp 22656 89
imp 22658 206
imp 22659 89
imp 22657 22660
imp 22661 89
imp 22662 1372
imp 22663 89
imp 22664 89
imp 287 22665
imp 22666 89
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 941 22673
all 22674
imp 22675 89
imp 937 22676
imp 22677 89
imp 22678 89
imp 1352 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
+ 961 1090
= 1089 22688
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
+ 958 1103
= 22700 1106
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
+ 958 1105
= 1125 22709
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 1124 22717
imp 22718 89
imp 22719 89
imp 1121 22720
imp 22721 89
imp 22722 89
imp 22708 22723
imp 22724 89
imp 22725 89
imp 22699 22726
imp 22727 89
imp 22728 89
imp 1087 22729
imp 22730 89
imp 22731 1160
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 22736 241
imp 22736 89
imp 22738 206
imp 22739 89
imp 22737 22740
imp 22741 89
imp 1195 22673
all 22743
imp 22744 89
imp 1450 22745
imp 22746 89
imp 22747 89
imp 1352 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 22742 22756
imp 22687 22757
all 22758
all 22759
all 22760
all 22761
spec 1471 278 3729
spec 22762 142 22763
spec 22608 127 22764
spec 22542 17 22765
spec 22510 5 22766
spec 22481 1 22767
mp 1430 22768 3729
mp 1435 22769 3729
mp 1464 22430 22770
intro 22771
mp 22429 3729 22772
intro 22773
gen 22774
mp 22340 22412 22775
intro 22776
dne 22777
mp 22338 3729 22778
intro 22779
gen 22780
mp 1504 3729 22781
intro 22782
dne 22783
intro 22784
gen 22785
mp 22197 22324 22786
gen 22787
gen 22788
gen 22789
mp 1509 22192 22790
intro 22791
s 18505
+ 22793 1
= 22794 11782
imp 22795 89
all 22796
imp 22797 89
+ 11787 18505
= 17 22799
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
imp 22798 22804
imp 22805 89
imp 22806 22415
imp 22807 89
imp 22808 89
imp 1352 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
s 18565
+ 22818 1
= 22819 7849
imp 22820 89
all 22821
imp 22822 89
+ 7854 18565
= 17 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
imp 22823 22829
imp 22830 89
imp 22831 22496
imp 22832 89
imp 22833 89
imp 1352 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
imp 8432 20942
all 22843
all 22844
imp 22845 89
imp 22831 22846
imp 22847 89
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
all 22852
imp 8463 20954
all 22854
all 22855
imp 22856 89
imp 8478 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
spec 919 340 20991
spec 22865 18449 22866
+ 385 722
s 22868
+ 22869 1
= 22870 7978
imp 22871 89
all 22872
imp 22873 89
+ 7983 22868
= 17 22875
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
imp 22874 22880
imp 22881 89
imp 7995 19338
all 22883
imp 22884 89
imp 22882 22885
imp 22886 89
imp 22887 89
imp 1352 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
+ 288 385
s 22897
+ 22898 1
= 22899 8553
imp 22900 89
all 22901
imp 22902 89
+ 8558 22897
= 17 22904
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
imp 22903 22909
imp 22910 89
imp 8570 19411
all 22912
imp 22913 89
imp 22911 22914
imp 22915 89
imp 22916 89
imp 1352 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
= 127 1345
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
imp 1344 22930
imp 22931 89
= 127 22875
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
imp 22874 22937
imp 22938 89
= 722 1364
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
imp 1363 22944
imp 22945 89
imp 22946 89
imp 19327 22947
imp 22948 89
imp 22949 89
imp 9819 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 7995 22958
all 22959
imp 22960 89
imp 22939 22961
imp 22962 89
imp 22963 89
imp 22932 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
spec 22923 5 3729
spec 22967 1 3729
imp 8685 21099
spec 22844 0 3729
spec 22972 0 22973
spec 460 722 3729
mp 8013 22974 22975
mp 19564 22976 3729
mp 1352 3729 22977
mp 22831 3729 3729
imp 2212 89
imp 19279 19577
imp 22981 89
imp 22982 89
imp 10616 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 19327 19611
imp 22991 89
imp 22992 89
imp 10673 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
imp 1293 23001
spec 23002 1 3729
mp 356 23003 3729
* 340 278
s 23005
= 184 23006
imp 23007 89
all 23008
imp 23009 89
* 1 23006
+ 23011 17
= 722 23012
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 23010 23017
imp 23018 89
= 2245 961
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
imp 2244 23024
imp 23025 89
+ 2255 3540
= 23027 3544
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
imp 3891 23035
imp 23036 89
imp 23037 89
imp 23026 23038
imp 23039 89
imp 23040 89
imp 3877 23041
imp 23042 89
imp 23043 89
imp 3867 23044
imp 23045 89
imp 23046 89
imp 3852 23047
imp 23048 89
= 2245 958
imp 23050 89
all 23051
imp 23052 89
imp 23053 3577
imp 23054 89
imp 23055 89
imp 23049 23056
imp 23057 89
imp 23058 89
all 23059
imp 23060 89
imp 23061 241
imp 23061 89
imp 23063 206
imp 23064 89
imp 23062 23065
imp 23066 89
* 1794 278
s 23068
= 1359 23069
imp 23070 89
all 23071
imp 23072 89
* 1 23069
+ 23074 18
= 722 23075
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 23073 23080
imp 23081 89
imp 23082 89
imp 23067 23083
imp 23084 89
imp 23085 89
imp 23019 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
* 770 722
s 23095
= 184 23096
imp 23097 89
all 23098
imp 23099 89
* 1 23096
+ 23101 17
= 385 23102
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
imp 23100 23107
imp 23108 89
= 5263 2104
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 6950 23114
imp 23115 89
+ 10119 3853
= 23117 3856
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
imp 4489 23125
imp 23126 89
imp 23127 89
imp 23116 23128
imp 23129 89
imp 23130 89
imp 4475 23131
imp 23132 89
imp 23133 89
imp 4465 23134
imp 23135 89
imp 23136 89
imp 4450 23137
imp 23138 89
= 5263 961
imp 23140 89
all 23141
imp 23142 89
imp 23143 3889
imp 23144 89
imp 23145 89
imp 23139 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
imp 23151 241
imp 23151 89
imp 23153 206
imp 23154 89
imp 23152 23155
imp 23156 89
* 1175 722
s 23158
= 1359 23159
imp 23160 89
all 23161
imp 23162 89
* 1 23159
+ 23164 18
= 385 23165
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 23163 23170
imp 23171 89
imp 23172 89
imp 23157 23173
imp 23174 89
imp 23175 89
imp 23109 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
= 872 23006
imp 23185 89
all 23186
imp 23187 89
+ 23011 127
= 722 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 23188 23194
imp 23195 89
s 150
+ 23197 1
= 23198 23069
imp 23199 89
all 23200
imp 23201 89
+ 23074 150
= 722 23203
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
imp 23202 23208
imp 23209 89
imp 23210 89
imp 23067 23211
imp 23212 89
imp 23213 89
imp 23196 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
spec 23182 5 3729
spec 23217 1 3729
= 872 4260
imp 23222 89
all 23223
imp 23224 89
= 341 4420
imp 23226 89
all 23227
imp 23228 89
* 340 385
s 23230
= 7 23231
imp 23232 89
all 23233
imp 23234 89
* 1 23231
+ 23236 5
= 288 23237
imp 23238 89
all 23239
imp 23240 89
imp 23241 89
imp 23235 23242
imp 23243 89
= 7 23006
imp 23245 89
all 23246
imp 23247 89
+ 23011 5
= 722 23249
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
imp 23248 23254
imp 23255 89
imp 23244 23256
imp 23229 23257
imp 21227 1759
all 23259
spec 23260 17 3729
spec 23258 5 23261
mp 23225 23262 3729
mp 10616 23263 3729
mp 287 3729 23264
mp 19279 3729 3729
= 21129 4260
imp 23267 89
all 23268
imp 23269 89
= 12213 4420
imp 23271 89
all 23272
imp 23273 89
* 1794 385
s 23275
= 7 23276
imp 23277 89
all 23278
imp 23279 89
* 1 23276
+ 23281 5
= 288 23282
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 23280 23287
imp 23288 89
= 7 23069
imp 23290 89
all 23291
imp 23292 89
+ 23074 5
= 722 23294
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
imp 23293 23299
imp 23300 89
imp 23289 23301
imp 23274 23302
spec 23260 183 3729
spec 23303 8 23304
= 12213 6
imp 23306 89
all 23307
imp 23308 89
imp 9501 23309
spec 190 183 3729
spec 23310 293 23311
mp 8744 23312 3729
mp 23270 23305 23313
mp 19576 23314 3729
mp 1371 23266 23315
intro 23316
mp 19281 23265 23317
intro 23318
mp 19284 23221 23319
intro 23320
mp 23219 23220 23321
intro 23322
intro 23323
mp 19576 3729 3729
intro 23325
intro 23326
mp 22981 3729 23327
intro 23328
dne 23329
mp 19576 23324 23330
intro 23331
intro 23266
intro 23333
mp 22981 3729 23334
intro 23335
dne 23336
mp 19279 23332 23337
intro 23338
mp 22982 3729 3729
intro 23340
intro 23341
mp 22984 3729 23342
intro 23343
dne 23344
mp 22982 23339 23345
intro 23346
mp 10616 3729 3729
intro 23348
intro 23349
mp 22984 3729 23350
intro 23351
dne 23352
mp 10616 23347 23353
intro 23354
mp 22985 23355 3729
mp 23184 3729 23356
intro 23357
gen 23358
mp 22987 3729 23359
intro 23360
dne 23361
mp 23094 3729 23362
intro 23363
gen 23364
mp 22990 23004 23365
intro 23366
dne 23367
intro 23368
= 8 288
imp 23370 89
all 23371
imp 23372 89
spec 225 1 3729
spec 224 385 23374
spec 488 1 3729
spec 487 385 23376
mp 7866 23377 3729
mp 23373 23375 23378
mp 22980 23379 3729
mp 356 23369 23380
mp 19290 3729 23381
intro 23382
= 1359 9438
imp 23384 89
all 23385
imp 23386 89
+ 9443 18
= 722 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23387 23393
imp 23394 89
imp 23395 89
imp 19327 23396
imp 23397 89
imp 23398 89
imp 9625 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
subst 243 1 385 3729 7787
* 4135 127
s 23409
= 4907 23410
imp 23411 89
all 23412
imp 23413 89
* 1 23410
+ 23415 288
= 142 23416
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 23414 23421
imp 23422 89
+ 4260 1
= 23424 946
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
imp 6478 23429
imp 23430 89
+ 15575 959
= 23432 963
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 2141 23440
imp 23441 89
imp 23442 89
imp 23431 23443
imp 23444 89
imp 23445 89
imp 2127 23446
imp 23447 89
imp 23448 89
imp 2117 23449
imp 23450 89
imp 23451 89
imp 2101 23452
imp 23453 89
= 23424 309
imp 23455 89
all 23456
imp 23457 89
imp 23458 998
imp 23459 89
imp 23460 89
imp 23454 23461
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 23466 241
imp 23466 89
imp 23468 206
imp 23469 89
imp 23467 23470
imp 23471 89
+ 288 5
s 23473
+ 23474 1
* 8551 127
s 23476
= 23475 23477
imp 23478 89
all 23479
imp 23480 89
* 1 23477
+ 23482 23473
= 142 23483
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 23481 23488
imp 23489 89
imp 23490 89
imp 23472 23491
imp 23492 89
imp 23493 89
imp 23423 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
* 4260 142
s 23500
= 184 23501
imp 23502 89
all 23503
imp 23504 89
* 1 23501
+ 23506 17
= 278 23507
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
imp 23505 23512
imp 23513 89
+ 4420 1
= 23515 958
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 6500 23520
imp 23521 89
+ 15694 2102
= 23523 2106
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 3579 23531
imp 23532 89
imp 23533 89
imp 23522 23534
imp 23535 89
imp 23536 89
imp 3565 23537
imp 23538 89
imp 23539 89
imp 3555 23540
imp 23541 89
imp 23542 89
imp 3539 23543
imp 23544 89
= 23515 946
imp 23546 89
all 23547
imp 23548 89
imp 23549 2139
imp 23550 89
imp 23551 89
imp 23545 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
imp 23557 241
imp 23557 89
imp 23559 206
imp 23560 89
imp 23558 23561
imp 23562 89
* 5264 142
s 23564
= 1359 23565
imp 23566 89
all 23567
imp 23568 89
* 1 23565
+ 23570 18
= 278 23571
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 23569 23576
imp 23577 89
imp 23578 89
imp 23563 23579
imp 23580 89
imp 23581 89
imp 23514 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
spec 23588 722 3729
s 8022
= 5708 23590
imp 23591 89
all 23592
imp 23593 89
* 1 23590
+ 23595 385
= 127 23596
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
imp 23594 23601
imp 23602 89
= 278 51
imp 10495 23604
imp 10497 13124
imp 23606 89
imp 23605 23607
imp 23608 89
* 7976 17
s 23610
= 22870 23611
imp 23612 89
all 23613
imp 23614 89
* 1 23611
+ 23616 22868
= 127 23617
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 23615 23622
imp 23623 89
imp 23624 89
imp 23609 23625
imp 23626 89
imp 23627 89
imp 23603 23628
imp 23629 89
spec 23497 278 3729
* 3748 142
s 23632
= 5708 23633
imp 23634 89
all 23635
imp 23636 89
* 1 23633
+ 23638 385
= 278 23639
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 23637 23644
imp 23645 89
* 4135 278
s 23647
= 7 23648
imp 23649 89
all 23650
imp 23651 89
* 1 23648
+ 23653 5
= 722 23654
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
imp 23652 23659
imp 23660 89
= 7 23410
imp 23662 89
all 23663
imp 23664 89
+ 23415 5
= 142 23666
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 23665 23671
imp 23672 89
imp 23661 23673
imp 21539 23674
imp 737 1773
imp 8463 23676
all 23677
spec 23678 385 3729
spec 23675 722 23679
mp 21535 23680 5704
mp 23646 23681 3729
mp 23603 3729 23682
mp 23609 3729 3729
mp 23624 23684 3729
intro 23685
mp 23627 23683 23686
intro 23687
mp 23630 23631 23688
intro 23689
mp 23499 23589 23690
intro 23691
subst 23407 385 1 23408 23692
mp 19290 3729 23693
intro 23694
mp 22980 23383 23695
intro 23696
dne 23697
intro 23698
gen 23699
mp 22495 22979 23700
intro 23701
mp 22833 22978 23702
intro 23703
mp 22836 22971 23704
intro 23705
mp 22969 22970 23706
intro 23707
intro 23708
mp 22845 3729 3729
intro 23710
intro 23711
mp 22847 3729 23712
intro 23713
dne 23714
mp 22845 23709 23715
intro 23716
intro 22979
intro 23718
mp 22847 3729 23719
intro 23720
dne 23721
mp 22831 23717 23722
intro 23723
mp 22848 23724 3729
mp 22925 3729 23725
intro 23726
gen 23727
mp 22850 3729 23728
intro 23729
dne 23730
mp 22896 3729 23731
intro 23732
gen 23733
mp 22853 22867 23734
intro 23735
dne 23736
intro 23737
mp 1418 3729 3729
intro 23739
intro 23740
mp 1420 3729 23741
intro 23742
dne 23743
mp 1418 23738 23744
intro 23745
mp 937 3729 3729
intro 23747
intro 23748
mp 1420 3729 23749
intro 23750
dne 23751
mp 937 23746 23752
intro 23753
mp 1421 3729 3729
intro 23755
intro 23756
mp 1423 3729 23757
intro 23758
dne 23759
mp 1421 23754 23760
intro 23761
mp 1423 3729 19249
intro 23763
dne 23764
mp 1352 23762 23765
intro 23766
mp 1424 23767 3729
mp 22842 3729 23768
intro 23769
gen 23770
mp 1426 3729 23771
intro 23772
dne 23773
mp 22817 3729 23774
intro 23775
gen 23776
mp 1429 3729 23777
intro 23778
dne 23779
intro 23780
intro 23781
gen 23782
gen 23783
gen 23784
gen 23785
gen 23786
gen 23787
mp 1472 22792 23788
intro 23789
= 0 1345
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
imp 1344 23795
imp 23796 89
= 0 280
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
imp 277 23802
imp 23803 89
imp 389 89
imp 339 23805
imp 23806 89
+ 360 1088
= 23808 1091
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
imp 23815 89
imp 2254 23816
imp 23817 89
imp 23818 89
imp 23807 23819
imp 23820 89
imp 23821 89
imp 2240 23822
imp 23823 89
imp 23824 89
imp 2230 23825
imp 23826 89
imp 23827 89
imp 2218 23828
imp 23829 89
imp 1118 1122
imp 23831 89
imp 23832 89
imp 23830 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 23838 241
imp 23838 89
imp 23840 206
imp 23841 89
imp 23839 23842
imp 23843 89
= 0 1364
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 1363 23849
imp 23850 89
imp 23851 89
imp 23844 23852
imp 23853 89
imp 23854 89
imp 23804 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
imp 270 23863
all 23864
imp 23865 89
imp 23797 23866
imp 23867 89
imp 23868 89
imp 23797 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
spec 1395 0 3729
* 51 0
s 23876
= 335 23877
imp 23878 89
all 23879
imp 23880 89
* 1 23877
+ 23882 0
= 0 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23881 23888
imp 23889 89
* 271 0
s 23891
= 184 23892
imp 23893 89
all 23894
imp 23895 89
* 1 23892
+ 23897 17
= 0 23898
imp 23899 89
all 23900
imp 23901 89
imp 23902 89
imp 23896 23903
imp 23904 89
* 412 0
s 23906
= 1359 23907
imp 23908 89
all 23909
imp 23910 89
* 1 23907
+ 23912 18
= 0 23913
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 23911 23918
imp 23919 89
imp 23920 89
imp 1435 23921
imp 23922 89
imp 23923 89
imp 23905 23924
imp 23925 89
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
imp 270 23932
all 23933
imp 23934 89
imp 23890 23935
imp 23936 89
imp 23937 89
imp 23890 23938
imp 23939 89
spec 23872 0 3729
spec 460 23876 3729
mp 23881 3729 23942
* 0 23877
+ 23944 0
= 0 23945
spec 23885 0 3729
= 1 23945
= 23945 1
= 23945 14457
= 23944 1
* 0 51
spec 49 51 3729
= 23944 48
= 23877 208
mul0 51
law 23956
refl 23877
law 23958
subst 23955 23876 0 23957 23959
refl 23944
law 23961
subst 23954 23877 51 23960 23962
subst 23951 23952 0 23953 23963
refl 23945
law 23965
subst 23950 23944 0 23964 23966
subst 23949 11519 0 11521 23967
subst 23948 23945 0 23968 23966
mp 23946 23947 23969
intro 23970
mp 23887 23943 23971
intro 23972
mp 23890 3729 23973
spec 196 1 3729
imp 112 201
imp 1728 23976
spec 10711 0 10712
spec 23977 1 23978
mp 270 23979 3729
mp 112 23980 12825
mp 195 23975 23981
intro 23982
dne 23983
intro 23984
gen 23985
mp 23934 23974 23986
intro 23987
mp 23937 23974 23988
intro 23989
mp 23940 23941 23990
intro 23991
mp 23874 23875 23992
intro 23993
gen 23994
gen 23995
gen 23996
mp 1400 23790 23997
intro 23998
imp 3200 89
all 24000
imp 24001 89
imp 1336 24002
all 24003
imp 3284 89
all 24005
imp 24006 89
ind 1336
spec 24005 51 3729
imp 22207 403
imp 22209 241
imp 24011 89
imp 24010 24012
imp 24013 89
imp 24014 428
imp 24015 89
imp 24016 89
imp 287 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
all 24023
imp 24024 89
imp 270 24025
all 24026
imp 24027 89
imp 266 24028
imp 24029 89
imp 24030 89
imp 266 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 22286 403
imp 22288 241
imp 24041 89
imp 24040 24042
imp 24043 89
imp 24044 428
imp 24045 89
imp 24046 89
imp 287 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 270 24055
all 24056
imp 24057 89
imp 266 24058
imp 24059 89
imp 24060 89
imp 266 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
all 24069
spec 455 17 3729
spec 24070 5 24071
spec 24039 1 24072
mp 453 24009 24073
intro 24074
mp 24007 24008 24075
imp 6847 1198
imp 24077 89
imp 24078 89
imp 266 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 1171 89
all 24091
imp 24092 89
= 51 5
imp 22371 24094
imp 22372 22392
imp 24096 89
imp 24095 24097
imp 24098 89
spec 24091 51 3729
mp 24095 3729 22384
mp 24096 24101 22402
intro 24102
mp 24099 24100 24103
intro 24104
mp 24093 3729 24105
intro 24106
imp 22371 18836
imp 22372 8677
imp 24109 89
imp 24108 24110
imp 24111 89
spec 24091 5 3729
mp 24108 3729 18851
mp 24109 24114 22384
intro 24115
mp 24112 24113 24116
intro 24117
mp 24093 3729 24118
intro 24119
mp 22372 24107 24120
intro 24121
dne 24122
imp 10658 3216
all 24124
imp 24125 89
imp 20242 24126
imp 24127 89
imp 24128 89
imp 266 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
spec 24138 59 3729
imp 22442 3219
imp 24142 89
imp 24143 89
imp 266 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
s 2792
+ 24153 1
= 24154 11782
imp 24155 89
all 24156
imp 24157 89
+ 11787 2792
= 17 24159
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 24158 24164
imp 24165 89
imp 24166 24126
imp 24167 89
imp 24168 89
imp 266 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 24174 89
all 24175
imp 24176 89
imp 3235 24177
imp 24152 24178
= 1174 7849
imp 24180 89
all 24181
imp 24182 89
+ 7854 1172
= 17 24184
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
imp 24183 24189
imp 24190 89
imp 7866 10097
all 24192
imp 24193 89
imp 24191 24194
imp 24195 89
imp 24196 89
imp 266 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
imp 24202 89
all 24203
imp 24204 89
imp 10156 24205
imp 10111 24206
all 24207
imp 941 10189
all 24209
imp 24210 89
imp 937 24211
imp 24212 89
imp 24213 89
imp 266 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 1195 10189
all 24223
imp 24224 89
imp 1190 24225
imp 24226 89
imp 24227 89
imp 266 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
imp 3259 24236
imp 24222 24237
all 24238
all 24239
imp 22547 403
imp 22549 241
imp 24242 89
imp 24241 24243
imp 24244 89
imp 24245 428
imp 24246 89
imp 24247 89
imp 287 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 941 24256
all 24257
imp 24258 89
imp 937 24259
imp 24260 89
imp 24261 89
imp 266 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 22583 403
imp 22585 241
imp 24272 89
imp 24271 24273
imp 24274 89
imp 1195 24256
all 24276
imp 24277 89
imp 1190 24278
imp 24279 89
imp 24280 89
imp 266 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24275 24289
imp 24270 24290
all 24291
all 24292
all 24293
imp 22656 403
imp 22658 241
imp 24296 89
imp 24295 24297
imp 24298 89
imp 24299 428
imp 24300 89
imp 24301 89
imp 287 24302
imp 24303 89
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
all 24308
imp 24309 89
imp 941 24310
all 24311
imp 24312 89
imp 937 24313
imp 24314 89
imp 24315 89
imp 266 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 22736 403
imp 22738 241
imp 24326 89
imp 24325 24327
imp 24328 89
imp 1195 24310
all 24330
imp 24331 89
imp 1190 24332
imp 24333 89
imp 24334 89
imp 266 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
imp 24329 24343
imp 24324 24344
all 24345
all 24346
all 24347
all 24348
spec 1216 278 3729
spec 24349 142 24350
spec 24294 127 24351
spec 24240 17 24352
spec 24208 5 24353
spec 24179 1 24354
mp 1072 24355 3729
mp 1171 24356 3729
mp 1209 24141 24357
intro 24358
mp 24140 3729 24359
intro 24360
gen 24361
mp 24092 24123 24362
intro 24363
dne 24364
mp 24090 3729 24365
intro 24366
gen 24367
mp 1335 3729 24368
intro 24369
dne 24370
intro 24371
gen 24372
mp 24004 24076 24373
gen 24374
gen 24375
gen 24376
mp 1340 23999 24377
intro 24378
s 13592
+ 24380 1
= 24381 11782
imp 24382 89
all 24383
imp 24384 89
+ 11787 13592
= 17 24386
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 24385 24391
imp 24392 89
imp 24393 24126
imp 24394 89
imp 24395 89
imp 266 24396
imp 24397 89
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
s 15662
+ 24405 1
= 24406 7849
imp 24407 89
all 24408
imp 24409 89
+ 7854 15662
= 17 24411
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
imp 24410 24416
imp 24417 89
imp 24418 24194
imp 24419 89
imp 24420 89
imp 266 24421
imp 24422 89
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
all 24427
imp 24428 89
imp 24418 22846
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
all 24435
spec 22865 579 22866
s 15681
+ 24438 1
= 24439 7978
imp 24440 89
all 24441
imp 24442 89
+ 7983 15681
= 17 24444
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
imp 24443 24449
imp 24450 89
imp 7995 10189
all 24452
imp 24453 89
imp 24451 24454
imp 24455 89
imp 24456 89
imp 266 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
* 288 385
s 24466
+ 24467 1
= 24468 8553
imp 24469 89
all 24470
imp 24471 89
+ 8558 24466
= 17 24473
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
imp 24472 24478
imp 24479 89
imp 8570 10340
all 24481
imp 24482 89
imp 24480 24483
imp 24484 89
imp 24485 89
imp 266 24486
imp 24487 89
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
= 127 24444
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
imp 24443 24499
imp 24500 89
= 722 420
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
imp 418 24506
imp 24507 89
imp 24508 89
imp 10178 24509
imp 24510 89
imp 24511 89
imp 9819 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 7995 24520
all 24521
imp 24522 89
imp 24501 24523
imp 24524 89
imp 24525 89
imp 21054 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
spec 24492 5 3729
spec 24529 1 3729
spec 22972 51 22973
mp 8013 24534 22975
mp 10601 24535 3729
mp 266 3729 24536
mp 24418 3729 3729
imp 10086 10632
imp 24539 89
imp 24540 89
imp 10616 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
all 24547
imp 10178 10689
imp 24549 89
imp 24550 89
imp 10673 24551
imp 24552 89
imp 24553 89
all 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 1293 24559
spec 24560 1 3729
mp 356 24561 3729
imp 23061 1636
imp 23063 241
imp 24564 89
imp 24563 24565
imp 24566 89
= 411 23069
imp 24568 89
all 24569
imp 24570 89
+ 23074 69
= 722 24572
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
imp 24571 24577
imp 24578 89
imp 24579 89
imp 24567 24580
imp 24581 89
imp 24582 89
imp 23019 24583
imp 24584 89
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
all 24589
imp 24590 89
imp 23151 3034
imp 23153 241
imp 24593 89
imp 24592 24594
imp 24595 89
= 411 23159
imp 24597 89
all 24598
imp 24599 89
+ 23164 69
= 385 24601
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
imp 24600 24606
imp 24607 89
imp 24608 89
imp 24596 24609
imp 24610 89
imp 24611 89
imp 23109 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
s 163
+ 24621 1
= 24622 23069
imp 24623 89
all 24624
imp 24625 89
+ 23074 163
= 722 24627
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
imp 24626 24632
imp 24633 89
imp 24634 89
imp 24567 24635
imp 24636 89
imp 24637 89
imp 23196 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
spec 24618 5 3729
spec 24641 1 3729
mp 10086 3729 3729
spec 23303 59 23304
mp 23270 24647 23313
mp 10631 24648 3729
mp 427 24646 24649
intro 24650
mp 10088 23265 24651
intro 24652
mp 10091 24645 24653
intro 24654
mp 24643 24644 24655
intro 24656
intro 24657
mp 10631 3729 3729
intro 24659
intro 24660
mp 24539 3729 24661
intro 24662
dne 24663
mp 10631 24658 24664
intro 24665
intro 24646
intro 24667
mp 24539 3729 24668
intro 24669
dne 24670
mp 10086 24666 24671
intro 24672
mp 24540 3729 3729
intro 24674
intro 24675
mp 24542 3729 24676
intro 24677
dne 24678
mp 24540 24673 24679
intro 24680
mp 24542 3729 23350
intro 24682
dne 24683
mp 10616 24681 24684
intro 24685
mp 24543 24686 3729
mp 24620 3729 24687
intro 24688
gen 24689
mp 24545 3729 24690
intro 24691
dne 24692
mp 24591 3729 24693
intro 24694
gen 24695
mp 24548 24562 24696
intro 24697
dne 24698
intro 24699
mp 356 24700 23380
mp 10097 3729 24701
intro 24702
= 411 9438
imp 24704 89
all 24705
imp 24706 89
+ 9443 69
= 722 24708
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
imp 24707 24713
imp 24714 89
imp 24715 89
imp 10178 24716
imp 24717 89
imp 24718 89
imp 9625 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 23466 298
imp 23468 241
imp 24729 89
imp 24728 24730
imp 24731 89
s 1088
+ 24733 1
= 24734 23477
imp 24735 89
all 24736
imp 24737 89
+ 23482 1088
= 142 24739
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
imp 24738 24744
imp 24745 89
imp 24746 89
imp 24732 24747
imp 24748 89
imp 24749 89
imp 23423 24750
imp 24751 89
imp 24752 89
all 24753
imp 24754 89
imp 23557 2324
imp 23559 241
imp 24757 89
imp 24756 24758
imp 24759 89
= 411 23565
imp 24761 89
all 24762
imp 24763 89
+ 23570 69
= 278 24765
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
imp 24764 24770
imp 24771 89
imp 24772 89
imp 24760 24773
imp 24774 89
imp 24775 89
imp 23514 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
spec 24782 722 3729
= 278 385
imp 10495 24784
imp 10497 23604
imp 24786 89
imp 24785 24787
imp 24788 89
= 24439 23611
imp 24790 89
all 24791
imp 24792 89
+ 23616 15681
= 127 24794
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24793 24799
imp 24800 89
imp 24801 89
imp 24789 24802
imp 24803 89
imp 24804 89
imp 23603 24805
imp 24806 89
spec 24753 278 3729
mp 24789 3729 3729
mp 24801 24809 3729
intro 24810
mp 24804 23683 24811
intro 24812
mp 24807 24808 24813
intro 24814
mp 24755 24783 24815
intro 24816
subst 24727 385 1 23408 24817
mp 10097 3729 24818
intro 24819
mp 22980 24703 24820
intro 24821
dne 24822
intro 24823
gen 24824
mp 24193 24538 24825
intro 24826
mp 24420 24537 24827
intro 24828
mp 24423 24533 24829
intro 24830
mp 24531 24532 24831
intro 24832
intro 24833
mp 24430 3729 23712
intro 24835
dne 24836
mp 22845 24834 24837
intro 24838
intro 24538
intro 24840
mp 24430 3729 24841
intro 24842
dne 24843
mp 24418 24839 24844
intro 24845
mp 24431 24846 3729
mp 24494 3729 24847
intro 24848
gen 24849
mp 24433 3729 24850
intro 24851
dne 24852
mp 24465 3729 24853
intro 24854
gen 24855
mp 24436 24437 24856
intro 24857
dne 24858
intro 24859
mp 1060 3729 3729
intro 24861
intro 24862
mp 1062 3729 24863
intro 24864
dne 24865
mp 1060 24860 24866
intro 24867
mp 1062 3729 23749
intro 24869
dne 24870
mp 937 24868 24871
intro 24872
mp 1063 3729 3729
intro 24874
intro 24875
mp 1065 3729 24876
intro 24877
dne 24878
mp 1063 24873 24879
intro 24880
mp 1065 3729 9734
intro 24882
dne 24883
mp 266 24881 24884
intro 24885
mp 1066 24886 3729
mp 24429 3729 24887
intro 24888
gen 24889
mp 1068 3729 24890
intro 24891
dne 24892
mp 24404 3729 24893
intro 24894
gen 24895
mp 1071 3729 24896
intro 24897
dne 24898
intro 24899
intro 24900
gen 24901
gen 24902
gen 24903
gen 24904
gen 24905
gen 24906
mp 1217 24379 24907
intro 24908
imp 590 240
imp 352 24910
all 24911
+ 278 17
+ 24913 1
= 24914 5
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 24912 24919
imp 24920 89
imp 24921 89
imp 352 24922
imp 24923 89
imp 24924 89
all 24925
+ 722 127
+ 24927 1
= 24928 5
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 503 24933
imp 24934 89
imp 24935 89
imp 352 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
spec 513 128 3729
spec 24941 5 24942
imp 1758 556
imp 1921 24944
all 24945
all 24946
imp 24947 89
imp 937 24948
imp 24949 89
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
imp 905 857
imp 890 24957
all 24958
all 24959
imp 24960 89
all 24961
= 8 278
imp 24963 89
all 24964
imp 24965 89
imp 24966 240
imp 352 24967
all 24968
imp 1758 857
imp 1921 24970
all 24971
all 24972
imp 24973 89
all 24974
imp 24975 89
imp 15320 24976
imp 24969 24977
imp 352 24978
= 9474 5
imp 24980 89
all 24981
imp 24982 89
imp 21242 857
imp 721 24984
all 24985
all 24986
imp 24987 89
all 24988
imp 24989 89
imp 24983 24990
imp 503 24991
imp 352 24992
all 24993
= 309 730
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 728 24999
imp 25000 89
imp 25001 857
imp 721 25002
all 25003
all 25004
imp 25005 89
all 25006
imp 25007 89
imp 9487 25008
imp 503 25009
imp 352 25010
all 25011
all 25012
spec 870 142 3729
spec 25013 127 25014
spec 24994 17 25015
spec 24979 1 25016
mp 352 25017 3729
mp 24912 25018 3729
= 6744 24913
imp 25020 89
all 25021
imp 25022 89
= 4411 24927
imp 25024 89
all 25025
imp 25026 89
imp 24932 15320
imp 25027 25028
= 9474 17
imp 25030 89
all 25031
imp 25032 89
imp 123 24983
imp 25033 25034
all 25035
spec 140 142 3729
spec 25036 5786 25037
spec 25029 1 25038
= 5786 5786
spec 25021 5 3729
refl 5786
law 25042
mp 25040 25041 25043
intro 25044
mp 25023 25039 25045
mp 24918 25046 3729
mp 18562 25019 25047
imp 21242 556
imp 4935 25049
all 25050
all 25051
imp 25052 89
imp 22442 25053
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
= 341 20829
imp 25062 89
all 25063
imp 25064 89
* 1 20829
+ 25066 142
= 5 25067
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
imp 25065 25072
imp 25073 89
= 142 20934
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
imp 20932 25079
imp 25080 89
= 127 20934
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
imp 20932 25086
imp 25087 89
imp 25081 25088
imp 1921 25089
all 25090
all 25091
imp 25092 89
imp 25074 25093
imp 25094 89
imp 25095 89
all 25096
imp 24966 641
imp 352 25098
all 25099
imp 19901 707
imp 352 25101
all 25102
* 1191 142
s 25104
= 184 25105
imp 25106 89
all 25107
imp 25108 89
* 1 25105
+ 25110 17
= 5 25111
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 25109 25116
imp 25117 89
= 278 730
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
imp 728 25123
imp 25124 89
imp 25125 744
imp 4935 25126
all 25127
all 25128
imp 25129 89
imp 25118 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 500 25135
imp 25103 25136
imp 703 25137
imp 500 594
imp 352 25139
all 25140
= 5 9618
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
imp 9617 25146
imp 25147 89
= 722 898
imp 25149 89
all 25150
imp 25151 89
imp 25152 89
imp 896 25153
imp 25154 89
= 127 898
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 896 25160
imp 25161 89
imp 25155 25162
imp 721 25163
all 25164
all 25165
imp 25166 89
imp 25148 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 590 25172
imp 25141 25173
imp 339 25174
all 25175
spec 760 1 3729
spec 759 5 25177
spec 25176 127 25178
spec 25138 17 25179
mp 465 25180 3729
mp 25100 25181 3729
= 24928 17
imp 25183 89
all 25184
imp 25185 89
= 128 24927
imp 25187 89
all 25188
imp 25189 89
+ 385 142
= 143 25191
imp 25192 89
all 25193
imp 25194 89
+ 25191 1
= 25196 5
imp 25197 89
all 25198
imp 25199 89
imp 25200 842
imp 25195 25201
spec 19171 24913 19172
spec 25202 5 25203
+ 17 278
= 25205 24913
spec 25188 278 3729
spec 5777 278 5778
mp 25206 25207 25208
intro 25209
mp 25190 25204 25210
mp 25186 25211 3729
mp 132 25182 25212
= 5263 3431
imp 25214 89
all 25215
imp 25216 89
+ 3436 722
= 17 25218
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 25217 25223
imp 25224 89
imp 21265 556
imp 4982 25226
all 25227
all 25228
imp 25229 89
imp 25225 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
spec 25236 1 3729
imp 1758 25088
imp 1921 25240
all 25241
all 25242
imp 25243 89
imp 25074 25244
imp 25245 89
spec 25056 17 3729
mp 25074 3729 3729
= 278 10778
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 10777 25253
imp 25254 89
= 142 10778
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 10777 25260
imp 25261 89
imp 25255 25262
imp 9482 25263
= 278 898
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
imp 896 25269
imp 25270 89
imp 25155 25271
imp 4982 25272
all 25273
spec 25274 5 3729
spec 25264 1 25275
mp 1921 25276 3729
* 271 293
s 25278
= 7 25279
imp 25280 89
all 25281
imp 25282 89
* 1 25279
+ 25284 5
= 306 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
imp 25283 25290
imp 25291 89
imp 25292 25255
imp 9482 25293
imp 21265 25155
imp 4982 25295
all 25296
spec 25297 5 3729
spec 25294 1 25298
mp 1921 25299 3729
mp 1758 25300 3729
mp 25081 25277 25301
intro 25302
intro 25303
gen 25304
gen 25305
mp 25243 25248 25306
intro 25307
mp 25246 25247 25308
intro 25309
mp 25058 25239 25310
intro 25311
intro 25312
mp 25092 3729 3729
intro 25314
intro 25315
mp 25094 3729 25316
intro 25317
dne 25318
mp 25092 25313 25319
intro 25320
intro 25248
intro 25322
mp 25094 3729 25323
intro 25324
dne 25325
mp 25074 25321 25326
intro 25327
mp 25095 25328 3729
mp 25238 3729 25329
intro 25330
gen 25331
mp 25097 25213 25332
intro 25333
dne 25334
mp 25061 3729 25335
intro 25336
gen 25337
mp 24962 25048 25338
intro 25339
dne 25340
intro 25341
mp 24918 3729 3729
intro 25343
intro 25344
mp 24920 3729 25345
intro 25346
dne 25347
mp 24918 25342 25348
intro 25349
mp 24912 3729 3729
intro 25351
intro 25352
mp 24920 3729 25353
intro 25354
dne 25355
mp 24912 25350 25356
intro 25357
mp 24921 3729 3729
intro 25359
intro 25360
mp 24923 3729 25361
intro 25362
dne 25363
mp 24921 25358 25364
intro 25365
mp 24923 3729 12781
intro 25367
dne 25368
mp 352 25366 25369
intro 25370
mp 24924 25371 3729
mp 24956 3729 25372
intro 25373
gen 25374
mp 24926 24943 25375
intro 25376
dne 25377
gen 25378
gen 25379
gen 25380
gen 25381
mp 922 24909 25382
intro 25383
imp 905 25088
imp 12475 25385
all 25386
all 25387
imp 25388 89
all 25389
imp 25390 89
imp 500 25391
all 25392
= 25 17
imp 25394 89
all 25395
imp 25396 89
spec 25392 5 3729
spec 107 5 3729
mp 25397 25398 25399
intro 25400
= 184 340
imp 25402 89
all 25403
imp 25404 89
imp 25405 25385
all 25406
all 25407
imp 25408 89
all 25409
imp 25410 89
imp 648 25411
imp 25392 25412
all 25413
imp 1728 858
all 25415
all 25416
imp 25417 89
all 25418
imp 25419 89
imp 22013 25420
ind 25392
= 0 549
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 538 25427
imp 25428 89
imp 20941 25429
imp 1728 25430
all 25431
all 25432
spec 25418 0 3729
mp 25433 25434 22031
intro 25435
intro 25436
mp 25421 25422 25437
mp 500 3729 3729
= 184 770
imp 25440 89
all 25441
imp 25442 89
imp 1758 744
imp 25443 25444
all 25445
all 25446
imp 25447 89
all 25448
imp 25449 89
imp 10785 89
all 25451
imp 905 89
all 25453
imp 25454 89
= 293 549
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
imp 538 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
all 25465
spec 566 278 3729
spec 25466 142 25467
spec 25455 5 25468
imp 21242 25162
imp 1787 25470
all 25471
all 25472
imp 25473 89
all 25474
imp 25475 89
= 5 23012
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
imp 23010 25481
imp 25482 89
imp 25271 25162
imp 890 25484
all 25485
all 25486
imp 25487 89
imp 25483 25488
imp 25489 89
imp 25490 89
all 25491
imp 24966 6735
imp 352 25493
all 25494
= 5 23102
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
imp 23100 25500
imp 25501 89
= 722 1751
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
imp 1749 25507
imp 25508 89
= 127 1751
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 1749 25514
imp 25515 89
imp 25509 25516
imp 1921 25517
all 25518
all 25519
imp 25520 89
imp 25502 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
imp 24966 25526
imp 25495 25527
imp 2244 25528
imp 500 1080
imp 352 25530
all 25531
= 5 10666
imp 25533 89
all 25534
imp 25535 89
imp 25536 89
imp 10664 25537
imp 25538 89
= 385 21235
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
imp 21233 25544
imp 25545 89
= 127 21235
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 21233 25551
imp 25552 89
imp 25546 25553
imp 721 25554
all 25555
all 25556
imp 25557 89
imp 25539 25558
imp 25559 89
imp 25560 89
all 25561
imp 25562 89
imp 19901 25563
imp 25532 25564
imp 6950 25565
all 25566
= 288 730
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 728 25572
imp 25573 89
imp 25574 744
imp 721 25575
all 25576
all 25577
imp 25578 89
imp 717 25579
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 500 25584
imp 710 25585
imp 703 25586
all 25587
all 25588
spec 760 5 3729
spec 25589 127 25590
spec 25567 17 25591
spec 25529 1 25592
mp 339 25593 3729
imp 4419 6735
imp 352 25595
spec 25596 1 3729
mp 352 25597 3729
= 143 722
imp 25599 89
all 25600
imp 25601 89
= 25 278
imp 25603 89
all 25604
imp 25605 89
imp 18562 123
imp 25606 25607
spec 139 127 12812
spec 25608 278 25609
mp 590 25610 3729
mp 25602 25611 3729
mp 19901 25598 25612
intro 25613
intro 25614
gen 25615
mp 597 25594 25616
= 9474 142
imp 25618 89
all 25619
imp 25620 89
imp 9487 123
imp 21382 25622
spec 139 722 12812
spec 25623 127 25624
imp 23244 23373
= 8 293
imp 25627 89
all 25628
imp 25629 89
imp 1758 25630
all 25631
= 8 306
imp 25633 89
all 25634
imp 25635 89
imp 21698 25636
all 25637
all 25638
spec 765 722 3729
spec 25639 278 25640
spec 25632 17 25641
spec 25626 1 25642
mp 10785 25643 3729
mp 4419 25625 25644
mp 25621 25645 3729
mp 590 25617 25646
imp 21265 25516
imp 6832 25648
all 25649
all 25650
imp 25651 89
all 25652
imp 25653 89
spec 25652 1 3729
= 5 278
imp 25656 89
= 872 385
imp 25658 89
all 25659
imp 25660 89
= 722 21799
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 21798 25666
imp 25667 89
= 142 21799
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
imp 21798 25673
imp 25674 89
imp 25668 25675
imp 25661 25676
= 278 21235
imp 25678 89
all 25679
imp 25680 89
imp 25681 89
imp 21233 25682
imp 25683 89
imp 25546 25684
imp 4935 25685
all 25686
spec 25687 5 3729
spec 25677 1 25688
mp 890 25689 3729
* 271 306
s 25691
= 7 25692
imp 25693 89
all 25694
imp 25695 89
* 1 25692
+ 25697 5
= 309 25698
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
imp 25696 25703
imp 25704 89
imp 25705 25668
imp 25661 25706
imp 21289 25546
imp 4935 25708
all 25709
spec 25710 5 3729
spec 25707 1 25711
mp 890 25712 3729
mp 21242 25713 3729
mp 25271 25690 25714
intro 25715
spec 21384 278 21385
mp 1787 15308 3729
mp 15229 25717 25718
mp 25657 25719 3729
mp 890 25716 25720
mp 25162 3729 25721
intro 25722
* 6 288
s 25724
= 184 25725
imp 25726 89
all 25727
imp 25728 89
* 1 25725
+ 25730 17
= 142 25731
imp 25732 89
all 25733
imp 25734 89
imp 25735 89
imp 25729 25736
imp 25737 89
subst 403 5 278 3729 7721
* 1191 293
s 25740
= 7 25741
imp 25742 89
all 25743
imp 25744 89
* 1 25741
+ 25746 5
= 306 25747
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
imp 25745 25752
imp 25753 89
* 3429 288
s 25755
= 7 25756
imp 25757 89
all 25758
imp 25759 89
* 1 25756
+ 25761 5
= 142 25762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
imp 25760 25767
imp 25768 89
= 341 25741
imp 25770 89
all 25771
imp 25772 89
+ 25746 142
= 306 25774
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
imp 25773 25779
imp 25780 89
* 3429 306
s 25782
= 2245 25783
imp 25784 89
all 25785
imp 25786 89
* 1 25783
+ 25788 278
= 309 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 25787 25794
imp 25795 89
= 7 25783
imp 25797 89
all 25798
imp 25799 89
+ 25788 5
= 309 25801
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
imp 25800 25806
imp 25807 89
imp 25808 6631
imp 25796 25809
* 3748 309
s 25811
= 184 25812
imp 25813 89
all 25814
imp 25815 89
* 1 25812
+ 25817 17
= 946 25818
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
imp 25816 25823
imp 25824 89
= 7 25812
imp 25826 89
all 25827
imp 25828 89
+ 25817 5
= 946 25830
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
imp 25829 25835
imp 25836 89
imp 25837 119
imp 25825 25838
all 25839
* 271 946
s 25841
= 184 25842
imp 25843 89
all 25844
imp 25845 89
* 1 25842
+ 25847 17
= 958 25848
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
imp 25846 25853
imp 25854 89
= 7 25842
imp 25856 89
all 25857
imp 25858 89
+ 25847 5
= 958 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 25859 25865
imp 25866 89
imp 25867 119
imp 25855 25868
all 25869
all 25870
= 961 280
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
imp 277 25876
imp 25877 89
= 961 824
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
imp 823 25883
imp 25884 89
imp 25885 119
imp 25878 25886
all 25887
all 25888
all 25889
spec 837 293 3729
spec 25890 288 25891
spec 25871 278 25892
spec 25840 127 25893
spec 25810 1 25894
mp 25781 25895 3729
mp 25754 25896 3729
subst 25769 127 1 25897 3729
intro 25898
* 6 306
s 25900
= 184 25901
imp 25902 89
all 25903
imp 25904 89
* 1 25901
+ 25906 17
= 309 25907
imp 25908 89
all 25909
imp 25910 89
imp 25911 89
imp 25905 25912
imp 25913 89
subst 1081 278 5 25739 5888
subst 25914 5 278 25915 3729
mp 25754 25899 25916
subst 25738 278 5 25739 25917
mp 25162 3729 25918
intro 25919
mp 25657 25723 25920
intro 25921
dne 25922
intro 25923
intro 25924
gen 25925
gen 25926
mp 25473 25655 25927
intro 25928
intro 25929
mp 25487 3729 3729
intro 25931
intro 25932
mp 25489 3729 25933
intro 25934
dne 25935
mp 25487 25930 25936
intro 25937
mp 25483 3729 3729
intro 25939
intro 25940
mp 25489 3729 25941
intro 25942
dne 25943
mp 25483 25938 25944
intro 25945
mp 25490 25946 3729
mp 25654 3729 25947
intro 25948
gen 25949
mp 25492 25647 25950
intro 25951
dne 25952
mp 25476 3729 25953
intro 25954
gen 25955
mp 25452 25469 25956
intro 25957
dne 25958
mp 25450 3729 25959
intro 25960
gen 25961
mp 25390 25439 25962
intro 25963
dne 25964
intro 25965
spec 12811 17 12813
mp 117 25967 12815
mp 648 25968 3729
mp 500 25966 25969
intro 25970
intro 25971
gen 25972
mp 25414 25438 25973
mp 25393 25401 25974
intro 25975
intro 25976
intro 25977
gen 25978
gen 25979
gen 25980
gen 25981
mp 871 25384 25982
intro 25983
+ 680 5
= 25985 278
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
imp 823 25990
imp 25991 89
+ 680 17
= 25993 278
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 277 25998
imp 25999 89
* 23006 1
+ 26001 127
= 26002 722
imp 26003 89
all 26004
imp 26005 89
imp 26006 89
imp 23188 26007
imp 26008 89
+ 26001 5
= 26010 722
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 23248 26015
imp 26016 89
imp 26017 2010
imp 26009 26018
* 23096 1
+ 26020 17
= 26021 385
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
imp 23100 26026
imp 26027 89
= 7 23096
imp 26029 89
all 26030
imp 26031 89
+ 26020 5
= 26033 385
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
imp 26032 26038
imp 26039 89
imp 26040 119
imp 26028 26041
all 26042
= 794 288
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
imp 793 26048
imp 26049 89
= 520 288
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
imp 518 26055
imp 26056 89
imp 26057 119
imp 26050 26058
all 26059
all 26060
spec 813 142 3729
spec 26061 533 26062
spec 26043 5 26063
spec 26019 1 26064
imp 23256 26017
* 724 1
+ 26067 5
= 26068 385
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
imp 728 26073
imp 26074 89
imp 737 26075
all 26076
= 288 549
imp 26078 89
all 26079
imp 26080 89
imp 26081 89
imp 538 26082
imp 26083 89
= 540 288
imp 26085 89
all 26086
imp 26087 89
imp 26088 89
imp 538 26089
imp 26090 89
imp 26084 26091
all 26092
all 26093
spec 818 142 3729
spec 26094 127 26095
spec 26077 17 26096
spec 26066 5 26097
mp 287 26098 3729
mp 26000 26065 26099
spec 26066 1 26097
mp 831 26101 3729
mp 25992 26100 26102
intro 26103
intro 26104
gen 26105
gen 26106
gen 26107
gen 26108
gen 26109
mp 838 25984 26110
intro 26111
mp 538 3729 3729
intro 26113
intro 26114
mp 555 3729 26115
intro 26116
dne 26117
mp 538 3729 26118
mp 553 3729 3729
intro 26120
intro 26121
mp 555 3729 26122
intro 26123
dne 26124
spec 25995 1 3729
* 273 5
+ 26127 17
= 26128 1
subst 6015 142 549 3729 6457
= 26128 42
= 680 279
spec 66 534 3729
spec 26132 1 26133
refl 540
law 26135
subst 26131 539 548 26134 26136
subst 26129 549 142 26130 26137
mp 541 26126 26138
intro 26139
mp 25997 3729 26140
intro 26141
gen 26142
mp 552 26125 26143
intro 26144
dne 26145
mp 544 26119 26146
intro 26147
intro 26148
gen 26149
gen 26150
gen 26151
gen 26152
mp 819 26112 26153
intro 26154
imp 780 89
all 26156
+ 775 17
= 776 26158
= 12143 5776
imp 26160 8522
spec 20018 17 20019
spec 26161 775 26162
+ 9293 142
= 26164 1
+ 8422 127
+ 9293 127
= 26166 26167
= 872 770
imp 26169 89
all 26170
imp 26171 89
= 341 1191
imp 26173 89
all 26174
imp 26175 89
+ 923 127
= 26177 722
+ 8422 142
= 26179 722
imp 26180 219
imp 26178 26181
imp 26176 26182
= 2245 3429
imp 26184 89
all 26185
imp 26186 89
+ 1510 142
= 26188 385
+ 8510 278
= 26190 385
imp 26191 219
imp 26189 26192
imp 26187 26193
all 26194
= 5263 3748
imp 26196 89
all 26197
imp 26198 89
+ 3430 278
= 26200 288
* 3429 1
+ 26202 17
= 26203 288
imp 26204 219
imp 26201 26205
imp 26199 26206
all 26207
all 26208
= 341 4135
imp 26210 89
all 26211
imp 26212 89
+ 3749 127
= 26214 293
* 3748 1
+ 26216 17
= 26217 293
imp 26218 219
imp 26215 26219
imp 26213 26220
all 26221
all 26222
all 26223
all 19949
spec 788 278 3729
spec 26225 142 26226
spec 26224 17 26227
spec 26209 127 26228
spec 26195 1 26229
spec 26183 5 26230
mp 26172 26231 3729
mp 780 26232 3729
mp 777 26233 3729
mp 123 19087 26234
= 2245 1191
imp 26236 89
all 26237
imp 26238 89
= 26164 722
= 26166 722
imp 26241 500
imp 26240 26242
imp 26239 26243
= 5263 3429
imp 26245 89
all 26246
imp 26247 89
+ 1510 278
= 26249 385
+ 8510 142
= 26251 385
imp 26252 219
imp 26250 26253
imp 26248 26254
all 26255
= 5708 3748
imp 26257 89
all 26258
imp 26259 89
+ 3430 722
= 26261 288
imp 26262 26205
imp 26260 26263
all 26264
all 26265
spec 26224 127 26227
spec 26266 17 26267
spec 26256 5 26268
spec 26244 1 26269
mp 774 26270 3729
mp 777 26271 3729
mp 780 26272 3729
mp 219 26235 26273
subst 403 5 1 26274 7721
subst 243 1 5 26275 7787
refl 26158
law 26277
subst 26168 5 1 26276 26278
= 1 26177
refl 779
law 26281
subst 26280 779 278 3729 26282
subst 4976 779 26158 26279 26283
subst 26165 278 26158 26284 3729
mp 26159 26163 26285
mp 7547 3729 26286
intro 26287
gen 26288
mp 26157 3729 26289
intro 26290
dne 26291
mp 37 3729 26292
intro 26293
gen 26294
mp 797 3729 26295
intro 26296
dne 26297
intro 26298
mp 805 3729 3729
intro 26300
intro 26301
mp 807 3729 26302
intro 26303
dne 26304
mp 805 26299 26305
intro 26306
mp 518 3729 3729
intro 26308
intro 26309
mp 807 3729 26310
intro 26311
dne 26312
mp 518 26307 26313
intro 26314
mp 808 26315 3729
intro 26316
mp 798 3729 3729
intro 26318
intro 26319
mp 800 3729 26320
intro 26321
dne 26322
mp 798 26317 26323
intro 26324
intro 18964
intro 26326
mp 800 3729 26327
intro 26328
dne 26329
mp 793 26325 26330
intro 26331
mp 801 26332 3729
intro 26333
intro 26334
gen 26335
gen 26336
gen 26337
gen 26338
mp 814 26155 26339
intro 26340
s 26164
+ 26342 1
= 26343 26164
imp 26344 89
all 26345
imp 26346 89
spec 196 776 3729
+ 26177 1
= 26349 26164
imp 26350 89
all 26351
imp 26352 89
= 26343 26177
imp 26354 89
all 26355
imp 26356 89
+ 9659 278
s 26358
+ 26359 1
+ 11822 142
= 26360 26361
imp 26362 89
all 26363
imp 26364 89
+ 26361 1
= 26366 5
imp 26367 89
all 26368
imp 26369 89
= 26360 5
imp 26371 89
all 26372
imp 26373 89
imp 26370 26374
imp 26365 26375
* 3429 142
+ 26377 722
s 26378
+ 26379 1
= 26380 17
imp 26381 89
all 26382
imp 26383 89
= 26380 5
imp 26385 89
all 26386
imp 26387 89
imp 123 26388
imp 26384 26389
all 26390
s 776
spec 140 26392 3729
spec 26391 779 26393
spec 26376 776 26394
+ 9293 770
+ 26396 1
= 26397 26177
imp 26398 89
all 26399
imp 26400 89
= 26343 26396
imp 26402 89
all 26403
imp 26404 89
+ 9659 1191
= 26360 26406
imp 26407 89
all 26408
imp 26409 89
+ 26406 1
= 26411 5
imp 26412 89
all 26413
imp 26414 89
imp 26415 26374
imp 26410 26416
+ 775 340
spec 26391 26418 26393
spec 26417 779 26419
+ 9293 340
+ 26421 1
= 26422 26396
imp 26423 89
all 26424
imp 26425 89
= 26343 26421
imp 26427 89
all 26428
imp 26429 89
+ 9659 770
= 26360 26431
imp 26432 89
all 26433
imp 26434 89
+ 26431 1
= 26436 5
imp 26437 89
all 26438
imp 26439 89
imp 26440 26374
imp 26435 26441
+ 775 271
spec 26391 26443 26393
spec 26442 26418 26444
= 26392 26443
= 26342 1
imp 26447 26374
spec 125 26392 3729
spec 26448 26443 26449
= 1 26421
addS 775 127
law 26452
refl 26443
law 26454
subst 26451 26443 26392 26453 26455
mp 26446 26450 26456
mp 26430 26445 26457
+ 9293 1
= 26459 9293
imp 26460 89
all 26461
imp 26462 89
+ 9659 1
= 26464 9659
imp 26465 89
all 26466
imp 26467 89
+ 9659 5
= 26436 26469
imp 26470 89
all 26471
imp 26472 89
imp 12195 26473
imp 26468 26474
+ 26377 1
= 26476 26377
imp 26477 89
all 26478
imp 26479 89
+ 26377 17
+ 26481 1
+ 26377 5
= 26482 26483
imp 26484 89
all 26485
imp 26486 89
imp 123 26487
imp 26480 26488
all 26489
+ 21517 1
= 26491 127
imp 26492 89
all 26493
imp 26494 89
+ 21517 17
+ 26496 1
= 26497 150
imp 26498 89
all 26499
imp 26500 89
imp 123 26501
imp 26495 26502
all 26503
all 26504
spec 159 775 3729
spec 26505 775 26506
spec 26490 271 26507
spec 26475 340 26508
spec 107 775 3729
mp 26463 26509 26510
mp 774 26511 3729
mp 26426 26458 26512
mp 26405 26420 26513
+ 923 1
= 26515 26177
imp 26516 89
all 26517
imp 26518 89
= 26397 923
imp 26520 89
all 26521
imp 26522 89
= 26411 11822
imp 26524 89
all 26525
imp 26526 89
+ 11822 1
= 26528 5
imp 26529 89
all 26530
imp 26531 89
imp 26532 26415
imp 26527 26533
+ 26377 3429
+ 26535 1
= 26536 17
imp 26537 89
all 26538
imp 26539 89
= 26536 5
imp 26541 89
all 26542
imp 26543 89
imp 123 26544
imp 26540 26545
all 26546
spec 140 26418 3729
spec 26547 778 26548
spec 26534 779 26549
* 770 183
+ 26551 1
= 26552 923
imp 26553 89
all 26554
imp 26555 89
= 26397 26551
imp 26557 89
all 26558
imp 26559 89
* 1191 271
= 26411 26561
imp 26562 89
all 26563
imp 26564 89
+ 26561 1
= 26566 5
imp 26567 89
all 26568
imp 26569 89
imp 26570 26415
imp 26565 26571
* 340 6
spec 26547 26573 26548
spec 26572 778 26574
= 26418 26573
= 26396 1
imp 26577 26415
spec 125 26418 3729
spec 26578 26573 26579
= 1 26551
mulS 340 5
law 26582
refl 26573
law 26584
subst 26581 26573 26418 26583 26585
mp 26576 26580 26586
mp 26560 26575 26587
= 26566 1510
imp 26589 89
all 26590
imp 26591 89
imp 9491 26592
imp 8621 26593
+ 7893 1
= 26595 3430
imp 26596 89
all 26597
imp 26598 89
imp 123 26599
imp 8625 26600
all 26601
= 4907 127
imp 26603 89
all 26604
imp 26605 89
+ 8022 1
= 26607 163
imp 26608 89
all 26609
imp 26610 89
imp 123 26611
imp 26606 26612
all 26613
all 26614
spec 172 340 3729
spec 26615 340 26616
spec 26602 6 26617
spec 26594 1 26618
mp 9658 26619 9693
mp 201 26620 3729
mp 26556 26588 26621
mp 26523 26550 26622
= 779 779
spec 26517 17 3729
mp 26624 26625 26282
intro 26626
mp 26519 26623 26627
mp 26401 26514 26628
mp 26357 26395 26629
= 779 776
= 26177 1
imp 26632 26370
spec 125 779 3729
spec 26633 776 26634
= 1 26164
refl 776
law 26637
subst 26636 776 278 3729 26638
subst 26632 278 776 26639 3729
mp 26631 26635 26640
mp 26353 26630 26641
mp 26347 26348 26642
intro 26643
imp 219 89
spec 768 1 3729
spec 767 5 26646
mp 26645 26647 3729
mp 201 26644 26648
intro 26649
dne 26650
intro 26651
intro 26652
intro 26653
gen 26654
gen 26655
gen 26656
gen 26657
gen 26658
gen 26659
mp 789 26341 26660
intro 26661
imp 243 89
spec 224 5 23374
mp 219 26664 18704
imp 2010 136
spec 125 5 3729
spec 26666 1 26667
subst 243 1 5 3729 7787
mp 119 26668 26669
mp 123 3729 26670
intro 26671
mp 26663 26665 26672
intro 26673
gen 26674
gen 26675
mp 769 26662 26676
intro 26677
+ 5 548
= 26679 142
spec 25604 548 3729
* 5 273
+ 17 26682
= 26683 1
spec 14637 548 14638
subst 26684 549 142 26130 26685
mp 26680 26681 26686
intro 26687
mp 25606 3729 26688
intro 26689
gen 26690
mp 552 26125 26691
intro 26692
dne 26693
intro 26694
gen 26695
gen 26696
gen 26697
gen 26698
mp 766 26678 26699
intro 26700
s 19973
* 26702 1
* 23006 17
s 26704
= 26703 26705
imp 26706 89
all 26707
imp 26708 89
imp 2027 26709
all 26710
imp 26711 89
all 26712
imp 219 594
imp 352 26714
all 26715
* 6 722
s 26717
* 26718 1
* 10603 17
s 26720
= 26719 26721
imp 26722 89
all 26723
imp 26724 89
imp 648 26725
all 26726
imp 26727 89
all 26728
imp 26729 89
imp 26716 26730
imp 339 26731
spec 665 17 3729
spec 26732 5 26733
mp 703 26734 3729
mp 710 26735 3729
= 5 23189
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
imp 23188 26741
imp 26742 89
imp 905 25162
imp 890 26744
all 26745
all 26746
imp 26747 89
imp 26743 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
s 26127
* 272 278
+ 26755 17
* 26754 26756
+ 278 26757
= 26758 280
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
imp 277 26763
imp 26764 89
* 23096 127
s 26766
* 23095 385
+ 26768 142
* 26767 26769
+ 385 26770
= 26771 730
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
imp 728 26776
imp 26777 89
imp 737 26778
imp 721 26779
all 26780
all 26781
imp 26782 89
imp 26765 26783
imp 26784 89
s 539
* 533 142
+ 26787 5
* 26786 26788
+ 142 26789
spec 26751 26790 3729
= 25 272
imp 26792 89
all 26793
imp 26794 89
imp 136 15305
spec 190 5 3729
spec 26796 533 26797
= 143 272
imp 26799 89
all 26800
imp 26801 89
= 25 142
imp 26803 89
all 26804
imp 26805 89
imp 18562 136
imp 19893 26807
= 143 17
imp 26809 89
all 26810
imp 26811 89
imp 123 842
imp 26812 26813
all 26814
spec 140 5 3729
spec 26815 127 26816
spec 26808 533 26817
mp 26806 26818 3729
+ 21084 1
= 26820 272
imp 26821 89
all 26822
imp 26823 89
= 143 21084
imp 26825 89
all 26826
imp 26827 89
* 51 278
= 6744 26829
imp 26830 89
all 26831
imp 26832 89
+ 26829 1
= 26834 5
imp 26835 89
all 26836
imp 26837 89
imp 26838 18562
imp 26833 26839
= 4411 17
imp 26841 89
all 26842
imp 26843 89
imp 123 15320
imp 26844 26845
all 26846
spec 140 127 3729
spec 26847 5820 26848
spec 26840 533 26849
= 127 5820
spec 18583 5820 18584
= 1 21084
spec 56 127 3729
refl 5820
law 26855
subst 26853 5820 127 26854 26856
mp 26851 26852 26857
mp 26828 26850 26858
= 26834 775
imp 26860 89
all 26861
imp 26862 89
imp 18562 26863
imp 12246 26864
+ 5818 1
= 26866 923
imp 26867 89
all 26868
imp 26869 89
imp 123 26870
imp 11813 26871
all 26872
= 26866 163
imp 26874 89
all 26875
imp 26876 89
imp 123 26877
imp 703 26878
all 26879
all 26880
spec 172 51 3729
spec 26881 183 26882
spec 26873 127 26883
spec 26865 127 26884
spec 460 17 3729
mp 19855 26885 26886
spec 107 127 3729
mp 14899 26887 26888
mp 26824 26859 26889
mp 26802 26819 26890
mp 26795 26798 26891
mp 277 3729 26892
* 1 26788
+ 26894 142
* 26895 534
+ 26896 5
= 26790 26897
spec 26760 26895 3729
s 680
* 26900 26756
+ 278 26901
* 1 26756
+ 26903 278
* 26904 273
+ 26905 17
= 26902 26906
s 26001
* 23005 722
+ 26909 5
* 26908 26910
+ 722 26911
* 1 26910
+ 26913 722
* 26914 23006
+ 26915 5
= 26912 26916
all 26917
s 26020
* 23095 17
+ 26920 5
* 26919 26921
+ 17 26922
* 1 26921
+ 26924 17
* 26925 23096
+ 26926 5
= 26923 26927
all 26928
all 26929
spec 678 533 3729
spec 26930 142 26931
spec 26918 5 26932
spec 26907 1 26933
mp 26898 26899 26934
intro 26935
mp 26762 26893 26936
intro 26937
mp 26765 3729 26938
= 26067 26770
imp 26940 89
all 26941
imp 26942 89
* 10660 1
= 26944 5
imp 26945 89
all 26946
imp 26947 89
= 23473 10666
imp 26949 89
all 26950
imp 26951 89
imp 26952 89
imp 10664 26953
imp 26954 89
imp 26948 26955
imp 10673 26956
+ 26909 127
* 26705 26958
= 184 21707
imp 26960 89
all 26961
imp 26962 89
+ 21712 17
= 293 26964
imp 26965 89
all 26966
imp 26967 89
imp 26968 89
imp 26963 26969
imp 26970 89
* 21707 1
= 26972 5
imp 26973 89
all 26974
imp 26975 89
+ 293 5
= 26977 26964
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
imp 26963 26982
imp 26983 89
imp 26976 26984
imp 26971 26985
all 26986
= 184 25279
imp 26988 89
all 26989
imp 26990 89
+ 25284 17
= 306 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26991 26997
imp 26998 89
* 25279 1
= 27000 5
imp 27001 89
all 27002
imp 27003 89
+ 306 5
= 27005 26992
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 26991 27010
imp 27011 89
imp 27004 27012
imp 26999 27013
all 27014
all 27015
= 309 280
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
imp 277 27021
imp 27022 89
+ 309 5
= 27024 280
imp 27025 89
all 27026
imp 27027 89
imp 27028 89
imp 277 27029
imp 27030 89
imp 684 27031
imp 27023 27032
all 27033
all 27034
all 27035
spec 698 722 3729
spec 27036 278 27037
spec 27016 5 27038
spec 26987 1 27039
spec 26957 26959 27040
mp 737 27041 3729
= 26067 26767
imp 27043 89
all 27044
imp 27045 89
* 1191 385
s 27047
* 27048 142
s 27049
= 26944 27050
imp 27051 89
all 27052
imp 27053 89
* 27050 5
= 26944 27055
imp 27056 89
all 27057
imp 27058 89
imp 27054 27059
= 26972 17
imp 27061 89
all 27062
imp 27063 89
= 26972 69
imp 27065 89
all 27066
imp 27067 89
imp 27064 27068
all 27069
spec 485 26702 3729
spec 27070 26705 27071
spec 27060 26958 27072
* 6 385
s 27074
* 27075 1
= 27076 27050
imp 27077 89
all 27078
imp 27079 89
imp 941 27080
spec 27081 5 3729
mp 721 27082 3729
mp 27046 27073 27083
mp 26943 27042 27084
intro 27085
intro 27086
gen 27087
gen 27088
mp 26782 26939 27089
intro 27090
mp 26785 26791 27091
intro 27092
mp 26753 3729 27093
intro 27094
gen 27095
mp 26713 26736 27096
intro 27097
dne 27098
intro 27099
intro 27100
intro 27101
gen 27102
gen 27103
gen 27104
gen 27105
mp 761 26701 27106
intro 27107
mp 277 3729 3729
intro 27109
intro 27110
mp 286 3729 27111
intro 27112
dne 27113
mp 277 3729 27114
mp 284 3729 3729
intro 27116
intro 27117
mp 286 3729 27118
intro 27119
dne 27120
+ 722 17
= 27122 23189
imp 27123 89
all 27124
imp 27125 89
= 26001 17
imp 27127 89
all 27128
+ 385 127
+ 23101 142
= 27130 27131
imp 27132 89
all 27133
imp 27134 89
* 8 23006
+ 27136 127
= 27122 27137
spec 27133 8 3729
* 18 23096
+ 27140 142
= 5776 27141
* 5 23006
+ 27143 127
subst 2212 722 27144 3729 14207
* 17 23096
+ 27146 142
+ 27147 1
= 27148 27141
* 23096 5
= 1 27150
refl 26001
law 27152
subst 27151 26001 17 3729 27153
subst 1636 17 26001 27154 7578
+ 27147 27150
= 27156 1
* 1 13210
* 5 13210
+ 13762 127
+ 27159 27160
+ 5 27161
+ 8911 27162
+ 27158 27163
+ 1 27164
= 1 27141
= 27141 1
+ 27159 13762
+ 5 27168
+ 8911 27169
+ 27158 27170
+ 1 27171
+ 27172 127
* 5 13396
* 17 13396
+ 27175 13425
+ 17 27176
+ 1829 27177
+ 27174 27178
+ 5 27179
+ 27180 142
= 27181 1
+ 27171 127
+ 1 27183
+ 27179 142
+ 5 27185
= 27186 8
= 27185 1
+ 27170 127
+ 27158 27189
+ 27178 142
+ 27174 27191
+ 27174 1
= 27192 27193
= 27191 1
+ 27169 127
+ 8911 27196
+ 27177 142
+ 1829 27198
= 27199 13974
= 27198 1
+ 27168 127
+ 5 27202
+ 27176 142
+ 17 27204
= 27205 25
+ 27176 1
+ 27175 14031
= 27207 27208
* 722 385
* 127 27210
+ 27211 5
+ 27212 1
+ 27211 8
= 27213 27214
all 27215
spec 23 27159 3729
spec 27216 13762 27217
spec 27209 127 27218
refl 27203
law 27220
subst 27206 27202 27161 27219 27221
+ 27177 1
+ 17 27207
= 27223 27224
spec 14368 27168 14369
spec 27225 127 27226
subst 27201 27203 27162 27222 27227
refl 27197
law 27229
subst 27200 27196 27162 27228 27230
+ 27178 1
+ 1829 27223
= 27232 27233
+ 13731 1
+ 13441 8
= 27235 27236
all 27237
spec 23 8911 3729
spec 27238 27169 27239
spec 27234 127 27240
subst 27195 27197 27163 27231 27241
refl 27190
law 27243
subst 27194 27189 27163 27242 27244
+ 27179 1
+ 27174 27232
= 27246 27247
* 17 27210
+ 27249 5
+ 27250 1
+ 27249 8
= 27251 27252
all 27253
spec 23 27158 3729
spec 27254 27170 27255
spec 27248 127 27256
subst 27188 27190 27164 27245 27257
refl 27184
law 27259
subst 27187 27183 27164 27258 27260
+ 27180 1
+ 5 27246
= 27262 27263
spec 23 1 3729
spec 22 27171 27265
spec 27264 127 27266
subst 27182 27184 27165 27261 27267
= 27141 12143
= 27140 1
+ 13210 278
+ 51 27271
* 13 27272
+ 13396 722
+ 51 27274
* 18405 27275
= 27276 1
+ 27158 8911
+ 1 27278
+ 27279 27169
+ 27174 1829
+ 5 27281
+ 27282 27177
= 27283 1
+ 27278 27169
+ 1 27285
+ 27281 27177
+ 5 27287
= 27288 8
+ 27281 1
+ 27174 13974
= 27290 27291
spec 27254 8911 27255
spec 27292 27169 27293
refl 27286
law 27295
subst 27289 27285 27171 27294 27296
+ 27282 1
+ 5 27290
= 27298 27299
spec 22 27278 27265
spec 27300 27169 27301
subst 27284 27286 27172 27297 27302
* 1 27272
* 5 27272
+ 27304 27305
* 5 27275
* 17 27275
+ 27307 27308
= 27309 1
+ 27279 27305
+ 27282 27308
= 27312 27298
= 27308 1
* 5 27271
+ 8982 27315
* 17 27274
+ 14975 27317
= 27318 1
+ 5 27315
+ 17 27317
= 27321 25
* 17 16511
+ 27175 70
= 27323 27324
* 127 8
+ 163 474
= 27326 27327
all 27328
spec 74 5 3729
spec 27329 13210 27330
spec 27325 278 27331
refl 27320
law 27333
subst 27322 27315 27168 27332 27334
+ 1 27317
= 27318 27336
refl 27316
law 27338
subst 27337 8982 5 15111 27339
subst 27319 27320 27169 27335 27340
* 17 335
+ 14975 70
= 27342 27343
spec 27329 51 27330
spec 27344 27271 27345
subst 27314 27316 27169 27341 27346
refl 27311
law 27348
subst 27313 27305 27169 27347 27349
+ 1 27308
= 27309 27351
= 27307 1
* 1 27271
+ 52 27354
* 5 27274
+ 8982 27356
= 27357 1
+ 1 27354
+ 5 27356
= 27360 8
* 5 16511
+ 27174 59
= 27362 27363
spec 73 13210 8993
spec 27364 278 27365
refl 27359
law 27367
subst 27361 27354 27278 27366 27368
+ 1 27356
= 27357 27370
refl 27355
law 27372
subst 27371 52 1 8986 27373
subst 27358 27359 27279 27369 27374
spec 8992 27271 8994
subst 27353 27355 27279 27375 27376
refl 27306
law 27378
subst 27352 27304 27279 27377 27379
subst 27310 27311 27280 27350 27380
* 18405 1
+ 59 70
= 27382 27383
spec 80 1 3729
spec 79 5 27385
spec 27384 27272 27386
subst 27277 27306 27280 27381 27387
subst 27277 27280 27172 27303 27388
* 13 23006
* 18405 23096
= 27391 27382
= 23096 1
+ 27271 51
+ 27274 51
= 27395 1
+ 13210 8915
+ 13396 335
+ 51 16511
= 27398 27399
+ 27210 8
+ 27210 1
+ 5 27402
= 27401 27403
all 27404
spec 34 13210 3729
spec 27405 51 27406
spec 27400 278 27407
+ 13210 8948
+ 13396 8953
= 27410 16511
refl 27409
law 27412
subst 27411 8948 8915 8952 27413
+ 27274 1
+ 13396 4411
= 27415 27416
+ 27210 5
+ 27418 1
= 27419 27401
all 27420
spec 23 13210 3729
spec 27421 278 27422
spec 27417 51 27423
subst 27396 27409 27397 27414 27424
subst 27396 27397 27272 27408 27425
s 27271
= 1 27395
+ 27271 0
s 27429
+ 27274 0
s 27431
= 27432 208
add0 27271
law 27434
refl 27430
law 27436
subst 27433 27429 27271 27435 27437
addS 27271 0
law 27439
subst 27396 27430 27427 27438 27440
refl 27394
law 27442
subst 27428 27394 27427 27441 27443
= 23096 208
= 23095 1
+ 51 142
* 27447 278
* 8915 722
= 27449 1
+ 278 13210
spec 8950 13210 8951
+ 26829 13210
* 51 722
+ 27454 13396
+ 1 13396
= 27455 27456
spec 56 278 3729
refl 27453
law 27459
subst 27457 26829 278 27458 27460
= 8916 8920
spec 5842 142 5843
spec 27462 278 27463
subst 27450 27453 27451 27461 27464
subst 27450 27451 27271 27452 27465
= 23095 8926
= 770 1
spec 13819 51 13820
= 1 8948
= 8948 1
= 8957 208
add0 142
law 27473
refl 12149
law 27475
subst 27472 12148 142 27474 27476
addS 142 0
law 27478
subst 27471 12149 340 27477 27479
refl 12140
law 27481
subst 27470 12140 340 27480 27482
subst 27468 12140 27447 27469 27483
refl 23005
law 27485
subst 27467 340 27447 27484 27486
subst 27446 27448 27271 27466 27487
refl 23006
law 27489
subst 27445 23005 27271 27488 27490
subst 27393 27427 27394 27444 27491
subst 27393 27394 27272 27426 27492
refl 27390
law 27494
subst 27392 23006 27272 27493 27495
= 27140 23101
refl 27136
law 27498
subst 27497 8 13 18439 27499
subst 27270 27390 27273 27496 27500
subst 27270 27273 27172 27389 27501
refl 27137
law 27503
subst 27269 27136 27172 27502 27504
subst 27167 27173 27165 27268 27505
subst 27166 27137 27165 27506 27504
+ 27162 27279
+ 13425 142
+ 27175 27509
+ 17 27510
+ 27511 27282
= 27512 1
+ 8911 27161
+ 27158 27514
+ 1 27515
+ 5 27516
+ 1829 27510
+ 27174 27518
+ 5 27519
+ 17 27520
= 27521 1
+ 5 27515
+ 1 27523
+ 17 27519
+ 5 27525
= 27526 8
= 27525 1
+ 5 27514
+ 27158 27529
+ 17 27518
+ 27174 27531
= 27532 27193
+ 17 13974
+ 1829 25
= 27534 27535
spec 14316 8911 14317
spec 27536 27161 27537
refl 27530
law 27539
subst 27533 27529 27163 27538 27540
+ 17 27193
+ 27174 25
= 27542 27543
spec 14316 27158 14317
spec 27544 27514 27545
subst 27528 27530 27164 27541 27546
refl 27524
law 27548
subst 27527 27523 27164 27547 27549
spec 14316 1 14317
spec 32 27515 27551
subst 27522 27524 27165 27550 27552
+ 27161 27279
+ 5 27554
+ 27510 27282
+ 17 27556
= 27557 25
= 27556 1
+ 8911 27160
+ 27158 27560
+ 1 27561
+ 27159 27562
+ 1829 27509
+ 27174 27564
+ 5 27565
+ 27175 27566
= 27567 1
+ 27159 27561
+ 1 27569
+ 27175 27565
+ 5 27571
= 27572 8
= 27571 1
+ 27159 27560
+ 27158 27575
+ 27175 27564
+ 27174 27577
= 27578 27193
+ 27175 13974
+ 27175 1
+ 1829 27581
= 27580 27582
+ 27211 1
+ 5 27584
= 27214 27585
all 27586
spec 34 27159 3729
spec 27587 8911 27588
spec 27583 27160 27589
refl 27576
law 27591
subst 27579 27575 27514 27590 27592
+ 27175 27193
+ 27174 27581
= 27594 27595
spec 27587 27158 27588
spec 27596 27560 27597
subst 27574 27576 27515 27593 27598
refl 27570
law 27600
subst 27573 27569 27515 27599 27601
+ 27175 8
+ 5 27581
= 27603 27604
spec 27587 1 27588
spec 27605 27561 27606
subst 27568 27570 27516 27602 27607
+ 27160 27279
+ 27159 27609
+ 27509 27282
+ 27175 27611
= 27612 27581
= 27611 1
+ 27158 13702
+ 1 27615
+ 13762 27616
+ 27174 13704
+ 5 27618
+ 13425 27619
= 27620 1
+ 13762 27615
+ 1 27622
+ 13425 27618
+ 5 27624
= 27625 8
= 27624 1
+ 13762 13702
+ 27158 27628
+ 13425 13704
+ 27174 27630
= 27631 27193
+ 13425 13974
+ 1829 14031
= 27633 27634
+ 13805 8
+ 13805 1
+ 5 27637
= 27636 27638
all 27639
spec 34 13762 3729
spec 27640 8911 27641
spec 27635 127 27642
refl 27629
law 27644
subst 27632 27628 27560 27643 27645
+ 13425 27193
+ 27174 14031
= 27647 27648
spec 27640 27158 27641
spec 27649 13702 27650
subst 27627 27629 27561 27646 27651
refl 27623
law 27653
subst 27626 27622 27561 27652 27654
+ 13425 8
+ 5 14031
= 27656 27657
spec 27640 1 27641
spec 27658 27615 27659
subst 27621 27623 27562 27655 27660
+ 127 27279
+ 13762 27662
+ 142 27282
+ 13425 27664
= 27665 14031
= 27664 1
+ 127 27278
+ 1 27668
+ 142 27281
+ 5 27670
= 27671 8
= 27670 1
+ 27158 13742
+ 142 1829
+ 27174 27675
= 27676 27193
refl 27674
law 27678
subst 27677 13742 13702 13743 27679
+ 142 27193
+ 27174 143
= 27681 27682
+ 278 8
+ 5 6744
= 27684 27685
all 27686
spec 34 127 3729
spec 27687 27158 27688
spec 27683 8911 27689
subst 27673 27674 27615 27680 27690
refl 27669
law 27692
subst 27672 27668 27615 27691 27693
spec 27687 1 27688
spec 5766 27278 27695
subst 27667 27669 27616 27694 27696
refl 27663
law 27698
subst 27666 27662 27616 27697 27699
+ 27509 1
+ 13425 143
= 27701 27702
+ 13806 1
= 27704 27636
all 27705
spec 23 13762 3729
spec 27706 127 27707
spec 27703 27279 27708
subst 27614 27663 27617 27700 27709
subst 27614 27617 27562 27661 27710
refl 27610
law 27712
subst 27613 27609 27562 27711 27713
+ 27510 1
+ 27175 27701
= 27715 27716
spec 27216 27160 27217
spec 27717 27279 27718
subst 27559 27610 27563 27714 27719
subst 27559 27563 27516 27608 27720
refl 27555
law 27722
subst 27558 27554 27516 27721 27723
+ 27511 1
+ 17 27715
= 27725 27726
spec 14368 27161 14369
spec 27727 27279 27728
subst 27513 27555 27517 27724 27729
subst 27513 27517 27165 27553 27730
+ 27162 26001
+ 27511 27150
= 27733 27725
= 27150 1
* 27272 1
* 27275 5
= 27737 1
* 27271 1
+ 55 27739
* 27274 5
+ 252 27741
= 27742 1
+ 1 27739
+ 5 27741
= 27745 8
= 27741 1
* 13210 1
+ 27748 2427
* 13396 5
+ 27750 2815
= 27751 1
+ 27158 2427
+ 27174 2815
= 27754 27193
refl 27753
law 27756
subst 27755 2427 8911 8929 27757
= 27751 8933
= 27750 1
* 142 8911
* 278 1829
= 27762 1
* 13692 278
* 13762 1
* 5 2427
= 27765 27766
spec 85 142 13655
spec 27767 278 27768
* 1687 278
* 2425 722
= 27771 8926
spec 13778 1 13779
refl 27770
law 27774
subst 27772 1687 13692 27773 27775
= 1 27771
all 13667
spec 86 142 3729
spec 27778 1 27779
spec 16214 278 27780
subst 27777 27770 27761 27781 27775
subst 27763 27770 27764 27776 27782
subst 27763 27764 27158 27769 27783
* 142 2427
* 278 2815
= 27786 2427
refl 27785
law 27788
subst 27787 2427 8911 8929 27789
* 13396 1
* 278 3042
= 27791 27792
spec 27778 278 27779
spec 27793 1 27794
subst 27760 27785 27761 27790 27795
subst 27760 27761 27158 27784 27796
refl 27749
law 27798
subst 27759 27748 27158 27797 27799
subst 27752 27753 27278 27758 27800
* 27274 1
+ 27791 3042
= 27802 27803
* 27418 1
* 27210 1
+ 27806 59
= 27805 27807
all 27808
spec 80 13210 3729
spec 27809 278 27810
spec 27804 1 27811
subst 27747 27749 27278 27801 27812
refl 27744
law 27814
subst 27746 27739 27278 27813 27815
+ 1 27741
= 27742 27817
refl 27740
law 27819
subst 27818 55 1 8935 27820
subst 27743 27744 27279 27816 27821
* 27275 1
+ 55 27802
= 27823 27824
spec 5842 27271 5843
spec 27825 1 27826
subst 27738 27740 27279 27822 27827
= 27150 64
subst 27829 23006 27272 27493 27153
subst 27735 27736 27279 27828 27830
refl 27732
law 27832
subst 27734 26001 27279 27831 27833
+ 1 27150
= 27156 27835
= 27147 1
= 27147 12143
= 27146 1
= 27146 70
refl 27143
law 27841
subst 27840 23006 27272 27493 27842
subst 27839 27305 27169 27347 27843
refl 27144
law 27845
subst 27838 27143 27169 27844 27846
subst 27837 27196 27162 27228 27847
+ 27144 26001
refl 27849
law 27850
subst 27836 27144 27162 27848 27851
subst 27157 27732 27508 27834 27852
subst 27157 27508 27165 27731 27853
subst 27157 27165 27137 27507 27854
subst 27149 26001 17 27155 27855
subst 27142 27144 722 27145 27856
mp 27138 27139 27857
intro 27858
mp 27135 3729 27859
intro 27860
gen 27861
mp 27129 3729 27862
intro 27863
dne 27864
mp 27126 3729 27865
intro 27866
gen 27867
mp 283 27121 27868
intro 27869
dne 27870
mp 689 27115 27871
intro 27872
intro 27873
intro 27874
gen 27875
gen 27876
gen 27877
gen 27878
gen 27879
mp 699 27108 27880
intro 27881
* 873 1999
+ 127 27883
= 27884 1
* 1 13641
* 1 2858
* 127 127
* 17 27888
* 1 27889
+ 17 2858
+ 5 27891
+ 27890 27892
+ 27887 27893
+ 27886 27894
+ 64 27895
* 5 1999
+ 27897 127
* 27898 340
+ 27899 17
= 1 27900
= 27900 1
+ 27890 27891
+ 27887 27903
+ 27886 27904
+ 64 27905
+ 27906 5
* 5 2856
* 5 13144
* 142 142
* 127 27910
* 5 27911
+ 127 13144
+ 27912 27913
+ 27909 27914
+ 27908 27915
+ 13125 27916
+ 27917 17
= 27918 1
+ 27905 5
+ 64 27920
+ 27916 17
+ 13125 27922
= 27923 14240
= 27922 1
+ 27904 5
+ 27886 27926
+ 27915 17
+ 27908 27928
+ 27908 1
= 27929 27930
= 27928 1
+ 27903 5
+ 27887 27933
+ 27914 17
+ 27909 27935
+ 27909 1
= 27936 27937
= 27935 1
+ 27891 5
+ 27890 27940
+ 27913 17
+ 27912 27942
+ 27912 1
= 27943 27944
= 27942 1
+ 5 2858
+ 17 27947
+ 127 25
+ 17 128
= 27949 27950
spec 5767 5 5768
spec 27951 2858 27952
+ 17 14550
+ 13144 17
+ 127 27955
= 27956 128
spec 13633 5 13634
refl 27954
law 27959
subst 27957 14550 27947 27958 27960
+ 27913 1
+ 127 13631
= 27962 27963
spec 5789 2858 5790
spec 27964 5 27965
subst 27946 27954 27948 27961 27966
subst 27946 27948 27892 27953 27967
refl 27941
law 27969
subst 27945 27940 27892 27968 27970
+ 27914 1
+ 27912 27962
= 27972 27973
* 278 278
* 142 27975
* 17 27976
+ 27977 5
+ 27978 1
+ 27977 8
= 27979 27980
all 27981
spec 23 27890 3729
spec 27982 27891 27983
spec 27974 5 27984
subst 27939 27941 27893 27971 27985
refl 27934
law 27987
subst 27938 27933 27893 27986 27988
+ 27915 1
+ 27909 27972
= 27990 27991
+ 13316 5
+ 27993 1
+ 13316 8
= 27994 27995
all 27996
spec 23 27887 3729
spec 27997 27903 27998
spec 27992 5 27999
subst 27932 27934 27894 27989 28000
refl 27927
law 28002
subst 27931 27926 27894 28001 28003
+ 27916 1
+ 27908 27990
= 28005 28006
* 17 13832
+ 28008 5
+ 28009 1
+ 28008 8
= 28010 28011
all 28012
spec 23 27886 3729
spec 28013 27904 28014
spec 28007 5 28015
subst 27925 27927 27895 28004 28016
refl 27921
law 28018
subst 27924 27920 27895 28017 28019
+ 27917 1
+ 13125 28005
= 28021 28022
spec 14554 27905 14555
spec 28023 5 28024
subst 27919 27921 27896 28020 28025
= 27900 42
= 27899 1
+ 27887 17
+ 64 28029
* 28030 6656
+ 27909 127
+ 13125 28032
* 28033 27447
= 28034 1
+ 64 27886
+ 28036 27904
+ 13125 27908
+ 28038 1
+ 13125 27930
= 28039 28040
spec 14554 27886 14555
spec 28041 27904 28042
* 64 6656
* 28029 6656
+ 28044 28045
* 13125 27447
* 28032 27447
+ 28047 28048
= 28049 1
+ 28036 28045
+ 28038 28048
= 28052 28039
= 28048 1
+ 27887 27890
+ 28055 27891
+ 27909 27912
+ 28057 1
+ 27909 27944
= 28058 28059
spec 27997 27890 27998
spec 28060 27891 28061
* 27887 6656
* 17 6656
+ 28063 28064
* 27909 27447
* 127 27447
+ 28066 28067
= 28068 1
+ 28055 28064
+ 28057 28067
= 28071 28058
= 28067 1
+ 14975 2858
+ 14962 13144
= 28075 13632
spec 53 17 3729
refl 28074
law 28078
subst 28076 14975 17 28077 28079
* 127 335
+ 14962 474
= 28081 28082
spec 13981 51 13982
spec 28083 127 28084
subst 28073 28074 27891 28080 28085
refl 28070
law 28087
subst 28072 28064 27891 28086 28088
+ 1 28067
= 28068 28090
= 28066 1
* 27887 51
* 27887 127
+ 28093 28094
* 27909 51
* 27909 142
+ 28096 28097
= 28098 1
+ 27887 28094
+ 27909 28097
= 28101 27937
= 28097 1
* 2858 127
* 1 28104
* 13144 142
* 5 28106
= 28107 59
* 13144 1
* 127 1687
= 28109 28110
spec 13964 127 13965
spec 28111 127 28112
refl 28105
law 28114
subst 28108 28104 27889 28113 28115
* 27909 1
* 5 28109
= 28117 28118
spec 85 2858 13655
spec 28119 127 28120
subst 28103 28105 27890 28116 28121
refl 28100
law 28123
subst 28102 28094 27890 28122 28124
+ 1 28097
= 28098 28126
spec 53 27887 3729
refl 28095
law 28129
subst 28127 28093 27887 28128 28130
subst 28099 28100 28055 28125 28131
* 27909 335
+ 28096 28117
= 28133 28134
* 13316 8
* 13316 5
* 13316 1
+ 28137 28138
= 28136 28139
all 28140
spec 74 27887 3729
spec 28141 51 28142
spec 28135 127 28143
subst 28092 28095 28055 28132 28144
refl 28065
law 28146
subst 28091 28063 28055 28145 28147
subst 28069 28070 28056 28089 28148
* 28032 1
+ 28117 474
= 28150 28151
* 27993 1
+ 28138 59
= 28153 28154
all 28155
spec 80 27887 3729
spec 28156 17 28157
spec 28152 6656 28158
subst 28054 28065 28056 28149 28159
subst 28054 28056 27904 28062 28160
refl 28051
law 28162
subst 28053 28045 27904 28161 28163
+ 1 28048
= 28049 28165
= 28047 1
* 64 51
* 64 127
+ 28168 28169
* 13125 51
* 13125 142
+ 28171 28172
= 28173 1
+ 64 28169
+ 13125 28172
= 28176 14240
* 13125 1
* 5 70
= 28178 28179
spec 85 5 13655
spec 28180 127 28181
refl 28175
law 28183
subst 28177 28169 27886 28182 28184
+ 1 28172
= 28173 28186
spec 53 64 3729
refl 28170
law 28189
subst 28187 28168 64 28188 28190
subst 28174 28175 28036 28185 28191
* 13125 335
+ 28171 28178
= 28193 28194
* 2858 8
* 2858 5
+ 28197 14008
= 28196 28198
all 28199
spec 74 64 3729
spec 28200 51 28201
spec 28195 127 28202
subst 28167 28170 28036 28192 28203
refl 28046
law 28205
subst 28166 28044 28036 28204 28206
subst 28050 28051 28037 28164 28207
* 28033 1
+ 28178 28150
= 28209 28210
* 14550 1
+ 14008 59
= 28212 28213
all 28214
spec 80 64 3729
spec 28215 28029 28216
spec 28211 6656 28217
subst 28035 28046 28037 28208 28218
subst 28035 28037 27906 28043 28219
* 28030 271
* 28033 340
= 28222 28209
refl 28221
law 28224
subst 28223 271 6656 12162 28225
* 1 340
= 27899 28227
= 27898 1
+ 64 27887
+ 28230 17
+ 13125 27909
+ 28232 1
+ 13125 27937
= 28233 28234
spec 14554 27887 14555
spec 28235 17 28236
= 27898 5776
= 27897 1
* 1 27947
spec 14386 2858 14387
= 27897 59
= 1999 1
= 1999 42
refl 668
law 28245
subst 28244 579 2858 13695 28246
subst 28243 14550 27947 27958 28247
refl 671
law 28249
subst 28242 668 27947 28248 28250
subst 28239 28240 28230 28241 28251
refl 672
law 28253
subst 28238 671 28230 28252 28254
subst 28229 28231 28030 28237 28255
refl 673
law 28257
subst 28228 672 28030 28256 28258
subst 28028 28221 28031 28226 28259
subst 28028 28031 27906 28220 28260
refl 674
law 28262
subst 28027 673 27906 28261 28263
subst 27902 27907 27896 28026 28264
subst 27901 674 27896 28265 28263
+ 27890 27947
+ 27887 28267
+ 27886 28268
+ 64 28269
+ 17 28270
+ 17 13144
+ 27912 28272
+ 27909 28273
+ 27908 28274
+ 13125 28275
+ 127 28276
= 28277 1
+ 17 28269
+ 64 28279
+ 127 28275
+ 13125 28281
= 28282 14240
= 28281 1
+ 17 28268
+ 27886 28285
+ 127 28274
+ 27908 28287
= 28288 27930
= 28287 1
+ 17 28267
+ 27887 28291
+ 127 28273
+ 27909 28293
= 28294 27937
= 28293 1
+ 27890 27948
+ 127 28272
+ 27912 28298
= 28299 27944
refl 28297
law 28301
subst 28300 27948 27892 27953 28302
+ 127 27944
+ 27912 128
= 28304 28305
spec 5767 27890 5768
spec 28306 27947 28307
subst 28296 28297 27893 28303 28308
refl 28292
law 28310
subst 28295 28291 27893 28309 28311
+ 127 27937
+ 27909 128
= 28313 28314
spec 5767 27887 5768
spec 28315 28267 28316
subst 28290 28292 27894 28312 28317
refl 28286
law 28319
subst 28289 28285 27894 28318 28320
+ 127 27930
+ 27908 128
= 28322 28323
spec 5767 27886 5768
spec 28324 28268 28325
subst 28284 28286 27895 28321 28326
refl 28280
law 28328
subst 28283 28279 27895 28327 28329
+ 127 14240
+ 13125 128
= 28331 28332
spec 5767 64 5768
spec 28333 28269 28334
subst 28278 28280 27896 28330 28335
= 27884 128
= 27883 1
+ 1 1965
+ 51 28339
* 28340 27947
+ 5 15960
+ 51 28342
* 28343 28272
= 28344 1
+ 27886 28055
+ 64 28346
+ 27947 28347
+ 27908 28057
+ 13125 28349
+ 28272 28350
= 28351 1
+ 27890 2858
+ 27887 28353
+ 27886 28354
+ 64 28355
+ 5 28356
+ 27912 13144
+ 27909 28358
+ 27908 28359
+ 13125 28360
+ 17 28361
= 28362 1
+ 5 28355
+ 64 28364
+ 17 28360
+ 13125 28366
= 28367 14240
= 28366 1
+ 5 28354
+ 27886 28370
+ 17 28359
+ 27908 28372
= 28373 27930
= 28372 1
+ 5 28353
+ 27887 28376
+ 17 28358
+ 27909 28378
= 28379 27937
+ 17 27944
+ 27912 25
= 28381 28382
spec 14316 27890 14317
spec 28383 2858 28384
refl 28377
law 28386
subst 28380 28376 28267 28385 28387
+ 17 27937
+ 27909 25
= 28389 28390
spec 14316 27887 14317
spec 28391 28353 28392
subst 28375 28377 28268 28388 28393
refl 28371
law 28395
subst 28374 28370 28268 28394 28396
+ 17 27930
+ 27908 25
= 28398 28399
spec 14316 27886 14317
spec 28400 28354 28401
subst 28369 28371 28269 28397 28402
refl 28365
law 28404
subst 28368 28364 28269 28403 28405
spec 14325 28355 14326
subst 28363 28365 28270 28406 28407
+ 2858 28347
+ 5 28409
+ 13144 28350
+ 17 28411
= 28412 25
= 28411 1
+ 2858 28346
+ 64 28415
+ 13144 28349
+ 13125 28417
= 28418 14240
= 28417 1
+ 2858 28055
+ 27886 28421
+ 13144 28057
+ 27908 28423
= 28424 27930
= 28423 1
+ 2858 27890
+ 27887 28427
+ 13144 27912
+ 27909 28429
= 28430 27937
spec 13633 27890 13634
refl 28428
law 28433
subst 28431 28427 28353 28432 28434
+ 13144 27937
+ 27909 13631
= 28436 28437
+ 13210 8
+ 5 16507
= 28439 28440
all 28441
spec 34 2858 3729
spec 28442 27887 28443
spec 28438 27890 28444
subst 28426 28428 28354 28435 28445
refl 28422
law 28447
subst 28425 28421 28354 28446 28448
+ 13144 27930
+ 27908 13631
= 28450 28451
spec 28442 27886 28443
spec 28452 28055 28453
subst 28420 28422 28355 28449 28454
refl 28416
law 28456
subst 28419 28415 28355 28455 28457
+ 13144 14240
+ 13125 13631
= 28459 28460
spec 28442 64 28443
spec 28461 28346 28462
subst 28414 28416 28356 28458 28463
refl 28410
law 28465
subst 28413 28409 28356 28464 28466
+ 28272 1
+ 17 13631
= 28468 28469
spec 14368 2858 14369
spec 28470 28347 28471
subst 28352 28410 28357 28467 28472
subst 28352 28357 28270 28408 28473
* 51 27947
* 28339 27947
+ 28475 28476
* 51 28272
* 28342 28272
+ 28478 28479
= 28480 1
+ 27947 28476
+ 28272 28479
= 28483 28468
= 28479 1
+ 27886 27890
+ 28230 28486
+ 27908 27912
+ 28232 28488
= 28489 1
+ 27887 28486
+ 64 28491
+ 27909 28488
+ 13125 28493
= 28494 14240
+ 27909 27930
+ 27908 27937
= 28496 28497
+ 13316 1
+ 5 28499
= 27995 28500
all 28501
spec 34 27887 3729
spec 28502 27886 28503
spec 28498 27890 28504
refl 28492
law 28506
subst 28495 28491 28346 28505 28507
spec 28235 28486 28236
subst 28490 28492 28347 28508 28509
* 1965 27947
+ 28240 28511
* 5 28272
* 15960 28272
+ 28513 28514
= 28515 1
+ 28230 28511
+ 28232 28514
= 28518 28233
= 28514 1
* 1965 5
* 1965 2858
+ 28521 28522
* 15960 17
* 15960 13144
+ 28524 28525
= 28526 1
+ 27886 28522
+ 27908 28525
= 28529 27930
= 28525 1
* 127 2858
* 1 28532
* 142 13144
* 5 28534
= 28535 59
= 28534 1
* 579 127
* 1172 142
= 28539 13692
refl 28538
law 28541
subst 28540 579 2858 13695 28542
= 1 28539
* 1172 1
* 142 474
= 28545 28546
spec 16215 17 16216
spec 28547 127 28548
subst 28544 28538 28532 28549 28542
subst 28537 28538 28104 28543 28550
subst 28537 28104 27889 28113 28551
refl 28533
law 28553
subst 28536 28532 27889 28552 28554
* 15960 1
* 5 1687
= 28556 28557
spec 85 127 13655
spec 28558 2858 28559
subst 28531 28533 27890 28555 28560
refl 28528
law 28562
subst 28530 28522 27890 28561 28563
+ 1 28525
= 28526 28565
= 28524 1
* 1 163
* 5 161
= 28569 59
spec 13693 5 13694
refl 28568
law 28572
subst 28570 163 13641 28571 28573
spec 28558 5 28559
subst 28567 28568 27886 28574 28575
refl 28523
law 28577
subst 28566 28521 27886 28576 28578
subst 28527 28528 28486 28564 28579
* 15960 25
+ 28524 28556
= 28581 28582
* 13623 8
* 13623 5
* 13623 1
+ 28585 28586
= 28584 28587
all 28588
spec 74 1965 3729
spec 28589 5 28590
spec 28583 2858 28591
subst 28520 28523 28486 28580 28592
refl 28517
law 28594
subst 28519 28511 28486 28593 28595
+ 1 28514
= 28515 28597
refl 28512
law 28599
subst 28598 28240 28230 28241 28600
subst 28516 28517 28487 28596 28601
* 28342 1
+ 59 28556
= 28603 28604
spec 79 1965 27385
spec 28605 27947 28606
subst 28485 28512 28487 28602 28607
subst 28485 28487 28347 28510 28608
refl 28482
law 28610
subst 28484 28476 28347 28609 28611
+ 1 28479
= 28480 28613
= 28478 1
* 51 2858
+ 252 28616
* 51 13144
+ 5818 28618
= 28619 1
+ 5 28616
+ 17 28618
= 28622 25
spec 56 2858 3729
refl 28621
law 28625
subst 28623 28616 2858 28624 28626
+ 1 28618
= 28619 28628
refl 28617
law 28630
subst 28629 252 5 14409 28631
subst 28620 28621 27947 28627 28632
spec 14416 2858 14422
subst 28615 28617 27947 28633 28634
refl 28477
law 28636
subst 28614 28475 27947 28635 28637
subst 28481 28482 28348 28612 28638
* 28343 1
+ 55 28603
= 28640 28641
spec 5842 28339 5843
spec 28642 27947 28643
subst 28345 28477 28348 28639 28644
subst 28345 28348 28270 28474 28645
* 28340 668
* 28343 1999
= 28648 28640
refl 28647
law 28650
subst 28649 668 27947 28248 28651
* 1 1999
= 27883 28653
= 873 1
+ 28339 51
+ 28342 51
= 28657 1
+ 51 1965
+ 1 28659
+ 5 335
+ 51 8
= 28661 28662
spec 34 1 3729
spec 33 51 28664
spec 28663 1965 28665
+ 1965 51
+ 1 28667
+ 15960 51
+ 5 28669
= 28670 8
+ 15960 1
+ 1 15960
= 28672 28673
spec 15 1965 3729
spec 28674 51 28675
refl 28668
law 28677
subst 28671 28667 28659 28676 28678
+ 28342 1
+ 5 28672
= 28680 28681
spec 22 1965 27265
spec 28682 51 28683
subst 28658 28668 28660 28679 28684
subst 28658 28660 28340 28666 28685
s 28339
= 1 28657
+ 28339 0
s 28689
+ 28342 0
s 28691
= 28692 208
add0 28339
law 28694
refl 28690
law 28696
subst 28693 28689 28339 28695 28697
addS 28339 0
law 28699
subst 28658 28690 28687 28698 28700
refl 28656
law 28702
subst 28688 28656 28687 28701 28703
= 873 208
= 775 1
* 6656 1
* 27447 5
= 28708 1
+ 55 474
+ 252 1685
= 28711 1
+ 1 474
+ 5 1685
= 28714 8
refl 28713
law 28716
subst 28715 474 1965 18377 28717
+ 1 1685
= 28711 28719
refl 28710
law 28721
subst 28720 55 1 8935 28722
subst 28712 28713 28339 28718 28723
* 27447 1
+ 55 1687
= 28725 28726
spec 5842 127 5843
spec 28727 1 28728
subst 28709 28710 28339 28724 28729
= 775 64
refl 519
law 28732
subst 28731 271 6656 12162 28733
subst 28706 28707 28339 28730 28734
refl 667
law 28736
subst 28705 519 28339 28735 28737
subst 28655 28687 28656 28704 28738
subst 28655 28656 28340 28686 28739
refl 669
law 28741
subst 28654 667 28340 28740 28742
subst 28338 28647 28341 28652 28743
subst 28338 28341 28270 28646 28744
refl 670
law 28746
subst 28337 669 28270 28745 28747
subst 27885 28271 27896 28336 28748
subst 27885 27896 674 28266 28749
gen 28750
gen 28751
gen 28752
gen 28753
mp 679 27882 28754
intro 28755
imp 648 26709
all 28757
imp 28758 89
all 28759
imp 28760 89
imp 219 28761
all 28762
spec 28762 1 3729
spec 107 1 3729
mp 107 28764 28765
intro 28766
imp 518 26709
all 28768
imp 28769 89
all 28770
imp 28771 89
imp 605 28772
imp 28762 28773
all 28774
imp 270 657
all 28776
imp 28777 89
all 28778
imp 28779 89
imp 112 28780
ind 28762
s 19910
* 28783 1
* 534 0
s 28785
= 28784 28786
imp 28787 89
all 28788
imp 28789 89
imp 270 28790
all 28791
spec 28778 0 3729
mp 28792 28793 23986
intro 28794
intro 28795
mp 28781 28782 28796
mp 605 12816 3729
mp 219 3729 28798
* 23096 17
s 28800
= 26719 28801
imp 28802 89
all 28803
imp 28804 89
imp 18937 28805
all 28806
imp 28807 89
all 28808
imp 28809 89
* 610 5
= 28811 26908
imp 28812 89
all 28813
imp 28814 89
imp 28815 89
all 28816
* 724 5
= 28818 26919
imp 28819 89
all 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 2027 28825
imp 14899 28826
imp 25495 28827
imp 2244 28828
imp 19901 1080
imp 352 28830
all 28831
* 892 5
s 26944
= 28833 28834
imp 28835 89
all 28836
imp 28837 89
imp 28838 89
all 28839
imp 28840 89
imp 605 28841
imp 25606 28842
imp 28832 28843
imp 6950 28844
all 28845
imp 590 2211
imp 352 28847
all 28848
* 1745 5
* 21781 1
s 28851
= 28850 28852
imp 28853 89
all 28854
imp 28855 89
imp 28856 89
all 28857
imp 28858 89
imp 605 28859
imp 601 28860
imp 28849 28861
imp 7046 28862
all 28863
all 28864
spec 626 127 3729
spec 28865 17 28866
spec 28846 17 28867
spec 28829 5 28868
mp 339 28869 3729
mp 597 28870 3729
mp 14895 28871 14918
mp 1766 28872 3729
* 27048 17
s 28874
= 27076 28875
imp 28876 89
all 28877
imp 28878 89
imp 2072 28879
all 28880
imp 28881 89
all 28882
imp 28883 89
* 25725 1
* 25756 17
s 28886
= 28885 28887
imp 28888 89
all 28889
imp 28890 89
imp 1195 28891
all 28892
imp 28893 89
all 28894
imp 28895 89
* 142 28875
+ 28897 17
* 27048 28898
s 28899
= 27076 28900
imp 28901 89
all 28902
imp 28903 89
imp 2072 28904
all 28905
* 17 26908
+ 28907 1
spec 28894 28908 3729
* 1745 1
= 28910 5
imp 28911 89
all 28912
imp 28913 89
s 27150
* 26767 28915
* 127 28915
+ 28917 5
* 23096 28918
s 28919
= 1 28900
* 27048 1
s 28922
* 142 28923
+ 28924 1
* 27048 28925
s 28926
* 27050 28923
= 28927 28928
* 25756 1
s 28930
* 5 28931
+ 28932 1
* 25756 28933
s 28934
* 25756 5
s 28936
* 28937 28931
= 28935 28938
all 28939
spec 636 23096 3729
spec 28940 127 28941
spec 28929 5 28942
refl 28920
law 28944
subst 28921 28920 28916 28943 28945
imp 3034 89
* 27050 28875
= 27076 28948
imp 28949 89
all 28950
imp 28951 89
* 25756 278
s 28953
= 28910 28954
imp 28955 89
all 28956
imp 28957 89
* 28954 5
= 28910 28959
imp 28960 89
all 28961
imp 28962 89
imp 28958 28963
= 27000 17
imp 28965 89
all 28966
imp 28967 89
= 27000 69
imp 28969 89
all 28970
imp 28971 89
imp 28968 28972
all 28973
* 208 722
s 28975
spec 485 28976 3729
spec 28974 26767 28977
spec 28964 28915 28978
= 28885 28954
imp 28980 89
all 28981
imp 28982 89
imp 941 28983
spec 28984 1 3729
spec 224 142 23374
spec 487 142 23376
mp 2072 28987 3729
mp 24966 28986 28988
mp 28947 28989 3729
mp 1156 28985 28990
mp 27080 28979 28991
mp 28952 3729 28992
intro 28993
* 25756 127
s 28995
* 28954 28996
= 28885 28997
imp 28998 89
all 28999
imp 29000 89
subst 243 1 142 3729 7787
* 1191 288
s 29003
* 29004 1
= 29005 5
imp 29006 89
all 29007
imp 29008 89
* 28915 26767
= 1 28948
* 27050 1
* 1 27050
= 29012 29013
spec 66 26767 3729
spec 29014 28915 29015
refl 28916
law 29017
subst 29011 28916 29010 29016 29018
* 21751 1
= 29020 28875
imp 29021 89
all 29022
imp 29023 89
= 29005 28996
imp 29025 89
all 29026
imp 29027 89
* 28996 5
= 29005 29029
imp 29030 89
all 29031
imp 29032 89
imp 29028 29033
* 3429 293
s 29035
* 29036 1
= 29037 17
imp 29038 89
all 29039
imp 29040 89
= 29037 69
imp 29042 89
all 29043
imp 29044 89
imp 29041 29045
all 29046
spec 485 21722 3729
spec 29047 28915 29048
spec 29034 26767 29049
* 21722 17
= 29051 28915
spec 29022 17 3729
mp 29052 29053 3729
intro 29054
mp 29024 29050 29055
subst 29009 29010 28916 29019 29056
subst 29001 142 1 29002 29057
mp 28952 3729 29058
intro 29059
mp 28947 28994 29060
intro 29061
dne 29062
subst 28914 28916 28920 28946 29063
intro 29064
gen 29065
mp 28906 28909 29066
intro 29067
mp 28896 3729 29068
intro 29069
gen 29070
mp 28814 3729 29071
intro 29072
dne 29073
mp 28884 3729 29074
intro 29075
gen 29076
mp 28817 28873 29077
intro 29078
dne 29079
mp 28810 3729 29080
intro 29081
gen 29082
mp 28760 28799 29083
intro 29084
dne 29085
intro 29086
intro 29087
gen 29088
mp 28775 28797 29089
mp 28763 28767 29090
intro 29091
intro 29092
gen 29093
gen 29094
mp 666 28756 29095
intro 29096
* 17 24621
+ 29098 5
* 127 29099
s 29100
= 29101 1
* 5 305
* 1 29103
+ 8526 13125
+ 29104 29105
+ 51 29106
s 579
* 29108 24621
= 1 29109
= 29109 1
+ 51 13125
+ 51 8526
* 29112 29113
+ 51 2858
+ 51 13641
* 29115 29116
= 29117 1
+ 29104 13125
+ 29113 29119
* 5 27889
+ 29121 2858
+ 29116 29122
= 29123 1
+ 8526 29119
+ 51 29125
+ 13641 29122
+ 51 29127
= 29128 335
+ 29121 1
+ 13641 29130
+ 29121 14824
= 29131 29132
+ 2856 8
+ 2856 1
+ 5 29135
= 29134 29136
all 29137
spec 34 8526 3729
spec 29138 29104 29139
spec 29133 13125 29140
refl 29126
law 29142
subst 29129 29125 29106 29141 29143
+ 29116 1
+ 51 14824
= 29145 29146
+ 1643 1
= 29148 28662
all 29149
spec 23 51 3729
spec 29150 8526 29151
spec 29147 29119 29152
subst 29124 29126 29107 29144 29153
* 51 29113
* 13125 29113
+ 29155 29156
* 51 29116
* 2858 29116
+ 29158 29159
= 29160 1
+ 29113 29156
+ 29116 29159
= 29163 29145
= 29159 1
+ 13125 29104
+ 2858 1
+ 1 2858
= 29167 29168
spec 15 13125 3729
spec 29169 29104 29170
* 13125 8526
+ 28171 29172
* 2858 51
* 2858 13641
+ 29174 29175
= 29176 1
+ 13125 29172
+ 2858 29175
= 29179 29167
= 29175 1
* 1 305
* 5 29182
* 5 27888
* 17 29184
= 29185 1
* 64 305
spec 28180 305 28181
* 59 305
* 69 27888
* 1 27888
= 29190 29191
= 70 8526
spec 66 5 3729
spec 29193 1 29194
refl 29189
law 29196
subst 29192 59 64 29195 29197
= 1 29190
spec 13448 1 13449
spec 84 305 29200
subst 29199 29189 29183 29201 29197
subst 29186 29189 29187 29198 29202
subst 29186 29187 29104 29188 29203
* 17 8526
* 5 29205
* 127 13641
* 17 29207
= 29208 70
= 29207 1
* 8526 17
spec 13951 17 13952
* 70 17
* 163 127
= 29214 1965
refl 29213
law 29216
subst 29215 70 8526 13682 29217
= 1 29214
spec 13447 17 13966
subst 29219 29213 29205 29220 29217
subst 29210 29213 29211 29218 29221
subst 29210 29211 29182 29212 29222
refl 29206
law 29224
subst 29209 29205 29182 29223 29225
spec 14010 8526 14011
subst 29181 29206 29183 29226 29227
subst 29181 29183 29104 29204 29228
refl 29178
law 29230
subst 29180 29172 29104 29229 29231
+ 1 29175
= 29176 29233
spec 53 13125 3729
refl 29173
law 29236
subst 29234 28171 13125 29235 29237
subst 29177 29178 29166 29232 29238
* 2858 335
+ 29174 14008
= 29240 29241
* 13144 8
* 13144 5
+ 29244 28109
= 29243 29245
all 29246
spec 74 13125 3729
spec 29247 51 29248
spec 29242 8526 29249
subst 29165 29173 29166 29239 29250
subst 29165 29166 29119 29171 29251
refl 29162
law 29253
subst 29164 29156 29119 29252 29254
+ 1 29159
= 29160 29256
= 29158 1
* 51 8526
+ 7549 29259
* 51 13641
+ 7549 29261
= 29262 1
+ 51 29259
+ 51 29261
= 29265 335
spec 56 8526 3729
refl 29264
law 29268
subst 29266 29259 8526 29267 29269
+ 1 29261
= 29262 29271
refl 29260
law 29273
subst 29272 7549 51 7580 29274
subst 29263 29264 29113 29270 29275
* 51 335
+ 7549 55
= 29277 29278
spec 14420 51 14421
spec 29279 8526 29280
subst 29258 29260 29113 29276 29281
refl 29157
law 29283
subst 29257 29155 29113 29282 29284
subst 29161 29162 29120 29255 29285
* 29115 1
+ 55 14008
= 29287 29288
spec 5842 13125 5843
spec 29289 29113 29290
subst 29118 29157 29120 29286 29291
subst 29118 29120 29107 29154 29292
* 29112 628
* 29115 24621
= 29295 29287
= 24621 1
+ 8526 51
+ 1 13641
= 14824 29299
spec 15 8526 3729
spec 29300 51 29301
s 8526
+ 13641 51
= 1 29304
= 29304 1
+ 8526 0
s 29307
+ 13641 0
s 29309
= 29310 208
add0 8526
law 29312
refl 29308
law 29314
subst 29311 29307 8526 29313 29315
addS 8526 0
law 29317
subst 29306 29308 29303 29316 29318
refl 29298
law 29320
subst 29305 29298 29303 29319 29321
= 24621 208
refl 628
law 29324
subst 29323 70 8526 13682 29325
subst 29297 29303 29298 29322 29326
subst 29297 29298 29113 29302 29327
refl 29294
law 29329
subst 29296 628 29113 29328 29330
* 1 24621
= 29109 29332
= 29108 1
+ 13125 51
spec 29169 51 29170
s 13125
+ 2858 51
= 1 29338
= 29338 1
+ 13125 0
s 29341
+ 2858 0
s 29343
= 29344 208
add0 13125
law 29346
refl 29342
law 29348
subst 29345 29341 13125 29347 29349
addS 13125 0
law 29351
subst 29340 29342 29337 29350 29352
refl 29335
law 29354
subst 29339 29335 29337 29353 29355
= 29108 208
refl 410
law 29358
subst 29357 69 13125 13862 29359
subst 29334 29337 29335 29356 29360
subst 29334 29335 29112 29336 29361
refl 633
law 29363
subst 29333 410 29112 29362 29364
subst 29111 29294 29114 29331 29365
subst 29111 29114 29107 29293 29366
subst 29110 633 29107 29367 29364
+ 29106 51
+ 13641 2858
+ 29121 29370
+ 29371 51
= 29372 1
+ 51 29105
+ 29104 29374
+ 29121 335
+ 51 29130
= 29376 29377
* 17 27911
+ 29379 8
+ 29379 1
+ 5 29381
= 29380 29382
all 29383
spec 34 29104 3729
spec 29384 51 29385
spec 29378 29105 29386
+ 29105 51
+ 29104 29388
+ 29370 51
+ 29121 29390
= 29391 29130
= 29390 1
+ 8526 29112
+ 13641 335
= 29395 29146
spec 29138 51 29139
spec 29396 13125 29397
+ 8526 29335
+ 13641 29338
= 29400 14824
refl 29399
law 29402
subst 29401 29335 29112 29336 29403
+ 29370 1
+ 13641 29167
= 29405 29406
+ 2856 5
+ 29408 1
= 29409 29134
all 29410
spec 23 8526 3729
spec 29411 13125 29412
spec 29407 51 29413
subst 29393 29399 29394 29404 29414
subst 29393 29394 29374 29398 29415
refl 29389
law 29417
subst 29392 29388 29374 29416 29418
+ 29371 1
+ 29121 29405
= 29420 29421
+ 29379 5
+ 29423 1
= 29424 29380
all 29425
spec 23 29104 3729
spec 29426 29105 29427
spec 29422 51 29428
subst 29373 29389 29375 29419 29429
subst 29373 29375 29107 29387 29430
s 29106
= 1 29372
+ 29106 0
s 29434
+ 29371 0
s 29436
= 29437 208
add0 29106
law 29439
refl 29435
law 29441
subst 29438 29434 29106 29440 29442
addS 29106 0
law 29444
subst 29373 29435 29432 29443 29445
refl 29369
law 29447
subst 29433 29369 29432 29446 29448
= 29101 208
= 29100 1
* 1 13125
+ 29452 5
+ 1 29453
* 17 29454
* 5 2858
+ 29456 17
+ 5 29457
* 127 29458
= 29459 1
* 17 29453
+ 70 29461
* 127 29457
+ 163 29463
= 29464 1
+ 8526 29461
+ 13641 29463
= 29467 14824
= 29463 1
* 17 29452
+ 29470 69
* 127 29456
+ 29472 579
= 29473 1
+ 29104 69
+ 29121 579
= 29476 29130
refl 29475
law 29478
subst 29477 69 13125 13862 29479
+ 1 579
= 29473 29481
= 29472 1
* 17 13125
* 1 29484
* 5 28532
= 29486 59
= 28532 1
* 13125 17
spec 14010 17 14011
* 69 17
= 28538 1965
refl 29491
law 29493
subst 29492 69 13125 13862 29494
= 1 28538
spec 14022 17 14023
subst 29496 29491 29484 29497 29494
subst 29488 29491 29489 29495 29498
subst 29488 29489 29103 29490 29499
refl 29485
law 29501
subst 29487 29484 29103 29500 29502
* 8526 13125
spec 13951 13125 13952
* 70 13125
* 163 2858
= 29507 27887
refl 29506
law 29509
subst 29508 70 8526 13682 29510
= 1 29507
spec 13447 13125 13966
subst 29512 29506 29470 29513 29510
subst 29483 29506 29504 29511 29514
subst 29483 29504 29485 29505 29515
subst 29483 29485 29104 29503 29516
refl 29471
law 29518
subst 29482 29470 29104 29517 29519
subst 29474 29475 29119 29480 29520
+ 29456 1
* 127 29522
+ 29472 474
= 29523 29524
spec 13981 29452 13982
spec 29525 5 29526
subst 29469 29471 29119 29521 29527
refl 29466
law 29529
subst 29468 29461 29119 29528 29530
+ 1 29463
= 29464 29532
refl 29462
law 29534
subst 29533 70 8526 13682 29535
subst 29465 29466 29125 29531 29536
spec 13981 1 13982
spec 27328 29453 29538
subst 29460 29462 29125 29537 29539
subst 29460 29125 29106 29141 29540
= 29100 474
= 29099 1
+ 29453 1
+ 29457 5
= 29545 1
+ 29452 13
+ 29456 8
+ 5 29522
= 29548 29549
* 17 13144
+ 29551 8
+ 29551 1
+ 5 29553
= 29552 29554
all 29555
spec 34 29452 3729
spec 29556 1 29557
spec 29550 5 29558
+ 29452 8
+ 29456 18
= 29561 29522
refl 29560
law 29563
subst 29562 8 13 18439 29564
+ 29457 1
+ 29456 25
= 29566 29567
+ 29551 5
+ 29569 1
= 29570 29552
all 29571
spec 23 29452 3729
spec 29572 5 29573
spec 29568 1 29574
subst 29546 29560 29547 29565 29575
subst 29546 29547 29454 29559 29576
= 29099 13
= 29098 1
* 5 29113
* 17 29116
= 29581 1
+ 5 29452
spec 14637 29452 14638
* 5 8526
+ 8982 29585
* 17 13641
+ 14975 29587
= 29588 1
+ 5 29585
+ 17 29587
= 29591 25
= 29587 1
* 64 17
spec 28180 17 28181
* 59 17
* 69 127
= 29597 1965
refl 29596
law 29599
subst 29598 59 64 29195 29600
= 1 29597
spec 84 17 29200
subst 29602 29596 29585 29603 29600
subst 29593 29596 29594 29601 29604
subst 29593 29594 29452 29595 29605
refl 29590
law 29607
subst 29592 29585 29452 29606 29608
+ 1 29587
= 29588 29610
refl 29586
law 29612
subst 29611 8982 5 15111 29613
subst 29589 29590 29583 29609 29614
spec 27344 8526 27345
subst 29582 29586 29583 29615 29616
subst 29582 29583 29453 29584 29617
= 29098 70
refl 629
law 29620
subst 29619 628 29113 29328 29621
subst 29579 29580 29453 29618 29622
refl 630
law 29624
subst 29578 629 29453 29623 29625
subst 29543 29544 29454 29577 29626
refl 631
law 29628
subst 29542 630 29454 29627 29629
subst 29451 29455 29106 29541 29630
refl 632
law 29632
subst 29450 631 29106 29631 29633
subst 29102 29432 29369 29449 29634
subst 29102 29369 29107 29431 29635
subst 29102 29107 633 29368 29636
gen 29637
gen 29638
gen 29639
mp 637 29097 29640
intro 29641
* 10603 5
* 21722 1
s 29644
= 29643 29645
imp 29646 89
all 29647
imp 29648 89
imp 29649 89
all 29650
imp 29651 89
= 58 278
imp 29653 89
all 29654
spec 25494 208 3729
spec 460 1 3729
mp 460 29656 29657
imp 842 201
imp 12475 29659
spec 10711 17 10712
spec 29660 127 29661
+ 208 5
= 29663 17
spec 646 5 3729
+ 6 17
= 29666 1
+ 51 13
+ 183 5
= 1 29669
= 29669 1
+ 5759 5
= 29672 1
+ 51 18
= 29674 335
refl 28662
law 29676
subst 29675 8 13 18439 29677
+ 5759 1
+ 51 25
= 29679 29680
spec 29150 5 29151
spec 29681 1 29682
subst 29673 28662 29668 29678 29683
= 29669 13
= 183 1
spec 14637 51 14638
= 1 5771
= 5771 1
= 6637 208
refl 14460
law 29691
subst 29690 14459 5 17622 29692
addS 5 0
law 29694
subst 29689 14460 6 29693 29695
refl 14454
law 29697
subst 29688 14454 6 29696 29698
subst 29686 14454 1643 29687 29699
refl 7
law 29701
subst 29685 6 1643 29700 29702
subst 29671 29148 29668 29684 29703
subst 29670 7 29668 29704 29702
+ 335 5
spec 29150 1 29151
spec 29149 5 29707
= 29666 42
refl 29663
law 29710
subst 29709 208 335 14473 29711
subst 29667 29706 29668 29708 29712
subst 29667 29668 7 29705 29713
subst 29667 7 17 3729 29714
mp 29664 29665 29715
intro 29716
mp 648 29662 29717
mp 2812 29718 3729
mp 2027 29658 29719
* 23231 5
s 29020
= 29721 29722
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
all 29727
imp 29728 89
* 10603 1
* 10602 10602
* 10602 29731
s 29732
= 29730 29733
imp 29734 89
all 29735
= 335 10602
imp 29737 89
all 29738
imp 29739 89
spec 577 606 3729
= 335 775
imp 29742 89
all 29743
imp 29744 89
imp 352 29745
imp 12246 29746
spec 472 183 3729
spec 29747 278 29748
mp 19855 29749 26886
mp 6950 29750 3729
mp 29740 29741 29751
* 770 288
s 29753
* 29754 5
s 29005
= 29755 29756
imp 29757 89
all 29758
imp 29759 89
imp 29760 89
all 29761
imp 29762 89
* 340 17
* 340 23230
* 29764 29765
+ 29766 5
* 23231 29767
= 29768 29722
imp 29769 89
all 29770
imp 29771 89
* 271 10602
* 5061 29773
+ 29774 1
spec 29761 29775 3729
* 10603 29775
* 21722 29774
s 29778
= 29777 29779
spec 29770 29774 3729
= 29768 1
* 10603 29774
+ 29783 29730
* 23231 29766
+ 29785 29721
= 29786 1
+ 29783 29733
* 23230 23230
* 23230 29789
s 29790
+ 29785 29791
= 29792 1
* 723 29774
s 29794
+ 29783 29795
* 10659 29766
s 29797
+ 29785 29798
= 29799 1
+ 10603 723
* 29801 29774
s 29802
+ 23231 10659
* 29804 29766
s 29805
* 1 29766
s 29807
= 29806 29808
= 1 21751
= 21751 1
+ 271 183
* 29812 722
s 29813
+ 340 271
* 29815 385
s 29816
= 29817 1
+ 10602 723
s 29819
= 1 29804
+ 23231 1
+ 23230 1
s 29823
= 29822 29824
spec 11 10602 3729
spec 29825 723 29826
refl 29801
law 29828
subst 29821 29801 29820 29827 29829
= 29817 208
* 29815 1
+ 778 519
= 29832 29833
+ 770 5
* 29835 1
+ 8422 59
= 29836 29837
all 29838
spec 80 271 3729
spec 29839 183 29840
spec 29834 722 29841
refl 29814
law 29843
subst 29831 29813 29819 29842 29844
subst 29818 29820 29801 29830 29845
s 13433
= 21751 29847
+ 271 17
s 29849
= 1 29815
addS 271 17
law 29852
refl 29812
law 29854
subst 29851 29812 29850 29853 29855
= 770 208
+ 340 127
= 1 29858
refl 29849
law 29860
subst 29859 29849 142 3729 29861
refl 340
law 29863
subst 29857 142 29849 29862 29864
subst 27468 29850 29812 29856 29865
refl 21722
law 29867
subst 29848 340 29812 29866 29868
subst 29811 29814 29801 29846 29869
subst 29810 21722 29801 29870 29868
refl 29803
law 29872
subst 29809 29801 21722 29871 29873
+ 29783 29794
s 29875
+ 29785 29797
s 29877
= 29878 208
= 1 29805
* 29804 1
* 23231 1
* 10659 1
+ 29882 29883
= 29881 29884
+ 29754 5
* 29886 1
* 29754 1
+ 29888 59
= 29887 29889
all 29890
spec 80 10603 3729
spec 29891 723 29892
spec 29885 29774 29893
refl 29802
law 29895
subst 29880 29802 29875 29894 29896
refl 29876
law 29898
subst 29879 29875 29802 29897 29899
addS 29783 29794
law 29901
subst 29800 29876 29803 29900 29902
subst 29800 29803 29779 29874 29903
+ 29785 208
= 29792 29905
= 1 29797
= 29797 1
* 183 5061
* 722 29773
* 29909 29910
* 385 29765
* 1 29912
= 29913 29790
* 271 29764
= 1 29915
= 29915 1
* 271 1655
* 340 20967
= 29919 778
refl 29918
law 29921
subst 29920 1655 722 3729 29922
+ 29456 13641
+ 13125 29924
+ 5 29925
= 1 29919
= 29919 1
+ 5 13125
* 6656 29929
* 27447 27891
= 29931 1
+ 29929 29924
+ 27891 1
+ 17 29167
= 29934 29935
spec 14368 13125 14369
spec 29936 29924 29937
* 51 29929
* 127 29929
+ 29939 29940
* 51 27891
* 142 27891
+ 29942 29943
= 29944 1
+ 29929 29940
+ 27891 29943
= 29947 29934
= 29943 1
+ 13641 29456
+ 1 2856
= 29135 29951
spec 15 13641 3729
spec 29952 29456 29953
* 127 13125
+ 163 29955
* 142 2858
+ 161 29957
= 29958 1
+ 13641 29955
+ 2856 29957
= 29961 29135
= 29957 1
* 5 579
* 17 1172
= 29965 70
refl 29964
law 29967
subst 29966 579 2858 13695 29968
* 13641 17
* 2856 1
* 17 1687
= 29971 29972
spec 13448 127 13449
spec 29973 17 29974
* 163 17
* 161 127
= 29977 1965
refl 29976
law 29979
subst 29978 163 13641 28571 29980
= 1 29977
* 161 1
* 142 70
= 29983 29984
spec 16215 5 16216
spec 29985 17 29986
subst 29982 29976 29955 29987 29980
subst 29963 29976 29970 29981 29988
subst 29963 29970 29964 29975 29989
subst 29963 29964 29456 29969 29990
refl 29960
law 29992
subst 29962 29955 29456 29991 29993
+ 1 29957
= 29958 29995
refl 29956
law 29997
subst 29996 163 13641 28571 29998
subst 29959 29960 29950 29994 29999
* 142 25
+ 161 1687
= 30001 30002
* 278 8
+ 2425 2427
= 30004 30005
all 30006
spec 74 127 3729
spec 30007 5 30008
spec 30003 13125 30009
subst 29949 29956 29950 30000 30010
subst 29949 29950 29924 29954 30011
refl 29946
law 30013
subst 29948 29940 29924 30012 30014
+ 1 29943
= 29944 30016
= 29942 1
* 51 13125
+ 252 30019
+ 5818 28616
= 30021 1
+ 5 30019
+ 17 28616
= 30024 25
spec 56 13125 3729
refl 30023
law 30027
subst 30025 30019 13125 30026 30028
+ 1 28616
= 30021 30030
refl 30020
law 30032
subst 30031 252 5 14409 30033
subst 30022 30023 29929 30029 30034
spec 14416 13125 14422
subst 30018 30020 29929 30035 30036
refl 29941
law 30038
subst 30017 29939 29929 30037 30039
subst 29945 29946 29933 30015 30040
spec 28727 29929 28728
subst 29932 29941 29933 30041 30042
subst 29932 29933 29926 29938 30043
* 6656 1655
* 27447 20967
= 30046 28725
= 20967 1
* 5759 5
* 6656 17
= 30050 1
+ 252 69
+ 5818 579
= 30053 1
+ 5 69
+ 17 579
= 30056 25
refl 30055
law 30058
subst 30057 69 13125 13862 30059
= 30053 29481
refl 30052
law 30062
subst 30061 252 5 14409 30063
subst 30054 30055 29929 30060 30064
= 28707 28710
spec 5842 17 5843
spec 30066 5 30067
subst 30051 30052 29929 30065 30068
= 20967 8526
refl 1655
law 30071
subst 30070 183 5759 6652 30072
subst 30048 30049 29929 30069 30073
refl 30045
law 30075
subst 30047 1655 29929 30074 30076
* 1 20967
= 29919 30078
subst 30079 271 6656 12162 29922
subst 29928 30045 29930 30077 30080
subst 29928 29930 29926 30044 30081
subst 29927 29918 29926 30082 29922
+ 5 13641
* 5759 30084
+ 17 2856
* 6656 30086
= 30087 1
+ 13125 29456
+ 30084 30089
+ 2858 29551
+ 30086 30091
= 30092 1
+ 13641 30089
+ 5 30094
+ 2856 30091
+ 17 30096
= 30097 25
= 30096 1
+ 13125 29950
+ 2856 29551
+ 2858 30101
= 30102 29167
refl 30100
law 30104
subst 30103 29950 29924 29954 30105
+ 2856 29167
+ 2858 29135
= 30107 30108
+ 13832 8
+ 5 13833
= 30110 30111
all 30112
spec 34 13641 3729
spec 30113 13125 30114
spec 30109 29456 30115
subst 30099 30100 29925 30106 30116
refl 30095
law 30118
subst 30098 30094 29925 30117 30119
+ 30086 1
+ 17 29135
= 30121 30122
spec 14368 13641 14369
spec 30123 30089 30124
subst 30093 30095 29926 30120 30125
* 51 30084
* 17 30084
+ 30127 30128
* 51 30086
* 127 30086
+ 30130 30131
= 30132 1
+ 30084 30128
+ 30086 30131
= 30135 30121
= 30131 1
+ 69 29587
* 127 2856
+ 579 30139
= 30140 1
+ 13125 29587
+ 2858 30139
= 30143 29167
= 30139 1
* 13125 127
spec 14010 127 14011
* 579 142
= 30148 13692
refl 29597
law 30150
subst 30149 69 13125 13862 30151
= 1 30148
spec 14022 127 14023
subst 30153 29597 29587 30154 30151
subst 30145 29597 30146 30152 30155
subst 30145 30146 29456 30147 30156
refl 30142
law 30158
subst 30144 29587 29456 30157 30159
+ 1 30139
= 30140 30161
refl 30138
law 30163
subst 30162 69 13125 13862 30164
subst 30141 30142 30089 30160 30165
* 127 25
+ 579 474
= 30167 30168
spec 13981 5 13982
spec 30169 13641 30170
subst 30137 30138 30089 30166 30171
refl 30134
law 30173
subst 30136 30128 30089 30172 30174
+ 1 30131
= 30132 30176
= 30130 1
+ 252 29261
* 51 2856
+ 5818 30180
= 30181 1
+ 5 29261
+ 17 30180
= 30184 25
spec 56 13641 3729
refl 30183
law 30187
subst 30185 29261 13641 30186 30188
+ 1 30180
= 30181 30190
refl 30179
law 30192
subst 30191 252 5 14409 30193
subst 30182 30183 30084 30189 30194
spec 14416 13641 14422
subst 30178 30179 30084 30195 30196
refl 30129
law 30198
subst 30177 30127 30084 30197 30199
subst 30133 30134 30090 30175 30200
spec 30066 30084 30067
subst 30088 30129 30090 30201 30202
subst 30088 30090 29926 30126 30203
* 5759 5061
* 6656 29764
= 30206 28707
= 29764 1
* 6656 5
* 27447 17
= 30210 1
+ 252 163
+ 5818 161
= 30213 1
+ 5 163
+ 17 161
= 30216 25
refl 30215
law 30218
subst 30217 163 13641 28571 30219
+ 1 161
= 30213 30221
refl 30212
law 30223
subst 30222 252 5 14409 30224
subst 30214 30215 30084 30220 30225
spec 28727 5 28728
subst 30211 30212 30084 30226 30227
= 29764 8526
refl 5061
law 30230
subst 30229 271 6656 12162 30231
subst 30208 30209 30084 30228 30232
refl 30205
law 30234
subst 30207 5061 30084 30233 30235
* 1 29764
= 29915 30237
refl 29909
law 30239
subst 30238 183 5759 6652 30240
subst 29917 30205 30085 30236 30241
subst 29917 30085 29926 30204 30242
subst 29917 29926 29918 30083 30243
subst 29917 29918 10602 29923 30244
subst 29916 29909 10602 30245 30240
* 23230 1
= 30247 29790
= 1 29912
= 29912 1
* 722 271
* 30251 10602
* 385 340
* 30253 23230
* 1 23230
= 30254 30255
spec 13434 271 13435
refl 30252
law 30258
subst 30256 30251 10602 30257 30259
= 1 30254
* 30253 1
* 385 778
= 30262 30263
spec 13464 271 13465
spec 30264 10602 30265
subst 30261 30252 29910 30266 30259
subst 30250 30252 29731 30260 30267
refl 29910
law 30269
subst 30249 29910 29731 30268 30270
refl 29732
law 30272
subst 30248 29731 29910 30271 30273
subst 29914 10602 29909 30246 30274
* 29764 1
* 10659 30276
* 29915 1105
= 30277 30278
* 21706 59
* 775 1090
= 30280 30281
all 30282
* 9293 59
* 923 70
= 30284 30285
all 30286
all 30287
spec 585 183 3729
spec 30288 722 30289
spec 30283 5061 30290
spec 30279 29773 30291
subst 29908 29911 29732 30275 30292
refl 29794
law 30294
subst 29907 29794 29732 30293 30295
refl 29788
law 30297
subst 29906 29732 29794 30296 30298
subst 29793 29796 29779 29904 30299
+ 29785 1
= 29786 30301
refl 29784
law 30303
subst 30302 29730 29733 3729 30304
subst 29787 29788 29779 30300 30305
+ 29766 1
* 23231 30307
+ 29785 29882
= 30308 30309
* 29754 8
+ 29755 29888
= 30311 30312
all 30313
spec 74 10603 3729
spec 30314 29774 30315
spec 30310 1 30316
subst 29782 29784 29779 30306 30317
mp 29780 29781 30318
intro 30319
mp 29772 29776 30320
intro 30321
mp 29763 3729 30322
intro 30323
gen 30324
mp 29736 29752 30325
intro 30326
dne 30327
mp 29729 3729 30328
intro 30329
gen 30330
mp 29655 29720 30331
intro 30332
dne 30333
mp 29652 3729 30334
intro 30335
gen 30336
mp 604 3729 30337
intro 30338
dne 30339
intro 30340
intro 30341
intro 30342
intro 30343
gen 30344
gen 30345
gen 30346
gen 30347
mp 627 29642 30348
intro 30349
* 1172 69
= 30351 1
* 127 83
* 127 69
* 142 30354
= 30355 1
* 127 28179
* 161 163
= 1 30358
spec 29985 70 29986
refl 581
law 30361
subst 30359 581 30357 30360 30362
= 30355 1687
= 30354 1
* 17 163
= 1 30366
= 30366 1
= 30366 70
refl 28179
law 30370
subst 30369 70 8526 13682 30371
subst 30368 29585 29452 29606 30372
subst 30367 28179 29452 30373 30371
* 17 64
= 29955 1
* 1 69
= 29964 59
refl 30377
law 30379
subst 30378 69 13125 13862 30380
* 8526 5
spec 13951 5 13952
* 70 5
= 29976 8526
refl 30384
law 30386
subst 30385 70 8526 13682 30387
= 1 29976
spec 13447 5 13966
subst 30389 30384 30375 30390 30387
subst 30376 30384 30382 30388 30391
subst 30376 30382 30377 30383 30392
subst 30376 30377 29452 30381 30393
= 30354 474
refl 83
law 30396
subst 30395 59 64 29195 30397
subst 30365 30375 29452 30394 30398
subst 30365 29452 28179 30374 30399
refl 30353
law 30401
subst 30364 83 28179 30400 30402
subst 30356 30357 581 30363 30403
spec 28547 59 28548
subst 30352 30353 581 30404 30405
gen 30406
gen 30407
gen 30408
gen 30409
mp 586 30350 30410
intro 30411
* 17 305
s 30413
= 3337 30414
imp 30415 89
all 30416
imp 30417 89
s 59
* 6 30419
= 30420 572
spec 30416 30419 3729
s 64
* 208 30423
* 1 1
* 1 30425
s 30426
= 30424 30427
* 6 5
s 30429
* 6788 30430
= 30431 1
+ 30425 30426
+ 30425 30433
+ 30425 30434
+ 1 30435
+ 1 30436
+ 1 30437
+ 51 30438
+ 51 30439
* 208 208
* 208 30441
s 30442
* 6 6
* 6 30444
s 30445
= 1 30446
= 30446 1
+ 30439 51
+ 570 571
+ 570 30450
+ 570 30451
+ 5 30452
+ 5 30453
+ 5 30454
+ 51 30455
+ 30456 51
= 30457 1
+ 30438 51
+ 51 30459
+ 30455 51
+ 51 30461
= 30462 335
= 30461 1
+ 51 30437
+ 1 30465
spec 28663 30437 28665
+ 30437 51
+ 1 30468
+ 30454 51
+ 5 30470
= 30471 8
= 30470 1
+ 51 30436
+ 1 30474
spec 28663 30436 28665
+ 30436 51
+ 1 30477
+ 30453 51
+ 5 30479
= 30480 8
= 30479 1
+ 51 30435
+ 1 30483
spec 28663 30435 28665
+ 30435 51
+ 1 30486
+ 30452 51
+ 5 30488
= 30489 8
= 30488 1
+ 51 30434
+ 30425 30492
+ 570 335
+ 570 1
+ 51 30495
= 30494 30496
+ 305 8
+ 305 1
+ 5 30499
= 30498 30500
all 30501
spec 34 30425 3729
spec 30502 51 30503
spec 30497 30434 30504
+ 30434 51
+ 30425 30506
+ 30451 51
+ 570 30508
= 30509 30495
= 30508 1
+ 51 30433
+ 30425 30512
spec 30497 30433 30504
+ 30433 51
+ 30425 30515
+ 30450 51
+ 570 30517
= 30518 30495
= 30517 1
+ 51 30426
+ 30425 30521
spec 30497 30426 30504
+ 30426 51
+ 30425 30524
+ 571 51
+ 570 30526
= 30527 30495
+ 571 1
+ 1 571
= 30529 30530
spec 15 30426 3729
spec 30531 51 30532
refl 30525
law 30534
subst 30528 30524 30521 30533 30535
+ 30450 1
+ 570 30529
= 30537 30538
+ 305 5
+ 30540 1
= 30541 30498
all 30542
spec 23 30425 3729
spec 30543 30426 30544
spec 30539 51 30545
subst 30520 30525 30522 30536 30546
subst 30520 30522 30512 30523 30547
refl 30516
law 30549
subst 30519 30515 30512 30548 30550
+ 30451 1
+ 570 30537
= 30552 30553
spec 30543 30433 30544
spec 30554 51 30555
subst 30511 30516 30513 30551 30556
subst 30511 30513 30492 30514 30557
refl 30507
law 30559
subst 30510 30506 30492 30558 30560
+ 30452 1
+ 570 30552
= 30562 30563
spec 30543 30434 30544
spec 30564 51 30565
subst 30491 30507 30493 30561 30566
subst 30491 30493 30483 30505 30567
refl 30487
law 30569
subst 30490 30486 30483 30568 30570
+ 30453 1
+ 5 30562
= 30572 30573
spec 22 30435 27265
spec 30574 51 30575
subst 30482 30487 30484 30571 30576
subst 30482 30484 30474 30485 30577
refl 30478
law 30579
subst 30481 30477 30474 30578 30580
+ 30454 1
+ 5 30572
= 30582 30583
spec 22 30436 27265
spec 30584 51 30585
subst 30473 30478 30475 30581 30586
subst 30473 30475 30465 30476 30587
refl 30469
law 30589
subst 30472 30468 30465 30588 30590
+ 30455 1
+ 5 30582
= 30592 30593
spec 22 30437 27265
spec 30594 51 30595
subst 30464 30469 30466 30591 30596
subst 30464 30466 30439 30467 30597
refl 30460
law 30599
subst 30463 30459 30439 30598 30600
+ 30456 1
+ 51 30592
= 30602 30603
spec 29150 30438 29151
spec 30604 51 30605
subst 30458 30460 30440 30601 30606
s 30439
= 1 30457
+ 30439 0
s 30610
+ 30456 0
s 30612
= 30613 208
add0 30439
law 30615
refl 30611
law 30617
subst 30614 30610 30439 30616 30618
addS 30439 0
law 30620
subst 30458 30611 30608 30619 30621
refl 30449
law 30623
subst 30609 30449 30608 30622 30624
= 30446 208
= 30445 1
+ 1 30425
+ 1 30628
+ 51 30629
* 335 30630
+ 5 570
+ 5 30632
+ 51 30633
* 1643 30634
= 30635 1
+ 1 30434
+ 30630 30637
+ 5 30451
+ 30634 30639
= 30640 1
+ 30629 30637
+ 51 30642
+ 30633 30639
+ 51 30644
= 30645 335
= 30644 1
+ 30628 30637
+ 1 30648
+ 30632 30639
+ 5 30650
= 30651 8
= 30650 1
+ 30425 30637
+ 1 30654
+ 570 30639
+ 5 30656
= 30657 8
+ 570 8
+ 5 30495
= 30659 30660
spec 30502 1 30503
spec 30661 30434 30662
refl 30655
law 30664
subst 30658 30654 30436 30663 30665
+ 30632 1
= 30667 30660
spec 22 30425 27265
spec 30668 30637 30669
subst 30653 30655 30437 30666 30670
refl 30649
law 30672
subst 30652 30648 30437 30671 30673
+ 30633 1
+ 5 30667
= 30675 30676
spec 22 30628 27265
spec 30677 30637 30678
subst 30647 30649 30438 30674 30679
refl 30643
law 30681
subst 30646 30642 30438 30680 30682
+ 30634 1
+ 51 30675
= 30684 30685
spec 29150 30629 29151
spec 30686 30637 30687
subst 30641 30643 30439 30683 30688
* 51 30630
* 1 30630
+ 30690 30691
* 51 30634
* 5 30634
+ 30693 30694
= 30695 1
+ 30630 30691
+ 30634 30694
= 30698 30684
= 30694 1
* 1 30629
+ 52 30701
* 5 30633
+ 8982 30703
= 30704 1
+ 1 30701
+ 5 30703
= 30707 8
= 30703 1
* 1 30628
+ 30425 30710
* 5 30632
+ 570 30712
= 30713 30495
* 5 8
+ 570 59
= 30715 30716
spec 73 1 8993
spec 30717 30425 30718
refl 30711
law 30720
subst 30714 30710 30433 30719 30721
spec 30717 30628 30718
subst 30709 30711 30434 30722 30723
refl 30706
law 30725
subst 30708 30701 30434 30724 30726
+ 1 30703
= 30704 30728
refl 30702
law 30730
subst 30729 52 1 8986 30731
subst 30705 30706 30637 30727 30732
spec 8992 30629 8994
subst 30700 30702 30637 30733 30734
refl 30697
law 30736
subst 30699 30691 30637 30735 30737
+ 1 30694
= 30695 30739
= 30693 1
* 51 30629
+ 7549 30742
* 51 30633
+ 7549 30744
= 30745 1
+ 51 30742
+ 51 30744
= 30748 335
= 30744 1
* 51 30628
+ 55 30751
* 51 30632
+ 252 30753
= 30754 1
+ 1 30751
+ 5 30753
= 30757 8
= 30753 1
* 51 30425
+ 55 30760
* 51 570
+ 252 30762
= 30763 1
+ 1 30760
+ 5 30762
= 30766 8
spec 56 30425 3729
refl 30765
law 30769
subst 30767 30760 30425 30768 30770
+ 1 30762
= 30763 30772
refl 30761
law 30774
subst 30773 55 1 8935 30775
subst 30764 30765 30628 30771 30776
spec 14420 1 14421
spec 14419 30425 30778
subst 30759 30761 30628 30777 30779
refl 30756
law 30781
subst 30758 30751 30628 30780 30782
+ 1 30753
= 30754 30784
refl 30752
law 30786
subst 30785 55 1 8935 30787
subst 30755 30756 30629 30783 30788
spec 14419 30628 30778
subst 30750 30752 30629 30789 30790
refl 30747
law 30792
subst 30749 30742 30629 30791 30793
+ 1 30744
= 30745 30795
refl 30743
law 30797
subst 30796 7549 51 7580 30798
subst 30746 30747 30630 30794 30799
spec 29279 30629 29280
subst 30741 30743 30630 30800 30801
refl 30692
law 30803
subst 30740 30690 30630 30802 30804
subst 30696 30697 30638 30738 30805
spec 5841 30630 14429
subst 30636 30692 30638 30806 30807
subst 30636 30638 30439 30689 30808
* 335 30441
* 1643 30444
= 30811 5839
= 30444 1
* 335 335
* 1643 1643
= 30815 1
+ 335 30628
spec 29149 30628 29707
* 1 335
+ 29277 30819
* 51 1643
* 5 1643
+ 30821 30822
= 30823 1
+ 335 30819
+ 1643 30822
= 30826 29148
= 30822 1
+ 52 30425
+ 8982 570
+ 1 570
= 30830 30831
refl 30829
law 30833
subst 30832 52 1 8986 30834
spec 8992 1 8994
subst 30828 30829 30628 30835 30836
refl 30825
law 30838
subst 30827 30819 30628 30837 30839
+ 1 30822
= 30823 30841
= 30821 1
+ 7549 252
= 30844 1
+ 51 55
+ 51 252
= 30847 335
refl 30846
law 30849
subst 30848 55 1 8935 30850
+ 1 252
= 30844 30852
refl 29278
law 30854
subst 30853 7549 51 7580 30855
subst 30845 30846 335 30851 30856
spec 29279 1 29280
subst 30843 29278 335 30857 30858
refl 30820
law 30860
subst 30842 29277 335 30859 30861
subst 30824 30825 30817 30840 30862
spec 5841 335 14429
subst 30816 30820 30817 30863 30864
subst 30816 30817 30630 30818 30865
* 335 208
* 1643 6
= 30868 5839
refl 30867
law 30870
subst 30869 208 335 14473 30871
* 1 6
= 30444 30873
refl 30441
law 30875
subst 30874 208 335 14473 30876
subst 30813 30867 30814 30872 30877
subst 30813 30814 30630 30866 30878
refl 30810
law 30880
subst 30812 30441 30630 30879 30881
* 1 30444
= 30445 30883
refl 30442
law 30885
subst 30884 208 335 14473 30886
subst 30627 30810 30631 30882 30887
subst 30627 30631 30439 30809 30888
refl 30443
law 30890
subst 30626 30442 30439 30889 30891
subst 30448 30608 30449 30625 30892
subst 30448 30449 30440 30607 30893
subst 30447 30443 30440 30894 30891
+ 51 335
+ 51 30628
* 30896 30897
+ 51 1643
+ 51 30632
* 30899 30900
= 30901 1
+ 1 30637
+ 51 30903
+ 30897 30904
+ 5 30639
+ 51 30906
+ 30900 30907
= 30908 1
+ 30628 30904
+ 51 30910
+ 30632 30907
+ 51 30912
= 30913 335
= 30912 1
+ 30425 30904
+ 1 30916
+ 570 30907
+ 5 30918
= 30919 8
= 30918 1
+ 30425 30903
+ 51 30922
+ 570 30906
+ 51 30924
= 30925 335
= 30924 1
spec 30661 30637 30662
subst 30927 30655 30437 30666 30928
refl 30923
law 30930
subst 30926 30922 30437 30929 30931
spec 30497 30903 30504
subst 30921 30923 30465 30932 30933
refl 30917
law 30935
subst 30920 30916 30465 30934 30936
spec 30668 30904 30669
subst 30915 30917 30466 30937 30938
subst 30915 30466 30439 30467 30939
refl 30911
law 30941
subst 30914 30910 30439 30940 30942
+ 30900 1
+ 51 30667
= 30944 30945
spec 29150 30628 29151
spec 30946 30904 30947
subst 30909 30911 30440 30943 30948
* 51 30897
* 335 30897
+ 30950 30951
* 51 30900
* 1643 30900
+ 30953 30954
= 30955 1
+ 30897 30951
+ 30900 30954
= 30958 30944
= 30954 1
+ 1 30433
+ 30897 30961
+ 5 30450
+ 30900 30963
= 30964 1
+ 30628 30961
+ 51 30966
+ 30632 30963
+ 51 30968
= 30969 335
= 30968 1
+ 30425 30961
+ 1 30972
+ 570 30963
+ 5 30974
= 30975 8
spec 30661 30433 30662
refl 30973
law 30978
subst 30976 30972 30637 30977 30979
spec 30668 30961 30669
subst 30971 30973 30903 30980 30981
refl 30967
law 30983
subst 30970 30966 30903 30982 30984
spec 30946 30961 30947
subst 30965 30967 30904 30985 30986
* 1 30897
+ 30950 30988
* 5 30900
+ 30953 30990
= 30991 1
+ 30897 30988
+ 30900 30990
= 30994 30944
= 30990 1
+ 52 30710
+ 8982 30712
= 30998 1
+ 1 30710
+ 5 30712
= 31001 8
refl 31000
law 31003
subst 31002 30710 30433 30719 31004
+ 1 30712
= 30998 31006
refl 30997
law 31008
subst 31007 52 1 8986 31009
subst 30999 31000 30961 31005 31010
spec 8992 30628 8994
subst 30996 30997 30961 31011 31012
refl 30993
law 31014
subst 30995 30988 30961 31013 31015
+ 1 30990
= 30991 31017
= 30953 1
+ 7549 30751
+ 7549 30753
= 31021 1
+ 51 30751
+ 51 30753
= 31024 335
refl 31023
law 31026
subst 31025 30751 30628 30780 31027
= 31021 30784
refl 31020
law 31030
subst 31029 7549 51 7580 31031
subst 31022 31023 30897 31028 31032
spec 29279 30628 29280
subst 31019 31020 30897 31033 31034
refl 30989
law 31036
subst 31018 30950 30897 31035 31037
subst 30992 30993 30962 31016 31038
spec 5841 30897 14429
subst 30960 30989 30962 31039 31040
subst 30960 30962 30904 30987 31041
refl 30957
law 31043
subst 30959 30951 30904 31042 31044
+ 1 30954
= 30955 31046
refl 30952
law 31048
subst 31047 30950 30897 31035 31049
subst 30956 30957 30905 31045 31050
* 30899 1
+ 55 5839
= 31052 31053
spec 5842 335 5843
spec 31054 30897 31055
subst 30902 30952 30905 31051 31056
subst 30902 30905 30440 30949 31057
* 208 1
s 31059
* 30896 31060
* 30899 30430
= 31062 31052
= 30430 1
+ 30628 51
+ 30632 51
= 31066 1
+ 51 30425
+ 1 31068
spec 28663 30425 28665
+ 30425 51
+ 1 31071
+ 570 51
+ 5 31073
= 31074 8
= 30495 30831
spec 15 30425 3729
spec 31076 51 31077
refl 31072
law 31079
subst 31075 31071 31068 31078 31080
spec 30668 51 30669
subst 31067 31072 31069 31081 31082
subst 31067 31069 30897 31070 31083
s 30628
= 1 31066
+ 30628 0
s 31087
+ 30632 0
s 31089
= 31090 208
add0 30628
law 31092
refl 31088
law 31094
subst 31091 31087 30628 31093 31095
addS 30628 0
law 31097
subst 31067 31088 31085 31096 31098
refl 31065
law 31100
subst 31086 31065 31085 31099 31101
= 30430 208
= 30429 1
* 335 1
* 1643 5
= 31106 1
+ 55 30425
+ 252 570
= 31109 30831
refl 31108
law 31111
subst 31110 55 1 8935 31112
spec 5841 1 14429
subst 31107 31108 30628 31113 31114
= 30429 64
refl 31059
law 31117
subst 31116 208 335 14473 31118
subst 31104 31105 30628 31115 31119
refl 31060
law 31121
subst 31103 31059 30628 31120 31122
subst 31064 31085 31065 31102 31123
subst 31064 31065 30897 31084 31124
refl 31061
law 31126
subst 31063 31060 30897 31125 31127
* 1 30430
= 30431 31129
s 208
= 6788 1
+ 335 51
+ 1643 51
= 31134 1
+ 51 5872
+ 51 14454
= 31137 335
refl 31136
law 31139
subst 31138 5872 335 14453 31140
spec 29149 51 29707
subst 31135 31136 30896 31141 31142
s 335
= 1 31134
+ 335 0
s 31146
+ 1643 0
s 31148
= 31149 208
add0 335
law 31151
refl 31147
law 31153
subst 31150 31146 335 31152 31154
addS 335 0
law 31156
subst 31135 31147 31144 31155 31157
refl 31133
law 31159
subst 31145 31133 31144 31158 31160
= 6788 208
refl 31131
law 31163
subst 31162 208 335 14473 31164
subst 31132 31144 31133 31161 31165
subst 31132 31133 30896 31143 31166
* 31131 31060
refl 31168
law 31169
subst 31130 31131 30896 31167 31170
subst 30432 31061 30898 31128 31171
subst 30432 30898 30440 31058 31172
subst 30432 30440 30443 30895 31173
subst 30428 208 5 18917 31174
mp 30421 30422 31175
intro 31176
mp 30418 3729 31177
intro 31178
gen 31179
mp 211 18910 31180
intro 31181
dne 31182
intro 31183
gen 31184
mp 578 30412 31185
intro 31186
spec 213 1 3729
mp 207 31188 17289
intro 31189
gen 31190
mp 569 31187 31191
intro 31192
imp 547 89
all 31194
= 25985 17
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 823 31200
imp 31201 89
imp 31202 89
all 31203
imp 31204 89
spec 531 14589 3729
spec 31205 17 31206
imp 831 89
all 31208
imp 31209 89
spec 31208 1 3729
imp 25992 831
* 607 1
+ 31213 5
= 31214 722
imp 31215 89
all 31216
imp 31217 89
imp 31218 89
imp 20932 31219
imp 31220 89
imp 31221 20941
all 31222
= 540 385
imp 31224 89
all 31225
imp 31226 89
imp 31227 89
imp 538 31228
imp 31229 89
= 385 549
imp 31231 89
all 31232
imp 31233 89
imp 31234 89
imp 538 31235
imp 31236 89
imp 31230 31237
all 31238
all 31239
spec 560 127 3729
spec 31240 17 31241
spec 31223 5 31242
spec 31212 1 31243
mp 547 31244 3729
mp 556 31211 31245
intro 31246
mp 31210 3729 31247
intro 31248
gen 31249
mp 31195 31207 31250
intro 31251
dne 31252
gen 31253
gen 31254
gen 31255
mp 567 31193 31256
intro 31257
mp 546 3729 26115
intro 31259
dne 31260
mp 538 3729 31261
mp 544 3729 3729
intro 31263
intro 31264
mp 546 3729 31265
intro 31266
dne 31267
spec 282 1 3729
= 1 26128
subst 31270 540 142 3729 26136
subst 6119 540 549 26137 31271
mp 550 31269 31272
intro 31273
mp 284 3729 31274
intro 31275
gen 31276
mp 543 31268 31277
intro 31278
dne 31279
mp 553 31262 31280
intro 31281
intro 31282
gen 31283
gen 31284
gen 31285
gen 31286
mp 561 31258 31287
intro 31288
= 520 183
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
imp 518 31294
imp 31295 89
imp 31296 89
all 31297
imp 31298 89
imp 530 31299
all 31300
= 18922 0
imp 31302 89
all 31303
imp 31304 89
imp 31305 89
imp 18921 31306
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
ind 530
+ 58 0
= 31313 0
imp 31314 89
all 31315
imp 31316 89
imp 31317 89
imp 460 31318
imp 31319 89
spec 31309 0 3729
mp 460 3729 29657
* 208 0
+ 31323 0
= 31324 0
spec 31315 0 3729
* 6 0
+ 31327 0
= 31328 1
mul0 208
law 31330
add0 31323
law 31332
subst 31329 31323 0 31331 31333
mp 31325 31326 31334
intro 31335
mp 31317 31322 31336
intro 31337
mp 31320 31321 31338
intro 31339
mp 31311 31312 31340
+ 778 5
= 31342 271
imp 31343 89
all 31344
imp 31345 89
imp 31346 89
imp 18937 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
mp 524 3729 3729
intro 31353
intro 31354
mp 526 3729 31355
intro 31356
dne 31357
+ 8422 5
= 31359 340
imp 31360 89
all 31361
imp 31362 89
imp 31363 89
imp 2072 31364
imp 31365 89
imp 31366 89
all 31367
imp 31368 89
= 6 271
imp 31370 89
= 21124 340
imp 31372 89
all 31373
imp 31374 89
+ 778 183
= 31376 271
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
imp 31375 31381
imp 31382 89
spec 31367 6 3729
imp 29686 89
= 21129 5
imp 31386 89
all 31387
imp 31388 89
imp 31385 31389
imp 9491 31390
spec 225 6 3729
spec 31391 271 31392
mp 25405 31393 3729
mp 31371 31394 3729
mp 31375 3729 31395
+ 519 6
= 31397 183
spec 31378 1 3729
+ 775 183
= 31400 1
s 520
s 26158
= 31403 208
refl 31402
law 31405
subst 31404 520 17 3729 31406
addS 519 5
law 31408
subst 31401 31402 183 31407 31409
mp 31398 31399 31410
intro 31411
mp 31380 31396 31412
intro 31413
mp 31383 31384 31414
intro 31415
mp 31369 3729 31416
intro 31417
+ 778 0
= 31419 271
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 12246 31424
imp 31425 89
spec 31367 0 3729
spec 460 127 3729
mp 12246 3729 31428
* 271 208
+ 31430 0
= 31431 183
spec 31421 208 3729
+ 26573 0
= 31434 1
+ 519 271
= 26418 1
+ 64 1
+ 64 183
= 31438 31439
= 1 183
refl 6
law 31442
subst 31441 6 271 3729 31443
subst 7925 271 6 31444 12164
+ 58 6
refl 31446
law 31447
subst 31440 6 271 31445 31448
subst 31437 31397 183 31410 31449
mulS 271 1
law 31451
add0 31430
law 31453
subst 31435 31430 31436 31452 31454
subst 31435 31436 183 31450 31455
mp 31432 31433 31456
intro 31457
mp 31423 31429 31458
intro 31459
mp 31426 31427 31460
intro 31461
mp 31369 3729 31462
intro 31463
mp 31371 31418 31464
intro 31465
dne 31466
mp 31369 3729 31467
intro 31468
gen 31469
mp 523 31358 31470
intro 31471
dne 31472
intro 31473
mp 526 3729 26310
intro 31475
dne 31476
mp 518 31474 31477
mp 31352 3729 31478
intro 31479
gen 31480
mp 529 3729 31481
intro 31482
dne 31483
intro 31484
gen 31485
mp 31301 31341 31486
gen 31487
mp 532 31289 31488
intro 31489
= 8 271
imp 31491 89
all 31492
imp 31493 89
imp 31494 240
imp 352 31495
all 31496
imp 31497 504
imp 31498 89
imp 31499 89
imp 352 31500
imp 31501 89
imp 31502 89
all 31503
imp 31504 89
imp 512 31505
all 31506
imp 2556 240
imp 352 31508
all 31509
imp 31510 215
imp 31511 89
imp 31512 89
imp 352 31513
imp 31514 89
imp 31515 89
all 31516
imp 31517 89
ind 512
= 59 183
imp 31520 89
all 31521
imp 31522 89
imp 2556 31523
imp 352 31524
all 31525
imp 117 89
imp 31526 31527
imp 31528 89
imp 31529 89
imp 460 31530
imp 31531 89
spec 31516 208 3729
spec 6676 0 12803
mp 352 31534 3729
mp 2556 31535 3729
mp 2453 9892 31536
intro 31537
dne 31538
intro 31539
intro 31540
gen 31541
mp 31526 3729 31542
mp 117 31543 12815
intro 31544
mp 31529 31322 31545
intro 31546
mp 31532 31533 31547
intro 31548
mp 31518 31519 31549
= 8 340
imp 31551 89
all 31552
imp 31553 89
imp 31554 240
imp 352 31555
all 31556
imp 842 89
imp 31557 31558
imp 31559 89
imp 31560 89
imp 352 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
* 5 183
= 335 31567
imp 31568 89
all 31569
imp 31570 89
* 17 271
= 59 31572
imp 31573 89
all 31574
imp 31575 89
imp 31494 31576
imp 352 31577
all 31578
= 128 31567
imp 31580 89
all 31581
imp 31582 89
imp 31583 89
imp 31579 31584
imp 31585 89
imp 31586 89
imp 31571 31587
imp 31588 89
spec 31564 30873 3729
spec 472 1 3729
spec 471 6 31591
mp 352 31592 3729
spec 460 5 3729
mp 18870 31593 31594
mp 31571 3729 31595
imp 31441 89
= 70 163
imp 31598 89
all 31599
imp 31600 89
imp 2528 31601
spec 485 1 3729
spec 484 5 31603
spec 31602 183 31604
imp 590 641
imp 352 31606
spec 31607 1 3729
mp 352 31608 3729
spec 487 17 23376
spec 224 183 23374
mp 31494 31611 3729
mp 31597 31612 3729
mp 518 31610 31613
mp 500 31609 31614
mp 240 31605 31615
mp 31576 3729 31616
intro 31617
= 64 31567
spec 31574 5 3729
= 8526 31572
subst 243 1 183 3729 7787
* 1 271
= 519 31623
spec 66 183 3729
spec 31624 5 31625
subst 31621 183 1 31622 31626
mp 31619 31620 31627
intro 31628
mp 31576 3729 31629
intro 31630
mp 31597 31618 31631
intro 31632
dne 31633
intro 31634
intro 31635
gen 31636
mp 31579 3729 31637
= 8 31567
imp 31639 89
all 31640
imp 31641 89
spec 19171 1 19172
spec 26814 30873 31643
mp 136 31644 3729
spec 495 1 3729
spec 494 6 31646
mp 18870 31647 31594
mp 31642 31645 31648
mp 31583 31638 31649
intro 31650
mp 31586 31596 31651
intro 31652
mp 31589 31590 31653
intro 31654
intro 31655
mp 136 3729 3729
intro 31657
intro 31658
mp 505 3729 31659
intro 31660
dne 31661
mp 136 31656 31662
intro 31663
mp 503 3729 3729
intro 31665
intro 31666
mp 505 3729 31667
intro 31668
dne 31669
mp 503 31664 31670
intro 31671
mp 506 3729 3729
intro 31673
intro 31674
mp 508 3729 31675
intro 31676
dne 31677
mp 506 31672 31678
intro 31679
mp 508 3729 12781
intro 31681
dne 31682
mp 352 31680 31683
intro 31684
mp 509 31685 3729
mp 31566 3729 31686
intro 31687
gen 31688
mp 511 3729 31689
intro 31690
dne 31691
intro 31692
gen 31693
mp 31507 31550 31694
gen 31695
mp 514 31490 31696
intro 31697
+ 14975 1
= 31699 69
imp 31700 89
all 31701
imp 31702 89
= 25 14975
imp 31704 89
all 31705
imp 31706 89
= 128 14962
imp 31708 89
all 31709
imp 31710 89
+ 14962 1
= 31712 5
imp 31713 89
all 31714
imp 31715 89
imp 31716 136
imp 31711 31717
spec 26815 8982 26816
spec 31718 59 31719
= 5 8982
spec 26666 8982 26667
= 1 14975
refl 8982
law 31724
subst 31723 8982 5 15111 31725
mp 31721 31722 31726
mp 31707 31720 31727
= 31712 163
imp 31729 89
all 31730
imp 31731 89
imp 352 31732
imp 14895 31733
= 162 1685
imp 31735 89
all 31736
imp 31737 89
imp 123 31738
imp 14899 31739
all 31740
= 16826 163
imp 31742 89
all 31743
imp 31744 89
imp 123 31745
imp 19897 31746
all 31747
all 31748
spec 172 5 3729
spec 31749 5 31750
spec 31741 51 31751
spec 31734 1 31752
mp 25397 31753 25399
mp 352 31754 3729
mp 31703 31728 31755
intro 31756
gen 31757
gen 31758
mp 496 31698 31759
intro 31760
+ 5771 1
= 31762 14454
imp 31763 89
all 31764
imp 31765 89
= 5787 18
imp 31767 89
all 31768
imp 31769 89
imp 31770 26812
all 31771
spec 181 5 3729
spec 31772 1 31773
spec 179 51 31774
= 184 14454
imp 31776 89
all 31777
imp 31778 89
= 31762 183
imp 31780 89
all 31781
imp 31782 89
+ 5773 1
= 31784 271
imp 31785 89
all 31786
imp 31787 89
= 31784 5
imp 31789 89
all 31790
imp 31791 89
imp 9491 31792
imp 31788 31793
+ 12140 1
= 31795 17
imp 31796 89
all 31797
imp 31798 89
= 31795 5
imp 31800 89
all 31801
imp 31802 89
imp 123 31803
imp 31799 31804
all 31805
spec 140 14454 3729
spec 31806 6 31807
spec 31794 5872 31808
= 14454 6
imp 29689 31792
spec 125 14454 3729
spec 31811 6 31812
subst 31441 6 1643 29700 31443
subst 29689 1643 6 31814 29687
mp 31810 31813 31815
mp 31783 31809 31816
= 7 14454
imp 31818 89
all 31819
imp 31820 89
imp 201 9491
imp 19909 31822
spec 9504 208 9505
spec 31823 5872 31824
mp 188 31825 3729
= 208 5872
imp 14451 201
spec 125 208 3729
spec 31828 5872 31829
subst 14455 5872 335 14453 14471
subst 14451 335 5872 31831 14473
mp 31827 31830 31832
mp 31821 31826 31833
mp 31779 31817 31834
mp 31766 31775 31835
intro 31836
gen 31837
gen 31838
mp 489 31761 31839
intro 31840
= 1687 579
imp 31842 89
all 31843
imp 31844 89
* 127 64
= 31846 69
spec 31843 64 3729
* 142 13125
= 31849 1
* 474 5
* 1685 17
= 31852 8526
refl 31851
law 31854
subst 31853 474 17 3729 31855
= 1 31852
spec 16215 1 16216
spec 13963 5 31858
subst 31857 31851 31846 31859 31855
subst 31850 31851 69 31856 31860
mp 31847 31848 31861
intro 31862
mp 31845 3729 31863
intro 31864
gen 31865
mp 477 3729 31866
intro 31867
dne 31868
intro 31869
gen 31870
gen 31871
gen 31872
mp 486 31841 31873
intro 31874
+ 7549 1
= 31876 69
imp 31877 89
all 31878
imp 31879 89
= 335 7549
imp 31881 89
all 31882
imp 31883 89
= 31876 5
imp 31885 89
all 31886
imp 31887 89
imp 31888 352
imp 31884 31889
spec 6677 7549 6678
spec 31890 59 31891
= 51 7549
imp 6532 352
spec 125 51 3729
spec 31894 7549 31895
= 1 7549
subst 31897 7549 51 7580 7790
mp 31893 31896 31898
mp 31884 31892 31899
= 31876 163
imp 31901 89
all 31902
imp 31903 89
imp 352 31904
imp 703 31905
= 26866 1685
imp 31907 89
all 31908
imp 31909 89
imp 123 31910
imp 339 31911
all 31912
spec 26881 5 26882
spec 31913 51 31914
spec 31906 1 31915
mp 465 31916 3729
mp 352 31917 3729
mp 31880 31900 31918
intro 31919
intro 31920
gen 31921
gen 31922
mp 473 31875 31923
intro 31924
gen 18878
mp 461 31925 31926
intro 31927
= 51 280
imp 31929 89
all 31930
imp 31931 89
imp 31932 89
imp 277 31933
imp 31934 89
imp 23838 403
imp 23840 241
imp 31937 89
imp 31936 31938
imp 31939 89
= 51 420
imp 31941 89
all 31942
imp 31943 89
imp 31944 89
imp 418 31945
imp 31946 89
imp 31947 89
imp 31940 31948
imp 31949 89
imp 31950 89
imp 31935 31951
imp 31952 89
imp 31953 89
all 31954
imp 31955 89
imp 31956 89
all 31957
imp 31958 89
imp 270 31959
all 31960
imp 31961 89
imp 21870 31962
imp 31963 89
imp 31964 89
imp 21870 31965
imp 31966 89
imp 31967 89
all 31968
imp 31969 89
spec 451 51 3729
* 271 51
s 31972
= 184 31973
imp 31974 89
all 31975
imp 31976 89
* 1 31973
+ 31978 17
= 51 31979
imp 31980 89
all 31981
imp 31982 89
imp 31983 89
imp 31977 31984
imp 31985 89
* 412 51
s 31987
= 411 31988
imp 31989 89
all 31990
imp 31991 89
* 1 31988
+ 31993 69
= 51 31994
imp 31995 89
all 31996
imp 31997 89
imp 31998 89
imp 31992 31999
imp 32000 89
imp 32001 89
imp 1171 32002
imp 32003 89
imp 32004 89
imp 31986 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
imp 32010 89
all 32011
imp 32012 89
imp 270 32013
all 32014
imp 32015 89
imp 21912 32016
imp 32017 89
imp 32018 89
imp 21912 32019
imp 32020 89
spec 31968 51 3729
= 231 21899
= 231 1
imp 32024 236
spec 125 231 3729
spec 32025 21899 32026
subst 32024 5814 21899 21965 5863
mp 32023 32027 32028
mp 21903 3729 32029
mp 21909 32030 22001
intro 32031
mp 21912 3729 32032
mp 32015 32033 23986
intro 32034
mp 32018 32033 32035
intro 32036
mp 32021 32022 32037
intro 32038
mp 31970 31971 32039
intro 32040
gen 32041
gen 32042
gen 32043
mp 456 31928 32044
intro 32045
mp 236 3729 3729
intro 32047
intro 32048
mp 248 3729 32049
intro 32050
dne 32051
intro 32052
gen 32053
mp 251 32046 32054
intro 32055
spec 9504 1 9505
spec 10710 5 32057
spec 21384 1 21385
mp 123 32059 3729
mp 202 32060 3729
mp 201 32058 32061
mp 219 32062 3729
mp 22008 22009 32063
intro 32064
dne 32065
intro 32066
intro 32067
gen 32068
gen 32069
mp 230 32056 32070
intro 32071
mp 207 31188 3729
spec 12933 1 3729
+ 340 5
= 32075 1
= 1 148
refl 150
law 32078
subst 32077 150 17 3729 32079
subst 1636 17 150 32080 7578
= 32075 143
+ 51 5776
+ 127 208
+ 142 6
= 1 32085
= 32085 1
+ 142 1643
= 32088 1
+ 51 5786
= 32090 335
spec 12144 1 12145
refl 5762
law 32093
subst 32091 128 5776 32092 32094
+ 142 335
+ 51 143
= 32096 32097
spec 27687 51 27688
spec 32098 1 32099
subst 32089 5762 32083 32095 32100
= 32085 143
refl 32084
law 32103
subst 32102 208 335 14473 32104
subst 32087 5761 32083 32101 32105
subst 32086 32084 32083 32106 32104
+ 6656 1
+ 27447 5
= 32109 1
+ 27447 1
= 32111 32097
spec 29150 127 29151
spec 32112 1 32113
subst 32110 5762 32083 32095 32114
= 32075 13
refl 872
law 32117
subst 32116 271 6656 12162 32118
subst 32076 32108 32083 32115 32119
subst 32076 32083 32084 32107 32120
subst 32082 208 5 18917 32121
subst 32076 150 17 32081 32122
mp 10705 32074 32123
intro 32124
mp 12935 3729 32125
intro 32126
gen 32127
mp 211 32073 32128
intro 32129
dne 32130
mp 10708 3729 32131
intro 32132
= 127 128
= 1 6638
refl 6636
law 32136
subst 32135 6636 17 6642 32137
subst 32134 0 1 12786 32138
subst 8585 25 5 3729 32139
mp 37 3729 32140
intro 32141
dne 32142
mp 10708 3729 32143
intro 32144
mp 207 32133 32145
intro 32146
dne 32147
mp 10708 3729 32148
intro 32149
gen 32150
mp 122 3729 32151
intro 32152
dne 32153
intro 32154
intro 32155
gen 32156
gen 32157
mp 226 32072 32158
intro 32159
imp 201 89
= 8 183
imp 32162 89
all 32163
imp 32164 89
imp 32161 32165
all 32166
imp 221 32167
all 32168
imp 112 89
imp 32170 2556
all 32171
ind 221
mp 112 3729 12825
intro 32174
dne 32175
intro 32176
gen 32177
mp 32172 32173 32178
= 25 271
imp 32180 89
all 32181
imp 32182 89
spec 190 1 3729
spec 189 17 32184
imp 31558 590
spec 32186 1 3729
imp 842 19877
spec 190 17 3729
spec 32188 1 32189
mp 136 32190 3729
subst 9501 208 5 18917 32191
mp 10708 3729 32192
intro 32193
mp 504 32187 32194
mp 500 32185 32195
subst 31554 208 5 18917 32196
mp 32183 3729 32197
intro 32198
gen 32199
mp 211 32073 32200
intro 32201
dne 32202
mp 32165 3729 32203
intro 32204
spec 112 6 3729
subst 31494 0 1 12786 32206
mp 32165 3729 32207
intro 32208
mp 207 32205 32209
intro 32210
dne 32211
intro 32212
gen 32213
intro 32214
gen 32215
mp 32169 32179 32216
mp 222 32160 32217
intro 32218
= 208 0
imp 32220 89
= 6 208
imp 32222 89
all 32223
imp 32224 89
imp 32221 32225
imp 213 32226
all 32227
imp 17270 89
= 0 208
imp 32230 89
all 32231
imp 32232 89
imp 32229 32233
ind 213
mp 17270 3729 8898
intro 32236
dne 32237
intro 32238
mp 32234 32235 32239
= 208 208
spec 32223 1 3729
refl 208
law 32243
mp 32241 32242 32244
intro 32245
intro 32246
intro 32247
gen 32248
mp 32228 32240 32249
mp 214 32219 32250
intro 32251
mp 201 32058 3729
spec 125 1 3729
spec 124 5 32254
subst 403 5 1 3729 7721
mp 243 32255 32256
mp 219 32253 32257
mp 22008 22009 32258
intro 32259
intro 32260
gen 32261
gen 32262
mp 205 32252 32263
intro 32264
nz 1
law 32266
+ 5 208
= 32268 14459
+ 1 6
= 32270 14457
= 6 0
imp 32271 32272
+ 1 183
= 32274 13
= 183 5
imp 32275 32276
all 32277
spec 46 208 3729
spec 32278 0 32279
spec 32273 5 32280
+ 17 6
= 32282 1
= 1 6636
refl 14459
law 32285
subst 32284 14459 5 17622 32286
subst 29671 5 14459 32287 3729
+ 17 1643
= 32289 1
+ 17 335
= 32291 29680
spec 14316 51 14317
spec 32292 1 32293
subst 32290 28662 29668 29678 32294
= 32282 25
refl 32268
law 32297
subst 32296 208 335 14473 32298
subst 32283 28661 29668 32295 32299
subst 32283 29668 7 29705 32300
subst 32283 7 14459 32288 32301
mp 32269 32281 32302
mp 32220 32267 32303
mp 89 3729 32304
intro 32305
gen 32306
mp 194 3729 32307
intro 32308
dne 32309
intro 32310
gen 32311
mp 197 32265 32312
intro 32313
spec 19907 1 3729
+ 271 5
= 32316 208
= 1 150
refl 25
law 32319
subst 32318 25 5 3729 32320
subst 403 5 25 32321 7721
= 32316 1
+ 51 42
s 25
= 1 23197
= 23197 1
+ 42 51
+ 16343 51
= 32329 1
+ 1 5759
spec 28663 17 28665
+ 1 5771
+ 5 5773
= 32334 8
refl 32333
law 32336
subst 32335 5771 5759 5779 32337
+ 16343 1
= 32339 14314
spec 22 17 27265
spec 32340 51 32341
subst 32330 32333 32331 32338 32342
subst 32330 32331 32324 32332 32343
s 42
= 1 32329
+ 42 0
s 32347
+ 16343 0
s 32349
= 32350 208
add0 42
law 32352
refl 32348
law 32354
subst 32351 32347 42 32353 32355
addS 42 0
law 32357
subst 32330 32348 32345 32356 32358
refl 32328
law 32360
subst 32346 32328 32345 32359 32361
= 23197 208
refl 32325
law 32364
subst 32363 25 42 18021 32365
subst 32327 32345 32328 32362 32366
subst 32327 32328 32324 32344 32367
subst 32326 32325 32324 32368 32365
+ 6656 5
= 32370 1
+ 51 150
= 32372 335
refl 29680
law 32374
subst 32373 25 42 18021 32375
= 32108 5762
spec 29150 17 29151
spec 32377 1 32378
subst 32371 29680 32324 32376 32379
= 32316 13
refl 184
law 32382
subst 32381 183 5759 6652 32383
subst 32323 29679 32324 32380 32384
subst 32323 32324 32325 32369 32385
subst 32317 25 5 32322 32386
mp 185 32315 32387
intro 32388
mp 19909 3729 32389
intro 32390
gen 32391
mp 122 3729 32392
intro 32393
dne 32394
intro 32395
gen 32396
gen 32397
mp 191 32314 32398
intro 32399
spec 145 1 3729
+ 128 5
= 32402 18
= 5787 128
= 5786 127
imp 32404 32405
= 24914 8
= 24913 5
imp 32407 32408
all 32409
spec 40 128 3729
spec 32410 17 32411
spec 32406 5 32412
+ 5786 17
= 32414 1
+ 1 16343
+ 148 5
= 1 32417
= 32417 1
+ 16345 5
= 32420 1
+ 5 5776
spec 32 127 27551
+ 17 5786
= 32424 25
refl 14314
law 32426
subst 32425 128 5776 32092 32427
+ 16345 1
+ 17 143
= 32429 32430
spec 14368 127 14369
spec 32431 1 32432
subst 32421 14314 32422 32428 32433
subst 32421 32422 32416 32423 32434
= 32417 13
refl 174
law 32437
subst 32436 150 16343 16415 32438
subst 32419 32339 32416 32435 32439
subst 32418 174 32416 32440 32438
+ 5776 5
+ 5 142
+ 32443 17
= 32444 1
+ 1 150
+ 5 148
= 32447 8
refl 32446
law 32449
subst 32448 150 16343 16415 32450
+ 32443 1
= 32452 5765
spec 22 127 27265
spec 32453 5 32454
subst 32445 32446 32416 32451 32455
= 32414 42
refl 32402
law 32458
subst 32457 128 5776 32092 32459
subst 32415 32442 32416 32456 32460
subst 32415 32416 174 32441 32461
subst 32415 174 18 3729 32462
mp 32403 32413 32463
mp 129 32401 32464
intro 32465
mp 147 3729 32466
intro 32467
gen 32468
mp 177 3729 32469
intro 32470
dne 32471
intro 32472
gen 32473
gen 32474
gen 32475
mp 182 32400 32476
intro 32477
= 19762 161
imp 32479 89
all 32480
imp 32481 89
+ 13590 1
= 32483 2792
imp 32484 89
all 32485
imp 32486 89
+ 13641 1687
+ 2792 32488
= 32489 161
spec 32485 32488 3729
+ 2856 64
+ 13590 32492
= 32493 1965
= 1 27122
refl 685
law 32496
subst 32495 685 142 3729 32497
subst 6015 142 685 32498 6457
* 27122 5
+ 2856 32500
+ 13590 32501
* 27122 1
= 32502 32503
= 1 5786
refl 128
law 32506
subst 32505 128 17 3729 32507
subst 1636 17 128 32508 7578
= 32502 1
+ 13641 13832
+ 8911 32511
+ 64 32512
* 685 128
* 27122 5786
= 1 32515
= 32515 1
+ 5 278
* 32518 5776
+ 17 722
* 32520 32443
= 32521 1
+ 64 13641
+ 8911 13832
+ 32523 32524
+ 13125 2856
+ 1829 13911
+ 32526 32527
= 32528 1
+ 13641 32524
+ 64 32530
+ 2856 32527
+ 13125 32532
= 32533 14240
+ 2856 13974
+ 1829 29135
= 32535 32536
spec 30113 8911 30114
spec 32537 13832 32538
refl 32531
law 32540
subst 32534 32530 32512 32539 32541
+ 32526 1
+ 13125 29135
= 32543 32544
spec 14554 13641 14555
spec 32545 32524 32546
subst 32529 32531 32513 32542 32547
* 5 5776
* 278 5776
+ 32549 32550
* 17 32443
* 722 32443
+ 32552 32553
= 32554 1
+ 32523 32550
+ 32526 32553
= 32557 32543
= 32553 1
+ 2427 2792
+ 2815 13590
= 32561 1
+ 8911 2792
+ 1829 13590
= 32564 13974
refl 32563
law 32566
subst 32565 2792 13832 16261 32567
+ 1 13590
= 32561 32569
refl 32560
law 32571
subst 32570 2427 8911 8929 32572
subst 32562 32563 32524 32568 32573
* 722 8
+ 2815 3042
= 32575 32576
spec 18754 1 18755
spec 32577 127 32578
subst 32559 32560 32524 32574 32579
refl 32556
law 32581
subst 32558 32550 32524 32580 32582
+ 1 32553
= 32554 32584
= 32552 1
+ 59 13641
+ 69 2856
= 32588 29951
refl 32587
law 32590
subst 32589 59 64 29195 32591
spec 27329 1 27330
spec 72 127 32593
subst 32586 32587 32523 32592 32594
refl 32551
law 32596
subst 32585 32549 32523 32595 32597
subst 32555 32556 32525 32583 32598
* 32520 1
+ 70 3042
= 32600 32601
* 150 1
+ 474 59
= 32603 32604
all 32605
spec 80 5 3729
spec 32606 278 32607
spec 32602 5776 32608
subst 32522 32551 32525 32599 32609
subst 32522 32525 32513 32548 32610
* 32518 128
* 32520 5786
= 32613 32600
refl 32612
law 32615
subst 32614 128 5776 32092 32616
* 1 5786
= 32515 32618
spec 8950 5 8951
refl 32514
law 32621
subst 32619 685 32518 32620 32622
subst 32517 32612 32519 32617 32623
subst 32517 32519 32513 32611 32624
subst 32516 32514 32513 32625 32622
+ 8911 13641
+ 64 32627
+ 13832 32628
+ 1829 2856
+ 13125 32630
+ 13911 32631
= 32632 1
+ 13832 32627
+ 64 32634
+ 13911 32630
+ 13125 32636
= 32637 14240
= 32636 1
+ 13832 13641
+ 8911 32640
+ 13911 2856
+ 1829 32642
= 32643 13974
+ 13911 1
+ 1 13911
= 32645 32646
spec 15 13832 3729
spec 32647 13641 32648
refl 32641
law 32650
subst 32644 32640 32511 32649 32651
+ 13911 13974
+ 1829 32645
= 32653 32654
* 278 385
+ 32656 8
+ 32656 1
+ 5 32658
= 32657 32659
all 32660
spec 34 13832 3729
spec 32661 8911 32662
spec 32655 13641 32663
subst 32639 32641 32512 32652 32664
refl 32635
law 32666
subst 32638 32634 32512 32665 32667
+ 13911 14240
+ 13125 32645
= 32669 32670
spec 32661 64 32662
spec 32671 32627 32672
subst 32633 32635 32513 32668 32673
* 685 1
+ 13641 32675
+ 13832 32676
+ 13911 32501
= 32678 32645
= 32501 1
+ 64 8911
+ 13641 32681
+ 13125 1829
+ 2856 32683
= 32684 1
+ 13641 8911
+ 64 32686
+ 2856 1829
+ 13125 32688
= 32689 14240
spec 29952 8911 29953
refl 32687
law 32692
subst 32690 32686 32627 32691 32693
+ 2856 14240
= 32695 32544
spec 30113 64 30114
spec 32696 8911 32697
subst 32685 32687 32628 32694 32698
= 32501 29135
= 32500 1
* 32518 1
* 32520 5
= 32703 1
+ 59 2427
+ 69 2815
= 32706 1
+ 64 2427
+ 13125 2815
= 32709 14240
refl 32708
law 32711
subst 32710 2427 8911 8929 32712
= 32706 8933
refl 32705
law 32715
subst 32714 59 64 29195 32716
subst 32707 32708 32681 32713 32717
spec 32602 1 32608
subst 32704 32705 32681 32718 32719
= 32500 64
refl 32675
law 32722
subst 32721 685 32518 32620 32723
subst 32701 32702 32681 32720 32724
refl 32676
law 32726
subst 32700 32675 32681 32725 32727
subst 32680 32682 32628 32699 32728
refl 32677
law 32730
subst 32679 32676 32628 32729 32731
+ 1 32501
= 32502 32733
+ 2792 32676
refl 32735
law 32736
subst 32734 2792 13832 16261 32737
subst 32510 32677 32629 32732 32738
subst 32510 32629 32513 32674 32739
subst 32510 32513 32514 32626 32740
subst 32504 128 17 32509 32741
subst 32494 685 142 32499 32742
mp 32490 32491 32743
intro 32744
mp 32487 3729 32745
intro 32746
gen 32747
mp 131 3729 32748
intro 32749
dne 32750
mp 32482 3729 32751
intro 32752
gen 32753
mp 146 3729 32754
intro 32755
dne 32756
intro 32757
intro 32758
gen 32759
gen 32760
gen 32761
gen 32762
mp 173 32478 32763
intro 32764
+ 22454 1
= 32766 148
imp 32767 89
all 32768
imp 32769 89
+ 722 142
+ 32771 1
= 32772 22454
imp 32773 89
all 32774
imp 32775 89
+ 22454 8
= 32777 148
spec 32774 8 3729
+ 32771 18
= 32780 5776
+ 27122 1
= 32780 32782
= 32780 1
+ 127 278
+ 5 32785
+ 1 32786
+ 685 128
+ 27122 5786
= 1 32789
= 32789 1
+ 32518 5776
+ 32520 32443
= 32793 1
+ 1 32785
+ 5 32795
spec 32 32785 27551
+ 278 5776
+ 5 32798
+ 722 32443
+ 17 32800
= 32801 25
= 32800 1
+ 1 22454
+ 5 32771
= 32805 8
spec 8950 127 8951
refl 32804
law 32808
subst 32806 22454 32785 32807 32809
spec 14265 1 14266
spec 17989 127 32811
subst 32803 32804 32795 32810 32812
refl 32799
law 32814
subst 32802 32798 32795 32813 32815
+ 32520 1
= 32817 14260
spec 14368 278 14369
spec 32818 5776 32819
subst 32794 32799 32796 32816 32820
subst 32794 32796 32787 32797 32821
+ 32518 128
+ 32520 5786
= 32824 32817
refl 32823
law 32826
subst 32825 128 5776 32092 32827
+ 1 5786
= 32789 32829
refl 32788
law 32831
subst 32830 685 32518 32620 32832
subst 32791 32823 32792 32828 32833
subst 32791 32792 32787 32822 32834
subst 32790 32788 32787 32835 32832
+ 32785 13
+ 142 722
+ 32838 18405
= 32839 1
+ 1 32518
+ 127 32841
+ 5 32520
+ 142 32843
= 32844 1
+ 127 32518
+ 1 32846
+ 142 32520
+ 5 32848
= 32849 8
+ 142 25
= 32851 32430
spec 27687 5 27688
spec 32852 278 32853
refl 32847
law 32855
subst 32850 32846 32786 32854 32856
spec 5766 32518 27695
subst 32845 32847 32787 32857 32858
+ 278 13
+ 127 32860
+ 722 18405
+ 142 32862
= 32863 143
= 32862 1
+ 1 685
+ 5 27122
= 32867 8
refl 32866
law 32869
subst 32868 685 32518 32620 32870
spec 17989 5 32811
subst 32865 32866 32841 32871 32872
refl 32861
law 32874
subst 32864 32860 32841 32873 32875
+ 32838 1
+ 142 4411
= 32877 32878
= 18481 27684
all 32880
spec 23 127 3729
spec 32881 278 32882
spec 32879 13 32883
subst 32840 32861 32842 32876 32884
subst 32840 32842 32787 32859 32885
+ 32785 8
+ 32838 18
= 32888 32877
refl 32887
law 32890
subst 32889 8 13 18439 32891
+ 1 18
= 32780 32893
refl 32777
law 32895
subst 32894 22454 32785 32807 32896
subst 32784 32887 32837 32892 32897
subst 32784 32837 32787 32886 32898
subst 32784 32787 32788 32836 32899
subst 32783 128 17 32509 32900
subst 32781 685 142 32499 32901
mp 32778 32779 32902
intro 32903
mp 32776 3729 32904
intro 32905
gen 32906
mp 131 3729 32907
intro 32908
dne 32909
mp 32770 3729 32910
intro 32911
gen 32912
mp 146 3729 32913
intro 32914
dne 32915
intro 32916
intro 32917
gen 32918
gen 32919
gen 32920
gen 32921
mp 160 32765 32922
intro 32923
= 5764 17
spec 19895 8 3729
+ 278 18
= 32927 1
= 32927 13
= 1 24913
subst 32930 5786 127 3729 25043
subst 3034 127 5786 32931 5742
+ 1 32443
+ 24913 5
= 1 32934
= 32934 1
+ 25205 5
= 32937 1
+ 5 12143
spec 32 142 27551
+ 17 685
= 32941 25
spec 13819 1 13820
refl 5765
law 32944
subst 32942 143 12143 32943 32945
+ 25205 1
+ 17 6744
= 32947 32948
spec 14368 142 14369
spec 32949 1 32950
subst 32938 5765 32939 32946 32951
subst 32938 32939 32933 32940 32952
= 32934 13
spec 13819 5 13820
refl 5787
law 32956
subst 32954 5786 32443 32955 32957
subst 32936 32452 32933 32953 32958
subst 32935 5787 32933 32959 32957
+ 142 13
+ 278 18405
= 32962 1
+ 5 24913
= 32964 8
refl 32829
law 32966
subst 32965 5786 32443 32955 32967
spec 17990 1 17991
spec 27686 5 32969
subst 32963 32829 32933 32968 32970
= 32927 6744
refl 5764
law 32973
subst 32972 8 13 18439 32974
subst 32928 32961 32933 32971 32975
subst 32928 32933 5787 32960 32976
subst 32929 5786 127 32932 32977
subst 32928 128 17 32509 32978
mp 32925 32926 32979
intro 32980
mp 19897 3729 32981
intro 32982
gen 32983
mp 131 3729 32984
intro 32985
dne 32986
mp 26812 3729 32987
intro 32988
gen 32989
mp 131 3729 32990
intro 32991
dne 32992
intro 32993
intro 32994
gen 32995
gen 32996
gen 32997
mp 141 32924 32998
intro 32999
= 14459 1
spec 121 0 3729
= 6636 1
subst 33003 5 1 3729 17622
mp 33001 33002 33004
intro 33005
intro 33006
gen 33007
gen 33008
mp 126 33000 33009
intro 33010
= 5872 208
spec 115 51 3729
subst 10943 208 335 14473 32244
subst 14456 335 208 33014 14453
mp 33012 33013 33015
intro 33016
gen 33017
mp 118 33011 33018
intro 33019
spec 110 1 3729
mp 3 33021 16985
intro 33022
gen 33023
mp 113 33020 33024
intro 33025
= 14457 1
spec 105 0 3729
mp 33027 33028 14463
intro 33029
gen 33030
mp 108 33026 33031
intro 33032
* 1 0
= 33034 0
spec 100 0 3729
mul0 1
law 33037
mp 33035 33036 33038
intro 33039
gen 33040
mp 103 33033 33041
intro 33042
spec 95 1 3729
mp 56 33044 8935
intro 33045
gen 33046
mp 98 33043 33047
intro 33048
spec 90 51 3729
mp 53 33050 8986
intro 33051
gen 33052
mp 93 33049 33053
intro 33054
* 69 208
* 5 208
* 17 33057
= 33056 33058
imp 84 33059
all 33060
* 59 0
* 5 33034
= 33062 33063
ind 84
* 69 0
= 33066 1
= 14984 70
= 1 14986
refl 33034
law 33070
subst 33069 33034 0 33038 33071
refl 14986
law 33073
subst 33068 0 33034 33072 33074
= 1 14984
subst 33076 14986 0 12873 33074
subst 8886 14986 33063 33075 33077
mul0 59
law 33079
subst 33067 0 33063 33078 33080
mp 33064 33065 33081
* 579 6
= 33083 1
+ 82 69
* 579 5
+ 33086 579
= 33087 1
+ 83 69
+ 30354 579
= 33090 1
+ 59 5
* 17 33092
+ 69 17
* 127 33094
= 33095 474
* 17 6
= 1 33097
mulS 5 1
law 33099
refl 33057
law 33101
subst 33098 33057 33092 33100 33102
refl 33093
law 33104
subst 33096 33092 33057 33103 33105
= 1 33095
* 127 2059
+ 30354 474
= 33108 33109
spec 13981 59 13982
spec 33110 5 33111
subst 33107 33093 33089 33112 33105
subst 33091 33093 33058 33106 33113
= 33087 29481
refl 33085
law 33116
subst 33115 82 83 3729 33117
subst 33088 33089 33058 33114 33118
mulS 69 1
law 33120
subst 33084 33085 33058 33119 33121
intro 33122
gen 33123
mp 33061 33082 33124
gen 33125
gen 33126
mp 87 33055 33127
intro 33128
* 18449 5
= 33130 1
* 1 18
* 5 18449
= 33133 1
+ 8526 64
+ 13641 13125
= 33136 1
+ 70 64
+ 163 13125
= 33139 2041
spec 66 1 3729
spec 65 5 33141
refl 33138
law 33143
subst 33140 64 59 33142 33144
= 33136 14642
spec 65 17 33141
refl 33135
law 33148
subst 33146 8526 70 33147 33149
subst 33137 33138 77 33145 33150
* 5 128
+ 13641 59
= 33152 33153
spec 73 17 8993
spec 33154 5 33155
subst 33134 33135 77 33151 33156
* 18449 1
* 1 18449
= 33158 33159
spec 66 18 3729
spec 33160 1 33161
subst 33131 33132 77 33157 33162
gen 33163
gen 33164
gen 33165
mp 81 33129 33166
intro 33167
* 17 32268
* 17 208
+ 69 33170
= 33169 33171
imp 72 33172
all 33173
* 5 14457
+ 59 14986
= 33175 33176
ind 72
* 17 14459
= 33179 1
+ 59 0
+ 69 0
= 33182 2059
refl 33181
law 33184
subst 33183 0 14986 33077 33185
= 1 33182
add0 59
law 33188
subst 33187 33181 59 33189 33185
subst 7548 33181 33176 33186 33190
= 33179 70
refl 33175
law 33193
subst 33192 14457 1 14463 33194
subst 33180 59 33176 33191 33195
mp 33177 33178 33196
* 127 32282
= 33198 1
* 17 9
* 127 1358
= 33201 1
+ 68 17
* 127 18
+ 33204 127
= 33205 1
+ 71 17
+ 579 163
+ 33208 127
= 33209 1
+ 70 17
+ 69 33211
+ 163 127
+ 579 33213
= 33214 2028
* 127 6
= 1 33216
mulS 17 1
law 33218
refl 33170
law 33220
subst 33217 33170 33211 33219 33221
refl 33212
law 33223
subst 33215 33211 33170 33222 33224
+ 33208 1
+ 579 2041
= 33226 33227
+ 17041 1
+ 1172 8
= 33229 33230
all 33231
spec 23 69 3729
spec 33232 70 33233
spec 33228 17 33234
subst 33210 33212 33171 33225 33235
= 33205 5776
refl 33203
law 33238
subst 33237 68 71 3729 33239
subst 33206 33207 33171 33236 33240
mulS 17 8
law 33242
subst 33202 33203 33171 33241 33243
= 33198 474
addS 5 1
law 33246
refl 33169
law 33248
subst 33245 32268 9 33247 33249
subst 33199 33200 33171 33244 33250
intro 33251
gen 33252
mp 33174 33197 33253
gen 33254
gen 33255
mp 75 33168 33256
intro 33257
= 33057 14589
imp 65 33259
all 33260
= 33034 48
ind 65
= 14986 1
subst 19136 48 0 19135 19138
subst 33264 0 48 33265 33038
mp 33262 33263 33266
= 33097 1
= 33094 1
= 1 14209
spec 62 1 3729
spec 61 5 33271
subst 33270 14589 14615 33272 14652
= 33094 42
refl 33092
law 33275
subst 33274 59 64 3729 33276
subst 33269 14615 14589 33273 33277
subst 33268 33092 14589 33278 33100
intro 33279
gen 33280
mp 33261 33267 33281
gen 33282
mp 67 33258 33283
intro 33284
* 6 208
+ 33057 208
= 33286 33287
imp 61 33288
all 33289
+ 33034 0
= 31323 33291
ind 61
= 31327 1
+ 14986 0
= 1 33295
add0 33034
law 33297
refl 33291
law 33299
subst 33296 33291 33034 33298 33300
subst 8886 33034 33291 33301 33072
subst 33294 0 33291 33302 31331
mp 33292 33293 33303
* 183 6
= 33305 1
+ 1655 183
= 33307 1
+ 60 6
+ 69 5
+ 33310 183
= 33311 1
+ 60 5
s 33313
+ 33310 17
s 33315
= 33316 1
+ 33092 1
s 33318
+ 33094 5
s 33320
= 33321 1
+ 33092 208
+ 33094 6
= 33324 32270
refl 33323
law 33326
subst 33325 33092 33057 33103 33327
= 1 33324
addS 33092 1
law 33330
subst 33329 33323 33319 33331 33327
subst 33322 33323 33287 33328 33332
= 33316 208
+ 33310 1
+ 2059 5
= 33335 33336
+ 668 1
+ 2028 5
= 33338 33339
all 33340
spec 29 59 3729
spec 33341 1 33342
spec 33337 5 33343
refl 33314
law 33345
subst 33334 33313 33318 33344 33346
subst 33317 33319 33287 33333 33347
addS 60 5
law 33349
subst 33312 33314 33287 33348 33350
= 33307 32274
subst 33352 58 60 3729 31448
subst 33308 33309 33287 33351 33353
mulS 6 1
law 33355
subst 33306 31446 33287 33354 33356
intro 33357
gen 33358
mp 33290 33304 33359
gen 33360
mp 63 33285 33361
intro 33362
* 51 208
= 33364 208
imp 56 33365
all 33366
= 23876 0
ind 56
mp 33368 33369 23957
* 51 6
= 33371 1
+ 55 51
+ 252 51
= 33374 1
+ 55 0
s 33376
+ 252 0
s 33378
= 33379 1
s 55
= 253 208
refl 33381
law 33383
subst 33382 55 1 3729 33384
= 33379 208
add0 55
law 33387
refl 33377
law 33389
subst 33386 33376 55 33388 33390
subst 33380 33381 208 33385 33391
addS 55 0
law 33393
subst 33375 33377 208 33392 33394
mulS 51 1
law 33396
subst 33372 33373 208 33395 33397
intro 33398
gen 33399
mp 33367 33370 33400
mp 57 33363 33401
intro 33402
= 8982 1
+ 33034 1
+ 14986 5
= 33406 1
= 33406 13
refl 33405
law 33409
subst 33408 33034 0 33038 33410
subst 33407 2 1 16985 33411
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
* 0 0
= 33423 0
ind 49
mul0 0
law 33426
mp 33424 33425 33427
* 0 6
= 33429 1
+ 48 0
+ 16987 0
= 33432 1
add0 48
law 33434
subst 33433 48 0 3729 33435
mulS 0 1
law 33437
subst 33430 33431 0 33436 33438
intro 33439
gen 33440
mp 33422 33428 33441
mp 50 33418 33442
intro 33443
= 128 25
imp 33445 7547
= 143 8
imp 33447 17056
all 33448
spec 40 17 3729
spec 33449 5 33450
spec 33446 1 33451
= 150 1
= 16343 1
spec 14 5 14452
subst 33454 13 8 33455 3729
subst 33453 42 8 33456 18021
mp 36 33452 33457
intro 33458
gen 33459
gen 33460
gen 33461
mp 47 33444 33462
intro 33463
+ 17 208
= 33465 32268
imp 33466 37
imp 38 33467
all 33468
= 14459 14457
imp 33470 119
ind 38
subst 33003 14457 1 14463 3729
subst 2010 14459 1 33473 32287
intro 33474
mp 33471 33472 33475
= 32325 9
inj 25 8
law 33478
+ 127 6
= 33480 1
subst 33481 32268 9 33247 3729
= 1 33480
addS 17 1
law 33484
refl 33465
law 33486
subst 33483 33465 32325 33485 33487
subst 32327 33465 9 33482 33488
mp 33477 33479 33489
mp 36 3729 33490
intro 33491
intro 33492
gen 33493
mp 33469 33476 33494
gen 33495
gen 33496
mp 41 33464 33497
intro 33498
+ 127 18
= 33500 1
+ 18449 5
= 33502 1
+ 18405 1
+ 18535 1
= 33505 27950
spec 14368 17 14369
spec 33506 1 33507
= 33502 13
spec 5777 5 5778
refl 19
law 33511
subst 33509 18 18405 33510 33512
subst 33503 33504 31 33508 33513
= 1 33502
+ 18449 1
= 33516 27949
spec 5789 5 5790
spec 33517 1 33518
subst 33515 19 20 33519 33512
subst 33501 19 31 33514 33520
gen 33521
gen 33522
gen 33523
mp 35 33499 33524
intro 33525
+ 17 13
+ 150 17
= 1 33528
spec 5789 1 5790
spec 14367 5 33530
refl 26
law 33532
subst 33529 26 33527 33531 33533
= 33500 128
refl 20
law 33536
subst 33535 8 13 18439 33537
subst 33501 33527 26 33534 33538
subst 33503 20 26 33539 33519
gen 33540
gen 33541
gen 33542
mp 30 33526 33543
intro 33544
+ 18 208
+ 17 32268
= 33546 33547
imp 21 33548
all 33549
+ 8 0
+ 5 14457
= 33551 33552
ind 21
+ 18 0
= 33555 1
= 18 25
= 1 14459
refl 14457
law 33559
subst 33558 14457 1 14463 33560
refl 8
law 33562
subst 33557 1 14457 33561 33563
add0 8
law 33565
subst 33556 8 33552 33564 33566
mp 33553 33554 33567
+ 18449 6
= 33569 1
s 19
s 33502
= 33572 1
s 20
s 33500
= 33575 1
+ 17 9
+ 127 1358
= 33578 128
= 1 32282
subst 33580 32268 9 33247 32298
refl 33577
law 33582
subst 33579 9 32268 33581 33583
= 1 33578
addS 17 8
law 33586
subst 33585 33577 33574 33587 33583
subst 33576 33577 33547 33584 33588
= 33572 208
refl 33571
law 33591
subst 33590 19 20 3729 33592
subst 33573 33574 33547 33589 33593
addS 18 1
law 33595
subst 33570 33571 33547 33594 33596
intro 33597
gen 33598
mp 33550 33568 33599
gen 33600
gen 33601
mp 24 33545 33602
intro 33603
= 32268 29663
imp 14 33605
all 33606
= 14457 2
ind 14
= 1 15084
refl 2
law 33611
subst 33610 2 1 16985 33612
subst 33001 1 2 33613 14463
mp 33608 33609 33614
= 1358 1
s 13
= 1 29666
spec 11 1 3729
spec 10 5 33619
subst 33618 29663 33617 33620 29711
= 1358 208
refl 9
law 33623
subst 33622 8 13 3729 33624
subst 33616 33617 29663 33621 33625
subst 32283 9 29663 33626 33247
intro 33627
gen 33628
mp 33607 33615 33629
gen 33630
mp 16 33604 33631
intro 33632
+ 6 208
s 32268
= 33634 33635
imp 10 33636
all 33637
+ 208 0
= 33639 14458
ind 10
+ 6 0
= 33642 1
subst 32222 1 14457 33561 32244
add0 208
law 33645
subst 33643 208 14458 33644 33646
mp 33640 33641 33647
+ 183 6
= 33649 1
s 7
s 29669
= 33652 1
s 9
s 1358
= 33655 208
refl 33654
law 33657
subst 33656 9 32268 33581 33658
= 33652 208
refl 33651
law 33661
subst 33660 7 9 3729 33662
subst 33653 33654 33635 33659 33663
addS 6 1
law 33665
subst 33650 33651 33635 33664 33666
intro 33667
gen 33668
mp 33638 33648 33669
gen 33670
mp 12 33633 33671
intro 33672
+ 0 208
= 33674 208
imp 3 33675
all 33676
= 11519 0
ind 3
mp 33678 33679 11521
+ 0 6
= 33681 1
s 2
s 15084
= 33684 208
refl 33683
law 33686
subst 33685 2 1 3729 33687
addS 0 1
law 33689
subst 33682 33683 208 33688 33690
intro 33691
gen 33692
mp 33677 33680 33693
mp 4 33673 33694"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (∀ n7 : Nat, (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, (((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n6) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n6) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6)))) → False)) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((n5 + (n6 * n16)) = (0 + (n6 * n17))) → False)) → False) → False)) → False) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n6) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n14 = n12)) → (((((∀ n15 : Nat, (((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n6) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n6) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6)))) → False)) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((n5 + (n6 * n16)) = (0 + (n6 * n17))) → False)) → False) → False)) → False) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n6) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, (((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n6) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n6) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6)))) → False)) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((n5 + (n6 * n16)) = (0 + (n6 * n17))) → False)) → False) → False)) → False) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n6) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n15 : Nat, (((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n6) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n6) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6)))) → False)) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n16 : Nat, (((∀ n17 : Nat, (((n5 + (n6 * n16)) = (0 + (n6 * n17))) → False)) → False) → False)) → False) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n6) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((n9 = ((Nat.succ (Nat.succ 0)) * n10)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + (n6 * n12)) = (n11 + (n6 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n5) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n5)))) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((Nat.succ 0) + n6) = n5)) → ((((∀ n8 : Nat, (((n5 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n5 * n8)) = (n6 + (n5 * n9))) → False)) → False) → False)) → False))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n5 = (Nat.succ 0)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((Nat.succ 0) + n6) = n5)) → ((((∀ n8 : Nat, (((n5 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = (Nat.succ n7)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n5) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n5)))) → False)) → False)))))))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + (n1 * n6)) = (n0 + (n1 * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 + n8) = n6)) → (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((((∃ n15 : Nat, ((((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n6)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n6)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6))))) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18)))))) → False) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, ((n5 + (n6 * n16)) = (0 + (n6 * n17))))) → False) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) ∧ (∃ n16 : Nat, (((Nat.succ n12) + n16) = n6))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n6))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n7)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n7))))) → (n14 = n12)) ∧ (((∃ n15 : Nat, ((((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n6)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n6)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6))))) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18)))))) → False) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, ((n5 + (n6 * n16)) = (0 + (n6 * n17))))) → False) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) ∧ (∃ n16 : Nat, (((Nat.succ n12) + n16) = n6))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n6))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n7)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n7))))) → False) → (n14 = (Nat.succ 0)))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((((∃ n15 : Nat, ((((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n6)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n6)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6))))) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18)))))) → False) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, ((n5 + (n6 * n16)) = (0 + (n6 * n17))))) → False) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) ∧ (∃ n16 : Nat, (((Nat.succ n12) + n16) = n6))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n6))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n7)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n7))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n15 : Nat, ((((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n6)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n6)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n6))))) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n16 * n16) + (n6 * n17)) = (n5 + (n6 * n18)))))) → False) ∧ (((∃ n16 : Nat, (∃ n17 : Nat, ((n5 + (n6 * n16)) = (0 + (n6 * n17))))) → False) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) ∧ (∃ n16 : Nat, (((Nat.succ n12) + n16) = n6))) ∧ (((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n6))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 * n15) + (n6 * n16)) = (n5 + (n6 * n17)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n7)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n7))))) → False) → (n14 = 0))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n9 = ((Nat.succ (Nat.succ 0)) * n10)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((n8 + (n6 * n12)) = (n11 + (n6 * n13)))))))))))))))))) → (((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))) ∧ (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12))))))))))))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n5)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n5)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n5))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (((Nat.succ 0) + n6) = n5)) ∧ ((∃ n8 : Nat, ((n5 + n8) = (Nat.succ 0))) → (n6 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n5 * n8)) = (n6 + (n5 * n9))))))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n5 = (Nat.succ 0)) → False) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (((Nat.succ 0) + n6) = n5)) ∧ ((∃ n8 : Nat, ((n5 + n8) = (Nat.succ 0))) → (n6 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → ((∃ n8 : Nat, ((n5 * n8) = (Nat.succ n7))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n5)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n5)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n5)))))))))))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + (n1 * n6)) = (n0 + (n1 * n7)))))) → False) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) ∧ ((n1 = (Nat.succ (Nat.succ 0))) → False))))))))))))))) :=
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
