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
  peanis_table% "v n5
* 0 0
v n4
* 2 2
+ 1 3
v n3
v n1
* 5 6
v n2
v n0
* 8 9
+ 7 10
* 11 9
* 8 6
* 5 9
+ 13 14
* 15 6
+ 12 16
+ 4 17
* 2 0
* 0 2
+ 19 20
* 11 6
* 15 9
+ 22 23
+ 21 24
+ 18 25
+ 23 22
+ 21 27
+ 16 12
+ 4 29
+ 28 30
= 26 31
all 32
all 33
all 34
all 35
all 36
all 37
+ 14 13
* 6 5
* 9 8
+ 40 41
+ 39 42
z
+ 43 44
+ 10 7
* 9 5
* 6 8
+ 47 48
+ 46 49
+ 50 44
= 45 51
all 52
all 53
all 54
all 55
* 39 6
* 46 9
+ 57 58
+ 4 59
+ 60 25
* 46 6
* 39 9
+ 62 63
+ 21 64
+ 65 30
= 61 66
all 67
all 68
all 69
all 70
all 71
all 72
+ 11 49
+ 74 44
+ 15 42
+ 76 44
= 75 77
all 78
all 79
all 80
all 81
+ 58 57
+ 4 83
+ 84 25
+ 63 62
+ 21 86
+ 87 30
= 85 88
all 89
all 90
all 91
all 92
all 93
all 94
bot
imp 95 96
imp 82 97
imp 98 96
imp 99 96
imp 73 100
imp 101 96
imp 102 96
imp 56 103
imp 104 96
imp 105 96
imp 38 106
imp 107 96"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n5
* 69 69
v n4
* 71 71
+ 70 72
v n3
* 74 5
+ 75 51
* 76 1
* 74 1
+ 50 78
* 79 5
+ 77 80
+ 73 81
* 71 69
* 69 71
+ 83 84
* 76 5
* 79 1
+ 86 87
+ 85 88
+ 82 89
+ 87 86
+ 85 91
+ 80 77
+ 73 93
+ 92 94
= 90 95
all 96
all 97
all 98
all 99
all 100
all 101
+ 78 50
* 5 74
* 1 17
+ 104 105
+ 103 106
+ 107 0
+ 51 75
* 1 74
* 5 17
+ 110 111
+ 109 112
+ 113 0
= 108 114
all 115
all 116
all 117
all 118
* 103 5
* 109 1
+ 120 121
+ 73 122
+ 123 89
* 109 5
* 103 1
+ 125 126
+ 85 127
+ 128 94
= 124 129
all 130
all 131
all 132
all 133
all 134
all 135
+ 76 112
+ 137 0
+ 79 106
+ 139 0
= 138 140
all 141
all 142
all 143
all 144
+ 121 120
+ 73 146
+ 147 89
+ 126 125
+ 85 149
+ 150 94
= 148 151
all 152
all 153
all 154
all 155
all 156
all 157
bot
imp 158 159
imp 145 160
imp 161 159
imp 162 159
imp 136 163
imp 164 159
imp 165 159
imp 119 166
imp 167 159
hyp
mp 102 169 169
mp 119 169 169
mp 136 169 169
mp 145 169 169
mp 158 173 169
intro 174
mp 162 172 175
intro 176
mp 165 171 177
intro 178
mp 168 170 179
intro 180
intro 181
v n6
* 183 183
+ 184 70
* 71 17
+ 75 186
* 187 5
* 71 5
* 74 17
+ 189 190
* 191 17
+ 188 192
+ 185 193
* 69 183
* 183 69
+ 195 196
+ 186 75
* 198 17
+ 190 189
* 200 5
+ 199 201
+ 197 202
+ 194 203
= 204 1
* 1 105
* 1 110
* 1 111
* 1 104
* 5 111
* 5 104
+ 83 70
+ 83 212
+ 72 213
+ 211 214
+ 210 215
+ 209 216
+ 209 217
+ 208 218
+ 208 219
+ 207 220
+ 206 221
* 191 5
* 187 17
+ 223 224
+ 197 225
* 200 17
* 198 5
+ 227 228
+ 185 229
+ 226 230
= 1 231
= 231 1
+ 83 83
+ 211 234
+ 208 235
+ 208 236
+ 207 237
+ 72 70
+ 210 239
+ 209 240
+ 209 241
+ 206 242
+ 238 243
* 5 71
* 5 245
* 17 74
* 5 247
* 17 71
* 17 249
+ 195 195
+ 250 251
+ 248 252
+ 248 253
+ 246 254
* 5 249
* 17 247
+ 70 184
+ 257 258
+ 256 259
+ 256 260
+ 211 261
+ 255 262
= 263 1
+ 206 220
+ 207 265
+ 211 1
+ 246 267
+ 246 1
+ 211 269
= 268 270
* 17 69
* 17 272
+ 273 8
+ 273 1
+ 5 275
= 274 276
all 277
spec 34 207 169
spec 278 206 279
spec 271 220 280
+ 237 243
+ 207 282
+ 254 262
+ 246 284
= 285 269
= 284 1
+ 206 219
+ 208 288
+ 248 267
+ 248 1
+ 211 291
= 290 292
* 74 71
* 17 294
+ 295 8
+ 295 1
+ 5 297
= 296 298
all 299
spec 34 208 169
spec 300 206 301
spec 293 219 302
+ 236 243
+ 208 304
+ 253 262
+ 248 306
= 307 291
= 306 1
+ 206 218
+ 208 310
spec 293 218 302
+ 235 243
+ 208 313
+ 252 262
+ 248 315
= 316 291
= 315 1
+ 210 214
+ 209 319
+ 209 320
+ 206 321
+ 211 322
+ 195 184
+ 195 324
+ 70 325
+ 257 326
+ 256 327
+ 256 328
+ 211 329
+ 250 330
= 331 1
+ 211 321
+ 206 333
+ 250 329
+ 211 335
= 336 267
= 335 1
+ 211 320
+ 209 339
+ 250 328
+ 256 341
+ 256 1
= 342 343
= 341 1
+ 211 319
+ 209 346
+ 250 327
+ 256 348
= 349 343
+ 257 1
+ 250 351
+ 250 1
+ 257 353
= 352 354
* 74 69
* 74 356
+ 357 8
+ 357 1
+ 5 359
= 358 360
all 361
spec 34 211 169
spec 362 210 363
spec 355 214 364
refl 347
law 366
subst 350 346 216 365 367
+ 250 343
+ 256 353
= 369 370
spec 362 209 363
spec 371 319 372
subst 345 347 217 368 373
refl 340
law 375
subst 344 339 217 374 376
spec 371 320 372
subst 338 340 218 377 378
refl 334
law 380
subst 337 333 218 379 381
+ 250 267
+ 211 353
= 383 384
spec 362 206 363
spec 385 321 386
subst 332 334 310 382 387
+ 234 243
+ 211 389
+ 251 262
+ 250 391
= 392 353
= 391 1
+ 72 212
+ 210 395
+ 209 396
+ 209 397
+ 206 398
+ 83 399
+ 70 324
+ 257 401
+ 256 402
+ 256 403
+ 211 404
+ 195 405
= 406 1
+ 83 398
+ 206 408
+ 195 404
+ 211 410
= 411 267
= 410 1
+ 83 397
+ 209 414
+ 195 403
+ 256 416
= 417 343
= 416 1
+ 83 396
+ 209 420
+ 195 402
+ 256 422
= 423 343
= 422 1
+ 83 395
+ 210 426
+ 195 401
+ 257 428
= 429 351
+ 70 1
+ 195 431
+ 195 1
+ 70 433
= 432 434
v n7
* 183 436
+ 437 8
+ 437 1
+ 5 439
= 438 440
all 441
spec 34 83 169
spec 442 72 443
spec 435 212 444
refl 427
law 446
subst 430 426 214 445 447
+ 195 351
+ 257 433
= 449 450
spec 442 210 443
spec 451 395 452
subst 425 427 319 448 453
refl 421
law 455
subst 424 420 319 454 456
+ 195 343
+ 256 433
= 458 459
spec 442 209 443
spec 460 396 461
subst 419 421 320 457 462
refl 415
law 464
subst 418 414 320 463 465
spec 460 397 461
subst 413 415 321 466 467
refl 409
law 469
subst 412 408 321 468 470
+ 195 267
+ 211 433
= 472 473
spec 442 206 443
spec 474 398 475
subst 407 409 322 471 476
+ 83 243
+ 83 478
+ 195 262
+ 195 480
= 481 433
= 480 1
+ 83 242
+ 206 484
+ 195 261
+ 211 486
= 487 267
= 486 1
+ 83 241
+ 209 490
+ 195 260
+ 256 492
= 493 343
= 492 1
+ 83 240
+ 209 496
+ 195 259
+ 256 498
= 499 343
= 498 1
+ 83 239
+ 210 502
+ 195 258
+ 257 504
= 505 351
spec 435 70 444
refl 503
law 508
subst 506 502 395 507 509
spec 451 239 452
subst 501 503 396 510 511
refl 497
law 513
subst 500 496 396 512 514
spec 460 240 461
subst 495 497 397 515 516
refl 491
law 518
subst 494 490 397 517 519
spec 460 241 461
subst 489 491 398 520 521
refl 485
law 523
subst 488 484 398 522 524
spec 474 242 475
subst 483 485 399 525 526
refl 479
law 528
subst 482 478 399 527 529
+ 251 1
+ 195 433
= 531 532
+ 437 5
+ 534 1
= 535 438
all 536
spec 23 83 169
spec 537 83 538
spec 533 243 539
subst 394 479 400 530 540
subst 394 400 322 477 541
refl 390
law 543
subst 393 389 322 542 544
+ 252 1
+ 250 531
= 546 547
+ 357 5
+ 549 1
= 550 358
all 551
spec 23 211 169
spec 552 234 553
spec 548 243 554
subst 318 390 323 545 555
subst 318 323 310 388 556
refl 314
law 558
subst 317 313 310 557 559
+ 253 1
+ 248 546
= 561 562
+ 295 5
+ 564 1
= 565 296
all 566
spec 23 208 169
spec 567 235 568
spec 563 243 569
subst 309 314 311 560 570
subst 309 311 288 312 571
refl 305
law 573
subst 308 304 288 572 574
+ 254 1
+ 248 561
= 576 577
spec 567 236 568
spec 578 243 579
subst 287 305 289 575 580
subst 287 289 265 303 581
refl 283
law 583
subst 286 282 265 582 584
+ 255 1
+ 246 576
= 586 587
+ 273 5
+ 589 1
= 590 274
all 591
spec 23 207 169
spec 592 237 593
spec 588 243 594
subst 264 283 266 585 595
subst 264 266 222 281 596
+ 238 94
+ 255 230
= 599 586
= 230 1
+ 209 210
+ 209 602
+ 206 603
+ 239 604
+ 256 257
+ 256 606
+ 211 607
+ 258 608
= 609 1
+ 210 70
+ 209 611
+ 209 612
+ 206 613
+ 72 614
+ 257 184
+ 256 616
+ 256 617
+ 211 618
+ 70 619
= 620 1
+ 72 613
+ 206 622
+ 70 618
+ 211 624
= 625 267
= 624 1
+ 72 612
+ 209 628
+ 70 617
+ 256 630
= 631 343
= 630 1
+ 72 611
+ 209 634
+ 70 616
+ 256 636
= 637 343
+ 70 351
+ 257 431
= 639 640
+ 184 8
+ 184 1
+ 5 643
= 642 644
all 645
spec 34 72 169
spec 646 210 647
spec 641 70 648
refl 635
law 650
subst 638 634 240 649 651
+ 70 343
+ 256 431
= 653 654
spec 646 209 647
spec 655 611 656
subst 633 635 241 652 657
refl 629
law 659
subst 632 628 241 658 660
spec 655 612 656
subst 627 629 242 661 662
refl 623
law 664
subst 626 622 242 663 665
+ 70 267
+ 211 431
= 667 668
spec 646 206 647
spec 669 613 670
subst 621 623 243 666 671
+ 70 604
+ 72 673
+ 184 608
+ 70 675
= 676 431
= 675 1
+ 70 603
+ 206 679
+ 184 607
+ 211 681
= 682 267
= 681 1
+ 70 602
+ 209 685
+ 184 606
+ 256 687
= 688 343
= 687 1
+ 70 210
+ 209 691
+ 184 257
+ 256 693
= 694 343
+ 1 184
= 643 696
spec 15 70 169
spec 697 210 698
refl 692
law 700
subst 695 691 611 699 701
+ 184 343
+ 256 643
= 703 704
* 436 436
+ 706 8
+ 706 1
+ 5 708
= 707 709
all 710
spec 34 70 169
spec 711 209 712
spec 705 210 713
subst 690 692 612 702 714
refl 686
law 716
subst 689 685 612 715 717
spec 705 602 713
subst 684 686 613 718 719
refl 680
law 721
subst 683 679 613 720 722
+ 184 267
+ 211 643
= 724 725
spec 711 206 712
spec 726 603 727
subst 678 680 614 723 728
refl 674
law 730
subst 677 673 614 729 731
+ 258 1
+ 70 643
= 733 734
+ 184 5
+ 736 1
= 737 642
all 738
spec 23 72 169
spec 739 70 740
spec 735 604 741
subst 610 674 615 732 742
subst 610 615 243 672 743
+ 239 93
+ 258 229
= 746 733
= 229 1
+ 206 209
+ 602 749
+ 211 256
+ 606 751
= 752 1
+ 206 602
+ 209 754
+ 256 267
+ 211 343
= 756 757
* 17 356
+ 759 8
+ 759 1
+ 5 761
= 760 762
all 763
spec 34 209 169
spec 764 206 765
spec 758 602 766
+ 210 749
+ 209 768
+ 257 751
+ 256 770
= 771 343
= 770 1
+ 210 209
+ 206 774
+ 257 256
+ 211 776
= 777 267
+ 1 257
= 351 779
spec 15 210 169
spec 780 209 781
refl 775
law 783
subst 778 774 602 782 784
+ 257 267
+ 211 351
= 786 787
* 74 294
+ 789 8
+ 789 1
+ 5 791
= 790 792
all 793
spec 34 210 169
spec 794 206 795
spec 788 209 796
subst 773 775 754 785 797
refl 769
law 799
subst 772 768 754 798 800
+ 606 1
+ 256 351
= 802 803
+ 759 5
+ 805 1
= 806 760
all 807
spec 23 209 169
spec 808 210 809
spec 804 749 810
subst 753 769 755 801 811
subst 753 755 604 767 812
+ 602 77
+ 606 228
= 815 802
= 228 1
+ 105 104
* 818 1
+ 104 249
* 820 5
= 821 1
* 105 1
* 104 1
+ 823 824
* 104 5
* 249 5
+ 826 827
= 828 1
+ 206 824
+ 211 827
= 831 267
= 827 1
* 5 110
* 17 245
= 835 1
* 45 74
* 111 1
* 5 51
= 838 839
spec 67 1 169
spec 66 5 841
spec 840 74 842
* 40 74
* 50 71
* 1 71
= 845 846
= 51 105
spec 47 5 169
spec 848 1 849
refl 844
law 851
subst 847 40 45 850 852
= 1 845
* 75 1
* 74 40
= 855 856
all 857
spec 67 5 169
spec 858 1 859
spec 65 74 860
subst 854 844 834 861 852
subst 836 844 837 853 862
subst 836 837 209 843 863
* 5 78
* 17 189
= 866 51
* 71 1
= 868 846
spec 47 74 169
spec 869 1 870
refl 865
law 872
subst 867 78 110 871 873
* 249 1
* 17 868
= 875 876
spec 858 74 859
spec 877 1 878
subst 833 865 834 874 879
subst 833 834 209 864 880
refl 830
law 882
subst 832 824 209 881 883
+ 1 827
= 828 885
= 826 1
* 1 51
* 5 75
= 889 40
= 78 110
spec 47 17 169
spec 891 1 892
refl 888
law 894
subst 890 51 105 893 895
= 824 865
spec 66 17 841
spec 897 1 898
subst 887 888 206 896 899
refl 825
law 901
subst 886 823 206 900 902
subst 829 830 749 884 903
* 820 1
+ 824 875
= 905 906
+ 249 5
* 908 1
+ 875 40
= 909 910
all 911
spec 61 105 169
spec 912 104 913
spec 907 1 914
subst 822 825 749 904 915
= 228 45
= 198 1
+ 249 1
+ 1 249
= 919 920
spec 15 104 169
spec 921 105 922
+ 104 51
+ 249 75
= 925 919
refl 924
law 927
subst 926 51 105 893 928
+ 1 75
= 198 930
spec 869 5 870
refl 76
law 933
subst 931 75 104 932 934
subst 918 924 106 929 935
subst 918 106 818 923 936
refl 77
law 938
subst 917 76 818 937 939
subst 817 819 749 916 940
refl 814
law 942
subst 816 77 749 941 943
+ 1 228
= 229 945
= 227 1
* 112 5
+ 245 247
* 949 17
= 950 1
* 110 5
* 111 5
+ 952 953
* 245 17
* 247 17
+ 955 956
= 957 1
+ 209 953
+ 256 956
= 960 343
= 956 1
* 5 50
* 17 190
= 964 51
spec 891 5 892
refl 963
law 967
subst 965 50 111 966 968
* 247 1
* 17 78
= 970 971
spec 858 17 859
spec 972 5 973
subst 962 963 210 969 974
refl 959
law 976
subst 961 953 210 975 977
+ 1 956
= 957 979
= 955 1
* 1 75
* 5 186
= 983 40
refl 982
law 985
subst 984 75 104 932 986
* 245 1
* 5 868
= 988 989
spec 66 74 841
spec 990 5 991
subst 981 982 209 987 992
refl 954
law 994
subst 980 952 209 993 995
subst 958 959 602 978 996
* 949 1
+ 988 970
= 998 999
+ 272 5
* 1001 1
* 272 1
+ 1003 40
= 1002 1004
all 1005
spec 61 110 169
spec 1006 111 1007
spec 1000 5 1008
subst 951 954 602 997 1009
= 227 105
= 200 1
+ 111 110
+ 247 1
+ 1 247
= 1014 1015
spec 15 111 169
spec 1016 110 1017
+ 111 78
+ 247 189
= 1020 1014
refl 1019
law 1022
subst 1021 78 110 871 1023
+ 1 189
= 200 1025
refl 79
law 1027
subst 1026 50 111 966 1028
subst 1012 1019 1013 1024 1029
subst 1012 1013 112 1018 1030
refl 80
law 1032
subst 1011 79 112 1031 1033
subst 947 948 602 1010 1034
refl 93
law 1036
subst 946 80 602 1035 1037
subst 748 814 750 944 1038
subst 748 750 604 813 1039
refl 745
law 1041
subst 747 93 604 1040 1042
+ 1 229
= 230 1044
spec 697 72 698
refl 94
law 1047
subst 1045 73 239 1046 1048
subst 601 745 605 1043 1049
subst 601 605 243 744 1050
refl 598
law 1052
subst 600 94 243 1051 1053
+ 1 230
= 231 1055
= 226 1
+ 208 211
+ 208 1058
+ 207 1059
+ 234 1060
+ 248 250
+ 248 1062
+ 246 1063
+ 251 1064
= 1065 1
+ 211 83
+ 208 1067
+ 208 1068
+ 207 1069
+ 83 1070
+ 250 195
+ 248 1072
+ 248 1073
+ 246 1074
+ 195 1075
= 1076 1
+ 83 1069
+ 207 1078
+ 195 1074
+ 246 1080
= 1081 269
= 1080 1
+ 83 1068
+ 208 1084
+ 195 1073
+ 248 1086
= 1087 291
= 1086 1
+ 83 1067
+ 208 1090
+ 195 1072
+ 248 1092
= 1093 291
+ 195 353
+ 250 433
= 1095 1096
spec 442 211 443
spec 1097 83 1098
refl 1091
law 1100
subst 1094 1090 235 1099 1101
+ 195 291
+ 248 433
= 1103 1104
spec 442 208 443
spec 1105 1067 1106
subst 1089 1091 236 1102 1107
refl 1085
law 1109
subst 1088 1084 236 1108 1110
spec 1105 1068 1106
subst 1083 1085 237 1111 1112
refl 1079
law 1114
subst 1082 1078 237 1113 1115
+ 195 269
+ 246 433
= 1117 1118
spec 442 207 443
spec 1119 1069 1120
subst 1077 1079 238 1116 1121
+ 83 1060
+ 83 1123
+ 195 1064
+ 195 1125
= 1126 433
= 1125 1
+ 83 1059
+ 207 1129
+ 195 1063
+ 246 1131
= 1132 269
= 1131 1
+ 83 1058
+ 208 1135
+ 195 1062
+ 248 1137
= 1138 291
= 1137 1
+ 83 211
+ 208 1141
+ 195 250
+ 248 1143
= 1144 291
+ 1 195
= 433 1146
spec 15 83 169
spec 1147 211 1148
refl 1142
law 1150
subst 1145 1141 1067 1149 1151
spec 1105 211 1106
subst 1140 1142 1068 1152 1153
refl 1136
law 1155
subst 1139 1135 1068 1154 1156
spec 1105 1058 1106
subst 1134 1136 1069 1157 1158
refl 1130
law 1160
subst 1133 1129 1069 1159 1161
spec 1119 1059 1120
subst 1128 1130 1070 1162 1163
refl 1124
law 1165
subst 1127 1123 1070 1164 1166
spec 533 1060 539
subst 1066 1124 1071 1167 1168
subst 1066 1071 238 1122 1169
+ 234 149
+ 251 225
= 1172 531
= 225 1
+ 207 208
+ 1175 1058
+ 246 248
+ 1177 1
+ 246 291
= 1178 1179
spec 592 208 593
spec 1180 1058 1181
+ 1175 125
+ 1177 224
= 1184 1178
= 224 1
* 818 5
* 820 17
= 1188 1
* 105 5
+ 1190 826
* 104 17
* 249 17
+ 1192 1193
= 1194 1
+ 208 826
+ 248 1193
= 1197 291
= 1193 1
* 17 186
= 1200 51
refl 889
law 1202
subst 1201 75 104 932 1203
spec 877 5 878
subst 1199 889 211 1204 1205
refl 1196
law 1207
subst 1198 826 211 1206 1208
+ 1 1193
= 1194 1210
= 1192 1
* 1 50
* 5 190
= 1214 40
refl 1213
law 1216
subst 1215 50 111 966 1217
spec 897 5 898
subst 1212 1213 208 1218 1219
refl 1191
law 1221
subst 1211 1190 208 1220 1222
subst 1195 1196 1058 1209 1223
spec 907 5 914
subst 1189 1191 1058 1224 1225
= 224 105
= 187 1
+ 105 75
+ 104 186
+ 104 1
= 1230 1231
refl 1229
law 1233
subst 1232 75 104 932 1234
+ 1 186
= 187 1236
refl 109
law 1238
subst 1237 51 105 893 1239
subst 1228 1229 818 1235 1240
refl 125
law 1242
subst 1227 109 818 1241 1243
subst 1186 1187 1058 1226 1244
refl 1183
law 1246
subst 1185 125 1058 1245 1247
+ 1 224
= 225 1249
= 223 1
* 112 1
* 949 5
= 1253 1
* 110 1
+ 1255 838
* 245 5
* 247 5
+ 1257 1258
= 1259 1
+ 207 838
+ 246 1258
= 1262 269
= 1258 1
* 5 105
* 17 104
= 1266 1
* 45 17
spec 840 17 842
* 40 17
* 50 74
= 1271 110
refl 1270
law 1273
subst 1272 40 45 850 1274
= 1 1271
spec 65 17 860
subst 1276 1270 1265 1277 1274
subst 1267 1270 1268 1275 1278
subst 1267 1268 208 1269 1279
* 17 75
= 1281 51
refl 839
law 1283
subst 1282 51 105 893 1284
spec 972 1 973
subst 1264 839 1265 1285 1286
subst 1264 1265 208 1280 1287
refl 1261
law 1289
subst 1263 838 208 1288 1290
+ 1 1258
= 1259 1292
= 1257 1
* 1 78
* 5 189
= 1296 40
refl 1295
law 1298
subst 1297 78 110 871 1299
spec 990 1 991
subst 1294 1295 207 1300 1301
refl 1256
law 1303
subst 1293 1255 207 1302 1304
subst 1260 1261 1175 1291 1305
spec 1000 1 1008
subst 1254 1256 1175 1306 1307
= 223 45
= 191 1
+ 110 50
+ 245 190
+ 245 1
= 1312 1313
refl 1311
law 1315
subst 1314 50 111 966 1316
+ 1 190
= 191 1318
refl 103
law 1320
subst 1319 78 110 871 1321
subst 1310 1311 112 1317 1322
refl 126
law 1324
subst 1309 103 112 1323 1325
subst 1251 1252 1175 1308 1326
refl 149
law 1328
subst 1250 126 1175 1327 1329
subst 1174 1183 1176 1248 1330
subst 1174 1176 1060 1182 1331
refl 1171
law 1333
subst 1173 149 1060 1332 1334
+ 1 225
= 226 1336
= 197 433
* 183 1
* 1 183
= 1339 1340
spec 47 69 169
spec 1341 71 1342
refl 85
law 1344
subst 1338 84 83 1343 1345
refl 150
law 1347
subst 1337 85 234 1346 1348
subst 1057 1171 1061 1335 1349
subst 1057 1061 238 1170 1350
refl 151
law 1352
subst 1056 150 238 1351 1353
subst 233 598 244 1054 1354
subst 233 244 222 597 1355
subst 232 151 222 1356 1353
+ 243 238
+ 262 255
= 1359 1
+ 242 238
+ 206 1361
+ 261 255
+ 211 1363
= 1364 267
= 1363 1
+ 208 217
+ 208 1367
+ 207 1368
+ 209 1369
+ 250 326
+ 257 1371
+ 256 1372
+ 248 1373
+ 248 1374
+ 246 1375
+ 256 1376
= 1377 1
+ 209 1368
+ 207 1379
+ 256 1375
+ 246 1381
= 1382 269
= 1381 1
+ 209 1367
+ 208 1385
+ 256 1374
+ 248 1387
= 1388 291
+ 256 291
+ 248 343
= 1390 1391
spec 764 208 765
spec 1392 217 1393
refl 1386
law 1395
subst 1389 1385 219 1394 1396
spec 1392 1367 1393
subst 1384 1386 220 1397 1398
refl 1380
law 1400
subst 1383 1379 220 1399 1401
+ 256 269
+ 246 343
= 1403 1404
spec 764 207 765
spec 1405 1368 1406
subst 1378 1380 221 1402 1407
+ 241 238
+ 209 1409
+ 260 255
+ 256 1411
= 1412 343
= 1411 1
+ 208 216
+ 208 1415
+ 207 1416
+ 209 1417
+ 248 1372
+ 248 1419
+ 246 1420
+ 256 1421
= 1422 1
+ 209 1416
+ 207 1424
+ 256 1420
+ 246 1426
= 1427 269
= 1426 1
+ 209 1415
+ 208 1430
+ 256 1419
+ 248 1432
= 1433 291
spec 1392 216 1393
refl 1431
law 1436
subst 1434 1430 1367 1435 1437
spec 1392 1415 1393
subst 1429 1431 1368 1438 1439
refl 1425
law 1441
subst 1428 1424 1368 1440 1442
spec 1405 1416 1406
subst 1423 1425 1369 1443 1444
+ 240 238
+ 209 1446
+ 259 255
+ 256 1448
= 1449 343
= 1448 1
+ 208 215
+ 208 1452
+ 207 1453
+ 210 1454
+ 248 1371
+ 248 1456
+ 246 1457
+ 257 1458
= 1459 1
+ 210 1453
+ 207 1461
+ 257 1457
+ 246 1463
= 1464 269
= 1463 1
+ 210 1452
+ 208 1467
+ 257 1456
+ 248 1469
= 1470 291
+ 257 291
+ 248 351
= 1472 1473
spec 794 208 795
spec 1474 215 1475
refl 1468
law 1477
subst 1471 1467 1415 1476 1478
spec 1474 1452 1475
subst 1466 1468 1416 1479 1480
refl 1462
law 1482
subst 1465 1461 1416 1481 1483
+ 257 269
+ 246 351
= 1485 1486
spec 794 207 795
spec 1487 1453 1488
subst 1460 1462 1417 1484 1489
+ 239 238
+ 210 1491
+ 258 255
+ 257 1493
= 1494 351
= 1493 1
+ 211 213
+ 208 1497
+ 208 1498
+ 207 1499
+ 72 1500
+ 250 325
+ 248 1502
+ 248 1503
+ 246 1504
+ 70 1505
= 1506 1
+ 72 1499
+ 207 1508
+ 70 1504
+ 246 1510
= 1511 269
= 1510 1
+ 72 1498
+ 208 1514
+ 70 1503
+ 248 1516
= 1517 291
= 1516 1
+ 72 1497
+ 208 1520
+ 70 1502
+ 248 1522
= 1523 291
+ 70 353
+ 250 431
= 1525 1526
spec 646 211 647
spec 1527 213 1528
refl 1521
law 1530
subst 1524 1520 215 1529 1531
+ 70 291
+ 248 431
= 1533 1534
spec 646 208 647
spec 1535 1497 1536
subst 1519 1521 1452 1532 1537
refl 1515
law 1539
subst 1518 1514 1452 1538 1540
spec 1535 1498 1536
subst 1513 1515 1453 1541 1542
refl 1509
law 1544
subst 1512 1508 1453 1543 1545
+ 70 269
+ 246 431
= 1547 1548
spec 646 207 647
spec 1549 1499 1550
subst 1507 1509 1454 1546 1551
+ 70 238
+ 72 1553
+ 184 255
+ 70 1555
= 1556 431
= 1555 1
+ 70 237
+ 207 1559
+ 184 254
+ 246 1561
= 1562 269
= 1561 1
+ 70 236
+ 208 1565
+ 184 253
+ 248 1567
= 1568 291
= 1567 1
+ 70 235
+ 208 1571
+ 184 252
+ 248 1573
= 1574 291
= 1573 1
+ 70 234
+ 211 1577
+ 184 251
+ 250 1579
= 1580 353
= 1579 1
+ 70 83
+ 83 1583
+ 184 195
+ 195 1585
= 1586 433
spec 697 83 698
refl 1584
law 1589
subst 1587 1583 212 1588 1590
+ 184 433
+ 195 643
= 1592 1593
spec 711 83 712
spec 1594 83 1595
subst 1582 1584 213 1591 1596
refl 1578
law 1598
subst 1581 1577 213 1597 1599
+ 184 353
+ 250 643
= 1601 1602
spec 711 211 712
spec 1603 234 1604
subst 1576 1578 1497 1600 1605
refl 1572
law 1607
subst 1575 1571 1497 1606 1608
+ 184 291
+ 248 643
= 1610 1611
spec 711 208 712
spec 1612 235 1613
subst 1570 1572 1498 1609 1614
refl 1566
law 1616
subst 1569 1565 1498 1615 1617
spec 1612 236 1613
subst 1564 1566 1499 1618 1619
refl 1560
law 1621
subst 1563 1559 1499 1620 1622
+ 184 269
+ 246 643
= 1624 1625
spec 711 207 712
spec 1626 237 1627
subst 1558 1560 1500 1623 1628
refl 1554
law 1630
subst 1557 1553 1500 1629 1631
spec 735 238 741
subst 1496 1554 1501 1632 1633
subst 1496 1501 1454 1552 1634
refl 1492
law 1636
subst 1495 1491 1454 1635 1637
+ 259 1
+ 257 733
= 1639 1640
+ 789 5
+ 1642 1
= 1643 790
all 1644
spec 23 210 169
spec 1645 239 1646
spec 1641 238 1647
subst 1451 1492 1455 1638 1648
subst 1451 1455 1417 1490 1649
refl 1447
law 1651
subst 1450 1446 1417 1650 1652
+ 260 1
+ 256 1639
= 1654 1655
spec 808 240 809
spec 1656 238 1657
subst 1414 1447 1418 1653 1658
subst 1414 1418 1369 1445 1659
refl 1410
law 1661
subst 1413 1409 1369 1660 1662
+ 261 1
+ 256 1654
= 1664 1665
spec 808 241 809
spec 1666 238 1667
subst 1366 1410 1370 1663 1668
subst 1366 1370 221 1408 1669
refl 1362
law 1671
subst 1365 1361 221 1670 1672
+ 262 1
+ 211 1664
= 1674 1675
+ 250 5
+ 1677 1
+ 250 8
= 1678 1679
all 1680
spec 23 206 169
spec 1681 242 1682
spec 1676 238 1683
subst 1360 1362 222 1673 1684
+ 243 89
+ 262 203
= 1687 1674
= 203 1
+ 234 88
+ 251 202
= 1691 531
= 202 1
+ 1058 1175
+ 1062 1177
= 1695 1
+ 207 1058
+ 208 1697
+ 248 269
= 1699 1179
spec 300 207 301
spec 1700 1058 1701
+ 211 1175
+ 208 1703
+ 250 1177
+ 248 1705
= 1706 291
= 1705 1
+ 211 208
+ 207 1709
+ 250 248
+ 246 1711
= 1712 269
+ 1 250
= 353 1714
spec 15 211 169
spec 1715 208 1716
refl 1710
law 1718
subst 1713 1709 1058 1717 1719
+ 250 269
+ 246 353
= 1721 1722
spec 362 207 363
spec 1723 208 1724
subst 1708 1710 1697 1720 1725
refl 1704
law 1727
subst 1707 1703 1697 1726 1728
+ 1062 1
+ 248 353
= 1730 1731
spec 567 211 568
spec 1732 1175 1733
subst 1696 1704 1698 1729 1734
subst 1696 1698 1060 1702 1735
+ 1058 87
+ 1062 201
= 1738 1730
= 201 1
= 201 45
refl 87
law 1742
subst 1741 79 112 1031 1743
subst 1740 1252 1175 1308 1744
refl 1737
law 1746
subst 1739 87 1175 1745 1747
+ 1 201
= 202 1749
= 199 1
= 199 105
refl 86
law 1753
subst 1752 76 818 937 1754
subst 1751 1187 1058 1226 1755
refl 88
law 1757
subst 1750 86 1058 1756 1758
subst 1693 1737 1694 1748 1759
subst 1693 1694 1060 1736 1760
refl 1690
law 1762
subst 1692 88 1060 1761 1763
+ 1 202
= 203 1765
refl 89
law 1767
subst 1766 85 234 1346 1768
subst 1689 1690 1061 1764 1769
subst 1689 1061 238 1170 1770
refl 1686
law 1772
subst 1688 89 238 1771 1773
+ 1 203
= 204 1775
= 194 1
+ 239 146
+ 258 193
= 1779 733
= 193 1
+ 749 602
+ 751 1
= 1783 757
spec 1681 209 1682
spec 1784 602 1785
+ 749 120
+ 751 192
= 1788 1783
= 192 1
= 192 105
refl 120
law 1792
subst 1791 103 112 1323 1793
subst 1790 948 602 1010 1794
refl 1787
law 1796
subst 1789 120 602 1795 1797
+ 1 192
= 193 1799
= 188 1
= 188 45
refl 121
law 1803
subst 1802 109 818 1241 1804
subst 1801 819 749 916 1805
refl 146
law 1807
subst 1800 121 749 1806 1808
subst 1781 1787 1782 1798 1809
subst 1781 1782 604 1786 1810
refl 1778
law 1812
subst 1780 146 604 1811 1813
+ 1 193
= 194 1815
refl 147
law 1817
subst 1816 73 239 1046 1818
subst 1777 1778 605 1814 1819
subst 1777 605 243 744 1820
refl 148
law 1822
subst 1776 147 243 1821 1823
subst 205 1686 1358 1774 1824
subst 205 1358 222 1685 1825
subst 205 222 151 1357 1826
gen 1827
gen 1828
gen 1829
gen 1830
gen 1831
gen 1832
mp 158 182 1833
intro 1834
+ 198 949
+ 1836 0
= 1837 1
+ 111 104
+ 110 1839
+ 105 1840
+ 249 104
+ 200 1842
+ 1843 0
= 1 1844
= 1844 1
+ 1841 0
add0 1841
law 1848
+ 1 0
= 1844 1850
= 1843 1
+ 112 818
+ 949 820
= 1854 1
+ 105 1839
+ 110 1856
+ 245 1231
+ 104 1313
= 1858 1859
+ 272 8
+ 272 1
+ 5 1862
= 1861 1863
all 1864
spec 34 110 169
spec 1865 105 1866
spec 1860 1839 1867
+ 111 818
+ 110 1869
+ 247 820
+ 245 1871
= 1872 1313
+ 247 1231
+ 104 1014
= 1874 1875
+ 294 8
+ 294 1
+ 5 1878
= 1877 1879
all 1880
spec 34 111 169
spec 1881 105 1882
spec 1876 104 1883
refl 1870
law 1885
subst 1873 1869 1856 1884 1886
+ 949 1
+ 245 1014
= 1888 1889
+ 1001 1
= 1891 1861
all 1892
spec 23 110 169
spec 1893 111 1894
spec 1890 818 1895
subst 1855 1870 1857 1887 1896
subst 1855 1857 1841 1868 1897
+ 112 106
+ 949 1842
= 1900 1888
refl 1899
law 1902
subst 1901 106 818 923 1903
+ 1 1842
= 1843 1905
refl 139
law 1907
subst 1906 79 112 1031 1908
subst 1852 1899 1853 1904 1909
subst 1852 1853 1841 1898 1910
refl 140
law 1912
subst 1851 139 1841 1911 1913
subst 1846 1847 1841 1849 1914
subst 1845 140 1841 1915 1913
= 1837 1850
= 1836 1
+ 818 112
+ 820 949
= 1920 1
+ 104 112
+ 105 1922
+ 249 949
+ 104 1924
= 1925 1231
= 1924 1
+ 104 111
+ 110 1928
+ 249 247
+ 245 1930
= 1931 1313
spec 921 111 922
refl 1929
law 1934
subst 1932 1928 1839 1933 1935
+ 249 1313
+ 245 919
= 1937 1938
+ 356 8
+ 356 1
+ 5 1941
= 1940 1942
all 1943
spec 34 104 169
spec 1944 110 1945
spec 1939 111 1946
subst 1927 1929 1840 1936 1947
refl 1923
law 1949
subst 1926 1922 1840 1948 1950
+ 820 1
+ 104 919
= 1952 1953
+ 908 1
+ 249 8
= 1955 1956
all 1957
spec 23 105 169
spec 1958 104 1959
spec 1954 112 1960
subst 1921 1923 1841 1951 1961
+ 1 949
= 1836 1963
refl 137
law 1965
subst 1964 76 818 937 1966
subst 1918 1919 1841 1962 1967
refl 138
law 1969
subst 1917 137 1841 1968 1970
subst 1838 1847 1841 1849 1971
subst 1838 1841 140 1916 1972
gen 1973
gen 1974
gen 1975
gen 1976
mp 145 1835 1977
intro 1978
+ 192 188
+ 185 1980
+ 1981 203
= 1982 1
+ 224 223
+ 197 1984
+ 1985 230
= 1 1986
= 1986 1
= 1986 1055
= 1985 1
+ 234 127
+ 251 1984
= 1992 531
= 1984 1
+ 1058 126
+ 1062 223
= 1996 1730
refl 1995
law 1998
subst 1997 126 1175 1327 1999
+ 1 223
= 1984 2001
refl 127
law 2003
subst 2002 125 1058 1245 2004
subst 1994 1995 1694 2000 2005
subst 1994 1694 1060 1736 2006
refl 1991
law 2008
subst 1993 127 1060 2007 2009
+ 1 1984
= 1985 2011
refl 128
law 2013
subst 2012 85 234 1346 2014
subst 1990 1991 1061 2010 2015
subst 1990 1061 238 1170 2016
refl 129
law 2018
subst 1989 128 238 2017 2019
subst 1988 598 244 1054 2020
subst 1988 244 222 597 2021
subst 1987 129 222 2022 2019
= 1982 1775
= 1981 1
+ 239 122
+ 258 1980
= 2027 733
= 1980 1
+ 602 121
+ 606 188
= 2031 802
refl 2030
law 2033
subst 2032 121 749 1806 2034
+ 1 188
= 1980 2036
refl 122
law 2038
subst 2037 120 602 1795 2039
subst 2029 2030 750 2035 2040
subst 2029 750 604 813 2041
refl 2026
law 2043
subst 2028 122 604 2042 2044
+ 1 1980
= 1981 2046
refl 123
law 2048
subst 2047 73 239 1046 2049
subst 2025 2026 605 2045 2050
subst 2025 605 243 744 2051
refl 124
law 2053
subst 2024 123 243 2052 2054
subst 1983 1686 1358 1774 2055
subst 1983 1358 222 1685 2056
subst 1983 222 129 2023 2057
gen 2058
gen 2059
gen 2060
gen 2061
gen 2062
gen 2063
mp 136 1979 2064
intro 2065
+ 191 1842
+ 2067 0
= 2068 1
+ 187 949
+ 2070 0
= 1 2071
= 2071 1
= 2071 1850
= 2070 1
= 2070 1963
refl 113
law 2077
subst 2076 109 818 1241 2078
subst 2075 1919 1841 1962 2079
refl 114
law 2081
subst 2074 113 1841 2080 2082
subst 2073 1847 1841 1849 2083
subst 2072 114 1841 2084 2082
= 2068 1850
= 2067 1
= 2067 1905
refl 107
law 2089
subst 2088 103 112 1323 2090
subst 2087 1899 1853 1904 2091
subst 2087 1853 1841 1898 2092
refl 108
law 2094
subst 2086 107 1841 2093 2095
subst 2069 1847 1841 1849 2096
subst 2069 1841 114 2085 2097
gen 2098
gen 2099
gen 2100
gen 2101
mp 119 2066 2102
intro 2103
+ 228 227
+ 185 2105
+ 2106 203
= 2107 1
+ 201 199
+ 197 2109
+ 2110 230
= 1 2111
= 2111 1
= 2111 1055
= 2110 1
+ 234 91
+ 251 2109
= 2117 531
= 2109 1
+ 1175 86
+ 1177 199
= 2121 1178
refl 2120
law 2123
subst 2122 86 1058 1756 2124
+ 1 199
= 2109 2126
refl 91
law 2128
subst 2127 87 1175 1745 2129
subst 2119 2120 1176 2125 2130
subst 2119 1176 1060 1182 2131
refl 2116
law 2133
subst 2118 91 1060 2132 2134
+ 1 2109
= 2110 2136
refl 92
law 2138
subst 2137 85 234 1346 2139
subst 2115 2116 1061 2135 2140
subst 2115 1061 238 1170 2141
refl 95
law 2143
subst 2114 92 238 2142 2144
subst 2113 598 244 1054 2145
subst 2113 244 222 597 2146
subst 2112 95 222 2147 2144
= 2107 1775
= 2106 1
+ 239 81
+ 258 2105
= 2152 733
= 2105 1
+ 749 80
+ 751 227
= 2156 1783
refl 2155
law 2158
subst 2157 80 602 1035 2159
+ 1 227
= 2105 2161
refl 81
law 2163
subst 2162 77 749 941 2164
subst 2154 2155 1782 2160 2165
subst 2154 1782 604 1786 2166
refl 2151
law 2168
subst 2153 81 604 2167 2169
+ 1 2105
= 2106 2171
refl 82
law 2173
subst 2172 73 239 1046 2174
subst 2150 2151 605 2170 2175
subst 2150 605 243 744 2176
refl 90
law 2178
subst 2149 82 243 2177 2179
subst 2108 1686 1358 1774 2180
subst 2108 1358 222 1685 2181
subst 2108 222 95 2148 2182
gen 2183
gen 2184
gen 2185
gen 2186
gen 2187
gen 2188
mp 102 2104 2189
intro 2190
s 1
* 50 2192
* 5 2192
* 17 2194
= 2193 2195
imp 65 2196
all 2197
* 40 0
* 1 0
* 5 2200
= 2199 2201
ind 65
* 50 0
= 2204 1
= 0 1
* 5 0
* 17 0
= 2208 51
= 1 2207
mul0 1
law 2211
refl 2200
law 2213
subst 2210 2200 0 2212 2214
refl 2207
law 2216
subst 2209 0 2200 2215 2217
= 1 2208
mul0 5
law 2220
subst 2219 2207 0 2221 2217
subst 2206 2207 2201 2218 2222
mul0 40
law 2224
subst 2205 0 2201 2223 2225
mp 2202 2203 2226
* 190 6
= 2228 1
+ 63 50
* 190 5
+ 2231 190
= 2232 1
+ 64 50
* 74 50
+ 2235 190
= 2236 1
+ 40 5
* 17 2238
+ 50 17
* 74 2240
= 2241 78
* 17 6
= 1 2243
mulS 5 1
law 2245
refl 2194
law 2247
subst 2244 2194 2238 2246 2248
refl 2239
law 2250
subst 2242 2238 2194 2249 2251
= 1 2241
+ 50 1
* 74 2254
+ 2235 78
= 2255 2256
* 71 8
+ 189 868
= 2258 2259
all 2260
spec 55 17 169
spec 2261 40 2262
spec 2257 5 2263
subst 2253 2239 2234 2264 2251
subst 2237 2239 2195 2252 2265
= 2232 1318
refl 2230
law 2268
subst 2267 63 64 169 2269
subst 2233 2234 2195 2266 2270
mulS 50 1
law 2272
subst 2229 2230 2195 2271 2273
intro 2274
gen 2275
mp 2198 2227 2276
gen 2277
gen 2278
mp 68 2191 2279
intro 2280
+ 74 17
* 2282 5
= 2283 1
* 1 18
* 5 2282
= 2286 1
+ 105 45
= 1928 1
+ 51 45
+ 75 111
+ 75 1
= 2291 2292
spec 47 1 169
spec 46 5 2294
refl 2290
law 2296
subst 2293 45 40 2295 2297
+ 1 111
= 1928 2299
spec 46 17 2294
refl 2288
law 2302
subst 2300 105 51 2301 2303
subst 2289 2290 58 2298 2304
+ 74 1
* 5 2306
+ 104 40
= 2307 2308
spec 55 1 169
spec 54 17 2310
spec 2309 5 2311
subst 2287 2288 58 2305 2312
* 2282 1
* 1 2282
= 2314 2315
spec 47 18 169
spec 2316 1 2317
subst 2284 2285 58 2313 2318
gen 2319
gen 2320
gen 2321
mp 62 2281 2322
intro 2323
+ 5 2192
* 17 2325
* 17 2192
+ 50 2327
= 2326 2328
imp 53 2329
all 2330
* 5 1850
+ 40 2207
= 2332 2333
ind 53
+ 5 0
* 17 2336
= 2337 1
= 50 1
+ 40 0
+ 50 0
= 2341 2254
refl 2340
law 2343
subst 2342 0 2207 2222 2344
= 1 2341
add0 40
law 2347
subst 2346 2340 40 2348 2344
subst 2339 2340 2333 2345 2349
= 2337 51
add0 1
law 2352
refl 2332
law 2354
subst 2351 1850 1 2353 2355
subst 2338 40 2333 2350 2356
mp 2334 2335 2357
+ 17 6
* 74 2359
= 2360 1
* 17 9
s 18
* 74 2363
= 2364 1
+ 49 17
* 74 18
+ 2367 74
= 2368 1
+ 52 17
+ 190 75
+ 2371 74
= 2372 1
+ 51 17
+ 50 2374
+ 75 74
+ 190 2376
+ 190 1
= 2377 2378
* 74 6
= 1 2380
mulS 17 1
law 2382
refl 2327
law 2384
subst 2381 2327 2374 2383 2385
refl 2375
law 2387
subst 2379 2374 2327 2386 2388
+ 2371 1
+ 190 2292
= 2390 2391
* 71 74
+ 2393 5
+ 2394 1
+ 2393 8
= 2395 2396
all 2397
spec 23 50 169
spec 2398 51 2399
spec 2392 17 2400
subst 2373 2375 2328 2389 2401
+ 1 74
= 2368 2403
refl 2366
law 2405
subst 2404 49 52 169 2406
subst 2369 2370 2328 2402 2407
mulS 17 8
law 2409
subst 2365 2366 2328 2408 2410
= 2360 78
addS 5 1
law 2413
refl 2326
law 2415
subst 2412 2325 9 2414 2416
subst 2361 2362 2328 2411 2417
intro 2418
gen 2419
mp 2331 2358 2420
gen 2421
gen 2422
mp 56 2324 2423
intro 2424
* 2192 5
= 2194 2426
imp 46 2427
all 2428
= 2200 36
ind 46
= 2207 1
* 0 5
= 1 2433
spec 37 1 169
refl 36
law 2436
subst 2434 36 0 2435 2437
subst 2432 0 36 2438 2212
mp 2430 2431 2439
= 2243 1
= 2240 1
+ 45 5
* 6 17
= 1 2444
spec 43 1 169
spec 42 5 2446
refl 2426
law 2448
subst 2445 2426 2443 2447 2449
+ 1 17
= 2240 2451
refl 2238
law 2453
subst 2452 40 45 169 2454
subst 2442 2443 2426 2450 2455
subst 2441 2238 2426 2456 2246
intro 2457
gen 2458
mp 2429 2440 2459
gen 2460
mp 48 2425 2461
intro 2462
* 6 2192
+ 2194 2192
= 2464 2465
imp 42 2466
all 2467
* 2192 0
+ 2200 0
= 2469 2470
ind 42
* 6 0
= 2473 1
+ 2207 0
= 1 2475
add0 2200
law 2477
refl 2470
law 2479
subst 2476 2470 2200 2478 2480
subst 2206 2200 2470 2481 2215
mul0 2192
law 2483
subst 2474 0 2470 2482 2484
mp 2471 2472 2485
s 17
* 2487 6
= 2488 1
+ 39 6
* 2487 5
+ 2491 2487
= 2492 1
+ 41 6
+ 50 5
+ 2495 2487
= 2496 1
+ 41 5
s 2498
+ 2495 17
s 2500
= 2501 1
+ 2238 1
s 2503
+ 2240 5
s 2505
= 2506 1
+ 2238 2192
+ 2240 6
+ 1 6
= 2509 2510
refl 2508
law 2512
subst 2511 2238 2194 2249 2513
= 1 2509
addS 2238 1
law 2516
subst 2515 2508 2504 2517 2513
subst 2507 2508 2465 2514 2518
= 2501 2192
+ 2495 1
+ 2254 5
= 2521 2522
+ 190 5
+ 2524 1
+ 2378 5
= 2525 2526
all 2527
spec 29 40 169
spec 2528 1 2529
spec 2523 5 2530
refl 2499
law 2532
subst 2520 2498 2503 2531 2533
subst 2502 2504 2465 2519 2534
addS 41 5
law 2536
subst 2497 2499 2465 2535 2537
+ 1 2487
= 2492 2539
refl 2490
law 2541
subst 2540 39 41 169 2542
subst 2493 2494 2465 2538 2543
mulS 6 1
law 2545
subst 2489 2490 2465 2544 2546
intro 2547
gen 2548
mp 2468 2486 2549
gen 2550
mp 44 2463 2551
intro 2552
* 0 2192
= 2554 0
imp 37 2555
all 2556
* 0 0
= 2558 0
ind 37
mul0 0
law 2561
mp 2559 2560 2562
* 0 6
= 2564 1
+ 36 0
+ 2433 0
= 2567 1
add0 36
law 2569
subst 2568 36 0 169 2570
mulS 0 1
law 2572
subst 2565 2566 0 2571 2573
intro 2574
gen 2575
mp 2557 2563 2576
mp 38 2553 2577
intro 2578
+ 74 18
= 2580 1
+ 2282 5
= 2582 1
+ 5 17
+ 2584 1
+ 17 74
+ 2586 1
+ 17 2306
= 2587 2588
+ 74 5
+ 2590 1
+ 74 8
= 2591 2592
all 2593
spec 23 5 169
spec 2594 17 2595
spec 2589 1 2596
= 2582 13
= 2306 2403
spec 15 17 169
spec 2599 5 2600
refl 19
law 2602
subst 2598 18 2584 2601 2603
subst 2583 2585 31 2597 2604
= 1 2582
+ 2282 1
+ 74 25
= 2607 2608
+ 71 5
+ 2610 1
+ 71 8
= 2611 2612
all 2613
spec 23 17 169
spec 2614 5 2615
spec 2609 1 2616
subst 2606 19 20 2617 2603
subst 2581 19 31 2605 2618
gen 2619
gen 2620
gen 2621
mp 35 2579 2622
intro 2623
+ 17 13
+ 2590 17
= 1 2626
spec 2614 1 2615
spec 2593 5 2628
refl 26
law 2630
subst 2627 26 2625 2629 2631
= 2580 2306
= 25 2451
spec 15 5 169
spec 2634 1 2635
refl 20
law 2637
subst 2633 8 13 2636 2638
subst 2581 2625 26 2632 2639
subst 2583 20 26 2640 2617
gen 2641
gen 2642
gen 2643
mp 30 2624 2644
intro 2645
+ 18 2192
+ 17 2325
= 2647 2648
imp 21 2649
all 2650
+ 8 0
+ 5 1850
= 2652 2653
ind 21
+ 18 0
= 2656 1
= 18 25
= 1 2336
refl 1850
law 2660
subst 2659 1850 1 2353 2661
refl 8
law 2663
subst 2658 1 1850 2662 2664
add0 8
law 2666
subst 2657 8 2653 2665 2667
mp 2654 2655 2668
+ 2282 6
= 2670 1
s 19
s 2582
= 2673 1
s 20
s 2580
= 2676 1
+ 17 9
+ 74 2363
= 2679 2306
= 1 2359
refl 2325
law 2682
subst 2681 2325 9 2414 2683
refl 2678
law 2685
subst 2680 9 2325 2684 2686
= 1 2679
addS 17 8
law 2689
subst 2688 2678 2675 2690 2686
subst 2677 2678 2648 2687 2691
= 2673 2192
refl 2672
law 2694
subst 2693 19 20 169 2695
subst 2674 2675 2648 2692 2696
addS 18 1
law 2698
subst 2671 2672 2648 2697 2699
intro 2700
gen 2701
mp 2651 2669 2702
gen 2703
gen 2704
mp 24 2646 2705
intro 2706
+ 2192 5
= 2325 2708
imp 14 2709
all 2710
= 1850 2
ind 14
= 2336 1
+ 0 5
= 1 2715
spec 3 1 169
refl 2
law 2718
subst 2716 2 1 2717 2719
subst 2714 1 2 2720 2353
mp 2712 2713 2721
= 2359 1
= 2363 1
s 13
+ 6 17
= 1 2726
spec 11 1 169
spec 10 5 2728
refl 2708
law 2730
subst 2727 2708 2725 2729 2731
= 2363 2192
refl 9
law 2734
subst 2733 8 13 169 2735
subst 2724 2725 2708 2732 2736
subst 2723 9 2708 2737 2414
intro 2738
gen 2739
mp 2711 2722 2740
gen 2741
mp 16 2707 2742
intro 2743
+ 6 2192
s 2325
= 2745 2746
imp 10 2747
all 2748
+ 2192 0
s 1850
= 2750 2751
ind 10
+ 6 0
= 2754 1
= 6 2192
refl 2192
law 2757
subst 2756 1 1850 2662 2758
add0 2192
law 2760
subst 2755 2192 2751 2759 2761
mp 2752 2753 2762
+ 2487 6
= 2764 1
s 7
+ 2487 5
s 2767
= 2768 1
s 9
s 2363
= 2771 2192
refl 2770
law 2773
subst 2772 9 2325 2684 2774
= 2768 2192
refl 2766
law 2777
subst 2776 7 9 169 2778
subst 2769 2770 2746 2775 2779
addS 6 1
law 2781
subst 2765 2766 2746 2780 2782
intro 2783
gen 2784
mp 2749 2763 2785
gen 2786
mp 12 2744 2787
intro 2788
+ 0 2192
= 2790 2192
imp 3 2791
all 2792
+ 0 0
= 2794 0
ind 3
add0 0
law 2797
mp 2795 2796 2798
+ 0 6
= 2800 1
s 2
s 2715
= 2803 2192
refl 2802
law 2805
subst 2804 2 1 169 2806
addS 0 1
law 2808
subst 2801 2802 2192 2807 2809
intro 2810
gen 2811
mp 2793 2799 2812
mp 4 2789 2813"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n5) + (n3 * n4)) * n4) + (((n3 * n5) + (n2 * n4)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n5) + (n2 * n4)) * n4) + (((n2 * n5) + (n3 * n4)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) + 0) = ((((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1))) + 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n5) + (n3 * n4)) * n4) + (((n3 * n5) + (n2 * n4)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n5) + (n2 * n4)) * n4) + (((n2 * n5) + (n3 * n4)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) + 0) = ((((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1))) + 0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))))))) :=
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
